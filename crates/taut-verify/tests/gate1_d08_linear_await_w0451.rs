//! Gate 1 PR-B1 Comprehensive Verification & MIR Lowering Tests:
//! 1. Unified `D-08` checked integer arithmetic & checked narrowing/sign-changing `as` casts
//!    (zero `--strict-overflow` mode toggle, `ProofSet` elision, `@verify.checkfree` `E0622`,
//!    `wrapping { x as T }` opt-out, and `x as? T` across all fixed-width ints / refined / `@distinct`).
//! 2. `VF-08` / `DEF-156` (`E0862`): ban live `@linear` resources across `ExprKind::Await`
//!    in straight-line, branches, loops, enum/Result/Option/tuple containers, and sibling temporaries.
//! 3. `W0451`: suppressible redundant runtime check warning for `@distinct` / `type ... where`
//!    invariants + zero-cost dead-branch folding (`const_if_conds`), with 100% silence on all
//!    exemptions (`requires`, generics, `comptime`, `unsafe`, `@ffi.export`, `@verify.model_check`,
//!    `@test`, `@allow(redundant_check)`).

use taut_mir::{MirInst, MirValue, eval_mir_fn, lower_program_to_ssa_mir};
use taut_syntax::{expand_program, parse};
use taut_verify::{TrapKind, check_program, check_program_cli_with_meta, collect_residual_traps};

fn parse_expanded(src: &str) -> taut_syntax::Program {
    let mut prog = parse(src).unwrap_or_else(|e| panic!("parse failed: {}\n{}", e, src));
    expand_program(&mut prog).unwrap_or_else(|e| panic!("expand failed: {:?}\n{}", e, src));
    prog
}

fn lower_verified_mir(src: &str) -> (taut_verify::CheckReport, taut_mir::MirProgram) {
    let prog = parse_expanded(src);
    let rep = check_program(&prog);
    assert!(
        rep.ok,
        "expected program to verify cleanly, got diagnostics: {:?}\n{}",
        rep.diagnostics,
        src
    );
    let mir = lower_program_to_ssa_mir(&prog, &rep.mir.to_mir_hints());
    (rep, mir)
}

fn fn_has_trap(mir: &taut_mir::MirProgram, fn_name: &str) -> bool {
    let mf = mir
        .functions
        .iter()
        .find(|f| f.name == fn_name)
        .unwrap_or_else(|| panic!("MIR function `{}` not found", fn_name));
    mf.blocks
        .iter()
        .any(|bb| bb.insts.iter().any(|i| matches!(i, MirInst::Trap { .. })))
}

// =========================================================================
// 1. Unified D-08 Checked Integer Arithmetic & Checked Narrowing/Sign-Changing Casts
// =========================================================================

#[test]
fn d08_checked_arith_and_narrowing_casts_trap_elide_wrap_and_checkfree() {
    let src = r#"
import std.verify

pub pure fn unproved_add(a Int, b Int) Int {
    a + b
}

@verify.checkfree
pub pure fn proved_add(a Int, b Int) Int
    requires 0 <= a && a <= 1000 && 0 <= b && b <= 1000
{
    a + b
}

@verify.checkfree
pub pure fn wrapped_add(a Int, b Int) Int {
    wrapping { a + b }
}

pub pure fn cast_u8_unchecked(x Int) UInt8 {
    x as UInt8
}

pub pure fn cast_i32_unchecked(x Int) Int32 {
    x as Int32
}

pub pure fn cast_u64_from_neg_unchecked(x Int) UInt64 {
    x as UInt64
}

pub pure fn cast_int_from_u64_unchecked(u UInt64) Int {
    u as Int
}

pub pure fn cast_i32_to_u32_unchecked(x Int32) UInt32 {
    x as UInt32
}

@verify.checkfree
pub pure fn cast_u8_masked_elided(x Int) UInt8 {
    (x & 255) as UInt8
}

@verify.checkfree
pub pure fn cast_u8_guarded_elided(x Int) UInt8
    requires 0 <= x && x <= 255
{
    x as UInt8
}

@verify.checkfree
pub pure fn cast_u64_nonneg_elided(x Int) UInt64
    requires x >= 0
{
    x as UInt64
}

@verify.checkfree
pub pure fn cast_u8_wrapping(x Int) UInt8 {
    wrapping { x as UInt8 }
}

@verify.checkfree
pub pure fn cast_u64_wrapping(x Int) UInt64 {
    wrapping { x as UInt64 }
}

@verify.checkfree
pub pure fn cast_int_from_u64_wrapping(u UInt64) Int {
    wrapping { u as Int }
}

pub pure fn u64_max_val() UInt64 {
    wrapping { (-1) as UInt64 }
}

pub pure fn trap_300_u8() Int {
    (300 as UInt8) as Int
}

pub pure fn trap_neg1_u64() Int {
    let u = (-1) as UInt64
    wrapping { u as Int }
}

pub pure fn trap_u64_max_to_int() Int {
    let u = u64_max_val()
    u as Int
}

pub pure fn trap_i32_neg1_to_u32() Int {
    let n = (-1) as Int32
    (n as UInt32) as Int
}
"#;
    let prog = parse_expanded(src);
    let (rep, mir) = lower_verified_mir(src);

    // Proved functions must have ZERO `MirInst::Trap` and record infallible casts / no-overflow proofs!
    assert!(!fn_has_trap(&mir, "cast_u8_masked_elided"), "masked `(x & 255) as UInt8` must elide trap");
    assert!(!fn_has_trap(&mir, "cast_u8_guarded_elided"), "guarded `x as UInt8` must elide trap");
    assert!(!fn_has_trap(&mir, "cast_u64_nonneg_elided"), "non-neg `x as UInt64` must elide trap");
    assert!(!fn_has_trap(&mir, "cast_u8_wrapping"), "wrapping `x as UInt8` must elide trap");
    assert!(!fn_has_trap(&mir, "cast_u64_wrapping"), "wrapping `x as UInt64` must elide trap");
    assert!(!fn_has_trap(&mir, "cast_int_from_u64_wrapping"), "wrapping `u as Int` must elide trap");

    // Unproved casts MUST emit `MirInst::Trap` and report residual NarrowingCast in `--report-traps`!
    assert!(fn_has_trap(&mir, "cast_u8_unchecked"));
    assert!(fn_has_trap(&mir, "cast_u64_from_neg_unchecked"));
    assert!(fn_has_trap(&mir, "cast_int_from_u64_unchecked"));
    assert!(fn_has_trap(&mir, "cast_i32_to_u32_unchecked"));

    let traps = collect_residual_traps(&prog, &rep, false);
    assert!(
        traps.residual_traps.iter().any(|t| t.function == "cast_int_from_u64_unchecked" && t.kind == TrapKind::NarrowingCast),
        "UInt64 as Int must be reported as residual NarrowingCast: {:?}",
        traps.residual_traps
    );
    assert!(
        traps.residual_traps.iter().all(|t| t.function != "cast_u8_masked_elided" && t.function != "cast_u8_wrapping"),
        "proved/wrapping casts must have 0 residual traps: {:?}",
        traps.residual_traps
    );

    // Runtime MIR evaluation:
    // - Unproved overflow traps
    let err_ov = eval_mir_fn(&mir, "unproved_add", &[MirValue::Int(i64::MAX), MirValue::Int(1)])
        .expect_err("unproved i64::MAX + 1 must trap");
    assert!(err_ov.contains("overflow"), "got: {}", err_ov);

    // - Wrapping arithmetic wraps cleanly
    assert_eq!(
        eval_mir_fn(&mir, "wrapped_add", &[MirValue::Int(i64::MAX), MirValue::Int(1)]).unwrap(),
        MirValue::Int(i64::MIN)
    );

    // - Unproved narrowing/sign-changing casts trap deterministically on out-of-range inputs
    for fname in ["trap_300_u8", "trap_neg1_u64", "trap_u64_max_to_int", "trap_i32_neg1_to_u32"] {
        let err = eval_mir_fn(&mir, fname, &[])
            .unwrap_err();
        assert!(
            err.contains("integer overflow") && err.contains("cast out of range"),
            "`{}` must trap with cast overflow, got: {}",
            fname,
            err
        );
    }

    // - In-range values pass checked casts cleanly
    assert_eq!(
        eval_mir_fn(&mir, "cast_u8_unchecked", &[MirValue::Int(200)]).unwrap(),
        MirValue::Int(200)
    );
    assert!(eval_mir_fn(&mir, "cast_u8_unchecked", &[MirValue::Int(-1)]).is_err());
    assert!(eval_mir_fn(&mir, "cast_u8_unchecked", &[MirValue::Int(256)]).is_err());
    assert!(eval_mir_fn(&mir, "cast_i32_unchecked", &[MirValue::Int(3_000_000_000)]).is_err());
    assert_eq!(
        eval_mir_fn(&mir, "cast_i32_unchecked", &[MirValue::Int(-42)]).unwrap(),
        MirValue::Int(-42)
    );

    // - Wrapping casts perform explicit two's-complement bit truncation
    assert_eq!(
        eval_mir_fn(&mir, "cast_u8_wrapping", &[MirValue::Int(300)]).unwrap(),
        MirValue::Int(44)
    );
    assert_eq!(
        eval_mir_fn(&mir, "cast_u64_wrapping", &[MirValue::Int(-1)]).unwrap(),
        MirValue::Int(-1) // raw i64 bits of u64::MAX
    );
    assert_eq!(
        eval_mir_fn(&mir, "cast_int_from_u64_wrapping", &[MirValue::Int(-1)]).unwrap(),
        MirValue::Int(-1)
    );

    // - `@verify.checkfree` MUST reject unproved narrowing/sign-changing casts with E0622!
    for bad_cf in [
        "import std.verify\n@verify.checkfree\npub fn f(x Int) UInt8 { x as UInt8 }",
        "import std.verify\n@verify.checkfree\npub fn f(x Int) UInt64 { x as UInt64 }",
        "import std.verify\n@verify.checkfree\npub fn f(u UInt64) Int { u as Int }",
        "import std.verify\n@verify.checkfree\npub fn f(x Int32) UInt32 { x as UInt32 }",
    ] {
        let rep_bad = check_program(&parse_expanded(bad_cf));
        assert!(
            !rep_bad.ok && rep_bad.diagnostics.iter().any(|d| d.code == "E0622"),
            "@verify.checkfree must reject unproved narrowing cast with E0622:\n{}\ngot: {:?}",
            bad_cf,
            rep_bad.diagnostics
        );
    }
}

#[test]
fn d08_fallible_try_cast_as_q_covers_all_fixed_widths_refined_and_distinct() {
    let src = r#"
pub type SmallByte = Int where self >= 0 && self <= 100
@distinct pub type Port = Int where self >= 0 && self <= 65535

pub pure fn check_try_casts() Int {
    var score = 0
    // Out-of-range literals return Err(...) cleanly (NOT E0416!)
    match 300 as? UInt8 {
        Ok(_) => {}
        Err(_) => { score += 1 }
    }
    match 200 as? UInt8 {
        Ok(v) => { if (v as Int) == 200 { score += 1 } }
        Err(_) => {}
    }
    match (-1) as? Byte {
        Ok(_) => {}
        Err(_) => { score += 1 }
    }
    match 127 as? Int8 {
        Ok(v) => { if (v as Int) == 127 { score += 1 } }
        Err(_) => {}
    }
    match 128 as? Int8 {
        Ok(_) => {}
        Err(_) => { score += 1 }
    }
    match (-1) as? UInt16 {
        Ok(_) => {}
        Err(_) => { score += 1 }
    }
    match 40000 as? Int16 {
        Ok(_) => {}
        Err(_) => { score += 1 }
    }
    match (-1) as? UInt32 {
        Ok(_) => {}
        Err(_) => { score += 1 }
    }
    match 3000000000 as? Int32 {
        Ok(_) => {}
        Err(_) => { score += 1 }
    }
    match (-1) as? UInt64 {
        Ok(_) => {}
        Err(_) => { score += 1 }
    }
    match (-1) as? USize {
        Ok(_) => {}
        Err(_) => { score += 1 }
    }
    let big_u64 = wrapping { (-1) as UInt64 }
    match big_u64 as? Int {
        Ok(_) => {}
        Err(_) => { score += 1 }
    }
    match (42 as UInt64) as? ISize {
        Ok(v) => { if (v as Int) == 42 { score += 1 } }
        Err(_) => {}
    }
    score
}

pub pure fn verify_refined_and_distinct_try_casts(a Int, b Int) Int {
    var score = 0
    match a as? SmallByte {
        Ok(v) => { if v == 50 { score += 1 } }
        Err(_) => { score += 1 }
    }
    match b as? Port {
        Ok(p) => { if p.raw() == 8080 { score += 1 } }
        Err(_) => { score += 1 }
    }
    score
}
"#;
    let (rep, mir) = lower_verified_mir(src);
    assert!(rep.ok, "refined & @distinct `as?` must verify cleanly: {:?}", rep.diagnostics);
    assert_eq!(
        eval_mir_fn(&mir, "check_try_casts", &[]).unwrap(),
        MirValue::Int(13)
    );
}

// =========================================================================
// 2. VF-08 / DEF-156 (`E0862`): Ban Live `@linear` Resources Across `await`
// =========================================================================

#[test]
fn vf08_e0862_rejects_live_linear_across_await_and_accepts_consumed_before_await() {
    let prelude = r#"
@linear pub record Tx { id Int }

impl Tx {
    pub fn commit(self) Int { self.id }
}

pub enum TxWrap {
    Holding(Tx)
    Empty
}

pub fn close_wrap(w TxWrap) Int {
    match w {
        TxWrap.Holding(t) => t.commit()
        TxWrap.Empty => 0
    }
}

pub fn pair_consume(t Tx, extra Int) Int {
    t.commit() + extra
}

pub async fn remote_step() Int {
    42
}
"#;

    // Negative controls: EVERY one MUST fail closed with `E0862`!
    let bad_cases: &[(&str, &str)] = &[
        (
            "straight_line_linear_across_await",
            r#"
pub async fn bad_straight(tok Tx) Int {
    let v = await remote_step()
    tok.commit() + v
}
"#,
        ),
        (
            "branch_linear_across_await",
            r#"
pub async fn bad_branch(tok Tx, flag Bool) Int {
    if flag {
        let v = await remote_step()
        return tok.commit() + v
    }
    tok.commit()
}
"#,
        ),
        (
            "while_loop_linear_across_await",
            r#"
pub async fn bad_loop(tok Tx, n Int) Int {
    var i = 0
    var acc = 0
    while i < n {
        acc = acc + await remote_step()
        i = i + 1
    }
    tok.commit() + acc
}
"#,
        ),
        (
            "enum_wrapping_linear_across_await",
            r#"
pub async fn bad_enum(w TxWrap) Int {
    let v = await remote_step()
    close_wrap(w) + v
}
"#,
        ),
        (
            "option_wrapping_linear_across_await",
            r#"
pub async fn bad_option(opt Option[Tx]) Int {
    let v = await remote_step()
    match opt {
        Some(t) => t.commit() + v
        None => v
    }
}
"#,
        ),
        (
            "result_wrapping_linear_across_await",
            r#"
pub async fn bad_result(res Result[Tx, Int]) Int {
    let v = await remote_step()
    match res {
        Ok(t) => t.commit() + v
        Err(e) => e + v
    }
}
"#,
        ),
        (
            "tuple_wrapping_linear_across_await",
            r#"
pub async fn bad_tuple(p (Tx, Int)) Int {
    let v = await remote_step()
    let (t, n) = p
    t.commit() + n + v
}
"#,
        ),
        (
            "call_arg_linear_before_later_await_arg",
            r#"
pub async fn bad_call_sibling(tok Tx) Int {
    pair_consume(tok, await remote_step())
}
"#,
        ),
        (
            "tuple_lit_linear_before_later_await_elem",
            r#"
pub async fn bad_tuple_sibling(tok Tx) Int {
    let (t, v) = (tok, await remote_step())
    t.commit() + v
}
"#,
        ),
    ];

    for (label, body) in bad_cases {
        let src = format!("{}\n{}", prelude, body);
        let rep = check_program(&parse_expanded(&src));
        assert!(
            !rep.ok && rep.diagnostics.iter().any(|d| d.code == "E0862"),
            "case `{}` MUST fail closed with E0862, got: {:?}",
            label,
            rep.diagnostics
        );
    }

    // Positive controls: consuming `@linear` BEFORE `await` (or creating/consuming AFTER `await`)
    // MUST pass cleanly with 0 diagnostics!
    let ok_src = r#"
import std.verify

@linear pub record Tx { id Int }

impl Tx {
    pub fn commit(self) Int { self.id }
}

@verify.gate
pub fn mint_tx(id Int) Tx {
    Tx { id = id }
}

pub async fn remote_step() Int {
    42
}

pub async fn ok_consume_before_await(tok Tx) Int {
    let id = tok.commit()
    let v = await remote_step()
    id + v
}

pub async fn ok_branch_consume_before_await(tok Tx, flag Bool) Int {
    let base = if flag { tok.commit() + 1 } else { tok.commit() }
    let v = await remote_step()
    base + v
}

pub async fn ok_create_and_consume_after_await() Int {
    let v = await remote_step()
    let t = mint_tx(v)
    t.commit()
}
"#;
    let rep_ok = check_program(&parse_expanded(ok_src));
    assert!(
        rep_ok.ok,
        "valid consume-before-await async fns must pass cleanly, got: {:?}",
        rep_ok.diagnostics
    );
}

// =========================================================================
// 3. W0451: Redundant Runtime Check Warning for `@distinct` / `type ... where`
// =========================================================================

#[test]
fn w0451_emits_warning_folds_dead_branch_and_respects_all_exemptions() {
    let warn_src = r#"
pub type Pos = Int where self >= 0
@distinct pub type Port = Int where self >= 0 && self <= 65535

pub fn redundant_alias_false(x Pos) Int {
    if x < 0 {
        -1
    } else {
        x
    }
}

pub fn redundant_alias_true(x Pos) Int {
    if x >= 0 {
        x
    } else {
        -1
    }
}

pub fn redundant_distinct_raw(p Port) Int {
    if p.raw() < 0 {
        -1
    } else {
        p.raw()
    }
}

pub fn redundant_distinct_let_raw(p Port) Int {
    let r = p.raw()
    if r > 65535 {
        -1
    } else {
        r
    }
}
"#;
    let prog_warn = parse_expanded(warn_src);
    let rep_warn = check_program(&prog_warn);
    assert!(
        rep_warn.ok && rep_warn.diagnostics.is_empty(),
        "W0451 must be a non-fatal warning (ok=true, 0 errors), got: {:?}",
        rep_warn.diagnostics
    );
    let w0451_count = rep_warn.warnings.iter().filter(|w| w.code == "W0451").count();
    assert_eq!(
        w0451_count, 4,
        "expected exactly 4 W0451 warnings (Pos false, Pos true, Port.raw(), let r = Port.raw()), got: {:?}",
        rep_warn.warnings
    );
    assert_eq!(
        rep_warn.mir.hir.const_if_conds.len(),
        4,
        "expected all 4 redundant if-conditions recorded in const_if_conds for zero-cost codegen folding"
    );

    // Verify MIR actually folds the dead branch (no conditional `Branch` left in `redundant_alias_false`)!
    let (_, mir_warn) = lower_verified_mir(warn_src);
    let mf_false = mir_warn
        .functions
        .iter()
        .find(|f| f.name == "redundant_alias_false")
        .unwrap();
    let has_branch = mf_false
        .blocks
        .iter()
        .any(|bb| matches!(bb.term, taut_mir::MirTerminator::Branch { .. }));
    assert!(
        !has_branch,
        "MIR must fold W0451-proved dead `if x < 0` check away (0 runtime branches), blocks: {:?}",
        mf_false.blocks
    );
    assert_eq!(
        eval_mir_fn(&mir_warn, "redundant_alias_false", &[MirValue::Int(42)]).unwrap(),
        MirValue::Int(42)
    );
    assert_eq!(
        eval_mir_fn(&mir_warn, "redundant_alias_true", &[MirValue::Int(42)]).unwrap(),
        MirValue::Int(42)
    );
    // Also verify MIR folded the dead branches on `@distinct Port` functions too (0 conditional Branch!)
    for fname in ["redundant_distinct_raw", "redundant_distinct_let_raw"] {
        let mf = mir_warn
            .functions
            .iter()
            .find(|f| f.name == fname)
            .unwrap();
        assert!(
            !mf.blocks
                .iter()
                .any(|bb| matches!(bb.term, taut_mir::MirTerminator::Branch { .. })),
            "MIR must fold W0451-proved dead branch in `{}`: {:?}",
            fname,
            mf.blocks
        );
    }

    // STRICT EXEMPTIONS: EVERY ONE OF THESE MUST BE 100% SILENT (0 warnings)!
    let silent_src = r#"
import std.ffi
import std.verify

pub type Age = Int where self >= 0
pub type Pos = Int where self >= 0
@distinct pub type Port = Int where self >= 0 && self <= 65535

// 1. Plain `Int` + explicit `requires` precondition (business policy check!)
pub fn requires_policy_plain(age Int) Int
    requires age >= 18
{
    if age >= 18 { 1 } else { 0 }
}

// 2. Refined `Age (>= 0)` + stronger explicit `requires age >= 18` -> `age >= 18` is from `requires`, NOT `Age`!
pub fn requires_policy_refined(age Age) Int
    requires age >= 18
{
    if age >= 18 { 1 } else { 0 }
}

// 3. Legitimate narrowing check inside invariant range (`p.raw() < 1024` is NOT redundant for Port `0..=65535`)
pub fn genuine_range_check(p Port) Int {
    if p.raw() < 1024 { 1 } else { 0 }
}

// 4. Generic function exemption
pub fn generic_exempt[T](x Pos, _v T) Int {
    if x < 0 { -1 } else { x }
}

// 5. `unsafe` block & `unsafe fn` exemptions
pub fn unsafe_block_exempt(x Pos) Int {
    unsafe {
        if x < 0 { -1 } else { x }
    }
}

pub unsafe fn unsafe_fn_exempt(x Pos) Int {
    if x < 0 { -1 } else { x }
}

// 6. `@ffi.export` boundary exemption
@ffi.export("ffi_port_check")
pub fn ffi_export_exempt(p Port) Int {
    if p.raw() < 0 { -1 } else { p.raw() }
}

// 7. `comptime` function exemption
comptime fn comptime_exempt(x Pos) Int {
    if x < 0 { -1 } else { x }
}

// 8. `@allow(redundant_check)` explicit suppression on fn and impl
@allow(redundant_check)
pub fn allow_attr_exempt(x Pos) Int {
    if x < 0 { -1 } else { x }
}

@allow(redundant_check)
impl Port {
    pub fn checked_port(self) Int {
        if self.raw() < 0 { -1 } else { self.raw() }
    }
}

// 9. `@test` exemption
@test
fn test_fn_exempt() Unit {
    let x Pos = 5
    if x < 0 { assert false }
}
"#;
    let rep_silent = check_program(&parse_expanded(silent_src));
    assert!(
        rep_silent.ok && rep_silent.diagnostics.is_empty(),
        "exemptions fixture must verify cleanly, got: {:?}",
        rep_silent.diagnostics
    );
    assert!(
        rep_silent.warnings.is_empty(),
        "ALL W0451 exemptions MUST be 100% silent, got warnings: {:?}",
        rep_silent.warnings
    );

    // Verify W0451 warnings survive warm `.tautmeta` disk cache hits too!
    let tmp = std::env::temp_dir().join(format!("taut_w0451_meta_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    let fpath = tmp.join("warn_mod.taut");
    std::fs::write(&fpath, warn_src).unwrap();
    let p_disk = taut_pkg::load_program_with_imports(&fpath).expect("load warn_mod.taut");
    let r_cold = check_program_cli_with_meta(&p_disk, true, true);
    let r_warm = check_program_cli_with_meta(&p_disk, true, true);
    assert!(r_cold.ok && r_warm.ok);
    assert_eq!(
        r_cold.warnings.iter().filter(|w| w.code == "W0451").count(),
        4
    );
    assert_eq!(
        r_warm.warnings.iter().filter(|w| w.code == "W0451").count(),
        4,
        "warm .tautmeta hit must still emit all 4 W0451 warnings: {:?}",
        r_warm.warnings
    );
    let _ = std::fs::remove_dir_all(&tmp);
}
