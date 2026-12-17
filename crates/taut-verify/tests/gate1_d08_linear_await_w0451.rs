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
use taut_verify::{
    CheckConfig, TrapKind, check_program, check_program_cli_with_meta, check_program_with_config,
    collect_residual_traps,
};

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
    x.as!(UInt8)
}

pub pure fn cast_i32_unchecked(x Int) Int32 {
    x.as!(Int32)
}

pub pure fn cast_u64_from_neg_unchecked(x Int) UInt64 {
    x.as!(UInt64)
}

pub pure fn cast_int_from_u64_unchecked(u UInt64) Int {
    u.as!(Int)
}

pub pure fn cast_i32_to_u32_unchecked(x Int32) UInt32 {
    x.as!(UInt32)
}

@verify.checkfree
pub pure fn cast_u8_masked_elided(x Int) UInt8 {
    (x & 255).as!(UInt8)
}

@verify.checkfree
pub pure fn cast_u8_guarded_elided(x Int) UInt8
    requires 0 <= x && x <= 255
{
    x.as!(UInt8)
}

@verify.checkfree
pub pure fn cast_u64_nonneg_elided(x Int) UInt64
    requires x >= 0
{
    x.as!(UInt64)
}

@verify.checkfree
pub pure fn cast_u8_wrapping(x Int) UInt8 {
    wrapping { x.as!(UInt8) }
}

@verify.checkfree
pub pure fn cast_u64_wrapping(x Int) UInt64 {
    wrapping { x.as!(UInt64) }
}

@verify.checkfree
pub pure fn cast_int_from_u64_wrapping(u UInt64) Int {
    wrapping { u.as!(Int) }
}

pub pure fn u64_max_val() UInt64 {
    wrapping { (-1).as!(UInt64) }
}

pub pure fn trap_300_u8() Int {
    300.as!(UInt8).as(Int)
}

pub pure fn trap_neg1_u64() Int {
    let u = (-1).as!(UInt64)
    wrapping { u.as!(Int) }
}

pub pure fn trap_u64_max_to_int() Int {
    let u = u64_max_val()
    u.as!(Int)
}

pub pure fn trap_i32_neg1_to_u32() Int {
    let n = (-1).as!(Int32)
    (n.as!(UInt32)).as!(Int)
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
        "import std.verify\n@verify.checkfree\npub fn f(x Int) UInt8 { x.as!(UInt8) }",
        "import std.verify\n@verify.checkfree\npub fn f(x Int) UInt64 { x.as!(UInt64) }",
        "import std.verify\n@verify.checkfree\npub fn f(u UInt64) Int { u.as!(Int) }",
        "import std.verify\n@verify.checkfree\npub fn f(x Int32) UInt32 { x.as!(UInt32) }",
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
pub alias SmallByte = Int where self >= 0 && self <= 100
pub type Port = Int where self >= 0 && self <= 65535

pub pure fn check_try_casts() Int {
    var score = 0
    // Out-of-range literals return None cleanly (NOT E0416!)
    match 300.as?(UInt8) {
        Some(_) => {}
        None => { score += 1 }
    }
    match 200.as?(UInt8) {
        Some(v) => { if v.as(Int) == 200 { score += 1 } }
        None => {}
    }
    match (-1).as?(Byte) {
        Some(_) => {}
        None => { score += 1 }
    }
    match 127.as?(Int8) {
        Some(v) => { if v.as(Int) == 127 { score += 1 } }
        None => {}
    }
    match 128.as?(Int8) {
        Some(_) => {}
        None => { score += 1 }
    }
    match (-1).as?(UInt16) {
        Some(_) => {}
        None => { score += 1 }
    }
    match 40000.as?(Int16) {
        Some(_) => {}
        None => { score += 1 }
    }
    match (-1).as?(UInt32) {
        Some(_) => {}
        None => { score += 1 }
    }
    match 3000000000.as?(Int32) {
        Some(_) => {}
        None => { score += 1 }
    }
    match (-1).as?(UInt64) {
        Some(_) => {}
        None => { score += 1 }
    }
    match (-1).as?(USize) {
        Some(_) => {}
        None => { score += 1 }
    }
    let big_u64 = wrapping { (-1).as(UInt64) }
    match big_u64.as?(Int) {
        Some(_) => {}
        None => { score += 1 }
    }
    match 42u64.as?(ISize) {
        Some(v) => { if v.as(Int) == 42 { score += 1 } }
        None => {}
    }
    score
}

pub pure fn verify_refined_and_distinct_try_casts(a Int, b Int) Int {
    var score = 0
    match a.as?(SmallByte) {
        Some(v) => { if v == 50 { score += 1 } }
        None => { score += 1 }
    }
    match b.as?(Port) {
        Some(p) => { if p.raw() == 8080 { score += 1 } }
        None => { score += 1 }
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
    let v = remote_step().await
    tok.commit() + v
}
"#,
        ),
        (
            "branch_linear_across_await",
            r#"
pub async fn bad_branch(tok Tx, flag Bool) Int {
    if flag {
        let v = remote_step().await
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
        acc = acc + remote_step().await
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
    let v = remote_step().await
    close_wrap(w) + v
}
"#,
        ),
        (
            "option_wrapping_linear_across_await",
            r#"
pub async fn bad_option(opt Option[Tx]) Int {
    let v = remote_step().await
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
    let v = remote_step().await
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
    let v = remote_step().await
    let (t, n) = p
    t.commit() + n + v
}
"#,
        ),
        (
            "call_arg_linear_before_later_await_arg",
            r#"
pub async fn bad_call_sibling(tok Tx) Int {
    pair_consume(tok, remote_step().await)
}
"#,
        ),
        (
            "tuple_lit_linear_before_later_await_elem",
            r#"
pub async fn bad_tuple_sibling(tok Tx) Int {
    let (t, v) = (tok, remote_step().await)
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
    let v = remote_step().await
    id + v
}

pub async fn ok_branch_consume_before_await(tok Tx, flag Bool) Int {
    let base = if flag { tok.commit() + 1 } else { tok.commit() }
    let v = remote_step().await
    base + v
}

pub async fn ok_create_and_consume_after_await() Int {
    let v = remote_step().await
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
pub alias Pos = Int where self >= 0
pub type Port = Int where self >= 0 && self <= 65535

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
    // Default (`warn_redundant_checks == false`): 0 W0451 warnings, while dead-branch folding stays active!
    let rep_default = check_program(&prog_warn);
    assert!(
        rep_default.ok && rep_default.diagnostics.is_empty(),
        "default check must succeed cleanly, got: {:?}",
        rep_default.diagnostics
    );
    assert!(
        rep_default.warnings.iter().all(|w| w.code != "W0451"),
        "default check (warn_redundant_checks=false) MUST NOT emit W0451, got: {:?}",
        rep_default.warnings
    );
    assert_eq!(
        rep_default.mir.hir.const_if_conds.len(),
        4,
        "zero-cost MIR dead-branch folding must stay active even when W0451 is off by default"
    );

    // Opt-in (`warn_redundant_checks == true`): emits all 4 W0451 warnings!
    let warn_cfg = CheckConfig {
        warn_redundant_checks: true,
        ..CheckConfig::default()
    };
    let rep_warn = check_program_with_config(&prog_warn, warn_cfg);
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

pub alias Age = Int where self >= 0
pub alias Pos = Int where self >= 0
pub type Port = Int where self >= 0 && self <= 65535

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
    let rep_silent = check_program_with_config(&parse_expanded(silent_src), warn_cfg);
    assert!(
        rep_silent.ok && rep_silent.diagnostics.is_empty(),
        "exemptions fixture must verify cleanly, got: {:?}",
        rep_silent.diagnostics
    );
    assert!(
        rep_silent.warnings.is_empty(),
        "ALL W0451 exemptions MUST be 100% silent even with warn_redundant_checks=true, got warnings: {:?}",
        rep_silent.warnings
    );

    // Verify W0451 warnings honor default-off AND opt-in across warm `.tautmeta` disk cache hits!
    let tmp = std::env::temp_dir().join(format!("taut_w0451_meta_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    let fpath = tmp.join("warn_mod.taut");
    std::fs::write(&fpath, warn_src).unwrap();
    let p_disk = taut_pkg::load_program_with_imports(&fpath).expect("load warn_mod.taut");
    let r_def_cold = check_program_cli_with_meta(&p_disk, true, true);
    assert!(r_def_cold.ok && r_def_cold.warnings.iter().all(|w| w.code != "W0451"));
    let mut meta_warn_cfg = CheckConfig::for_cli_with_meta(true, true);
    meta_warn_cfg.warn_redundant_checks = true;
    let r_warn_warm = check_program_with_config(&p_disk, meta_warn_cfg);
    assert!(r_warn_warm.ok);
    assert_eq!(
        r_warn_warm.warnings.iter().filter(|w| w.code == "W0451").count(),
        4,
        "warm .tautmeta hit with warn_redundant_checks=true must emit all 4 W0451 warnings: {:?}",
        r_warn_warm.warnings
    );
    let r_def_warm = check_program_cli_with_meta(&p_disk, true, true);
    assert!(
        r_def_warm.ok && r_def_warm.warnings.iter().all(|w| w.code != "W0451"),
        "warm .tautmeta hit with warn_redundant_checks=false must suppress W0451: {:?}",
        r_def_warm.warnings
    );
    let _ = std::fs::remove_dir_all(&tmp);
}

// =========================================================================
// 4. R2 Soundness & Precision Regression Tests (All 15 Codex R1 Findings)
// =========================================================================

#[test]
fn r2_slice1_slice2_slice4_d08_and_w0451_soundness_regressions() {
    // Finding #1 [P0]: Unconstrained `u UInt64` and compound `UInt64` expressions in `as? Int`
    // MUST NEVER be proved infallible and MUST return `Err(...)` at runtime when `u > i64::MAX`.
    let f1_src = r#"
pub pure fn u64_param_try_int(u UInt64) Int {
    match u.as?(Int) {
        Some(v) => v
        None => -999
    }
}

pub pure fn u64_expr_try_int(u UInt64) Int {
    match (wrapping { u + 0u64 }).as?(Int) {
        Some(v) => v
        None => -888
    }
}
"#;
    let (rep1, mir1) = lower_verified_mir(f1_src);
    assert!(
        rep1.mir.infallible_casts.is_empty(),
        "Finding #1 [P0]: unconstrained UInt64 `as? Int` MUST NOT be marked infallible, got: {:?}",
        rep1.mir.infallible_casts
    );
    assert_eq!(
        eval_mir_fn(&mir1, "u64_param_try_int", &[MirValue::Int(-1)]).unwrap(),
        MirValue::Int(-999),
        "Finding #1 [P0]: u64::MAX `as? Int` must return Err"
    );
    assert_eq!(
        eval_mir_fn(&mir1, "u64_expr_try_int", &[MirValue::Int(-1)]).unwrap(),
        MirValue::Int(-888),
        "Finding #1 [P0]: compound u64::MAX `as? Int` must return Err"
    );
    assert_eq!(
        eval_mir_fn(&mir1, "u64_param_try_int", &[MirValue::Int(42)]).unwrap(),
        MirValue::Int(42)
    );

    // Finding #3 [P1]: Inherited refinement predicates (`type AliasPos = Pos` where `Pos` is refined)
    // MUST NOT be bypassed by `as`.
    let f3_bad = r#"
pub alias Pos = Int where self > 0
pub alias AliasPos = Pos

pub fn bypass_inherited_refinement(x Int) AliasPos {
    x.as(AliasPos)
}
"#;
    let rep3_bad = check_program(&parse_expanded(f3_bad));
    assert!(
        !rep3_bad.ok,
        "Finding #3 [P1]: `x as AliasPos` must NOT bypass inherited refinement predicate of `Pos`"
    );

    let f3_ok = r#"
pub alias Pos = Int where self > 0
pub alias AliasPos = Pos

pub pure fn checked_inherited_try_cast(x Int) Int {
    match x.as?(AliasPos) {
        Some(v) => v
        None => -1
    }
}
"#;
    let rep3_ok = check_program(&parse_expanded(f3_ok));
    assert!(rep3_ok.ok, "got: {:?}", rep3_ok.diagnostics);
    assert!(
        rep3_ok.mir.infallible_casts.is_empty(),
        "Finding #3 [P1]: `x as? AliasPos` with inherited predicate MUST NOT be marked infallible: {:?}",
        rep3_ok.mir.infallible_casts
    );

    // Finding #4 [P1]: Folded/bare signed `-1` cast to `UInt64` MUST NOT be mistaken for a
    // high `u64`-suffixed literal: must fail `@verify.checkfree` and trap at runtime.
    let f4_cf_bad = r#"
import std.verify
const NEG Int = -1
@verify.checkfree
pub pure fn bad_const_neg_u64() UInt64 {
    NEG.as!(UInt64)
}
"#;
    let rep4_cf = check_program(&parse_expanded(f4_cf_bad));
    assert!(
        !rep4_cf.ok && rep4_cf.diagnostics.iter().any(|d| d.code == "E0622"),
        "Finding #4 [P1]: `NEG as UInt64` must fail @verify.checkfree with E0622, got: {:?}",
        rep4_cf.diagnostics
    );

    let f4_rt = r#"
const NEG Int = -1
pub pure fn trap_const_neg_u64() Int {
    let u = NEG.as!(UInt64)
    wrapping { u.as!(Int) }
}
pub pure fn trap_comptime_neg_u64() Int {
    let u = (comptime { -1 }).as!(UInt64)
    wrapping { u.as!(Int) }
}
pub pure fn ok_suffixed_u64_lit() Int {
    let u UInt64 = 18446744073709551614u64
    if u > (0.as(UInt64)) { 1 } else { 0 }
}
"#;
    let (_, mir4) = lower_verified_mir(f4_rt);
    assert!(
        eval_mir_fn(&mir4, "trap_const_neg_u64", &[]).is_err(),
        "Finding #4 [P1]: `NEG as UInt64` must trap at runtime"
    );
    assert!(
        eval_mir_fn(&mir4, "trap_comptime_neg_u64", &[]).is_err(),
        "Finding #4 [P1]: `(comptime {{ -1 }}) as UInt64` must trap at runtime"
    );
    assert_eq!(
        eval_mir_fn(&mir4, "ok_suffixed_u64_lit", &[]).unwrap(),
        MirValue::Int(1)
    );

    // Finding #5 [P1]: Chained `((x as? Int)?) as? UInt64` MUST return `Err(...)` for `x = -1`
    // (NOT `Ok(-1)` via `MirType::Any` fallback!).
    let f5_src = r#"
pub pure fn chained_try_u64(x Int) Option[UInt64] {
    let v = x.as?(Int)?
    v.as?(UInt64)
}

pub pure fn run_chained(x Int) Int {
    match chained_try_u64(x) {
        Some(u) => wrapping { u.as(Int) }
        None => -777
    }
}
"#;
    let (_, mir5) = lower_verified_mir(f5_src);
    assert_eq!(
        eval_mir_fn(&mir5, "run_chained", &[MirValue::Int(-1)]).unwrap(),
        MirValue::Int(-777),
        "Finding #5 [P1]: `(((-1) as? Int)?) as? UInt64` must return Err, NOT Ok(-1)!"
    );
    assert_eq!(
        eval_mir_fn(&mir5, "run_chained", &[MirValue::Int(42)]).unwrap(),
        MirValue::Int(42)
    );

    // Finding #6 [P1]: M5 MIR verifier MUST refute checked unary integer negation `-x`
    // at `i64::MIN` under `@verify.checkfree`, and prove it when guarded `x > i64::MIN`.
    let f6_src = r#"
import std.verify

@verify.checkfree
pub pure fn bad_neg(x Int) Int {
    -x
}

@verify.checkfree
pub pure fn good_neg(x Int) Int
    requires x > -9223372036854775807
{
    -x
}
"#;
    let prog6 = parse_expanded(f6_src);
    let m5_rep = taut_prove::mir_verify::verify_program_via_mir_m5(&prog6);
    let bad_outcome = m5_rep
        .results
        .iter()
        .find(|r| r.fn_name == "bad_neg")
        .expect("M5 result for bad_neg");
    assert!(
        matches!(
            bad_outcome.outcome,
            taut_prove::mir_verify::MirVerifyOutcome::Refuted { .. }
        ),
        "Finding #6 [P1]: M5 MUST refute `@verify.checkfree` `-x` at i64::MIN, got: {:?}",
        bad_outcome.outcome
    );
    let good_outcome = m5_rep
        .results
        .iter()
        .find(|r| r.fn_name == "good_neg")
        .expect("M5 result for good_neg");
    assert!(
        matches!(
            good_outcome.outcome,
            taut_prove::mir_verify::MirVerifyOutcome::Proved { .. }
        ),
        "Finding #6 [P1]: M5 must prove guarded `-x`, got: {:?}",
        good_outcome.outcome
    );

    // Finding #15 [P1]: `(-x == 0) || p.raw() >= 0` MUST NOT be folded by W0451 `const_if_conds`
    // because `-x` can trap at `x == i64::MIN` before `p.raw() >= 0` is evaluated.
    let f15_src = r#"
pub type Port = Int where self >= 0 && self <= 65535

pub pure fn neg_trap_or_port(x Int, p Port) Int {
    if (-x == 0) || p.raw() >= 0 {
        1
    } else {
        0
    }
}
"#;
    let (rep15, mir15) = lower_verified_mir(f15_src);
    assert!(
        rep15.mir.hir.const_if_conds.is_empty(),
        "Finding #15 [P1]: `(-x == 0) || p.raw() >= 0` MUST NOT fold away overflowing `-x`: {:?}",
        rep15.mir.hir.const_if_conds
    );
    let err15 = eval_mir_fn(
        &mir15,
        "neg_trap_or_port",
        &[MirValue::Int(i64::MIN), MirValue::Int(80)],
    )
    .expect_err("Finding #15 [P1]: `neg_trap_or_port(i64::MIN, 80)` must trap on `-x` overflow");
    assert!(
        err15.contains("overflow"),
        "expected overflow trap, got: {}",
        err15
    );
}

#[test]
fn r2_slice3_e0862_soundness_and_positive_regressions() {
    let prelude = r#"
import std.mem
import std.verify

@linear pub record Tx { id Int }

impl Tx {
    pub fn commit(self) Int { self.id }

    @mem.borrow
    pub fn peek_with(self, extra Int) Int { self.id + extra }
}

pub record NumPair { a Int, b Int }

@verify.gate
pub fn mint_tx(id Int) Tx {
    Tx { id = id }
}

@mem.consume
pub fn consume_tx(t Tx) Int {
    t.id
}

@mem.borrow
pub fn borrow_pair(t Tx, extra Int) Int {
    t.id + extra
}

pub fn pair_consume(t Tx, extra Int) Int {
    t.commit() + extra
}

pub fn combine_ints(a Int, b Int) Int {
    a + b
}

pub async fn remote_step() Int {
    42
}

pub async fn ready() Bool {
    true
}
"#;

    // Negative controls covering Findings #7, #8, #9, #10, #11: EVERY one MUST emit `E0862`!
    let bad_cases: &[(&str, &str)] = &[
        (
            "finding_7_defer_consume_then_await",
            r#"
pub async fn bad_defer_await(tok Tx) Int {
    defer { discard tok.commit() }
    remote_step().await
}
"#,
        ),
        (
            "finding_8_mem_consume_param_across_await",
            r#"
@mem.consume
pub async fn bad_consume_await(t Tx) Int {
    let v = remote_step().await
    t.id + v
}
"#,
        ),
        (
            "finding_8_owning_method_self_across_await",
            r#"
impl Tx {
    pub async fn bad_self_await(self) Int {
        let v = remote_step().await
        self.id + v
    }
}
"#,
        ),
        (
            "finding_9_while_zero_iter_return_then_await",
            r#"
pub async fn bad_while_zero_iter(tok Tx, cond Bool) Int {
    while cond {
        return tok.commit()
    }
    let v = remote_step().await
    tok.commit() + v
}
"#,
        ),
        (
            "finding_9_for_zero_iter_return_then_await",
            r#"
pub async fn bad_for_zero_iter(tok Tx, n Int) Int {
    for i in 0..n {
        return tok.commit() + i
    }
    let v = remote_step().await
    tok.commit() + v
}
"#,
        ),
        (
            "finding_10_wildcard_match_guard_await",
            r#"
pub async fn bad_match_guard(opt Option[Tx]) Int {
    match opt {
        _ if ready().await => 0
        Some(t) => t.commit()
        None => 0
    }
}
"#,
        ),
        (
            "finding_11_borrow_fresh_temp_sibling_await",
            r#"
pub async fn bad_borrow_temp_arg() Int {
    borrow_pair(mint_tx(1), remote_step().await)
}
"#,
        ),
        (
            "finding_11_borrow_method_fresh_temp_recv_await",
            r#"
pub async fn bad_borrow_temp_recv() Int {
    mint_tx(1).peek_with(remote_step().await)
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

    // Finding #14 [P1] + valid #7/#8/#9 positive controls: MUST pass with 0 diagnostics!
    let ok_cases = format!(
        "{}\n{}",
        prelude,
        r#"
pub fn ok_defer_without_await(tok Tx) Int {
    defer { discard tok.commit() }
    42
}

pub fn ok_while_zero_iter_without_await(tok Tx, cond Bool) Int {
    while cond {
        return tok.commit()
    }
    tok.commit()
}

impl Tx {
    pub async fn ok_self_consume_before_await(self) Int {
        let id = self.commit()
        let v = remote_step().await
        id + v
    }
}

pub async fn ok_combine_consumed_method_and_await(tok Tx) Int {
    combine_ints(tok.commit(), remote_step().await)
}

pub async fn ok_combine_consumed_fn_and_await(tok Tx) Int {
    combine_ints(consume_tx(tok), remote_step().await)
}

pub async fn ok_tuple_consumed_and_await(tok Tx) (Int, Int) {
    (tok.commit(), remote_step().await)
}

pub async fn ok_list_consumed_and_await(tok Tx) List[Int] {
    [tok.commit(), remote_step().await]
}

pub async fn ok_record_consumed_and_await(tok Tx) NumPair {
    NumPair { a = tok.commit(), b = remote_step().await }
}
"#
    );
    let rep_ok = check_program(&parse_expanded(&ok_cases));
    assert!(
        rep_ok.ok && rep_ok.diagnostics.is_empty(),
        "Finding #14 & valid positive controls MUST pass with 0 diagnostics, got: {:?}",
        rep_ok.diagnostics
    );

    // Finding #12 [P1]: Direct MIR `audit_program_cfg` MUST catch factory-produced locals AND
    // unbound linear SSA temporaries held across `await`!
    let f12_src = format!(
        "{}\n{}",
        prelude,
        r#"
pub async fn mir_factory_local_await() Int {
    let t = mint_tx(7)
    let v = remote_step().await
    t.commit() + v
}

pub async fn mir_unbound_ssa_temp_await() Int {
    pair_consume(mint_tx(9), remote_step().await)
}
"#
    );
    let prog12 = parse_expanded(&f12_src);
    let spec12 = taut_mir::CfgAuditSpec::from_program(&prog12);
    let mir12 = taut_mir::lower_program_to_mir_for_audit(&prog12);
    let cfg_diags12 = taut_mir::audit_program_cfg(&mir12, &spec12);
    assert!(
        cfg_diags12
            .iter()
            .any(|d| d.code == "E0862" && d.fn_name == "mir_factory_local_await"),
        "Finding #12 [P1]: MIR cfg_audit must emit E0862 for factory-produced linear local across await, got: {:?}",
        cfg_diags12
    );
    assert!(
        cfg_diags12
            .iter()
            .any(|d| d.code == "E0862" && d.fn_name == "mir_unbound_ssa_temp_await"),
        "Finding #12 [P1]: MIR cfg_audit must emit E0862 for unbound linear SSA temp across await, got: {:?}",
        cfg_diags12
    );

    // Finding #13 [P1]: An unrelated `MirInst::Unsupported` in the same function MUST NOT
    // disable `E0862` suspension auditing at `await`!
    let mut mir13 = mir12.clone();
    let mf13 = mir13
        .functions
        .iter_mut()
        .find(|f| f.name == "mir_factory_local_await")
        .expect("mir_factory_local_await");
    mf13.blocks[0].insts.insert(
        0,
        MirInst::Unsupported {
            dst: taut_mir::MirVal(999_999),
            reason: "synthetic unrelated unsupported op".into(),
        },
    );
    let cfg_diags13 = taut_mir::audit_program_cfg(&mir13, &spec12);
    assert!(
        cfg_diags13
            .iter()
            .any(|d| d.code == "E0862" && d.fn_name == "mir_factory_local_await"),
        "Finding #13 [P1]: unrelated MirInst::Unsupported must NOT disable E0862 at await, got: {:?}",
        cfg_diags13
    );
}

#[test]
fn r3_final_7_soundness_p1_regressions() {
    // R3-1: >16-hop alias chain MUST fail closed instead of silently dropping inherited predicates.
    let mut deep_src = String::from("pub alias A0 = Int where self > 0\n");
    for i in 1..=18 {
        deep_src.push_str(&format!("pub alias A{} = A{}\n", i, i - 1));
    }
    deep_src.push_str("pub fn deep_bypass(x Int) A18 { x.as(A18) }\n");
    let rep_deep = check_program(&parse_expanded(&deep_src));
    assert!(
        !rep_deep.ok,
        "R3-1: >16-hop alias chain MUST fail closed on `x as A18`, got ok=true"
    );

    // R3-2: `(u, 0).0 as? Int` preserves UInt64 element AST type across AllocTuple/TupleLoad
    // and returns `Err` for `u64::MAX` (never silently Ok(-1)!).
    let tup_src = r#"
pub pure fn u64_tuple_try_int(u UInt64) Int {
    let pair = (u, 0)
    match pair.0.as?(Int) {
        Some(v) => v
        None => -555
    }
}
"#;
    let (_, mir_tup) = lower_verified_mir(tup_src);
    assert_eq!(
        eval_mir_fn(&mir_tup, "u64_tuple_try_int", &[MirValue::Int(-1)]).unwrap(),
        MirValue::Int(-555),
        "R3-2: `(u64::MAX, 0).0 as? Int` must return Err"
    );
    assert_eq!(
        eval_mir_fn(&mir_tup, "u64_tuple_try_int", &[MirValue::Int(19)]).unwrap(),
        MirValue::Int(19)
    );

    // R3-3: `wrapping { u as Int }` signed-wrap in M5 & extended MIR verifier:
    // at `u = 2^63`, `x = i64::MIN`, so checked `-x` MUST be Refuted under `@verify.checkfree`!
    let wrap_neg_src = r#"
import std.verify

@verify.checkfree
pub pure fn bad_wrap_u64_neg(u UInt64) Int
    ensures true
{
    let x = wrapping { u.as!(Int) }
    -x
}

@verify.checkfree
pub pure fn bad_ext_u64_wrap_neg(x Int) Int
    ensures true
{
    let u = wrapping { x.as!(UInt64) }
    let y = wrapping { u.as!(Int) }
    -y
}

@verify.checkfree
pub pure fn bad_u64_list_to_int_neg(xs List[UInt64]) Int
    requires len(xs) > 0
{
    let x = wrapping { xs[0].as!(Int) }
    -x
}
"#;
    let prog_wn = parse_expanded(wrap_neg_src);
    let m5_wn = taut_prove::mir_verify::verify_program_via_mir_m5(&prog_wn);
    for fname in ["bad_wrap_u64_neg", "bad_ext_u64_wrap_neg", "bad_u64_list_to_int_neg"] {
        let out = m5_wn
            .results
            .iter()
            .find(|r| r.fn_name == fname)
            .unwrap_or_else(|| panic!("missing M5 result for {}", fname));
        assert!(
            matches!(out.outcome, taut_prove::mir_verify::MirVerifyOutcome::Refuted { .. }),
            "R3-3: M5 MUST refute `@verify.checkfree` `-wrapping{{u as Int}}` in `{}`, got: {:?}",
            fname,
            out.outcome
        );
    }
    let (hyb_diags, _) = taut_prove::mir_verify::run_mir_hybrid_pass(&prog_wn);
    assert!(
        hyb_diags
            .iter()
            .any(|d| d.message.contains("bad_ext_u64_wrap_neg")),
        "R3-3: MIR hybrid pass MUST emit refutation diagnostic for bad_ext_u64_wrap_neg, got: {:?}",
        hyb_diags
    );

    // R3-4, R3-5, R3-6, R3-7: Linear `while`/`break`, `MaybeLive` on `LoadLocal`, `RecordUpdate`,
    // `MethodCall` factory `touches_linear`, and exact-token `TxId` vs `Tx` matching.
    let lin_prelude = r#"
import std.verify

@linear pub record Tx { id Int }
impl Tx {
    pub fn commit(self) Int { self.id }
}

pub record TxId { raw Int }
pub record PlainRec { a Int, b Int }

pub record Factory { tag Int }
impl Factory {
    @verify.gate
    pub fn make(self) Tx {
        Tx { id = self.tag }
    }
}

pub async fn remote_step() Int { 1 }
"#;

    // R3-4 positive: `while true { discard tok.commit(); break }; await remote_step()` -> 0 diags!
    // R3-7 positive: non-linear `TxId` across `await` -> 0 diags!
    let r3_ok = format!(
        "{}\n{}",
        lin_prelude,
        r#"
pub async fn ok_while_true_consume_break_then_await(tok Tx) Int {
    while true {
        discard tok.commit()
        break
    }
    remote_step().await
}

pub async fn ok_nonlinear_txid_across_await(id TxId) Int {
    let v = remote_step().await
    id.raw + v
}
"#
    );
    let prog_r3_ok = parse_expanded(&r3_ok);
    let rep_r3_ok = check_program(&prog_r3_ok);
    assert!(
        rep_r3_ok.ok && rep_r3_ok.diagnostics.is_empty(),
        "R3-4 & R3-7 positive controls MUST pass with 0 diagnostics, got: {:?}",
        rep_r3_ok.diagnostics
    );
    let spec_r3_ok = taut_mir::CfgAuditSpec::from_program(&prog_r3_ok);
    let mir_r3_ok = taut_mir::lower_program_to_mir_for_audit(&prog_r3_ok);
    let cfg_r3_ok = taut_mir::audit_program_cfg(&mir_r3_ok, &spec_r3_ok);
    assert!(
        cfg_r3_ok.is_empty(),
        "R3-7: direct MIR cfg_audit must NOT treat `TxId` as linear `Tx`, got: {:?}",
        cfg_r3_ok
    );

    // R3-4 negative: `while flag { discard tok.commit(); break }; tok.commit()` -> E0821!
    let r3_4_bad = format!(
        "{}\n{}",
        lin_prelude,
        r#"
pub fn bad_while_flag_break_double_consume(tok Tx, flag Bool) Int {
    while flag {
        discard tok.commit()
        break
    }
    tok.commit()
}
"#
    );
    let prog_r3_4_bad = parse_expanded(&r3_4_bad);
    let rep_r3_4_bad = check_program(&prog_r3_4_bad);
    assert!(
        !rep_r3_4_bad.ok && rep_r3_4_bad.diagnostics.iter().any(|d| d.code == "E0821"),
        "R3-4: `while flag {{ consume(t); break }}; consume(t)` MUST emit E0821, got: {:?}",
        rep_r3_4_bad.diagnostics
    );
    let spec_r3_4 = taut_mir::CfgAuditSpec::from_program(&prog_r3_4_bad);
    let mir_r3_4 = taut_mir::lower_program_to_mir_for_audit(&prog_r3_4_bad);
    let cfg_r3_4 = taut_mir::audit_program_cfg(&mir_r3_4, &spec_r3_4);
    assert!(
        cfg_r3_4
            .iter()
            .any(|d| d.code == "E0821" && d.fn_name == "bad_while_flag_break_double_consume"),
        "R3-4: MIR cfg_audit must reject MaybeLive on LoadLocal with E0821, got: {:?}",
        cfg_r3_4
    );

    // R3-5 negative: `RecordUpdate` with `await` holding linear base or live linear binding -> E0862!
    for (label, body) in [
        (
            "record_update_linear_base_field_await",
            r#"
pub async fn bad_rec_update_lin_base(tok Tx) Int {
    let t2 = Tx { ..tok, id = remote_step().await }
    t2.commit()
}
"#,
        ),
        (
            "record_update_plain_base_with_live_linear",
            r#"
pub async fn bad_rec_update_plain_with_live(tok Tx, p PlainRec) Int {
    let p2 = PlainRec { ..p, a = remote_step().await }
    tok.commit() + p2.a
}
"#,
        ),
    ] {
        let src = format!("{}\n{}", lin_prelude, body);
        let rep = check_program(&parse_expanded(&src));
        assert!(
            !rep.ok && rep.diagnostics.iter().any(|d| d.code == "E0862"),
            "R3-5 case `{}` MUST emit E0862, got: {:?}",
            label,
            rep.diagnostics
        );
    }

    // R3-6 negative: `MethodCall` linear factory (`fac.make()`) caught in direct MIR `cfg_audit`!
    let r3_6_bad = format!(
        "{}\n{}",
        lin_prelude,
        r#"
pub async fn bad_method_factory_await(fac Factory) Int {
    let t = fac.make()
    let v = remote_step().await
    t.commit() + v
}
"#
    );
    let prog_r3_6 = parse_expanded(&r3_6_bad);
    let spec_r3_6 = taut_mir::CfgAuditSpec::from_program(&prog_r3_6);
    let mir_r3_6 = taut_mir::lower_program_to_mir_for_audit(&prog_r3_6);
    let cfg_r3_6 = taut_mir::audit_program_cfg(&mir_r3_6, &spec_r3_6);
    assert!(
        cfg_r3_6
            .iter()
            .any(|d| d.code == "E0862" && d.fn_name == "bad_method_factory_await"),
        "R3-6: MIR cfg_audit must emit E0862 for MethodCall linear factory across await, got: {:?}",
        cfg_r3_6
    );

    // R4-3: Even when `val_type_names` metadata is absent on receiver & dst, MethodCall
    // linear factory fallback suffix lookup MUST still track the temp and emit E0862!
    let mut mir_r4_3 = mir_r3_6.clone();
    let mf_r4_3 = mir_r4_3
        .functions
        .iter_mut()
        .find(|f| f.name == "bad_method_factory_await")
        .expect("bad_method_factory_await");
    mf_r4_3.val_type_names.clear();
    mf_r4_3.local_type_names.clear();
    let cfg_r4_3 = taut_mir::audit_program_cfg(&mir_r4_3, &spec_r3_6);
    assert!(
        cfg_r4_3
            .iter()
            .any(|d| d.code == "E0862" && d.fn_name == "bad_method_factory_await"),
        "R4-3: MIR cfg_audit must still emit E0862 for MethodCall linear factory without val_type_names, got: {:?}",
        cfg_r4_3
    );

    // R4-1: `if/else` consuming `tok` on only one branch + `break` + `tok.commit()` -> E0821!
    let r4_1_bad = format!(
        "{}\n{}",
        lin_prelude,
        r#"
pub fn bad_if_else_partial_break_double_consume(tok Tx, flag Bool) Int {
    while true {
        if flag {
            discard tok.commit()
        } else {
            let _x = 1
        }
        break
    }
    tok.commit()
}
"#
    );
    let rep_r4_1 = check_program(&parse_expanded(&r4_1_bad));
    assert!(
        !rep_r4_1.ok && rep_r4_1.diagnostics.iter().any(|d| d.code == "E0821"),
        "R4-1: partial if/else consumption + break + consume MUST emit E0821, got: {:?}",
        rep_r4_1.diagnostics
    );

    // R4-2: Pending linear temp dropped by `?` in `RecordUpdate` or sibling call arg -> E0821
    // in BOTH AST `mir_linear` AND MIR `cfg_audit` (`live_temps` at Return)!
    let r4_2_bad = format!(
        "{}\n{}",
        lin_prelude,
        r#"
pub fn fallible() Result[Int, Text] { Err("boom") }
pub fn pair_consume(t Tx, extra Int) Int { t.commit() + extra }

pub fn bad_rec_update_try(tok Tx) Result[Int, Text] {
    let t2 = Tx { ..tok, id = fallible()? }
    Ok(t2.commit())
}

pub fn bad_sibling_temp_try(fac Factory) Result[Int, Text] {
    Ok(pair_consume(fac.make(), fallible()?))
}
"#
    );
    let prog_r4_2 = parse_expanded(&r4_2_bad);
    let rep_r4_2 = check_program(&prog_r4_2);
    assert!(
        !rep_r4_2.ok
            && rep_r4_2
                .diagnostics
                .iter()
                .any(|d| d.code == "E0821" && d.message.contains("bad_rec_update_try")),
        "R4-2: RecordUpdate with `?` holding linear base MUST emit E0821, got: {:?}",
        rep_r4_2.diagnostics
    );
    assert!(
        !rep_r4_2.ok
            && rep_r4_2
                .diagnostics
                .iter()
                .any(|d| d.code == "E0821" && d.message.contains("bad_sibling_temp_try")),
        "R4-2: sibling linear temp with `?` MUST emit E0821, got: {:?}",
        rep_r4_2.diagnostics
    );
    let spec_r4_2 = taut_mir::CfgAuditSpec::from_program(&prog_r4_2);
    let mir_r4_2 = taut_mir::lower_program_to_mir_for_audit(&prog_r4_2);
    let cfg_r4_2 = taut_mir::audit_program_cfg(&mir_r4_2, &spec_r4_2);
    assert!(
        cfg_r4_2
            .iter()
            .any(|d| d.code == "E0821" && d.fn_name == "bad_sibling_temp_try"),
        "R4-2: MIR cfg_audit must catch leaked live_temps at Return on `?` err path, got: {:?}",
        cfg_r4_2
    );
}
