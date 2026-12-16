use taut_syntax::parse;
use taut_verify::{ProofTier, check_program, check_program_cli_with_meta};

#[test]
fn def101_text_match_and_distinct_ctor_discharge_purely_in_l0_fast() {
    let src = r#"
pub type RegId = Int where self >= -1 && self <= 31

impl RegId {
    pub pure fn none() RegId { RegId.from(-1) }
}

pub type PlainId = Int

pub pure fn parse_small_reg_num(s Text, start Int, max_val Int where 0 <= self && self <= 31) Int
    requires start >= 0
    ensures result >= -1 && result <= max_val
{
    let n = s.len()
    if start >= n || n - start > 2 {
        return -1
    }
    let d0 = (s.byte_at(start) as Int) - 48
    if d0 < 0 || d0 > 9 {
        return -1
    }
    if start + 1 == n {
        if d0 <= max_val { return d0 }
        return -1
    }
    let d1 = (s.byte_at(start + 1) as Int) - 48
    if d1 < 0 || d1 > 9 {
        return -1
    }
    let v = d0 * 10 + d1
    if v <= max_val { v } else { -1 }
}

// (a) Text-literal match with diverging `if` guard in `_` arm feeds `RegId.from(raw)` purely in L0!
pub pure fn riscv_gpr_direct(name Text) RegId
    ensures result.raw() >= -1 && result.raw() <= 31
{
    let raw = match name {
        "ZERO" => 0
        "RA" => 1
        "S0" | "FP" => 8
        "T6" => 31
        _ => {
            if name.len() >= 2 && (name.byte_at(0) as Int) == 88 {
                let idx = parse_small_reg_num(name, 1, 31)
                return RegId.from(idx)
            }
            -1
        }
    }
    RegId.from(raw)
}

// (b) Direct `return RegId.from(31)` / `return PlainId.from(31)` + `RegId.none()` + tighter `<= 15` ensures!
pub pure fn amd64_xmm_direct(name Text) RegId
    ensures result.raw() >= -1 && result.raw() <= 15
{
    if name == "XMM15" { return RegId.from(15) }
    if name.len() >= 2 && (name.byte_at(0) as Int) == 88 {
        let idx = parse_small_reg_num(name, 1, 15)
        let r = RegId.from(idx)
        return r
    }
    RegId.none()
}

pub pure fn arm64_plain_direct(name Text) PlainId
    ensures result.raw() >= 0 && result.raw() <= 31
{
    if name == "ZR" { return PlainId.from(31) }
    if name == "LR" { return PlainId.from(30) }
    PlainId.from(0)
}

// (c) Unannotated pure function returning `@distinct` `PlainId` from Text match infers `[-1, 1]`!
pub pure fn inferred_distinct_return(name Text) PlainId {
    match name {
        "ZERO" => PlainId.from(0)
        "X1" => PlainId.from(1)
        _ => PlainId.from(-1)
    }
}

pub pure fn caller_of_inferred(name Text) Int
    ensures result >= -1 && result <= 1
{
    inferred_distinct_return(name).raw()
}
"#;
    let prog = parse(src).expect("parse");
    let rep = check_program(&prog);
    assert!(rep.ok, "DEF-101 valid program failed: {:?}", rep.diagnostics);
    let l1_proofs: Vec<_> = rep
        .proofs
        .iter()
        .filter(|p| p.tier == ProofTier::L1Smt && !p.obligation.contains("parse_small_reg_num"))
        .collect();
    assert!(
        l1_proofs.is_empty(),
        "DEF-101 regression: expected 0 L1-Z3 proofs on Text-match & distinct-ctor fns, got: {:?}",
        l1_proofs
    );

    // Negative control: out-of-range arm ("BAD" => 32) MUST STILL fail closed!
    let bad_src = r#"
pub type RegId = Int where self >= -1 && self <= 31

pub pure fn bad_match(name Text) RegId
    ensures result.raw() >= -1 && result.raw() <= 31
{
    let raw = match name {
        "ZERO" => 0
        "BAD" => 32
        _ => -1
    }
    RegId.from(raw)
}
"#;
    let bad_prog = parse(bad_src).expect("parse bad");
    let bad_rep = check_program(&bad_prog);
    assert!(
        !bad_rep.ok,
        "DEF-101 negative control MUST reject out-of-range match arm 32"
    );
    assert!(
        bad_rep.diagnostics.iter().any(|d| d.code == "E0412" || d.code == "V1004"),
        "expected E0412/V1004, got: {:?}",
        bad_rep.diagnostics
    );
}

#[test]
fn def100_inline_test_trait_bounds_not_poisoned_by_normal_mode_tautmeta() {
    struct CacheEnvGuard {
        prev_cache_dir: Option<std::ffi::OsString>,
        prev_no_cache: Option<std::ffi::OsString>,
        prev_no_disk: Option<std::ffi::OsString>,
        prev_no_meta: Option<std::ffi::OsString>,
    }
    impl CacheEnvGuard {
        fn enable_isolated(cache_dir: &std::path::Path) -> Self {
            let g = Self {
                prev_cache_dir: std::env::var_os("TAUT_CACHE_DIR"),
                prev_no_cache: std::env::var_os("TAUT_NO_CACHE"),
                prev_no_disk: std::env::var_os("TAUT_NO_DISK_CACHE"),
                prev_no_meta: std::env::var_os("TAUT_NO_META_CACHE"),
            };
            unsafe {
                std::env::set_var("TAUT_CACHE_DIR", cache_dir);
                std::env::remove_var("TAUT_NO_CACHE");
                std::env::remove_var("TAUT_NO_DISK_CACHE");
                std::env::remove_var("TAUT_NO_META_CACHE");
            }
            g
        }
    }
    impl Drop for CacheEnvGuard {
        fn drop(&mut self) {
            unsafe {
                match &self.prev_cache_dir {
                    Some(v) => std::env::set_var("TAUT_CACHE_DIR", v),
                    None => std::env::remove_var("TAUT_CACHE_DIR"),
                }
                match &self.prev_no_cache {
                    Some(v) => std::env::set_var("TAUT_NO_CACHE", v),
                    None => std::env::remove_var("TAUT_NO_CACHE"),
                }
                match &self.prev_no_disk {
                    Some(v) => std::env::set_var("TAUT_NO_DISK_CACHE", v),
                    None => std::env::remove_var("TAUT_NO_DISK_CACHE"),
                }
                match &self.prev_no_meta {
                    Some(v) => std::env::set_var("TAUT_NO_META_CACHE", v),
                    None => std::env::remove_var("TAUT_NO_META_CACHE"),
                }
            }
        }
    }

    let uniq = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let tmp = std::env::temp_dir().join(format!(
        "taut_def100_inline_test_{}_{}",
        std::process::id(),
        uniq
    ));
    let pkg_dir = tmp.join("pkg");
    let cache_dir = tmp.join("cache");
    let _ = std::fs::create_dir_all(&pkg_dir);
    let _ = std::fs::create_dir_all(&cache_dir);
    let _cache_guard = CacheEnvGuard::enable_isolated(&cache_dir);

    let bad_key_src = r#"
import std.collections

pub type BadKey = Int

pub fn prod_ok() Int { 1 }

@test
fn test_map_missing_hash() {
    var m = collections.Map[BadKey, Int].new()
    m.insert(BadKey.from(1), 42)
}
"#;
    let main_file = pkg_dir.join("lib.taut");
    std::fs::write(&main_file, bad_key_src).unwrap();

    // Step 1: Production-mode check strips inline `@test` -> PASSES and writes `.tautmeta`.
    let norm_prog = taut_pkg::load_program_with_imports(&main_file).expect("load normal");
    let norm_rep = check_program_cli_with_meta(&norm_prog, true, true);
    assert!(
        norm_rep.ok,
        "normal mode without @test should pass: {:?}",
        norm_rep.diagnostics
    );

    // Step 2: Immediately run Test-mode check (WARM cache!) — MUST NOT reuse normal-mode
    // `.tautmeta` and MUST fail closed with E0505 on `Map[BadKey, Int]` inside `@test`!
    let test_prog = taut_pkg::load_program_for_test(&main_file).expect("load test");
    let test_rep = check_program_cli_with_meta(&test_prog, true, true);
    assert!(
        !test_rep.ok,
        "DEF-100: LoadMode::Test MUST NOT be poisoned by LoadMode::Normal .tautmeta! meta={:?}",
        test_rep.meta_stats
    );
    assert!(
        test_rep.diagnostics.iter().any(|d| d.code == "E0505"),
        "expected E0505 trait-bound error inside @test, got: {:?}",
        test_rep.diagnostics
    );

    // Step 3: Add `@derive(Eq, Hash)` -> Test-mode check PASSES, and second run hits `.tautmeta`.
    let fixed_src = bad_key_src.replace("pub type BadKey", "@derive(Eq, Hash)\npub type BadKey");
    std::fs::write(&main_file, &fixed_src).unwrap();
    let ok_test_prog = taut_pkg::load_program_for_test(&main_file).expect("load fixed test");
    let ok_rep1 = check_program_cli_with_meta(&ok_test_prog, true, true);
    assert!(
        ok_rep1.ok,
        "fixed @derive(Eq, Hash) @test should pass: {:?}",
        ok_rep1.diagnostics
    );
    let ok_rep2 = check_program_cli_with_meta(&ok_test_prog, true, true);
    assert!(ok_rep2.ok);
    assert!(
        ok_rep2.meta_stats.user_pkg_hits >= 1,
        "second warm LoadMode::Test run should hit its own :tests=1 .tautmeta! stats={:?}",
        ok_rep2.meta_stats
    );

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn def121_impure_if_match_block_tail_intervals_l0_fast_and_fail_closed() {
    let ok_src = r#"
alias Reg0_15 = Int where 0 <= self && self <= 15

fn side_effect(inout buf List[Int], r Reg0_15) {
    buf.push(r)
}

// Exact Kova x64 `div_r` pattern: impure `then` block with local `dt` + `else { rm }`.
pub fn emit_div(inout buf List[Int], rn Reg0_15, rm Reg0_15) Reg0_15 {
    let div_r = if rm == 0 || rm == 2 {
        let dt = if rn == 10 { 11 } else { 10 }
        side_effect(buf, dt)
        dt
    } else {
        rm
    }
    side_effect(buf, div_r)
    div_r
}

// Impure `match` with side effects in arms + direct argument & `var` reassignment.
pub fn emit_match_and_block(inout buf List[Int], inout aux List[Int], tag Int, rm Reg0_15) Reg0_15 {
    let m_r = match tag {
        0 => {
            let tmp = 3
            side_effect(buf, tmp)
            tmp
        }
        1 => {
            side_effect(buf, 7)
            7
        }
        _ => rm
    }
    side_effect(buf, m_r)

    var r Reg0_15 = 0
    r = {
        let b = if tag == 0 { 4 } else { 9 }
        side_effect(buf, b)
        b
    }
    side_effect(buf, r)

    // Direct impure `if` passed straight as refined call argument (disjoint `aux` satisfies E0820):
    side_effect(buf, if tag == 0 {
        let k = 12
        side_effect(aux, k)
        k
    } else {
        rm
    })
    r
}
"#;
    let prog = parse(ok_src).expect("parse ok");
    let rep = check_program(&prog);
    assert!(rep.ok, "DEF-121 valid program failed: {:?}", rep.diagnostics);
    let l1_proofs: Vec<_> = rep
        .proofs
        .iter()
        .filter(|p| p.tier == ProofTier::L1Smt)
        .collect();
    assert!(
        l1_proofs.is_empty(),
        "DEF-121: expected 0 L1-Z3 proofs (purely L0Fast), got: {:?}",
        l1_proofs
    );

    // Negative control 1: out-of-range branch value (`16`) MUST fail closed with E0410!
    let bad_oob = r#"
alias Reg0_15 = Int where 0 <= self && self <= 15
fn side_effect(inout buf List[Int], r Int) { buf.push(r) }
pub fn bad_div(inout buf List[Int], rm Reg0_15) Reg0_15 {
    let div_r = if rm == 0 {
        let dt = 16
        side_effect(buf, dt)
        dt
    } else {
        rm
    }
    div_r
}
"#;
    let rep_oob = check_program(&parse(bad_oob).expect("parse bad_oob"));
    assert!(!rep_oob.ok, "DEF-121 negative control 1 MUST fail closed on 16");
    assert!(
        rep_oob.diagnostics.iter().any(|d| d.code == "E0410"),
        "expected E0410, got: {:?}",
        rep_oob.diagnostics
    );

    // Negative control 2: unbounded Int parameter branch MUST fail closed!
    let bad_unbounded = r#"
alias Reg0_15 = Int where 0 <= self && self <= 15
fn side_effect(inout buf List[Int], r Int) { buf.push(r) }
pub fn bad_unb(inout buf List[Int], u Int, rm Reg0_15) Reg0_15 {
    let div_r = if rm == 0 {
        side_effect(buf, u)
        u
    } else {
        rm
    }
    div_r
}
"#;
    let rep_unb = check_program(&parse(bad_unbounded).expect("parse bad_unbounded"));
    assert!(!rep_unb.ok, "DEF-121 negative control 2 MUST fail closed on unbounded Int");
    assert!(
        rep_unb.diagnostics.iter().any(|d| d.code == "E0410" || d.code == "E0411"),
        "expected E0410/E0411, got: {:?}",
        rep_unb.diagnostics
    );

    // Negative control 3: `wrapping { ... }` MUST NOT fabricate non-wrapping bounds!
    let bad_wrap = r#"
alias Reg0_15 = Int where 0 <= self && self <= 15
fn side_effect(inout buf List[Int], r Int) { buf.push(r) }
pub fn bad_wrapping(inout buf List[Int], a Reg0_15, b Int) Reg0_15 {
    let w = wrapping {
        let dt = if a == 0 { a + b } else { 1 }
        side_effect(buf, dt)
        dt
    }
    w
}
"#;
    let rep_wrap = check_program(&parse(bad_wrap).expect("parse bad_wrap"));
    assert!(!rep_wrap.ok, "DEF-121 negative control 3 MUST fail closed inside wrapping block");
    assert!(
        rep_wrap.diagnostics.iter().any(|d| d.code == "E0410" || d.code == "E0411"),
        "expected E0410/E0411, got: {:?}",
        rep_wrap.diagnostics
    );

    // Negative control 4: loop widening MUST NOT observe stale pre-loop expr_abs_ints!
    let bad_loop = r#"
alias Reg0_15 = Int where 0 <= self && self <= 15
fn side_effect(inout buf List[Int], r Int) { buf.push(r) }
pub fn bad_loop_stale(inout buf List[Int], n Int, cond Bool) Reg0_15 {
    var x Int = 0
    var i Int = 0
    var out Reg0_15 = 0
    while i < n {
        let v = if cond {
            side_effect(buf, x)
            x
        } else {
            0
        }
        out = v
        x = x + 100
        i = i + 1
    }
    out
}
"#;
    let rep_loop = check_program(&parse(bad_loop).expect("parse bad_loop"));
    assert!(!rep_loop.ok, "DEF-121 negative control 4 MUST fail closed when loop widens x");
    assert!(
        rep_loop.diagnostics.iter().any(|d| d.code == "E0410" || d.code == "E0411"),
        "expected E0410/E0411, got: {:?}",
        rep_loop.diagnostics
    );
}

