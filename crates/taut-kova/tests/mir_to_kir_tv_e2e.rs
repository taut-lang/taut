//! End-to-End Positive + Deliberate Mutation Negative-Control Suite for
//! MIR -> Kova KIR Exact 64-Bit `QF_BV` / `QF_FPBV` Translation Validation
//! (including exact checked-overflow `.ovf`, `uov_trap`, `intrin.umulh`, div0/`MIN / -1`,
//! narrow-int `sext`/`zext`, path-sensitive diamond traps, `switch`, stack slots,
//! unbounded checked loops, `@distinct` erasure, and intra-module pure scalar calls).

use std::time::Instant;
use taut_kova::{
    KirEmitOptions, KirTvOptions, KirTvStatus, emit_kir_from_mir, prepare_ssa_mir_for_kova,
    validate_mir_vs_kir,
};

fn compile_to_mir_and_kir(src: &str, checked_overflow: bool) -> (taut_mir::MirProgram, String) {
    let prog = taut_syntax::parse(src).expect("parse Taut source");
    let report = taut_verify::check_program(&prog);
    assert!(report.ok, "taut-verify failed: {:?}", report.diagnostics);
    let mir = prepare_ssa_mir_for_kova(&prog, &report).expect("prepare SSA MIR");
    let kir = emit_kir_from_mir(
        &mir,
        &KirEmitOptions {
            module_name: "mir_to_kir_tv_e2e".into(),
            checked_overflow,
            ..KirEmitOptions::default()
        },
    )
    .expect("emit KIR");
    (mir, kir.kir_text)
}

fn assert_mutation_caught(
    mir: &taut_mir::MirProgram,
    mutated_kir: &str,
    opts: &KirTvOptions,
    label: &str,
) {
    let rep = validate_mir_vs_kir(mir, mutated_kir, opts).expect("validate mutated KIR");
    assert!(
        !rep.ok && rep.failed >= 1,
        "mutation `{}` MUST be rejected fail-closed by Z3 QF_BV TV, got: {:?}",
        label,
        rep
    );
    let has_cex = rep.functions.iter().any(|f| {
        matches!(&f.status, KirTvStatus::Mismatch { counterexample } if !counterexample.is_empty())
    });
    assert!(
        has_cex,
        "mutation `{}` MUST yield a concrete Z3 SAT counterexample, got: {:?}",
        label,
        rep.functions
    );
}

#[test]
fn mir_to_kir_tv_positive_suite_checked_and_wrapping_16_functions() {
    let src = r#"
pub type Score = Int where self >= 0

pub fn checked_i64_arith(a Int, b Int) Int {
    let s = a + b
    let d = s - b
    let m = d * 3
    -m
}

pub pure fn proved_nsw_i64(a Int, b Int) Int
    requires a >= 0 && a <= 1000 && b >= 0 && b <= 1000
{
    (a + b) * 2 - a
}

pub fn wrapping_block_ops(a Int, b Int) Int {
    wrapping {
        let s = a + b
        let m = a * b
        s - m
    }
}

pub fn checked_u64_add_sub_mul(a UInt64, b UInt64) UInt64 {
    let s = a + b
    let d = s - b
    d * 3u64
}

pub fn checked_narrow_i8_u8(a Int8, b UInt8) Int {
    let x = a + 1i8
    let y = b + 2u8
    (x.as!(Int)) + (y.as!(Int))
}

pub fn checked_narrow_i32_u32(a Int32, b UInt32) Int {
    let x = a * 2i32
    let y = b + 5u32
    let c = ((x.as!(Int)) + (y.as!(Int))).as!(Int32)
    c.as!(Int)
}

pub fn checked_signed_div_rem(a Int, b Int) Int
    requires b != 0
{
    let q = a / b
    let r = a % b
    q.wrapping_add(r)
}

pub fn checked_unsigned_div_rem(a UInt64, b UInt64) UInt64
    requires b != 0u64
{
    let q = a / b
    let r = a % b
    q.wrapping_add(r)
}

pub fn bitwise_and_shifts(a Int, b UInt64) Int {
    let x = (a & 255) | ((a ^ 15) << 2)
    let sr = a >> 3
    let ur = (b >> 4u64).as!(Int)
    let nb = ~a
    x.wrapping_add(sr).wrapping_add(ur).wrapping_add(nb)
}

pub fn diamond_cfg_path_sensitive_trap(flag Bool, a Int, b Int) Int {
    if flag {
        a + b
    } else {
        a.wrapping_add(b)
    }
}

pub fn match_integer_switch(k Int, x Int) Int {
    match k {
        0 => x.wrapping_add(10)
        1 => x.wrapping_sub(20)
        2 => x.wrapping_mul(3)
        3 => x ^ 0x55
        _ => x
    }
}

pub fn mutable_var_stack_slots(x Int, y Int) Int {
    var acc = x
    if x < y {
        acc = acc + 7
    } else {
        acc = acc - 3
    }
    acc = acc.wrapping_mul(2)
    acc
}

pub fn unbounded_checked_loop(n Int) Int {
    var i = 0
    var acc = 0
    while i < n {
        acc = acc + i
        i = i + 1
    }
    acc
}

pub fn distinct_scalar_erasure(s Score, delta Int) Int {
    s.raw().wrapping_add(delta)
}

pub fn pure_helper_double(x Int) Int {
    x + x
}

pub fn pure_helper_caller(a Int, b Int) Int {
    pure_helper_double(a) + b
}

pub fn ieee754_float_ops(x Float, y Float) Float {
    if x != y {
        (x + y) * 0.5
    } else {
        x - 1.0
    }
}
"#;

    // 1. Checked-overflow mode (default production Taut semantics: proves BOTH return & trap parity!)
    let (mir_chk, kir_chk) = compile_to_mir_and_kir(src, true);
    assert!(kir_chk.contains("add.ovf.i64"), "expected add.ovf.i64 in checked KIR");
    assert!(kir_chk.contains("neg.ovf.i64"), "expected neg.ovf.i64 in checked KIR");
    assert!(kir_chk.contains("intrin.umulh.i64"), "expected intrin.umulh.i64 in checked KIR");
    let t0 = Instant::now();
    let rep_chk = validate_mir_vs_kir(
        &mir_chk,
        &kir_chk,
        &KirTvOptions { checked_overflow: true },
    )
    .expect("validate checked KIR");
    let dt_chk_ms = t0.elapsed().as_secs_f64() * 1000.0;
    assert!(
        rep_chk.ok && rep_chk.proved >= 16 && rep_chk.failed == 0 && rep_chk.unknown == 0,
        "expected >= 16 functions ProvedEquivalent in checked_overflow=true mode ({:.1}ms), got: {:?}",
        dt_chk_ms,
        rep_chk
    );

    // 2. Wrapping mode (checked_overflow=false)
    let (mir_wrp, kir_wrp) = compile_to_mir_and_kir(src, false);
    let t1 = Instant::now();
    let rep_wrp = validate_mir_vs_kir(
        &mir_wrp,
        &kir_wrp,
        &KirTvOptions { checked_overflow: false },
    )
    .expect("validate wrapping KIR");
    let dt_wrp_ms = t1.elapsed().as_secs_f64() * 1000.0;
    assert!(
        rep_wrp.ok && rep_wrp.proved >= 16 && rep_wrp.failed == 0 && rep_wrp.unknown == 0,
        "expected >= 16 functions ProvedEquivalent in checked_overflow=false mode ({:.1}ms), got: {:?}",
        dt_wrp_ms,
        rep_wrp
    );
}

#[test]
fn mir_to_kir_tv_mutation_negative_controls_catch_all_9_bugs() {
    let src = r#"
pub fn mut_checked_add(a Int, b Int) Int {
    a + b
}

pub fn mut_signed_cmp(a Int, b Int) Int {
    if a < b { 10 } else { 20 }
}

pub fn mut_narrow_sext(x Int) Int {
    (x.as!(Int8)).as!(Int)
}

pub fn mut_u64_checked_mul(a UInt64, b UInt64) UInt64 {
    a * b
}

pub fn mut_signed_ashr(a Int) Int {
    a >> 2
}

pub fn mut_checked_sdiv(a Int, b Int) Int
    requires b != 0
{
    a / b
}

pub fn mut_checked_loop(n Int) Int {
    var i = 0
    var acc = 0
    while i < n {
        acc = acc + i
        i = i + 1
    }
    acc
}
"#;
    let opts = KirTvOptions { checked_overflow: true };
    let (mir, kir_text) = compile_to_mir_and_kir(src, true);

    // Baseline: unmutated KIR MUST prove all 7 functions 100% equivalent!
    let base = validate_mir_vs_kir(&mir, &kir_text, &opts).expect("baseline TV");
    assert!(
        base.ok && base.proved == 7 && base.failed == 0 && base.unknown == 0,
        "baseline checked KIR must pass 7/7: {:?}",
        base
    );

    let slice_replace = |fn_sym: &str, from: &str, to: &str| -> String {
        let p = kir_text
            .find(fn_sym)
            .unwrap_or_else(|| panic!("missing `{}` in KIR:\n{}", fn_sym, kir_text));
        let mut out = kir_text[..p].to_string();
        let tail = kir_text[p..].replacen(from, to, 1);
        assert_ne!(
            tail,
            &kir_text[p..],
            "expected `{}` inside `{}`:\n{}",
            from,
            fn_sym,
            &kir_text[p..]
        );
        out.push_str(&tail);
        out
    };

    // Mutation 1: Flip `add.ovf.i64` -> `sub.ovf.i64`
    let m1 = slice_replace("fn @taut_fn_mut_checked_add", "add.ovf.i64", "sub.ovf.i64");
    assert_mutation_caught(&mir, &m1, &opts, "flip add.ovf -> sub.ovf");

    // Mutation 2: Swap `icmp.slt.i1` -> `icmp.ult.i1`
    let m2 = slice_replace("fn @taut_fn_mut_signed_cmp", "icmp.slt.i1", "icmp.ult.i1");
    assert_mutation_caught(&mir, &m2, &opts, "swap icmp.slt -> icmp.ult");

    // Mutation 3: Drop `sext.i64` -> `zext.i64` on narrow Int8 cast
    let m3 = slice_replace("fn @taut_fn_mut_narrow_sext", "sext.i64", "zext.i64");
    assert_mutation_caught(&mir, &m3, &opts, "drop sext.i64 -> zext.i64");

    // Mutation 4: Drop `.ovf` trap (`add.ovf.i64` -> `add.i64`) under checked_overflow=true!
    let m4 = slice_replace("fn @taut_fn_mut_checked_add", "add.ovf.i64", "add.i64");
    assert_mutation_caught(&mir, &m4, &opts, "drop add.ovf.i64 -> add.i64 trap");

    // Mutation 5: Drop UInt64 checked multiply high-half trap (`intrin.umulh.i64 %p0, %p1` -> `const.i64 0`)!
    let p_mul = kir_text.find("fn @taut_fn_mut_u64_checked_mul").expect("u64 mul fn");
    let umul_line = kir_text[p_mul..]
        .lines()
        .find(|l| l.contains("intrin.umulh.i64"))
        .expect("intrin.umulh.i64 line");
    let dst_reg = umul_line.split('=').next().unwrap().trim();
    let m5 = slice_replace(
        "fn @taut_fn_mut_u64_checked_mul",
        umul_line.trim(),
        &format!("{} = const.i64 0", dst_reg),
    );
    assert_mutation_caught(&mir, &m5, &opts, "drop intrin.umulh.i64 overflow trap");

    // Mutation 6: Flip `ashr.i64` -> `lshr.i64` on signed right shift
    let m6 = slice_replace("fn @taut_fn_mut_signed_ashr", "ashr.i64", "lshr.i64");
    assert_mutation_caught(&mir, &m6, &opts, "flip ashr.i64 -> lshr.i64");

    // Mutation 7: Swap diamond `br` true/false targets in `mut_signed_cmp`
    let p_cmp = kir_text.find("fn @taut_fn_mut_signed_cmp").expect("signed cmp fn");
    let br_line = kir_text[p_cmp..]
        .lines()
        .find(|l| l.trim().starts_with("br ") || l.trim().starts_with("br.cold "))
        .expect("br line in mut_signed_cmp")
        .trim();
    let (kw, rest) = br_line.split_once(' ').unwrap();
    let parts: Vec<&str> = rest.split(',').map(str::trim).collect();
    assert_eq!(parts.len(), 3, "expected 3-part br in `{}`", br_line);
    let swapped_br = format!("{} {}, {}, {}", kw, parts[0], parts[2], parts[1]);
    let m7 = slice_replace("fn @taut_fn_mut_signed_cmp", br_line, &swapped_br);
    assert_mutation_caught(&mir, &m7, &opts, "swap diamond br targets");

    // Mutation 8: Drop signed division `MIN / -1` trap guard in `mut_checked_sdiv`
    let m8 = slice_replace("fn @taut_fn_mut_checked_sdiv", "and.i1", "xor.i1");
    assert_mutation_caught(&mir, &m8, &opts, "corrupt signed sdiv MIN/-1 trap guard");

    // Mutation 9: Drop `.ovf` trap (`add.ovf.i64` -> `add.i64`) inside unbounded `while` loop!
    let m9 = slice_replace("fn @taut_fn_mut_checked_loop", "add.ovf.i64", "add.i64");
    assert_mutation_caught(&mir, &m9, &opts, "drop add.ovf.i64 inside unbounded while loop");
}

#[test]
fn mir_to_kir_tv_honest_d53_skip_reporting_for_non_scalar_fn() {
    let src = r#"
pub fn scalar_add(a Int, b Int) Int {
    a + b
}

pub fn non_scalar_list_len(xs List[Int]) Int {
    len(xs)
}
"#;
    let opts = KirTvOptions { checked_overflow: true };
    let (mir, kir_text) = compile_to_mir_and_kir(src, true);
    let rep = validate_mir_vs_kir(&mir, &kir_text, &opts).expect("validate mixed module");
    assert!(rep.ok && rep.proved == 1 && rep.skipped >= 1 && rep.failed == 0 && rep.unknown == 0,
        "D-53: scalar fn must be ProvedEquivalent and List[Int] fn must be SkippedUnsupported (never counted as proved): {:?}",
        rep
    );
    assert!(rep.functions.iter().any(|f| {
        f.fn_name == "non_scalar_list_len"
            && matches!(f.status, KirTvStatus::SkippedUnsupported { .. })
    }));
}
