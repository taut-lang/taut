//! Phase C Part 1 — Proof-Driven LLVM IR Optimizations Integration & Soundness Suite.
//!
//! Verifies:
//! 1. Double-locked pure function attributes (`memory(none)` / `memory(read)` + `nofree` +
//!    `nosync` + `nounwind` + conservative `willreturn` ONLY on acyclic zero-call scalar fns)
//!    and strict negative controls (mutating, allocating, trapping, FFI, `main`).
//! 2. Sound LLVM `!range` metadata & `@llvm.assume` contract hints (verified `requires`/`ensures`,
//!    fixed-width scalar returns, null-safe enum tag ranges) and negative controls (full-range
//!    `Int`, `@ffi.export`, `extern "C"`).
//! 3. Proved-safe shift-guard elimination (`0 <= rhs < width`) and negative controls (unbounded,
//!    over-wide mask, `@ffi.export`).
//! 4. Proved-bounds tight numeric loop vectorization hints (`!llvm.loop` + `vectorize.enable`)
//!    and negative controls (unproved bounds, allocating/RC loops).
//! 5. `opt -passes=verify` IR validity, `rc_verify`, `tbaa_verify`, and live execution parity
//!    across `-O0`, `-O2`, and `-O3` (`live_objects=0`).

use std::io::Write;
use std::process::{Command, Stdio};
use taut_llvm::llvm_aot::{
    BuildOptions, compile_and_run_for_test, emit_llvm_ir_with_mir_stats, has_clang,
};
use taut_syntax::parse;
use taut_verify::check_program;

fn extract_fn_ir<'a>(ir: &'a str, sym: &str) -> &'a str {
    let needle = format!("@{}(", sym);
    let pos = ir
        .find(&needle)
        .unwrap_or_else(|| panic!("missing function `@{}` in emitted LLVM IR", sym));
    let start = ir[..pos].rfind("define ").expect("define before symbol");
    let rest = &ir[start..];
    let end = rest
        .find("\n}\n")
        .map(|i| i + 3)
        .unwrap_or(rest.len());
    &rest[..end]
}

fn find_llvm_opt() -> Option<String> {
    for cand in [
        "opt",
        "/opt/homebrew/bin/opt",
        "/opt/homebrew/opt/llvm/bin/opt",
        "/usr/local/opt/llvm/bin/opt",
        "/usr/bin/opt",
        "/usr/bin/opt-18",
        "/usr/bin/opt-19",
        "/usr/bin/opt-20",
    ] {
        if Command::new(cand)
            .arg("--version")
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()
            .is_ok_and(|s| s.success())
        {
            return Some(cand.to_string());
        }
    }
    None
}

fn verify_ir_with_llvm_opt(ir: &str) {
    let Some(opt_bin) = find_llvm_opt() else {
        return;
    };
    let mut child = Command::new(&opt_bin)
        .args(["-passes=verify", "-disable-output"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn llvm opt");
    child
        .stdin
        .take()
        .unwrap()
        .write_all(ir.as_bytes())
        .expect("write IR to opt stdin");
    let out = child.wait_with_output().expect("wait opt");
    assert!(
        out.status.success(),
        "LLVM `opt -passes=verify` FAILED ({}):\n{}\nIR:\n{}",
        opt_bin,
        String::from_utf8_lossy(&out.stderr),
        ir
    );
}

fn verify_and_emit_ir(src: &str, checked_overflow: bool) -> String {
    let prog = parse(src).expect("parse program");
    let rep = check_program(&prog);
    assert!(rep.ok, "taut_verify failed: {:?}", rep.diagnostics);
    let mut opts = BuildOptions {
        opt_level: "O3".into(),
        checked_overflow,
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let (ir, _stats) = emit_llvm_ir_with_mir_stats(&prog, &opts).expect("emit llvm ir");
    taut_llvm::rc_verify::verify_emitted_llvm_rc_balance(&ir)
        .expect("emitted IR must pass rc_verify");
    taut_llvm::tbaa_verify::verify_emitted_llvm_tbaa_soundness(&ir)
        .expect("emitted IR must pass tbaa_verify");
    verify_ir_with_llvm_opt(&ir);
    ir
}

#[test]
fn pure_fn_llvm_attributes_positive_and_negative_controls() {
    let src = r#"
import std.ffi

pure fn pure_acyclic(a Int, b Int) Int
    requires a >= 0 && a <= 1000 && b >= 0 && b <= 1000
{
    a * 3 + b + 7
}

pure fn pure_looping(n Int) Int
    requires n >= 0 && n <= 1000
{
    var acc = 0
    var i = 0
    while i < n {
        acc = wrapping_add(acc, i)
        i += 1
    }
    acc
}

pure fn pure_recursive(n Int) Int
    requires n >= 0 && n <= 100
{
    if n <= 0 {
        0
    } else {
        wrapping_add(n, pure_recursive(n - 1))
    }
}

pure fn pure_readonly_sum(xs List[Int]) Int {
    var acc = 0
    var i = 0
    let n = len(xs)
    while i < n {
        acc = wrapping_add(acc, xs[i])
        i += 1
    }
    acc
}

fn mutating_inout(inout x Int, d Int) Int {
    x = wrapping_add(x, d)
    x
}

fn allocating_fn(n Int) List[Int] {
    var xs List[Int] = []
    xs = push(xs, n)
    xs
}

pure fn trapping_unproved_add(a Int, b Int) Int {
    a + b
}

@ffi.export
pure fn ffi_pure_entry(a Int, b Int) Int
    requires a >= 0 && a <= 100 && b >= 0 && b <= 100
{
    a + b
}

pub fn main() Int {
    var v = 10
    let m = mutating_inout(v, 5)
    let xs = allocating_fn(7)
    pure_acyclic(12, 34)
        + pure_looping(10)
        + pure_recursive(5)
        + pure_readonly_sum(xs)
        + m
        + trapping_unproved_add(1, 2)
        + ffi_pure_entry(3, 4)
}
"#;
    let ir = verify_and_emit_ir(src, true);

    // 1. Positive: acyclic zero-call pure scalar fn -> `memory(none) nofree nosync nounwind willreturn`
    let f_acyc = extract_fn_ir(&ir, "taut_fn_pure_acyclic");
    let h_acyc = f_acyc.lines().next().unwrap();
    assert!(
        h_acyc.contains("memory(none) nofree nosync nounwind willreturn"),
        "expected memory(none)+willreturn on pure_acyclic, got:\n{}",
        f_acyc
    );

    // 2. Positive: looping pure scalar fn -> `memory(none) nofree nosync nounwind`, NO `willreturn`!
    let f_loop = extract_fn_ir(&ir, "taut_fn_pure_looping");
    let h_loop = f_loop.lines().next().unwrap();
    assert!(
        h_loop.contains("memory(none) nofree nosync nounwind") && !h_loop.contains("willreturn"),
        "expected memory(none) WITHOUT willreturn on pure_looping, got:\n{}",
        f_loop
    );

    // 3. Positive: self-recursive pure scalar fn -> `memory(none)` WITHOUT `willreturn`!
    let f_rec = extract_fn_ir(&ir, "taut_fn_pure_recursive");
    let h_rec = f_rec.lines().next().unwrap();
    assert!(
        h_rec.contains("memory(none) nofree nosync nounwind") && !h_rec.contains("willreturn"),
        "expected memory(none) WITHOUT willreturn on pure_recursive, got:\n{}",
        f_rec
    );

    // 4. Positive: read-only list sum -> `memory(read) nofree nosync nounwind` (NOT `memory(none)`)
    let f_ro = extract_fn_ir(&ir, "taut_fn_pure_readonly_sum");
    let h_ro = f_ro.lines().next().unwrap();
    assert!(
        h_ro.contains("memory(read) nofree nosync nounwind") && !h_ro.contains("memory(none)"),
        "expected memory(read) on pure_readonly_sum, got:\n{}",
        f_ro
    );

    // 5. Negative controls: mutating, allocating, trapping, @ffi.export, main MUST NOT receive memory(none)/memory(read)!
    for bad_sym in [
        "taut_fn_mutating_inout",
        "taut_fn_allocating_fn",
        "taut_fn_trapping_unproved_add",
        "taut_fn_ffi_pure_entry",
        "taut_fn_main",
    ] {
        let f_bad = extract_fn_ir(&ir, bad_sym);
        let h_bad = f_bad.lines().next().unwrap();
        assert!(
            !h_bad.contains("memory(none)")
                && !h_bad.contains("memory(read)")
                && !h_bad.contains("willreturn"),
            "negative control `{}` must NOT receive memory(none)/memory(read)/willreturn, got:\n{}",
            bad_sym,
            h_bad
        );
    }
}

#[test]
fn range_metadata_assume_and_enum_tag_ranges_with_negative_controls() {
    let src = r#"
import std.ffi

enum Color {
    Red
    Green
    Blue
}

extern "C" fn abs(x Int32) Int32

pure fn bounded_percent(p Int) Int
    requires p >= 0 && p <= 100
    ensures result >= 0 && result <= 200
{
    if p < 200 {
        p * 2
    } else {
        0
    }
}

pure fn get_u8_val(x UInt8) UInt8 {
    x
}

pure fn is_positive(x Int) Bool {
    x > 0
}

pure fn full_range_int(x Int) Int {
    wrapping_add(x, 1)
}

@ffi.export
fn ffi_untrusted_param(p Int) Int
    requires p >= 0 && p <= 100
{
    if p < 200 { p } else { 0 }
}

pure fn color_code(c Color) Int {
    match c {
        Color.Red => 1
        Color.Green => 2
        Color.Blue => 3
    }
}

pure fn opt_code(o Option[Int]) Int {
    match o {
        Some(v) => v
        None => 0
    }
}

pub fn main() Int {
    let a = bounded_percent(40)
    let b = get_u8_val(200.as(UInt8)).as!(Int)
    let f = if is_positive(5) { 1 } else { 0 }
    let u = full_range_int(9)
    let e = unsafe { abs((-7).as!(Int32)).as!(Int) }
    let c = color_code(Color.Green)
    let o = opt_code(Some(11))
    let x = ffi_untrusted_param(25)
    a + b + f + u + e + c + o + x
}
"#;
    let ir = verify_and_emit_ir(src, true);

    // 1. Positive: `bounded_percent` emits entry `@llvm.assume`, `!range` on param load `[0, 101)`,
    //    and return `@llvm.assume` for `ensures result >= 0 && result <= 200`.
    let f_pct = extract_fn_ir(&ir, "taut_fn_bounded_percent");
    assert!(
        f_pct.contains("call void @llvm.assume(i1 ") && f_pct.contains(", !range !"),
        "expected @llvm.assume and !range in bounded_percent, got:\n{}",
        f_pct
    );
    assert!(
        ir.contains("!{i64 0, i64 101}"),
        "expected !range !{{i64 0, i64 101}} definition in module IR"
    );

    // 2. Verify LLVM `-O3` uses the entry `@llvm.assume` to fold `if p < 200` away!
    if let Some(opt_bin) = find_llvm_opt() {
        let mut child = Command::new(&opt_bin)
            .args(["-passes=default<O3>", "-S"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn opt O3");
        // Make bounded_percent external so O3 keeps it for inspection
        let exported = ir.replace(
            "define internal i64 @taut_fn_bounded_percent(",
            "define i64 @taut_fn_bounded_percent(",
        );
        child
            .stdin
            .take()
            .unwrap()
            .write_all(exported.as_bytes())
            .expect("write IR");
        let out = child.wait_with_output().expect("wait opt O3");
        assert!(out.status.success(), "opt -O3 failed");
        let opt_ir = String::from_utf8_lossy(&out.stdout);
        let opt_pct = extract_fn_ir(&opt_ir, "taut_fn_bounded_percent");
        assert!(
            !opt_pct.contains("icmp slt i64") && !opt_pct.contains("200"),
            "expected LLVM -O3 to fold `p < 200` using @llvm.assume, got:\n{}",
            opt_pct
        );
    }

    // 3. Positive: direct calls to verified narrow-int (`UInt8`) and `Bool` functions carry `!range`.
    let f_main = extract_fn_ir(&ir, "taut_fn_main");
    assert!(
        f_main.contains("@taut_fn_get_u8_val(") && f_main.contains(", !range !"),
        "expected !range on verified UInt8 call in main:\n{}",
        f_main
    );
    assert!(
        ir.contains("!{i64 0, i64 256}") && ir.contains("!{i64 0, i64 2}"),
        "expected UInt8 [0, 256) and Bool [0, 2) !range definitions in IR"
    );

    // 4. Positive: enum tag queries carry null-safe `!range !{i64 -1, i64 0, ...}`.
    let f_opt = extract_fn_ir(&ir, "taut_fn_opt_code");
    assert!(
        f_opt.contains("call i64 @__tn_rc_tag(") && f_opt.contains(", !range !"),
        "expected !range on @__tn_rc_tag in opt_code:\n{}",
        f_opt
    );
    assert!(
        ir.contains("!{i64 -1, i64 0, i64 2, i64 4}"),
        "expected null-safe Option tag !range !{{i64 -1, i64 0, i64 2, i64 4}}"
    );
    let f_col = extract_fn_ir(&ir, "taut_fn_color_code");
    assert!(
        f_col.contains("call i64 @__tn_rc_tag(") && f_col.contains(", !range !"),
        "expected !range on @__tn_rc_tag in color_code:\n{}",
        f_col
    );

    // 5. Negative controls:
    //    - NEVER emit invalid full-range `!{i64 -9223372036854775808, i64 -9223372036854775808}`
    assert!(
        !ir.contains("!{i64 -9223372036854775808, i64 -9223372036854775808}"),
        "must never emit invalid full-width 64-bit !range"
    );
    //    - `full_range_int` has NO `!range` or `@llvm.assume`
    let f_full = extract_fn_ir(&ir, "taut_fn_full_range_int");
    assert!(
        !f_full.contains("!range") && !f_full.contains("@llvm.assume"),
        "full_range_int must not emit !range or @llvm.assume:\n{}",
        f_full
    );
    //    - `@ffi.export` untrusted param MUST NOT emit `@llvm.assume` or `!range`
    let f_ffi = extract_fn_ir(&ir, "taut_fn_ffi_untrusted_param");
    assert!(
        !f_ffi.contains("@llvm.assume") && !f_ffi.contains("!range"),
        "@ffi.export function must never trust requires via @llvm.assume or !range:\n{}",
        f_ffi
    );
    //    - `extern "C" fn abs` call MUST NOT carry `!range`
    for ln in f_main.lines() {
        if ln.contains("@abs(") {
            assert!(
                !ln.contains("!range"),
                "extern C call @abs must not attach Taut !range: {}",
                ln
            );
        }
    }
}

#[test]
fn shift_guard_elimination_and_proved_bounds_loop_vectorization() {
    let src = r#"
import std.ffi

pure fn shift_const(x Int) Int {
    (x << 3) | (x >> 2)
}

pure fn shift_masked(x Int, s Int) Int {
    x << (s & 63)
}

pure fn shift_proved_req(x Int, s Int) Int
    requires s >= 0 && s < 64
{
    x << s
}

pure fn shift_unproved(x Int, s Int) Int {
    x << s
}

pure fn shift_bad_mask(x Int, s Int) Int {
    x << (s & 64)
}

@ffi.export
fn shift_ffi_untrusted(x Int, s Int) Int {
    x << s
}

pure fn sum_proved_vec_loop(xs List[Int]) Int {
    var acc = 0
    var i = 0
    let n = len(xs)
    while i < n {
        acc = wrapping_add(acc, xs[i])
        i += 1
    }
    acc
}

fn push_alloc_loop(n Int) List[Int]
    requires n >= 0 && n <= 100
{
    var xs List[Int] = []
    var i = 0
    while i < n {
        xs = push(xs, i)
        i += 1
    }
    xs
}

fn unproved_bounds_loop(xs List[Int], k Int) Int
    requires k >= 0 && k <= 10
{
    var acc = 0
    var i = 0
    while i < k {
        acc = wrapping_add(acc, xs[i])
        i += 1
    }
    acc
}

pub fn main() Int {
    let xs = push_alloc_loop(8)
    shift_const(12)
        + shift_masked(12, 67)
        + shift_proved_req(12, 4)
        + shift_unproved(12, 2)
        + shift_bad_mask(12, 3)
        + shift_ffi_untrusted(12, 1)
        + sum_proved_vec_loop(xs)
        + unproved_bounds_loop(xs, 4)
}
"#;
    let ir = verify_and_emit_ir(src, true);

    // Positive shift-guard elimination: ZERO `shift_trap`!
    for ok_sym in [
        "taut_fn_shift_const",
        "taut_fn_shift_masked",
        "taut_fn_shift_proved_req",
    ] {
        let f_ir = extract_fn_ir(&ir, ok_sym);
        assert!(
            !f_ir.contains("shift_trap") && !f_ir.contains("taut_rt_overflow_trap"),
            "expected shift_trap eliminated in `{}`:\n{}",
            ok_sym,
            f_ir
        );
    }

    // Negative shift-guard controls: MUST KEEP `shift_trap`!
    for guarded_sym in [
        "taut_fn_shift_unproved",
        "taut_fn_shift_bad_mask",
        "taut_fn_shift_ffi_untrusted",
    ] {
        let f_ir = extract_fn_ir(&ir, guarded_sym);
        assert!(
            f_ir.contains("shift_trap") && f_ir.contains("taut_rt_overflow_trap"),
            "expected shift_trap RETAINED in `{}`:\n{}",
            guarded_sym,
            f_ir
        );
    }

    // Positive vectorization hint: proved-bounds numeric loop emits `!llvm.loop` + `vectorize.enable`.
    let f_vec = extract_fn_ir(&ir, "taut_fn_sum_proved_vec_loop");
    assert!(
        f_vec.contains(", !llvm.loop !"),
        "expected !llvm.loop metadata on proved-bounds numeric loop:\n{}",
        f_vec
    );
    assert!(
        ir.contains("!\"llvm.loop.vectorize.enable\", i1 true"),
        "expected llvm.loop.vectorize.enable metadata node in module IR"
    );

    // Negative vectorization controls: allocating & unproved-bounds loops MUST NOT emit `!llvm.loop`!
    for no_vec_sym in ["taut_fn_push_alloc_loop", "taut_fn_unproved_bounds_loop"] {
        let f_no = extract_fn_ir(&ir, no_vec_sym);
        assert!(
            !f_no.contains("!llvm.loop"),
            "loop in `{}` must NOT receive !llvm.loop vectorize hint:\n{}",
            no_vec_sym,
            f_no
        );
    }
}

#[test]
fn live_execution_parity_across_o0_o2_o3_zero_leaks() {
    if !has_clang() {
        return;
    }
    let src = r#"
enum Mode {
    Add
    Sub
    Mix
}

pure fn pure_kernel(x Int, y Int) Int
    requires x >= 0 && x <= 1000 && y >= 0 && y <= 1000
    ensures result >= 0 && result <= 5000
{
    let s = (x * 3) + (y * 2)
    if s <= 5000 { s } else { 0 }
}

pure fn shift_mix(a Int, s Int) Int
    requires s >= 0 && s < 64
{
    wrapping_add(a << (s & 7), a >> 1)
}

pure fn sum_proved(xs List[Int]) Int {
    var acc = 0
    var i = 0
    let n = len(xs)
    while i < n {
        acc = wrapping_add(acc, xs[i])
        i += 1
    }
    acc
}

pure fn apply_mode(m Mode, v Int) Int {
    match m {
        Mode.Add => wrapping_add(v, 7)
        Mode.Sub => wrapping_sub(v, 3)
        Mode.Mix => wrapping_add(v, 11)
    }
}

pub fn main() Int {
    var xs List[Int] = []
    var i = 0
    while i < 64 {
        let base = pure_kernel(i * 5, 17)
        let sh = shift_mix(base, i % 8)
        let mv = if i % 3 == 0 {
            apply_mode(Mode.Add, sh)
        } else if i % 3 == 1 {
            apply_mode(Mode.Sub, sh)
        } else {
            apply_mode(Mode.Mix, sh)
        }
        xs = push(xs, mv)
        i += 1
    }
    sum_proved(xs)
}
"#;
    let prog = parse(src).expect("parse parity prog");
    let rep = check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    let mut baseline: Option<String> = None;
    for opt_level in ["O0", "O2", "O3"] {
        let mut opts = BuildOptions {
            opt_level: opt_level.into(),
            checked_overflow: true,
            ..Default::default()
        };
        opts.apply_verified_mir(&rep.mir);
        let bin = std::env::temp_dir().join(format!(
            "taut_phase_c_parity_{}_{}",
            opt_level,
            std::process::id()
        ));
        let (_art, out) = compile_and_run_for_test(&prog, &bin, &opts)
            .unwrap_or_else(|e| panic!("compile/run failed at {}: {}", opt_level, e));
        let _ = std::fs::remove_file(&bin);
        let stdout = String::from_utf8_lossy(&out.stdout).to_string();
        assert!(
            out.status.success() && stdout.contains("live_objects=0"),
            "unexpected exit at {}: status={:?}\nstdout={}\nstderr={}",
            opt_level,
            out.status,
            stdout,
            String::from_utf8_lossy(&out.stderr)
        );
        let ret_line = stdout
            .lines()
            .find(|l| l.contains("main() =>"))
            .unwrap_or_else(|| panic!("missing main() => line at {}:\n{}", opt_level, stdout))
            .to_string();
        if let Some(prev) = &baseline {
            assert_eq!(
                prev, &ret_line,
                "result mismatch between O0 and {}: `{}` vs `{}`",
                opt_level, prev, ret_line
            );
        } else {
            baseline = Some(ret_line);
        }
    }
}

#[test]
fn def145_u64_unbounded_upper_and_unsafe_controls_and_post_o2_tv() {
    let src = r#"
import std.ffi

pure fn u64_ge_ten(u UInt64) UInt64
    requires u >= 10
    ensures result >= 10
{
    u
}

pure fn u64_bounded_small(u UInt64) UInt64
    requires u >= 10 && u <= 100
    ensures result >= 10 && result <= 100
{
    u
}

unsafe fn unsafe_untrusted_req(p Int) Int
    requires p >= 0 && p <= 10
{
    if p < 20 { p } else { 0 }
}

pure fn bounded_percent(p Int) Int
    requires p >= 0 && p <= 100
    ensures result >= 0 && result <= 200
{
    if p < 200 {
        p * 2
    } else {
        0
    }
}

pub fn main() Int {
    // High-bit UInt64 (`2^63 + 5` = `0x8000_0000_0000_0005`), negative as signed i64!
    let hi = ((1.as(UInt64)) << 63) + (5.as(UInt64))
    let a = u64_ge_ten(hi)
    let b = u64_bounded_small(42.as(UInt64))
    let c = unsafe { unsafe_untrusted_req(5) }
    let d = bounded_percent(30)
    ((a - hi).as!(Int)) + (b.as!(Int)) + c + d
}
"#;
    let prog = parse(src).expect("parse def145 prog");
    let rep = check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    let mut opts = BuildOptions {
        opt_level: "O3".into(),
        checked_overflow: true,
        ..Default::default()
    };
    opts.apply_verified_mir(&rep.mir);
    let (ir, _stats) = emit_llvm_ir_with_mir_stats(&prog, &opts).expect("emit llvm ir");
    verify_ir_with_llvm_opt(&ir);

    // 1. UInt64 with NO upper bound (`requires u >= 10`) MUST NOT emit signed `@llvm.assume` / `!range`
    //    (which would be UB for valid `u64 >= 2^63`!).
    let f_u64_unb = extract_fn_ir(&ir, "taut_fn_u64_ge_ten");
    assert!(
        !f_u64_unb.contains("@llvm.assume") && !f_u64_unb.contains("!range"),
        "UInt64 without explicit upper bound <= i64::MAX must NOT emit signed assume/!range:\n{}",
        f_u64_unb
    );

    // 2. UInt64 with explicit `[10, 100]` upper bound IS strictly non-negative and safely emits range hints.
    let f_u64_bnd = extract_fn_ir(&ir, "taut_fn_u64_bounded_small");
    assert!(
        f_u64_bnd.contains("call void @llvm.assume(i1 ") && f_u64_bnd.contains(", !range !"),
        "UInt64 bounded in [10, 100] should safely emit @llvm.assume and !range:\n{}",
        f_u64_bnd
    );

    // 3. `unsafe fn` MUST NOT trust `requires` via `@llvm.assume` or `!range`.
    let f_uns = extract_fn_ir(&ir, "taut_fn_unsafe_untrusted_req");
    assert!(
        !f_uns.contains("@llvm.assume") && !f_uns.contains("!range"),
        "unsafe fn must NOT emit @llvm.assume or !range:\n{}",
        f_uns
    );

    // 4. Pre-O2 AND Post-O2 Translation Validation MUST prove all 4 functions equivalent (including
    //    `bounded_percent` after `-O2` folds `if p < 200` away using `@llvm.assume`)!
    let pre_tv = taut_llvm::translation_validation::validate_program_lowering(&prog, &ir)
        .expect("Pre-O2 TV on def145 prog");
    assert!(pre_tv.ok && pre_tv.failed == 0, "Pre-O2 TV failed: {:?}", pre_tv);
    if has_clang() {
        let post_tv = taut_llvm::translation_validation::validate_program_post_opt_lowering(
            &prog, &ir, "O2",
        )
        .expect("Post-O2 TV on def145 prog");
        assert!(
            post_tv.ok && post_tv.failed == 0 && post_tv.proved_mir_vs_post_opt >= 4,
            "Post-O2 TV failed on def145 prog: {:?}",
            post_tv
        );

        // 5. Live execution parity with high-bit `UInt64` (`2^63 + 5`) across O0/O2/O3!
        for opt_level in ["O0", "O2", "O3"] {
            let mut run_opts = BuildOptions {
                opt_level: opt_level.into(),
                checked_overflow: true,
                ..Default::default()
            };
            run_opts.apply_verified_mir(&rep.mir);
            let bin = std::env::temp_dir().join(format!(
                "taut_def145_u64_{}_{}",
                opt_level,
                std::process::id()
            ));
            let (_art, out) = compile_and_run_for_test(&prog, &bin, &run_opts)
                .unwrap_or_else(|e| panic!("compile/run failed at {}: {}", opt_level, e));
            let _ = std::fs::remove_file(&bin);
            let stdout = String::from_utf8_lossy(&out.stdout);
            assert!(
                out.status.success()
                    && stdout.contains("main() => 107")
                    && (!stdout.contains("live_objects=") || stdout.contains("live_objects=0")),
                "unexpected output at {}: status={:?}\nstdout={}\nstderr={}",
                opt_level,
                out.status,
                stdout,
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }
}

#[test]
fn def146_o2_elides_trace_unlocks_pure_attrs_preserves_traps_and_debug_and_post_o2_tv() {
    let src = r#"
pure fn pure_licm_step(a Int, b Int) Int
    requires a >= 0 && a <= 10000 && b >= 0 && b <= 10000
{
    let x = a * 3 + b * 5 + 7
    let y = (x * 7 + a) ^ (b * 13 + 11)
    (y & 65535) + (a * b)
}

pure fn shift_step(x Int, s Int) Int
    requires s >= 0 && s < 64
{
    let a = (x << s) ^ (x >> (63 - s))
    (a << (s & 7)) ^ (a >> 3)
}

pure fn pure_looping(n Int) Int
    requires n >= 0 && n <= 1000
{
    var acc = 0
    var i = 0
    while i < n {
        acc = wrapping_add(acc, i)
        i += 1
    }
    acc
}

pure fn pure_readonly_sum(xs List[Int]) Int {
    var acc = 0
    var i = 0
    let n = len(xs)
    while i < n {
        acc = wrapping_add(acc, xs[i])
        i += 1
    }
    acc
}

pure fn trapping_unproved_add(a Int, b Int) Int {
    a + b
}

pure fn pure_calls_trapping(a Int, b Int) Int {
    trapping_unproved_add(a, b)
}

pure fn unproved_neg(x Int) Int {
    -x
}

fn mutating_inout(inout x Int, d Int) Int {
    x = wrapping_add(x, d)
    x
}

pub fn main() Int {
    var xs List[Int] = []
    xs = push(xs, 3)
    xs = push(xs, 7)
    var v = 10
    let m = mutating_inout(v, 5)
    let a = pure_licm_step(12, 34)
    let b = shift_step(123, 5)
    let c = pure_looping(8)
    let d = pure_readonly_sum(xs)
    let e = pure_calls_trapping(1, 2)
    let f = unproved_neg(4)
    wrapping_add(a, wrapping_add(b, wrapping_add(c, wrapping_add(d, wrapping_add(e, wrapping_add(f, m))))))
}
"#;
    let prog = parse(src).expect("parse def146 prog");
    let rep = check_program(&prog);
    assert!(rep.ok, "verify failed: {:?}", rep.diagnostics);

    // 1. Non-debug `-O2`: proven-pure non-trapping functions elide `@taut_trace_push`/`pop`
    //    and unlock `memory(none)` / `memory(read)` / `willreturn`!
    let mut o2_opts = BuildOptions {
        opt_level: "O2".into(),
        checked_overflow: true,
        debug_info: false,
        ..Default::default()
    };
    o2_opts.apply_verified_mir(&rep.mir);
    let (ir_o2, _stats) = emit_llvm_ir_with_mir_stats(&prog, &o2_opts).expect("emit O2 llvm ir");
    taut_llvm::rc_verify::verify_emitted_llvm_rc_balance(&ir_o2)
        .expect("O2 IR must pass rc_verify");
    taut_llvm::tbaa_verify::verify_emitted_llvm_tbaa_soundness(&ir_o2)
        .expect("O2 IR must pass tbaa_verify");
    verify_ir_with_llvm_opt(&ir_o2);

    for sym in ["taut_fn_pure_licm_step", "taut_fn_shift_step"] {
        let f_ir = extract_fn_ir(&ir_o2, sym);
        let hdr = f_ir.lines().next().unwrap();
        assert!(
            hdr.contains("memory(none) nofree nosync nounwind willreturn"),
            "expected memory(none)+willreturn at -O2 on `{}`, got:\n{}",
            sym,
            f_ir
        );
        assert!(
            !f_ir.contains("@taut_trace_push") && !f_ir.contains("@taut_trace_pop"),
            "expected trace push/pop elided at -O2 on proven-pure `{}`, got:\n{}",
            sym,
            f_ir
        );
    }
    let f_shift = extract_fn_ir(&ir_o2, "taut_fn_shift_step");
    assert!(
        !f_shift.contains("shift_trap"),
        "expected shift_trap eliminated in shift_step at -O2:\n{}",
        f_shift
    );

    let f_loop = extract_fn_ir(&ir_o2, "taut_fn_pure_looping");
    let h_loop = f_loop.lines().next().unwrap();
    assert!(
        h_loop.contains("memory(none) nofree nosync nounwind")
            && !h_loop.contains("willreturn")
            && !f_loop.contains("@taut_trace_push"),
        "expected memory(none) without willreturn and no trace on pure_looping at -O2:\n{}",
        f_loop
    );

    let f_ro = extract_fn_ir(&ir_o2, "taut_fn_pure_readonly_sum");
    let h_ro = f_ro.lines().next().unwrap();
    assert!(
        h_ro.contains("memory(read) nofree nosync nounwind")
            && !h_ro.contains("memory(none)")
            && !f_ro.contains("@taut_trace_push"),
        "expected memory(read) and no trace on pure_readonly_sum at -O2:\n{}",
        f_ro
    );

    // Potentially-trapping or impure functions MUST preserve `@taut_trace_push`/`pop` at `-O2`
    // and MUST NOT receive `memory(none)`/`memory(read)`/`willreturn`!
    for trap_sym in [
        "taut_fn_trapping_unproved_add",
        "taut_fn_pure_calls_trapping",
        "taut_fn_unproved_neg",
        "taut_fn_mutating_inout",
        "taut_fn_main",
    ] {
        let f_ir = extract_fn_ir(&ir_o2, trap_sym);
        let hdr = f_ir.lines().next().unwrap();
        assert!(
            f_ir.contains("@taut_trace_push") && f_ir.contains("@taut_trace_pop"),
            "potentially-trapping/impure `{}` must preserve trace frames at -O2:\n{}",
            trap_sym,
            f_ir
        );
        assert!(
            !hdr.contains("memory(none)")
                && !hdr.contains("memory(read)")
                && !hdr.contains("willreturn"),
            "potentially-trapping/impure `{}` must NOT receive pure LLVM attrs at -O2:\n{}",
            trap_sym,
            hdr
        );
    }

    // 2. `--debug` (`debug_info = true`) at `-O2`: MUST preserve trace frames on EVERY function!
    let mut dbg_opts = BuildOptions {
        opt_level: "O2".into(),
        checked_overflow: true,
        debug_info: true,
        ..Default::default()
    };
    dbg_opts.apply_verified_mir(&rep.mir);
    let (ir_dbg, _) = emit_llvm_ir_with_mir_stats(&prog, &dbg_opts).expect("emit debug O2 ir");
    for sym in ["taut_fn_pure_licm_step", "taut_fn_shift_step"] {
        let f_ir = extract_fn_ir(&ir_dbg, sym);
        let hdr = f_ir.lines().next().unwrap();
        assert!(
            f_ir.contains("@taut_trace_push") && f_ir.contains("@taut_trace_pop"),
            "--debug build must preserve trace frames on `{}`:\n{}",
            sym,
            f_ir
        );
        assert!(
            !hdr.contains("memory(none)") && !hdr.contains("willreturn"),
            "--debug build with active trace must NOT emit memory(none)/willreturn on `{}`:\n{}",
            sym,
            hdr
        );
    }

    // 3. Pre-O2 AND Post-O2 Translation Validation MUST pass on the `-O2` emitted IR!
    let pre_tv = taut_llvm::translation_validation::validate_program_lowering(&prog, &ir_o2)
        .expect("Pre-O2 TV on def146 O2 IR");
    assert!(
        pre_tv.ok && pre_tv.failed == 0,
        "Pre-O2 TV failed on def146 O2 IR: {:?}",
        pre_tv
    );
    if has_clang() {
        let post_tv = taut_llvm::translation_validation::validate_program_post_opt_lowering(
            &prog, &ir_o2, "O2",
        )
        .expect("Post-O2 TV on def146 O2 IR");
        assert!(
            post_tv.ok && post_tv.failed == 0 && post_tv.proved_mir_vs_post_opt >= 2,
            "Post-O2 TV failed on def146 O2 IR: {:?}",
            post_tv
        );

        // 4. Live execution parity at `-O2` with `live_objects=0`!
        let bin = std::env::temp_dir().join(format!("taut_def146_o2_{}", std::process::id()));
        let (_art, out) = compile_and_run_for_test(&prog, &bin, &o2_opts)
            .expect("compile/run def146 at O2");
        let _ = std::fs::remove_file(&bin);
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            out.status.success()
                && stdout.contains("main() =>")
                && (!stdout.contains("live_objects=") || stdout.contains("live_objects=0")),
            "unexpected def146 O2 run output: status={:?}\nstdout={}\nstderr={}",
            out.status,
            stdout,
            String::from_utf8_lossy(&out.stderr)
        );
    }
}
