//! Regression & Soundness Suite for Zero-Heap Small POD Record & `Option[Pod]` /
//! `Result[Pod, ScalarErr]` Stack `sret`, Non-Escaping In-Place `inout` POD Parameters,
//! Stack-Promoted `MutPtr.of(pod)`, and `!uses_taut_rt` Escape Safety (`lower_par.rs`).

use std::path::PathBuf;
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use taut_kova::{
    KirEmitOptions, KovaBuildOptions, KovaOutputKind, compile_mir_with_kova, emit_kir_from_mir,
    is_kova_available, prepare_ssa_mir_and_meta_for_kova, run_mir_with_kova_with_meta,
};
use taut_syntax::{expand_program, parse_with_file_id};
use taut_verify::check_program;

fn load_and_prepare(src: &str, name: &str) -> (taut_mir::MirProgram, taut_kova::KovaProgramMeta) {
    let mut prog = parse_with_file_id(src, 0).expect("parse program");
    prog.source_files = vec![format!("{name}.taut")];
    taut_syntax::virtual_std::resolve_virtual_std_imports(&mut prog)
        .expect("resolve virtual std");
    expand_program(&mut prog).expect("expand program");
    let report = check_program(&prog);
    assert!(
        report.ok,
        "program `{name}` must verify cleanly, got: {:?}",
        report.diagnostics
    );
    prepare_ssa_mir_and_meta_for_kova(&prog, &report, None).expect("prepare ssa mir")
}

fn unique_tmp_dir(tag: &str) -> PathBuf {
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let dir = std::env::temp_dir().join(format!(
        "taut_kova_zero_heap_pod_{}_{}_{}",
        tag,
        std::process::id(),
        nonce
    ));
    std::fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn emit_no_rt_kir(src: &str, name: &str) -> (taut_mir::MirProgram, taut_kova::KovaProgramMeta, String) {
    let (mir, meta) = load_and_prepare(src, name);
    let kir = emit_kir_from_mir(
        &mir,
        &KirEmitOptions {
            module_name: name.to_string(),
            rename_main_for_c_entry: false,
            meta: Some(meta.clone()),
            no_runtime: true,
            ..KirEmitOptions::default()
        },
    )
    .expect("emit KIR");
    (mir, meta, kir.kir_text)
}

fn build_no_rt_static_and_run_c_harness(
    mir: &taut_mir::MirProgram,
    meta: taut_kova::KovaProgramMeta,
    name: &str,
    c_main_src: &str,
) {
    if !is_kova_available() {
        return;
    }
    let dir = unique_tmp_dir(name);
    let archive_path = dir.join(format!("{name}.a"));
    let c_path = dir.join("main.c");
    let bin_path = dir.join("test_bin");

    compile_mir_with_kova(
        mir,
        &archive_path,
        &KovaBuildOptions {
            module_name: name.to_string(),
            opt_level: "O2".to_string(),
            output_kind: KovaOutputKind::StaticLib,
            no_runtime: true,
            meta: Some(meta),
            ..KovaBuildOptions::default()
        },
    )
    .expect("compile --no-runtime static archive with Kova");

    std::fs::write(&c_path, c_main_src).expect("write C harness");
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".to_string());
    let link = Command::new(&cc)
        .arg(&c_path)
        .arg(&archive_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .expect("invoke C compiler");
    assert!(
        link.status.success(),
        "pure C link against --no-runtime `{name}.a` failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&link.stdout),
        String::from_utf8_lossy(&link.stderr)
    );

    let run = Command::new(&bin_path)
        .output()
        .expect("execute linked C harness");
    assert!(
        run.status.success(),
        "C harness `{name}` failed (exit {:?}):\nstdout:\n{}\nstderr:\n{}",
        run.status.code(),
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn gantry_repro_option_stack_bounds_zero_kova_taut_and_pure_c_link() {
    let src = r#"
import std.ffi

@derive(Eq, Ord)
pub type VirtAddr = USize

pub record StackBounds {
    pub lo VirtAddr
    pub hi VirtAddr
    where lo.raw() <= hi.raw()
}

fn get_bounds(lo USize, hi USize) Option[StackBounds] {
    if lo == 0usize || hi <= lo { return None }
    Some(StackBounds { lo = VirtAddr.from(lo), hi = VirtAddr.from(hi) })
}

@ffi.export("demo")
pub fn demo(a Int, b Int) Int {
    match get_bounds(a.wrapping_as(USize), b.wrapping_as(USize)) {
        Some(sb) => (sb.hi.raw() - sb.lo.raw()).wrapping_as(Int)
        None => 0
    }
}
"#;
    let (mir, meta, kir) = emit_no_rt_kir(src, "gantry_repro");
    assert!(
        !kir.contains("kova_taut_"),
        "repro.taut must emit ZERO `kova_taut_` symbols:\n{kir}"
    );
    assert!(
        !kir.contains("__kova_drop_"),
        "repro.taut must emit ZERO `__kova_drop_` helpers:\n{kir}"
    );

    build_no_rt_static_and_run_c_harness(
        &mir,
        meta,
        "gantry_repro",
        r#"
#include <stdint.h>
#include <stdlib.h>
extern int64_t demo(int64_t a, int64_t b);
int main(void) {
    if (demo(100, 250) != 150) return 1;
    if (demo(0, 250) != 0) return 2;
    if (demo(300, 200) != 0) return 3;
    if (demo(4096, 4096) != 0) return 4;
    if (demo(4096, 8192) != 4096) return 5;
    return 0;
}
"#,
    );
}

#[test]
fn option_pod_direct_pod_result_nested_chain_loop_and_extern_c_zero_heap() {
    // Covers:
    //  - `extern "C"` forcing `uses_taut_rt == true` in a `--no-runtime` library (exact Gantry rt_exports pattern)
    //  - Direct 4-field mixed-scalar POD record return (`Pod4`)
    //  - `Option[StackBounds]` nested forwarding chain (`inner -> middle -> demo_chain`)
    //  - `Result[StackBounds, Int]` on both `Ok` and `Err` paths
    //  - Calling `Option[StackBounds]` repeatedly inside a `while` loop
    let src = r#"
import std.ffi

extern "C" {
    fn c_adjust(x USize) USize
}

@derive(Eq, Ord)
pub type VirtAddr = USize

pub record StackBounds {
    pub lo VirtAddr
    pub hi VirtAddr
    where lo.raw() <= hi.raw()
}

pub record Pod4 {
    pub a Int
    pub b USize
    pub ok Bool
    pub d Int
}

fn make_bounds(lo USize, hi USize) StackBounds
    requires lo <= hi
{
    StackBounds { lo = VirtAddr.from(lo), hi = VirtAddr.from(hi) }
}

fn inner_bounds(lo USize, hi USize) Option[StackBounds] {
    let adj = unsafe { c_adjust(lo) }
    if adj == 0usize || hi <= adj { return None }
    Some(make_bounds(adj, hi))
}

fn middle_bounds(lo USize, hi USize) Option[StackBounds] {
    inner_bounds(lo, hi)
}

fn checked_bounds(lo USize, hi USize) Result[StackBounds, Int] {
    if lo == 0usize { return Err(-1) }
    if hi <= lo { return Err(-2) }
    Ok(make_bounds(lo, hi))
}

fn make_pod4(x Int, y USize) Pod4 {
    Pod4 { a = x, b = y, ok = x > 0, d = x + 7 }
}

@ffi.export("demo_all")
pub fn demo_all(a Int, b Int) Int {
    let r1 = match middle_bounds(a.wrapping_as(USize), b.wrapping_as(USize)) {
        Some(sb) => (sb.hi.raw() - sb.lo.raw()).wrapping_as(Int)
        None => -10
    }
    let r2 = match checked_bounds(a.wrapping_as(USize), b.wrapping_as(USize)) {
        Ok(sb) => (sb.hi.raw() - sb.lo.raw()).wrapping_as(Int)
        Err(code) => code
    }
    let p4 = make_pod4(a, b.wrapping_as(USize))
    let r3 = if p4.ok { p4.a + p4.d + p4.b.wrapping_as(Int) } else { 0 }

    var acc = 0
    var i = 1usize
    while i <= 10usize {
        match middle_bounds(i, i + 5usize) {
            Some(sb) => {
                acc = acc.wrapping_add((sb.hi.raw() - sb.lo.raw()).wrapping_as(Int))
            }
            None => {}
        }
        i = i + 1usize
    }
    r1.wrapping_add(r2).wrapping_add(r3).wrapping_add(acc)
}
"#;
    let (mir, meta, kir) = emit_no_rt_kir(src, "pod_all_variants");
    assert!(
        !kir.contains("kova_taut_"),
        "pod_all_variants must emit ZERO `kova_taut_` symbols even with extern C:\n{kir}"
    );
    assert!(
        !kir.contains("__kova_drop_"),
        "pod_all_variants must emit ZERO `__kova_drop_` helpers:\n{kir}"
    );

    build_no_rt_static_and_run_c_harness(
        &mir,
        meta,
        "pod_all_variants",
        r#"
#include <stdint.h>
uint64_t c_adjust(uint64_t x) { return x; }
extern int64_t demo_all(int64_t a, int64_t b);
int main(void) {
    // a=10, b=30: r1=20, r2=20, r3=10+17+30=57, acc=10*5=50 -> total=147
    if (demo_all(10, 30) != 147) return 1;
    // a=0, b=30: r1=-10, r2=-1, r3=0, acc=50 -> total=39
    if (demo_all(0, 30) != 39) return 2;
    // a=50, b=20: r1=-10, r2=-2, r3=50+57+20=127, acc=50 -> total=165
    if (demo_all(50, 20) != 165) return 3;
    return 0;
}
"#,
    );
}

#[test]
fn inout_pod_and_mutptr_of_pod_under_no_runtime_zero_heap() {
    let src = r#"
import std.ffi

extern "C" {
    fn c_touch(p MutPtr[USize]) Int
}

@ffi.repr(C)
pub record StackBoundsC {
    pub lo USize
    pub hi USize
}

pub record PodLocal {
    pub lo USize
    pub hi USize
}

fn fill_bounds(inout out StackBoundsC, lo USize, hi USize) Bool {
    if lo == 0usize || hi <= lo { return false }
    out.lo = lo
    out.hi = hi
    true
}

@ffi.export("demo_inout")
pub fn demo_inout(a Int, b Int) Int {
    var dummy = 42usize
    let t = unsafe { c_touch(MutPtr.of(dummy)) }
    var sb = StackBoundsC { lo = 0usize, hi = 0usize }
    if fill_bounds(sb, a.wrapping_as(USize), b.wrapping_as(USize)) {
        t + (sb.hi - sb.lo).wrapping_as(Int)
    } else {
        t
    }
}

@ffi.export("demo_mutptr")
pub fn demo_mutptr(a Int, b Int) Int {
    var dummy = 7usize
    let t = unsafe { c_touch(MutPtr.of(dummy)) }
    var sb = PodLocal { lo = a.wrapping_as(USize), hi = b.wrapping_as(USize) }
    let p = MutPtr.of(sb)
    if !p.is_null() {
        t + (sb.hi - sb.lo).wrapping_as(Int)
    } else {
        0
    }
}
"#;
    let (mir, meta, kir) = emit_no_rt_kir(src, "inout_mutptr_pod");
    assert!(
        !kir.contains("kova_taut_"),
        "inout/MutPtr.of POD record under --no-runtime must emit ZERO `kova_taut_` symbols:\n{kir}"
    );
    assert!(
        !kir.contains("__kova_drop_"),
        "inout/MutPtr.of POD record under --no-runtime must emit ZERO `__kova_drop_` helpers:\n{kir}"
    );

    build_no_rt_static_and_run_c_harness(
        &mir,
        meta,
        "inout_mutptr_pod",
        r#"
#include <stdint.h>
int64_t c_touch(uint64_t* p) { return (int64_t)(*p); }
extern int64_t demo_inout(int64_t a, int64_t b);
extern int64_t demo_mutptr(int64_t a, int64_t b);
int main(void) {
    if (demo_inout(100, 260) != 202) return 1;
    if (demo_inout(0, 260) != 42) return 2;
    if (demo_mutptr(10, 40) != 37) return 3;
    return 0;
}
"#,
    );
}

#[test]
fn negative_controls_non_pod_loop_carried_alias_and_escaping_inout_fail_closed() {
    // 1. Non-POD record (`Text` field) inside `Option[NonPod]` MUST NOT use PodSret and MUST run
    //    with exact values and 0 leaks.
    let non_pod_src = r#"
pub record NamedSpan {
    pub label Text
    pub width Int
}

fn make_named(w Int) Option[NamedSpan] {
    if w <= 0 { return None }
    Some(NamedSpan { label = "ok" ++ "!", width = w })
}

pub fn main() Int {
    match make_named(42) {
        Some(ns) => ns.width + ns.label.len()
        None => 0
    }
}
"#;
    let (mir_np, meta_np) = load_and_prepare(non_pod_src, "neg_non_pod");
    let kir_np = emit_kir_from_mir(
        &mir_np,
        &KirEmitOptions {
            module_name: "neg_non_pod".to_string(),
            rename_main_for_c_entry: false,
            meta: Some(meta_np.clone()),
            ..KirEmitOptions::default()
        },
    )
    .expect("emit KIR for non-POD");
    assert!(
        kir_np.kir_text.contains("fn @taut_fn_make_named(i64) -> (ptr<as0>)"),
        "non-POD Option[NamedSpan] must NOT be PodSret-rewritten:\n{}",
        kir_np.kir_text
    );

    // 2. Loop-carried aliasing (`saved = cur` on iteration 2 while iterations 3..5 keep calling
    //    `get_bounds`) MUST fail closed (NOT overwrite `saved`'s stack slot!).
    let loop_alias_src = r#"
pub record StackBounds {
    pub lo Int
    pub hi Int
}

fn get_bounds(lo Int, hi Int) Option[StackBounds] {
    if lo <= 0 || hi <= lo { return None }
    Some(StackBounds { lo = lo, hi = hi })
}

pub fn main() Int {
    var saved Option[StackBounds] = None
    var i = 1
    while i <= 5 {
        let cur = get_bounds(i * 10, i * 10 + i * 7)
        if i == 2 {
            saved = cur
        }
        i = i + 1
    }
    match saved {
        Some(sb) => sb.lo * 100 + (sb.hi - sb.lo)
        None => -1
    }
}
"#;
    let (mir_la, meta_la) = load_and_prepare(loop_alias_src, "neg_loop_alias");
    let kir_la = emit_kir_from_mir(
        &mir_la,
        &KirEmitOptions {
            module_name: "neg_loop_alias".to_string(),
            rename_main_for_c_entry: false,
            meta: Some(meta_la.clone()),
            ..KirEmitOptions::default()
        },
    )
    .expect("emit KIR for loop-carried alias");
    assert!(
        kir_la.kir_text.contains("fn @taut_fn_get_bounds(i64, i64) -> (ptr<as0>)"),
        "loop-carried Option[StackBounds] call must disqualify PodSret fail-closed:\n{}",
        kir_la.kir_text
    );

    // 3. Escaping `AllocRecord` stored into `inout` param inside a `Unit`-returning function
    //    (audits `lower_par.rs:1038` `!uses_taut_rt` use-after-return bug!).
    let uar_src = r#"
pub record StackBounds {
    pub lo Int
    pub hi Int
}

fn overwrite_inout(inout out StackBounds, lo Int, hi Int) {
    out = StackBounds { lo = lo, hi = hi }
}

fn clobber_stack(n Int) Int {
    var a = n + 1
    var b = a * 3
    var c = b + 7
    a + b + c
}

pub fn main() Int {
    var sb = StackBounds { lo = 1, hi = 2 }
    overwrite_inout(sb, 1234, 5678)
    let _c = clobber_stack(99)
    sb.lo + sb.hi
}
"#;
    let (mir_uar, meta_uar) = load_and_prepare(uar_src, "neg_inout_uar");
    let kir_uar = emit_kir_from_mir(
        &mir_uar,
        &KirEmitOptions {
            module_name: "neg_inout_uar".to_string(),
            rename_main_for_c_entry: false,
            meta: Some(meta_uar.clone()),
            ..KirEmitOptions::default()
        },
    )
    .expect("emit KIR for inout overwrite UAR guard");
    assert!(
        kir_uar.uses_taut_rt,
        "escaping AllocRecord into `inout` param in Unit-returning fn MUST force uses_taut_rt=true (never stack-slot UAR!):\n{}",
        kir_uar.kir_text
    );

    if is_kova_available() {
        let r_np = run_mir_with_kova_with_meta(&mir_np, "neg_non_pod", true, Some(meta_np))
            .expect("run neg_non_pod");
        assert_eq!(r_np.exit_code, 0);
        assert_eq!(r_np.stdout.trim(), "main() => 45");

        let r_la = run_mir_with_kova_with_meta(&mir_la, "neg_loop_alias", true, Some(meta_la))
            .expect("run neg_loop_alias");
        assert_eq!(r_la.exit_code, 0);
        // Iteration 2: lo = 20, hi - lo = 14 => 20 * 100 + 14 = 2014 (NOT 5035 from iteration 5!).
        assert_eq!(r_la.stdout.trim(), "main() => 2014");

        let r_uar = run_mir_with_kova_with_meta(&mir_uar, "neg_inout_uar", true, Some(meta_uar))
            .expect("run neg_inout_uar");
        assert_eq!(r_uar.exit_code, 0);
        assert_eq!(r_uar.stdout.trim(), "main() => 6912");
    }
}

#[test]
fn non_pod_option_in_loop_preserves_rc_inc_on_enum_field_load() {
    // Regression test for P0 SIGSEGV in `taut-lean` (`Elaborator.elab_match_on`):
    // A local `var matched: Option[MatchAlt] = None` (where `MatchAlt` owns a `List[Int]`)
    // assigned `Some(alt)` inside a loop and matched via `match matched { Some(a) => a, None => ... }`
    // MUST NOT have its `AllocEnum` or `EnumFieldLoad` placed in `stack_only_flat_vals` /
    // `immortal_vals`. Otherwise `StoreLocal` skips `kova_taut_rec_rc_inc`, causing `MatchAlt`
    // (still owned by `alts`) to be prematurely freed on the next loop iteration and overwritten
    // with `tag = 1` (SIGSEGV at `0x11` in `__kova_mk_len`).
    let src = r#"
pub record MatchAlt {
    pub pats List[Int]
    pub rhs Int
}

fn process_alts(alts List[MatchAlt], n Int) Int {
    var total = 0
    var ci = 0
    while ci < n {
        var matched Option[MatchAlt] = None
        var j = 0
        while j < alts.len() {
            let alt = alts[j]
            if alt.pats.len() == 0 {
                j = j + 1
                continue
            }
            if alt.pats[0] == ci {
                matched = Some(alt)
                break
            }
            if alt.pats[0] == -1 && matched.is_none() {
                matched = Some(alt)
            }
            j = j + 1
        }
        let chosen = match matched {
            Some(a) => a
            None => return -1
        }
        total = total + chosen.rhs + chosen.pats.len()
        ci = ci + 1
    }
    total
}

pub fn main() Int {
    let alts = [
        MatchAlt { pats = [0, 10], rhs = 100 },
        MatchAlt { pats = [1, 20, 30], rhs = 200 },
        MatchAlt { pats = [2], rhs = 300 },
        MatchAlt { pats = [-1, 99], rhs = 400 },
    ]
    process_alts(alts, 5)
}
"#;
    let (mir, meta) = load_and_prepare(src, "reg_non_pod_option_loop");
    let kir = emit_kir_from_mir(
        &mir,
        &KirEmitOptions {
            module_name: "reg_non_pod_option_loop".to_string(),
            rename_main_for_c_entry: false,
            meta: Some(meta.clone()),
            ..KirEmitOptions::default()
        },
    )
    .expect("emit KIR for reg_non_pod_option_loop");
    // Verify `process_alts` does NOT treat `MatchAlt` unwrap as immortal; `kova_taut_rec_rc_inc`
    // MUST be emitted when copying `MatchAlt` out of `matched` into `chosen`.
    let fn_start = kir
        .kir_text
        .find("fn @taut_fn_process_alts(")
        .expect("missing taut_fn_process_alts in KIR");
    let fn_tail = &kir.kir_text[fn_start..];
    let fn_end = fn_tail.find("\n}\n").map_or(fn_tail.len(), |i| i + 3);
    let fn_kir = &fn_tail[..fn_end];
    assert!(
        fn_kir.contains("@kova_taut_rec_rc_inc"),
        "expected `@kova_taut_rec_rc_inc` in `process_alts` for RC-bearing `Option[MatchAlt]`:\n{fn_kir}"
    );
    if is_kova_available() {
        let res = run_mir_with_kova_with_meta(&mir, "reg_non_pod_option_loop", true, Some(meta))
            .expect("run reg_non_pod_option_loop");
        assert_eq!(res.exit_code, 0, "stdout: {}", res.stdout);
        // ci=0: 100+2=102; ci=1: 200+3=203; ci=2: 300+1=301; ci=3: 400+2=402; ci=4: 400+2=402 => 1410
        assert_eq!(res.stdout.trim(), "main() => 1410");
    }
}
