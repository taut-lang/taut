//! Regression tests for `TAUT_SANITIZE` cache isolation and multi-package builds (D-31).
//!
//! Verifies two soundness/correctness invariants:
//! 1. Whole-build `fastbin_v1` caching (`taut build --backend llvm`, `taut run --backend aot`,
//!    `taut test --backend aot`) NEVER serves an uninstrumented cached binary when
//!    `TAUT_SANITIZE` is set against an already-warmed shared cache directory.
//! 2. Multi-package projects (`distinct_pkgs >= 2`, which normally activate `split_by_package`)
//!    compile cleanly with `TAUT_SANITIZE=address,undefined` on BOTH cold and warm caches
//!    without dropping `tmp_ll` (`no such file or directory: '.../taut_aot_<pid>_1.ll'`).

#![cfg(unix)]

use std::fs;
use std::path::Path;
use std::process::Command;

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

fn taut_cmd(shared_cache: &Path) -> Command {
    let mut cmd = Command::new(taut_bin());
    cmd.env_remove("TAUT_NO_CACHE")
        .env_remove("TAUT_NO_DISK_CACHE")
        .env_remove("TAUT_BUILD_CACHE_DIR")
        .env_remove("TAUT_CACHE_NO_AUTO_GC")
        .env_remove("TAUT_SANITIZE")
        .env_remove("TAUT_TRIGGER_OOB")
        .env("TAUT_CACHE_DIR", shared_cache)
        .env("TAUT_CACHE_NO_AUTO_GC", "1");
    cmd
}

fn asan_env<'a>(cmd: &'a mut Command) -> &'a mut Command {
    cmd.env("ASAN_OPTIONS", "detect_leaks=0:halt_on_error=1")
        .env("UBSAN_OPTIONS", "print_stacktrace=1:halt_on_error=1")
}

fn list_build_cache_files(shared_cache: &Path) -> Vec<String> {
    let build_dir = shared_cache.join("build");
    let Ok(rd) = fs::read_dir(&build_dir) else {
        return Vec::new();
    };
    rd.flatten()
        .filter_map(|e| e.file_name().into_string().ok())
        .collect()
}

/// Companion C probe:
/// - Default (`TAUT_TRIGGER_OOB` unset): strictly valid memory access, returns `x + 42`.
/// - When `TAUT_TRIGGER_OOB=1`: performs a deterministic 1-byte read at offset 8 of an
///   8-byte `calloc(1, 8)` block. Unsanitized 64-bit allocators (16B+ quantum) read safely
///   without crashing and return `x + 42`, while AddressSanitizer poisons byte `[8..]` as a
///   heap right-redzone and deterministically traps with `AddressSanitizer: heap-buffer-overflow`.
const C_SAN_PROBE: &str = r#"#include <stdint.h>
#include <stdlib.h>

int64_t taut_san_cache_probe(int64_t x) {
    unsigned char *buf = (unsigned char *)calloc(1, 8);
    if (!buf) {
        return -1;
    }
    int64_t extra = 0;
    if (getenv("TAUT_TRIGGER_OOB") != NULL) {
        volatile unsigned char *vp = (volatile unsigned char *)buf;
        extra = (int64_t)(vp[8] & 0u);
    }
    free(buf);
    return x + 42 + extra;
}
"#;

#[test]
fn fastbin_cache_never_poisons_taut_sanitize_build_run_test() {
    let ws = std::env::temp_dir().join(format!(
        "taut_sanitize_fastbin_iso_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&ws);
    let proj = ws.join("single_pkg");
    let shared_cache = ws.join("cache");
    fs::create_dir_all(&proj).unwrap();

    fs::write(
        proj.join("taut.toml"),
        "[package]\nname = \"san_single\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(proj.join("probe.c"), C_SAN_PROBE).unwrap();
    let main_path = proj.join("main.taut");
    fs::write(
        &main_path,
        r#"import std.ffi

@ffi.c_src("probe.c")
extern "C" fn taut_san_cache_probe(x Int) Int

pub fn compute(x Int) Int {
    unsafe { taut_san_cache_probe(x) }
}

@test fn test_san_probe() {
    assert compute(5) == 47
}

pub fn main() Int {
    compute(5)
}
"#,
    )
    .unwrap();

    // 1. Warm the shared cache with unsanitized `build`, `test`, and `run`.
    let plain_bin = ws.join("plain_bin");
    let b_plain = taut_cmd(&shared_cache)
        .current_dir(&proj)
        .args([
            "build",
            "--backend",
            "llvm",
            "--opt",
            "O2",
            "-o",
            plain_bin.to_str().unwrap(),
            main_path.to_str().unwrap(),
        ])
        .output()
        .expect("unsanitized taut build");
    assert!(
        b_plain.status.success(),
        "unsanitized build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&b_plain.stdout),
        String::from_utf8_lossy(&b_plain.stderr)
    );
    let cache_files = list_build_cache_files(&shared_cache);
    assert!(
        cache_files
            .iter()
            .any(|f| f.starts_with("fastbin_v1_") && f.ends_with(".out")),
        "expected unsanitized build to populate fastbin_v1_*.out, found: {:?}",
        cache_files
    );

    // Unsanitized binary runs cleanly even with TAUT_TRIGGER_OOB=1.
    let run_plain_oob = Command::new(&plain_bin)
        .env("TAUT_TRIGGER_OOB", "1")
        .output()
        .expect("run plain_bin");
    assert!(
        run_plain_oob.status.success(),
        "unsanitized probe should exit 0:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&run_plain_oob.stdout),
        String::from_utf8_lossy(&run_plain_oob.stderr)
    );

    // Warm `taut test --backend aot` and `taut run --backend aot` fastbin entries too.
    let t_plain = taut_cmd(&shared_cache)
        .current_dir(&proj)
        .args(["test", "--backend", "aot", main_path.to_str().unwrap()])
        .output()
        .expect("unsanitized taut test");
    assert!(
        t_plain.status.success(),
        "unsanitized taut test failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&t_plain.stdout),
        String::from_utf8_lossy(&t_plain.stderr)
    );

    let r_plain = taut_cmd(&shared_cache)
        .current_dir(&proj)
        .args(["run", "--backend", "aot", main_path.to_str().unwrap()])
        .output()
        .expect("unsanitized taut run");
    assert!(
        r_plain.status.success(),
        "unsanitized taut run failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&r_plain.stdout),
        String::from_utf8_lossy(&r_plain.stderr)
    );

    // 2. Against the EXACT same warm cache, `TAUT_SANITIZE=address,undefined` MUST bypass
    //    uninstrumented fastbin and produce a genuinely ASan-instrumented binary.
    let asan_bin = ws.join("asan_bin");
    let b_asan = taut_cmd(&shared_cache)
        .current_dir(&proj)
        .env("TAUT_SANITIZE", "address,undefined")
        .args([
            "build",
            "--backend",
            "llvm",
            "--opt",
            "O2",
            "-o",
            asan_bin.to_str().unwrap(),
            main_path.to_str().unwrap(),
        ])
        .output()
        .expect("sanitized taut build");
    assert!(
        b_asan.status.success(),
        "sanitized build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&b_asan.stdout),
        String::from_utf8_lossy(&b_asan.stderr)
    );
    let b_asan_out = String::from_utf8_lossy(&b_asan.stdout);
    assert!(
        b_asan_out.contains("cache=0/"),
        "sanitized build must not reuse cached objects/fastbin, got:\n{}",
        b_asan_out
    );

    // Clean path under ASan exits 0 with exact return value (tiny-scalar RT path).
    let mut cmd_clean = Command::new(&asan_bin);
    asan_env(&mut cmd_clean).env("TAUT_PRINT_STATS", "1");
    let run_asan_clean = cmd_clean.output().expect("run asan_bin clean");
    let clean_combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&run_asan_clean.stdout),
        String::from_utf8_lossy(&run_asan_clean.stderr)
    );
    assert!(
        run_asan_clean.status.success() && clean_combined.contains("main() => 47"),
        "sanitized clean run failed:\n{}",
        clean_combined
    );

    // OOB probe under ASan MUST trap with AddressSanitizer (proving no fastbin poisoning).
    let mut cmd_oob = Command::new(&asan_bin);
    asan_env(&mut cmd_oob).env("TAUT_TRIGGER_OOB", "1");
    let run_asan_oob = cmd_oob.output().expect("run asan_bin oob");
    let oob_combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&run_asan_oob.stdout),
        String::from_utf8_lossy(&run_asan_oob.stderr)
    );
    assert!(
        !run_asan_oob.status.success() && oob_combined.contains("AddressSanitizer"),
        "TAUT_SANITIZE build failed to instrument binary (fastbin cache poisoning!):\n{}",
        oob_combined
    );

    // 3. `TAUT_SANITIZE=address,undefined taut test --backend aot` against the SAME warm cache
    //    must also bypass `compile_cached_exec_path` fastbin and fire AddressSanitizer.
    let mut t_asan_cmd = taut_cmd(&shared_cache);
    asan_env(&mut t_asan_cmd)
        .current_dir(&proj)
        .env("TAUT_SANITIZE", "address,undefined")
        .env("TAUT_TRIGGER_OOB", "1")
        .args(["test", "--backend", "aot", main_path.to_str().unwrap()]);
    let t_asan = t_asan_cmd.output().expect("sanitized taut test");
    let t_asan_combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&t_asan.stdout),
        String::from_utf8_lossy(&t_asan.stderr)
    );
    assert!(
        !t_asan.status.success() && t_asan_combined.contains("AddressSanitizer"),
        "TAUT_SANITIZE `taut test --backend aot` hit uninstrumented fastbin cache:\n{}",
        t_asan_combined
    );

    // 4. `TAUT_SANITIZE=address,undefined taut run --backend aot` against the SAME warm cache
    //    must also bypass fastbin and fire AddressSanitizer.
    let mut r_asan_cmd = taut_cmd(&shared_cache);
    asan_env(&mut r_asan_cmd)
        .current_dir(&proj)
        .env("TAUT_SANITIZE", "address,undefined")
        .env("TAUT_TRIGGER_OOB", "1")
        .args(["run", "--backend", "aot", main_path.to_str().unwrap()]);
    let r_asan = r_asan_cmd.output().expect("sanitized taut run");
    let r_asan_combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&r_asan.stdout),
        String::from_utf8_lossy(&r_asan.stderr)
    );
    assert!(
        !r_asan.status.success() && r_asan_combined.contains("AddressSanitizer"),
        "TAUT_SANITIZE `taut run --backend aot` hit uninstrumented fastbin cache:\n{}",
        r_asan_combined
    );

    // 5. Subsequent unsanitized rebuild STILL hits the warm fastbin cache cleanly.
    let plain_bin2 = ws.join("plain_bin2");
    let b_plain2 = taut_cmd(&shared_cache)
        .current_dir(&proj)
        .args([
            "build",
            "--backend",
            "llvm",
            "--opt",
            "O2",
            "-o",
            plain_bin2.to_str().unwrap(),
            main_path.to_str().unwrap(),
        ])
        .output()
        .expect("second unsanitized taut build");
    let b_plain2_out = String::from_utf8_lossy(&b_plain2.stdout);
    assert!(
        b_plain2.status.success() && !b_plain2_out.contains("cache=0/"),
        "expected warm fastbin cache hit on unsanitized rebuild:\nstdout:\n{}\nstderr:\n{}",
        b_plain2_out,
        String::from_utf8_lossy(&b_plain2.stderr)
    );

    let _ = fs::remove_dir_all(&ws);
}

#[test]
fn multipackage_sanitize_build_and_test_with_cache_enabled() {
    let ws = std::env::temp_dir().join(format!(
        "taut_sanitize_multipkg_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&ws);
    let proj = ws.join("multi_pkg");
    let math_dir = proj.join("math");
    let probe_dir = proj.join("probe");
    let cold_cache = ws.join("cold_cache");
    let warm_cache = ws.join("warm_cache");
    fs::create_dir_all(&math_dir).unwrap();
    fs::create_dir_all(&probe_dir).unwrap();

    fs::write(
        proj.join("taut.toml"),
        "[package]\nname = \"san_multi\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        math_dir.join("ops.taut"),
        r#"pub pure fn mul_add(a Int, b Int, c Int) Int
    requires a >= 0 && a <= 1000 && b >= 0 && b <= 1000 && c >= 0 && c <= 1000
    ensures result == a * b + c
{
    a * b + c
}
"#,
    )
    .unwrap();
    fs::write(probe_dir.join("probe.c"), C_SAN_PROBE).unwrap();
    fs::write(
        probe_dir.join("probe.taut"),
        r#"import std.ffi

@ffi.c_src("probe.c")
extern "C" fn taut_san_cache_probe(x Int) Int

pub fn check_probe(x Int) Int {
    unsafe { taut_san_cache_probe(x) }
}
"#,
    )
    .unwrap();
    let main_path = proj.join("main.taut");
    fs::write(
        &main_path,
        r#"import math
import probe

pub fn run_all() Int {
    var xs List[Int] = [1, 2, 3]
    xs.push(math.mul_add(3, 4, 5))
    let base = xs[3]
    probe.check_probe(base)
}

@test fn test_multipkg_san() {
    assert run_all() == 59
}

pub fn main() Int {
    run_all()
}
"#,
    )
    .unwrap();

    // 1. Cold-cache multi-package sanitized build (regression for missing `tmp_ll` when
    //    `split_by_package` remained true while `use_obj_cache` was false).
    let cold_asan_bin = ws.join("multi_cold_asan");
    let b_cold = taut_cmd(&cold_cache)
        .current_dir(&proj)
        .env("TAUT_SANITIZE", "address,undefined")
        .args([
            "build",
            "--backend",
            "llvm",
            "--opt",
            "O2",
            "-o",
            cold_asan_bin.to_str().unwrap(),
            main_path.to_str().unwrap(),
        ])
        .output()
        .expect("cold-cache multi-package sanitized build");
    assert!(
        b_cold.status.success(),
        "cold-cache multi-package TAUT_SANITIZE build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&b_cold.stdout),
        String::from_utf8_lossy(&b_cold.stderr)
    );

    let mut run_cold_cmd = Command::new(&cold_asan_bin);
    asan_env(&mut run_cold_cmd).env("TAUT_PRINT_STATS", "1");
    let run_cold = run_cold_cmd.output().expect("run cold_asan_bin");
    let run_cold_out = format!(
        "{}\n{}",
        String::from_utf8_lossy(&run_cold.stdout),
        String::from_utf8_lossy(&run_cold.stderr)
    );
    assert!(
        run_cold.status.success()
            && run_cold_out.contains("main() => 59")
            && run_cold_out.contains("live_objects=0"),
        "cold multi-package ASan binary failed:\n{}",
        run_cold_out
    );

    // 2. Warm-cache multi-package build: first build unsanitized (populates per-package `.o`
    //    + `fastbin_v1`), then build & test sanitized against the EXACT same warm cache!
    let warm_plain_bin = ws.join("multi_warm_plain");
    let b_warm_plain = taut_cmd(&warm_cache)
        .current_dir(&proj)
        .args([
            "build",
            "--backend",
            "llvm",
            "--opt",
            "O2",
            "-o",
            warm_plain_bin.to_str().unwrap(),
            main_path.to_str().unwrap(),
        ])
        .output()
        .expect("warm-cache multi-package unsanitized build");
    assert!(
        b_warm_plain.status.success(),
        "unsanitized multi-package build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&b_warm_plain.stdout),
        String::from_utf8_lossy(&b_warm_plain.stderr)
    );
    let t_warm_plain = taut_cmd(&warm_cache)
        .current_dir(&proj)
        .args(["test", "--backend", "aot", main_path.to_str().unwrap()])
        .output()
        .expect("warm-cache multi-package unsanitized test");
    assert!(
        t_warm_plain.status.success(),
        "unsanitized multi-package test failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&t_warm_plain.stdout),
        String::from_utf8_lossy(&t_warm_plain.stderr)
    );

    // Now build sanitized against the warm cache: must succeed AND detect the OOB probe!
    let warm_asan_bin = ws.join("multi_warm_asan");
    let b_warm_asan = taut_cmd(&warm_cache)
        .current_dir(&proj)
        .env("TAUT_SANITIZE", "address,undefined")
        .args([
            "build",
            "--backend",
            "llvm",
            "--opt",
            "O2",
            "-o",
            warm_asan_bin.to_str().unwrap(),
            main_path.to_str().unwrap(),
        ])
        .output()
        .expect("warm-cache multi-package sanitized build");
    assert!(
        b_warm_asan.status.success(),
        "warm-cache multi-package TAUT_SANITIZE build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&b_warm_asan.stdout),
        String::from_utf8_lossy(&b_warm_asan.stderr)
    );

    let mut run_warm_oob_cmd = Command::new(&warm_asan_bin);
    asan_env(&mut run_warm_oob_cmd).env("TAUT_TRIGGER_OOB", "1");
    let run_warm_oob = run_warm_oob_cmd.output().expect("run warm_asan_bin oob");
    let warm_oob_out = format!(
        "{}\n{}",
        String::from_utf8_lossy(&run_warm_oob.stdout),
        String::from_utf8_lossy(&run_warm_oob.stderr)
    );
    assert!(
        !run_warm_oob.status.success() && warm_oob_out.contains("AddressSanitizer"),
        "warm-cache multi-package TAUT_SANITIZE build missed OOB probe:\n{}",
        warm_oob_out
    );

    // Clean sanitized `taut test --backend aot` passes, while OOB-triggered sanitized test traps!
    let mut t_warm_asan_ok = taut_cmd(&warm_cache);
    asan_env(&mut t_warm_asan_ok)
        .current_dir(&proj)
        .env("TAUT_SANITIZE", "address,undefined")
        .args(["test", "--backend", "aot", main_path.to_str().unwrap()]);
    let t_ok = t_warm_asan_ok.output().expect("sanitized multi-pkg test clean");
    assert!(
        t_ok.status.success(),
        "sanitized multi-pkg test (clean) failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&t_ok.stdout),
        String::from_utf8_lossy(&t_ok.stderr)
    );

    let mut t_warm_asan_oob = taut_cmd(&warm_cache);
    asan_env(&mut t_warm_asan_oob)
        .current_dir(&proj)
        .env("TAUT_SANITIZE", "address,undefined")
        .env("TAUT_TRIGGER_OOB", "1")
        .args(["test", "--backend", "aot", main_path.to_str().unwrap()]);
    let t_oob = t_warm_asan_oob.output().expect("sanitized multi-pkg test oob");
    let t_oob_out = format!(
        "{}\n{}",
        String::from_utf8_lossy(&t_oob.stdout),
        String::from_utf8_lossy(&t_oob.stderr)
    );
    assert!(
        !t_oob.status.success() && t_oob_out.contains("AddressSanitizer"),
        "sanitized multi-pkg test failed to trap OOB probe (fastbin leak):\n{}",
        t_oob_out
    );

    let _ = fs::remove_dir_all(&ws);
}
