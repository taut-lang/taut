//! End-to-end 4-way parity, Kova `--validate-lowering` TV, trap parity, `KOVA_LIB` precedence,
//! and `DEF-173` bit-rotation/bswap hang-free regression suite (`VF-06`, `DEF-162`, `DEF-173`).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("resolve repo root")
}

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "taut_vf06_def162_def173_{}_{}",
        tag,
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

/// Executes `bin` under a 15-second alarm guard (`perl -e 'alarm 15; exec @ARGV'`) so a
/// regressing self-branch (`DEF-173`) fails fast instead of hanging CI.
fn run_bin_with_alarm(bin: &Path, rc_audit: bool) -> std::process::Output {
    let mut cmd = if cfg!(unix) {
        let mut c = Command::new("perl");
        c.args(["-e", "alarm 15; exec @ARGV", "--"]).arg(bin);
        c
    } else {
        Command::new(bin)
    };
    if rc_audit {
        cmd.env("TAUT_CHECK_LEAKS", "1");
    }
    cmd.output()
        .unwrap_or_else(|e| panic!("failed to run {}: {e}", bin.display()))
}

fn assert_no_leaks(stdout: &str, stderr: &str, label: &str) {
    assert!(
        !stdout.contains("LEAK") && !stderr.contains("LEAK"),
        "{label}: Perceus RC leak detected!\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
}

fn extract_program_output(raw: &str) -> String {
    raw.lines()
        .filter(|l| {
            !l.starts_with("Verified (")
                && !l.starts_with("Perceus/Async stats:")
                && !l.starts_with("main() => ")
        })
        .collect::<Vec<_>>()
        .join("\n")
}

fn run_backend_run(src_path: &Path, backend: &str) -> String {
    let out = Command::new(taut_bin())
        .current_dir(repo_root())
        .args(["run", "--backend", backend])
        .arg(src_path)
        .output()
        .expect("run taut");
    assert!(
        out.status.success(),
        "taut run --backend {backend} failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let raw = String::from_utf8_lossy(&out.stdout);
    if backend == "jit" {
        assert!(
            raw.contains("live_objects=0"),
            "JIT expected live_objects=0 in stats:\n{raw}"
        );
    }
    extract_program_output(&raw)
}

fn build_and_run_aot(
    src_path: &Path,
    out_bin: &Path,
    backend: &str,
    opt: &str,
    validate_lowering: bool,
    rc_audit: bool,
) -> String {
    let mut cmd = Command::new(taut_bin());
    cmd.current_dir(repo_root())
        .args(["build", "--backend", backend, "--opt", opt, "-o"])
        .arg(out_bin)
        .arg(src_path);
    if validate_lowering {
        cmd.arg("--validate-lowering");
    }
    let build_out = cmd.output().expect("build taut");
    assert!(
        build_out.status.success(),
        "taut build --backend {backend} --opt {opt} (tv={validate_lowering}) failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&build_out.stdout),
        String::from_utf8_lossy(&build_out.stderr)
    );
    let run_out = run_bin_with_alarm(out_bin, rc_audit);
    let stdout = String::from_utf8_lossy(&run_out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&run_out.stderr).into_owned();
    assert!(
        run_out.status.success(),
        "{backend} {opt} binary failed (status {:?}):\nstdout:\n{stdout}\nstderr:\n{stderr}",
        run_out.status
    );
    if rc_audit {
        assert_no_leaks(&stdout, &stderr, &format!("{backend} {opt}"));
    }
    extract_program_output(&stdout)
}

fn run_taut_test_live_zero(src_path: &Path, backend: &str, opt: &str) {
    let mut cmd = Command::new(taut_bin());
    cmd.current_dir(repo_root())
        .env("TAUT_KOVA_JOBS", "1")
        .env("TAUT_CHECK_LEAKS", "1")
        .args(["test", "--backend", backend])
        .arg(src_path);
    if backend != "jit" && backend != "mir" {
        cmd.args(["--opt", opt]);
    }
    let out = cmd.output().expect("run taut test");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "taut test --backend {backend} --opt {opt} failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    if backend != "mir" {
        assert!(
            stdout.contains("live=0"),
            "expected `live=0` in taut test --backend {backend} --opt {opt}:\n{stdout}"
        );
    }
}

#[test]
fn def162_part1_kova_checked_shift_traps_and_narrow_4way_parity_and_tv() {
    if !taut_kova::is_kova_available() {
        eprintln!("skipping def162_part1: kova not available");
        return;
    }
    let dir = temp_dir("shifts");
    let ok_src = dir.join("shifts_ok.taut");
    fs::write(
        &ok_src,
        r#"
pub pure fn shl_i64_dyn(x Int, k Int) Int { x << k }
pub pure fn shr_i64_dyn(x Int, k Int) Int { x >> k }
pub pure fn ushr_u64_dyn(x UInt64, k UInt64) UInt64 { x >> k }
pub pure fn shl_u8_dyn(x UInt8, k UInt8) UInt8 { x << k }
pub pure fn shr_u8_dyn(x UInt8, k UInt8) UInt8 { x >> k }
pub pure fn shl_i8_dyn(x Int8, k Int8) Int8 { x << k }
pub pure fn shr_i8_dyn(x Int8, k Int8) Int8 { x >> k }
pub pure fn shl_u16_dyn(x UInt16, k UInt16) UInt16 { x << k }
pub pure fn shr_i16_dyn(x Int16, k Int16) Int16 { x >> k }
pub pure fn shl_u32_dyn(x UInt32, k UInt32) UInt32 { x << k }
pub pure fn shr_i32_dyn(x Int32, k Int32) Int32 { x >> k }
pub pure fn shr_u32_dyn(x UInt32, k UInt32) UInt32 { x >> k }

pub pure fn proved_shift(x Int, k Int) Int
    requires k >= 0 && k < 64
{
    (x << k) ^ (x >> k)
}

fn main() Int {
    let a = shl_i64_dyn(1, 63)
    let b = shr_i64_dyn(a, 63)
    let c = ushr_u64_dyn(0x8000000000000000u64, 63u64).as!(Int)
    let d = shl_u8_dyn(0x81u8, 1u8).as!(Int)
    let e = shr_u8_dyn(0x80u8, 7u8).as!(Int)
    let f = shl_i8_dyn(64i8, 1i8).as!(Int)
    let g = shr_i8_dyn(-128i8, 7i8).as!(Int)
    let h = shl_u16_dyn(0x8001u16, 1u16).as!(Int)
    let i = shr_i16_dyn(-32768i16, 15i16).as!(Int)
    let j = shl_u32_dyn(0x80000001u32, 1u32).as!(Int)
    let k = shr_i32_dyn(-2147483648i32, 31i32).as!(Int)
    let l = shr_u32_dyn(0x80000000u32, 31u32).as!(Int)
    let p = proved_shift(0x12345678, 5)
    let tag = f"{a}:{b}:{c}:{d}:{e}:{f}:{g}:{h}:{i}:{j}:{k}:{l}:{p}"
    print(tag)
    0
}
"#,
    )
    .expect("write shifts_ok.taut");

    let mir_out = run_backend_run(&ok_src, "mir");
    let jit_out = run_backend_run(&ok_src, "jit");
    let llvm_out = build_and_run_aot(&ok_src, &dir.join("shifts_llvm"), "llvm", "O2", false, true);
    let kova_o0 = build_and_run_aot(&ok_src, &dir.join("shifts_kova_o0"), "kova", "O0", false, true);
    let kova_o2 = build_and_run_aot(&ok_src, &dir.join("shifts_kova_o2"), "kova", "O2", true, true);

    assert_eq!(mir_out, jit_out, "MIR vs JIT shift mismatch");
    assert_eq!(mir_out, llvm_out, "MIR vs LLVM shift mismatch");
    assert_eq!(mir_out, kova_o0, "MIR vs Kova -O0 shift mismatch");
    assert_eq!(mir_out, kova_o2, "MIR vs Kova -O2 shift mismatch");

    // Out-of-range shift trap verification across widths & signedness on Kova -O0 and -O2!
    let trap_cases: &[(&str, &str)] = &[
        ("shl_i64_64", "fn sh(x Int, k Int) Int { x << k }\nfn main() Int { sh(1, 64) }"),
        ("shr_i64_neg", "fn sh(x Int, k Int) Int { x >> k }\nfn main() Int { sh(1, -1) }"),
        ("ushr_u64_64", "fn sh(x UInt64, k UInt64) UInt64 { x >> k }\nfn main() Int { sh(1u64, 64u64).as!(Int) }"),
        ("shl_u8_8", "fn sh(x UInt8, k UInt8) UInt8 { x << k }\nfn main() Int { sh(1u8, 8u8).as(Int) }"),
        ("shr_i8_neg", "fn sh(x Int8, k Int8) Int8 { x >> k }\nfn main() Int { sh(1i8, -1i8).as(Int) }"),
        ("shl_u16_16", "fn sh(x UInt16, k UInt16) UInt16 { x << k }\nfn main() Int { sh(1u16, 16u16).as(Int) }"),
        ("shr_i32_32", "fn sh(x Int32, k Int32) Int32 { x >> k }\nfn main() Int { sh(1i32, 32i32).as(Int) }"),
    ];
    for (name, code) in trap_cases {
        let p = dir.join(format!("trap_{name}.taut"));
        fs::write(&p, code).expect("write trap case");
        for opt in ["O0", "O2"] {
            let bin = dir.join(format!("trap_{name}_{opt}"));
            let b = Command::new(taut_bin())
                .current_dir(repo_root())
                .args(["build", "--backend", "kova", "--opt", opt, "-o"])
                .arg(&bin)
                .arg(&p)
                .output()
                .expect("build trap case");
            assert!(
                b.status.success(),
                "build failed for trap case {name} {opt}:\n{}",
                String::from_utf8_lossy(&b.stderr)
            );
            let r = run_bin_with_alarm(&bin, false);
            assert!(
                !r.status.success(),
                "DEF-162.1: Kova {opt} MUST trap on out-of-range shift `{name}`, but exited cleanly!"
            );
        }
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn def162_part2_typed_saturating_add_sub_mul_all_widths_4way_parity() {
    if !taut_kova::is_kova_available() {
        eprintln!("skipping def162_part2: kova not available");
        return;
    }
    let dir = temp_dir("sat");
    let src_path = dir.join("sat_all_widths.taut");
    fs::write(
        &src_path,
        r#"
const U64_ZERO UInt64 = 0u64

fn sat_u64_sub(a UInt64, b UInt64) UInt64 { a.saturating_sub(b) }
fn sat_u64_add(a UInt64, b UInt64) UInt64 { a.saturating_add(b) }
fn sat_u64_mul(a UInt64, b UInt64) UInt64 { a.saturating_mul(b) }
fn sat_i64_sub(a Int, b Int) Int { a.saturating_sub(b) }
fn sat_i64_add(a Int, b Int) Int { a.saturating_add(b) }
fn sat_i64_mul(a Int, b Int) Int { a.saturating_mul(b) }
fn sat_u8_all(a UInt8, b UInt8) Int {
    let s1 = a.saturating_add(b).as!(Int)
    let s2 = a.saturating_sub(b).as!(Int)
    let s3 = a.saturating_mul(b).as!(Int)
    s1 * 1000000 + s2 * 1000 + s3
}
fn sat_i8_all(a Int8, b Int8) Int {
    let s1 = a.saturating_add(b).as!(Int)
    let s2 = a.saturating_sub(b).as!(Int)
    let s3 = a.saturating_mul(b).as!(Int)
    s1 * 1000000 + s2 * 1000 + s3
}
fn sat_u16_all(a UInt16, b UInt16) Int {
    let s1 = a.saturating_add(b).as!(Int)
    let s2 = a.saturating_sub(b).as!(Int)
    let s3 = a.saturating_mul(b).as!(Int)
    s1 ^ (s2 << 16) ^ (s3 << 32)
}
fn sat_i16_all(a Int16, b Int16) Int {
    let s1 = a.saturating_add(b).as!(Int)
    let s2 = a.saturating_sub(b).as!(Int)
    let s3 = a.saturating_mul(b).as!(Int)
    s1 ^ (s2 << 16) ^ (s3 << 32)
}
fn sat_u32_all(a UInt32, b UInt32) Int {
    let s1 = a.saturating_add(b).as!(Int)
    let s2 = a.saturating_sub(b).as!(Int)
    let s3 = a.saturating_mul(b).as!(Int)
    s1 ^ (s2 << 1) ^ (s3 << 2)
}
fn sat_i32_all(a Int32, b Int32) Int {
    let s1 = a.saturating_add(b).as!(Int)
    let s2 = a.saturating_sub(b).as!(Int)
    let s3 = a.saturating_mul(b).as!(Int)
    s1 ^ (s2 << 1) ^ (s3 << 2)
}

fn main() Int {
    let imax = 9223372036854775807
    let imin = -9223372036854775807 - 1
    let umax = 18446744073709551615u64

    // Exact DEF-162.2 repro: UInt64(0).saturating_sub(1) MUST be 0, NOT -1/u64::MAX!
    let u0 = wrapping { sat_u64_sub(0u64, 1u64).as!(Int) }
    let u0c = wrapping { U64_ZERO.saturating_sub(1u64).as!(Int) }
    let u1 = wrapping { sat_u64_sub(5u64, 100u64).as!(Int) }
    let u2 = wrapping { sat_u64_sub(10u64, 3u64).as!(Int) }
    let u3 = wrapping { sat_u64_add(umax, 1u64).as!(Int) }
    let u4 = wrapping { sat_u64_add(umax, umax).as!(Int) }
    let u5 = wrapping { sat_u64_mul(umax, 2u64).as!(Int) }
    let u6 = wrapping { sat_u64_mul(0u64, umax).as!(Int) }
    let u7 = wrapping { sat_u64_mul(10000000000u64, 10000000000u64).as!(Int) }

    // Signed 64-bit boundary cases
    let s0 = sat_i64_add(imax, 1)
    let s1 = sat_i64_add(imin, -1)
    let s2 = sat_i64_sub(imin, 1)
    let s3 = sat_i64_sub(imax, -1)
    let s4 = sat_i64_mul(imin, -1)
    let s5 = sat_i64_mul(imin, 2)
    let s6 = sat_i64_mul(imax, 2)
    let s7 = sat_i64_mul(imax, -2)
    let s8 = sat_i64_mul(imin, 0)
    let s9 = sat_i64_mul(-1, -1)
    let s10 = sat_i64_mul(imin, imin)

    // Narrow widths (UInt8, Int8, UInt16, Int16, UInt32, Int32)
    let n_u8_a = sat_u8_all(0u8, 1u8)
    let n_u8_b = sat_u8_all(250u8, 20u8)
    let n_i8_a = sat_i8_all(-128i8, -1i8)
    let n_i8_b = sat_i8_all(120i8, 20i8)
    let n_i8_c = sat_i8_all(-100i8, 50i8)
    let n_u16_a = sat_u16_all(0u16, 1u16)
    let n_u16_b = sat_u16_all(65500u16, 100u16)
    let n_i16_a = sat_i16_all(-32768i16, -1i16)
    let n_i16_b = sat_i16_all(32000i16, 1000i16)
    let n_u32_a = sat_u32_all(0u32, 1u32)
    let n_u32_b = sat_u32_all(4294967295u32, 2u32)
    let n_i32_a = sat_i32_all(-2147483648i32, -1i32)
    let n_i32_b = sat_i32_all(2147483647i32, 2i32)

    if u0 != 0 || u0c != 0 || u1 != 0 || u2 != 7 { return 1 }
    if u3 != -1 || u4 != -1 || u5 != -1 || u6 != 0 || u7 != -1 { return 2 }
    if s0 != imax || s1 != imin || s2 != imin || s3 != imax { return 3 }
    if s4 != imax || s5 != imin || s6 != imax || s7 != imin || s8 != 0 || s9 != 1 || s10 != imax { return 4 }

    let report = f"{u0},{u0c},{u1},{u2},{u3},{u5},{u6}|{s0},{s2},{s4},{s5},{s6},{s7},{s10}|{n_u8_a},{n_u8_b},{n_i8_a},{n_i8_b},{n_i8_c}|{n_u16_a},{n_u16_b},{n_i16_a},{n_i16_b}|{n_u32_a},{n_u32_b},{n_i32_a},{n_i32_b}"
    print(report)
    0
}

@test
fn test_saturating_all_widths_live_zero() {
    assert (0u64).saturating_sub(1u64) == 0u64
    assert U64_ZERO.saturating_sub(1u64) == 0u64
    assert (18446744073709551615u64).saturating_add(1u64) == 18446744073709551615u64
    assert (18446744073709551615u64).saturating_mul(2u64) == 18446744073709551615u64
    assert (0u8).saturating_sub(1u8) == 0u8
    assert (250u8).saturating_add(20u8) == 255u8
    assert (20u8).saturating_mul(20u8) == 255u8
    assert (-128i8).saturating_mul(-1i8) == 127i8
    let msg = f"sat_ok_{sat_u64_sub(0u64, 1u64) as Int}"
    assert msg == "sat_ok_0"
}
"#,
    )
    .expect("write sat_all_widths.taut");

    let mir_out = run_backend_run(&src_path, "mir");
    let jit_out = run_backend_run(&src_path, "jit");
    let llvm_out = build_and_run_aot(&src_path, &dir.join("sat_llvm"), "llvm", "O2", false, true);
    let kova_o0 = build_and_run_aot(&src_path, &dir.join("sat_kova_o0"), "kova", "O0", false, true);
    let kova_o2 = build_and_run_aot(&src_path, &dir.join("sat_kova_o2"), "kova", "O2", true, true);

    assert_eq!(mir_out, jit_out, "MIR vs JIT saturation mismatch");
    assert_eq!(mir_out, llvm_out, "MIR vs LLVM saturation mismatch");
    assert_eq!(mir_out, kova_o0, "MIR vs Kova -O0 saturation mismatch");
    assert_eq!(mir_out, kova_o2, "MIR vs Kova -O2 saturation mismatch");

    // Verify `live=0` Perceus RC audit across JIT, LLVM, and Kova (-O0 / -O2) via `taut test`!
    for (backend, opt) in [("jit", "O0"), ("aot", "O2"), ("kova", "O0"), ("kova", "O2")] {
        run_taut_test_live_zero(&src_path, backend, opt);
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn def162_part3_kova_lib_env_precedence_and_fail_closed_cli() {
    if !taut_kova::is_kova_available() {
        eprintln!("skipping def162_part3: kova not available");
        return;
    }
    let dir = temp_dir("kova_lib_env");
    let src = dir.join("hello.taut");
    fs::write(&src, "fn main() Int { print(\"ok\"); 0 }\n").expect("write hello.taut");

    // 1. Nonexistent KOVA_LIB MUST override static `libkova.a` and fail closed!
    let bad_path = dir.join("definitely_nonexistent_libkova.dylib");
    let out_missing = Command::new(taut_bin())
        .current_dir(repo_root())
        .env("TAUT_NO_CACHE", "1")
        .env("KOVA_LIB", &bad_path)
        .args(["build", "--backend", "kova", "--opt", "O2", "-o"])
        .arg(dir.join("out_missing"))
        .arg(&src)
        .output()
        .expect("run taut build with bad KOVA_LIB");
    assert!(
        !out_missing.status.success(),
        "KOVA_LIB pointing to nonexistent path MUST fail closed even when static libkova.a is linked!"
    );
    let err_txt = format!(
        "{}\n{}",
        String::from_utf8_lossy(&out_missing.stdout),
        String::from_utf8_lossy(&out_missing.stderr)
    );
    assert!(
        err_txt.contains("KOVA_LIB"),
        "expected KOVA_LIB diagnostic in error output, got:\n{err_txt}"
    );

    // 2. Existing dummy (invalid) file at KOVA_LIB MUST also override static libkova.a & fail closed!
    let dummy_dylib = dir.join("dummy_libkova.dylib");
    fs::write(&dummy_dylib, b"not a valid shared library").expect("write dummy");
    let out_dummy = Command::new(taut_bin())
        .current_dir(repo_root())
        .env("TAUT_NO_CACHE", "1")
        .env("KOVA_LIB", &dummy_dylib)
        .args(["build", "--backend", "kova", "--opt", "O2", "-o"])
        .arg(dir.join("out_dummy"))
        .arg(&src)
        .output()
        .expect("run taut build with dummy KOVA_LIB");
    assert!(
        !out_dummy.status.success(),
        "KOVA_LIB pointing to invalid dylib MUST fail closed instead of falling back to static libkova.a!"
    );

    // 3. Empty KOVA_LIB="" keeps the default static/auto fast-path working cleanly!
    let bin_empty = dir.join("out_empty");
    let out_empty = Command::new(taut_bin())
        .current_dir(repo_root())
        .env("TAUT_NO_CACHE", "1")
        .env("KOVA_LIB", "")
        .args(["build", "--backend", "kova", "--opt", "O2", "-o"])
        .arg(&bin_empty)
        .arg(&src)
        .output()
        .expect("run taut build with empty KOVA_LIB");
    assert!(
        out_empty.status.success(),
        "empty KOVA_LIB must use default fast-path:\n{}",
        String::from_utf8_lossy(&out_empty.stderr)
    );
    let run_empty = run_bin_with_alarm(&bin_empty, false);
    assert!(run_empty.status.success());
    assert!(
        String::from_utf8_lossy(&run_empty.stdout).starts_with("ok\n"),
        "unexpected stdout: {}",
        String::from_utf8_lossy(&run_empty.stdout)
    );

    // 4. Real dylib override (when ~/.local/lib/libkova.dylib exists on host) succeeds cleanly!
    if let Ok(home) = std::env::var("HOME") {
        let lib_name = if cfg!(target_os = "macos") {
            "libkova.dylib"
        } else {
            "libkova.so"
        };
        let real_lib = PathBuf::from(home).join(".local/lib").join(lib_name);
        if real_lib.is_file() {
            let bin_real = dir.join("out_real");
            let out_real = Command::new(taut_bin())
                .current_dir(repo_root())
                .env("TAUT_NO_CACHE", "1")
                .env("KOVA_LIB", &real_lib)
                .args(["build", "--backend", "kova", "--opt", "O2", "-o"])
                .arg(&bin_real)
                .arg(&src)
                .output()
                .expect("run taut build with real KOVA_LIB");
            assert!(
                out_real.status.success(),
                "valid KOVA_LIB `{}` must compile cleanly:\n{}",
                real_lib.display(),
                String::from_utf8_lossy(&out_real.stderr)
            );
            let run_real = run_bin_with_alarm(&bin_real, false);
            assert!(run_real.status.success());
            assert!(
                String::from_utf8_lossy(&run_real.stdout).starts_with("ok\n"),
                "unexpected stdout: {}",
                String::from_utf8_lossy(&run_real.stdout)
            );
        }
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn def173_kova_rotl64_rotr64_bswap_o0_and_o2_no_hang_4way_parity() {
    if !taut_kova::is_kova_available() {
        eprintln!("skipping def173: kova not available");
        return;
    }
    let dir = temp_dir("rotl_rotr");

    // Part A: Pure Taut 4-way parity (MIR, JIT, LLVM -O2, Kova -O0, Kova -O2 --validate-lowering)
    let src_parity = dir.join("bitops_parity.taut");
    fs::write(
        &src_parity,
        r#"
fn test_rotl(x UInt64, k Int) UInt64 { x.rotl(k) }
fn test_rotr(x UInt64, k Int) UInt64 { x.rotr(k) }

fn main() Int {
    let vals = [0x0123456789abcdefu64, 0x8000000000000001u64, 0u64, 18446744073709551615u64]
    let counts = [0, 1, 7, 31, 32, 63, 64, 65, -1, -64, 129, -129]
    var acc = 0u64
    var i = 0
    while i < vals.len() {
        let x = vals[i]
        var j = 0
        while j < counts.len() {
            let k = counts[j]
            let l = test_rotl(x, k)
            let r = test_rotr(x, k)
            // Inverse identity: rotr(rotl(x, k), k) == x
            if test_rotr(l, k) != x || test_rotl(r, k) != x {
                return 10 + i * 100 + j
            }
            acc = acc.wrapping_add(l ^ r)
            j = j + 1
        }
        i = i + 1
    }
    let b16 = (0x1234u16).bswap().as!(Int)
    let b32 = (0x12345678u32).bswap().as!(Int)
    let b64 = wrapping { (0x0123456789abcdefu64).bswap().as!(Int) }
    let cz = (0x0010000000000000u64).clz()
    let tz = (0x0010000000000000u64).ctz()
    let pc = (0x0123456789abcdefu64).popcnt()
    let summary = f"{wrapping { acc as Int }}:{b16}:{b32}:{b64}:{cz}:{tz}:{pc}"
    print(summary)
    0
}
"#,
    )
    .expect("write bitops_parity.taut");

    let mir_out = run_backend_run(&src_parity, "mir");
    let jit_out = run_backend_run(&src_parity, "jit");
    let llvm_out = build_and_run_aot(&src_parity, &dir.join("bitops_llvm"), "llvm", "O2", false, true);
    let kova_o0 = build_and_run_aot(&src_parity, &dir.join("bitops_kova_o0"), "kova", "O0", false, true);
    let kova_o2 = build_and_run_aot(&src_parity, &dir.join("bitops_kova_o2"), "kova", "O2", true, true);

    assert_eq!(mir_out, jit_out, "MIR vs JIT bitops mismatch");
    assert_eq!(mir_out, llvm_out, "MIR vs LLVM bitops mismatch");
    assert_eq!(mir_out, kova_o0, "MIR vs Kova -O0 bitops mismatch");
    assert_eq!(mir_out, kova_o2, "MIR vs Kova -O2 bitops mismatch");

    // Part B: Direct call to exported Pure-Taut CoreAbi runtime C symbols (`taut_rotl64`,
    // `taut_rotr64`, `taut_bswap16`, `taut_bswap32`, `taut_bswap64`) — directly tests the
    // exact DEF-173 bug where CoreAbi `_taut_rotl64` compiled to `b _taut_rotl64`!
    let src_rt = dir.join("bitops_rt_export.taut");
    fs::write(
        &src_rt,
        r#"
extern "C" fn taut_rotl64(x Int, n Int) Int
extern "C" fn taut_rotr64(x Int, n Int) Int
extern "C" fn taut_bswap16(x Int) Int
extern "C" fn taut_bswap32(x Int) Int
extern "C" fn taut_bswap64(x Int) Int

fn main() Int {
    let x = 0x0123456789abcdef
    let r0 = unsafe { taut_rotl64(x, 0) }
    let r1 = unsafe { taut_rotl64(x, 1) }
    let r63 = unsafe { taut_rotl64(x, 63) }
    let r64 = unsafe { taut_rotl64(x, 64) }
    let r65 = unsafe { taut_rotl64(x, 65) }
    let rneg = unsafe { taut_rotl64(x, -1) }
    let rr1 = unsafe { taut_rotr64(r1, 1) }
    let rr65 = unsafe { taut_rotr64(r65, 65) }
    let rrneg = unsafe { taut_rotr64(rneg, -1) }
    let b16 = unsafe { taut_bswap16(0x1234) }
    let b32 = unsafe { taut_bswap32(0x12345678) }
    let b64 = unsafe { taut_bswap64(0x0123456789abcdef) }
    if r0 != x || r64 != x || r1 != r65 || r63 != rneg || rr1 != x || rr65 != x || rrneg != x {
        return 1
    }
    if b16 != 0x3412 || b32 != 0x78563412 {
        return 2
    }
    print(f"{r1}:{r63}:{b16}:{b32}:{b64}")
    0
}
"#,
    )
    .expect("write bitops_rt_export.taut");

    let rt_llvm = build_and_run_aot(&src_rt, &dir.join("rt_bitops_llvm"), "llvm", "O2", false, true);
    let rt_kova_o0 = build_and_run_aot(&src_rt, &dir.join("rt_bitops_kova_o0"), "kova", "O0", false, true);
    let rt_kova_o2 = build_and_run_aot(&src_rt, &dir.join("rt_bitops_kova_o2"), "kova", "O2", false, true);
    assert_eq!(rt_llvm, rt_kova_o0, "CoreAbi runtime bitops LLVM vs Kova -O0 mismatch");
    assert_eq!(rt_llvm, rt_kova_o2, "CoreAbi runtime bitops LLVM vs Kova -O2 mismatch");

    let _ = fs::remove_dir_all(&dir);
}
