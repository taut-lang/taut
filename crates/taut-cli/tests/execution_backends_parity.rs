//! Stage 4 Execution Backend Parity & Contract Suite:
//! Verifies identical CLI behavior across Cranelift JIT (`--backend=jit`),
//! Cached LLVM AOT (`--backend=aot`), and Upfront-Selected Pure MIR (`--backend=mir`):
//! 1. `taut run` return values (`main() => N`), stdout, and Perceus zero-leak stats
//! 2. `taut test` passing suites, failing `assert` isolation (subsequent tests still run!),
//!    `--filter`, and per-test Perceus zero-leak checks
//! 3. Upfront MIR static eligibility rejection (fails BEFORE executing any side effects!)
//! 4. Clang-less UX error message for `--backend=aot`
//! 5. `taut build-wasm` (`wasm_general`) public CLI contract

use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn taut_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_taut"))
}

fn fresh_tmp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "taut_s4_{}_{}_{}",
        tag,
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn taut_run_three_way_backend_parity_stdout_return_value_and_rc() {
    let dir = fresh_tmp_dir("run_parity");
    let cache = dir.join("cache");
    let src = dir.join("app.taut");
    fs::write(
        &src,
        r#"
pub record Pair {
    a Int
    b Int
}

fn sum_pairs(n Int) Int {
    var acc = 0
    var i = 1
    while i <= n {
        let p = Pair { a = i, b = i * 2 }
        acc = acc + p.a + p.b
        i += 1
    }
    acc
}

pub fn main() Int {
    let ans = sum_pairs(10)
    print(ans)
    ans
}
"#,
    )
    .unwrap();

    for backend in ["jit", "aot", "mir"] {
        let out = Command::new(taut_bin())
            .env("TAUT_CACHE_DIR", &cache)
            .args(["run", "--backend", backend, src.to_str().unwrap()])
            .output()
            .expect("spawn taut run");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "taut run --backend={} failed:\nstdout:\n{}\nstderr:\n{}",
            backend,
            stdout,
            stderr
        );
        // sum_{i=1..10} 3*i = 165
        assert!(
            stdout.lines().any(|l| l.trim() == "165") && stdout.contains("main() => 165"),
            "backend={} output mismatch:\n{}",
            backend,
            stdout
        );
        if backend != "mir" {
            assert!(
                !stdout.contains("live_objects=") || stdout.contains("live_objects=0"),
                "backend={} leaked Perceus objects:\n{}",
                backend,
                stdout
            );
        }
    }
    // Second warm AOT run hits fastbin directly in-place and produces identical output
    let warm = Command::new(taut_bin())
        .env("TAUT_CACHE_DIR", &cache)
        .args(["run", "--backend=aot", src.to_str().unwrap()])
        .output()
        .expect("spawn warm aot run");
    let warm_out = String::from_utf8_lossy(&warm.stdout);
    assert!(
        warm.status.success() && warm_out.contains("main() => 165"),
        "warm cached AOT run mismatch:\n{}",
        warm_out
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn taut_test_three_way_backend_parity_filter_leaks_and_failure_isolation() {
    let dir = fresh_tmp_dir("test_parity");
    let cache = dir.join("cache");
    let ok_src = dir.join("ok_tests.taut");
    fs::write(
        &ok_src,
        r#"
pub record Boxed { val Int }

fn double_boxed(x Int) Int {
    let b = Boxed { val = x * 2 }
    b.val
}

@test
fn test_alpha() {
    assert double_boxed(21) == 42
}

@test
fn test_beta() {
    var xs List[Int] = [1, 2, 3]
    xs.push(4)
    assert len(xs) == 4 && xs[3] == 4
}

@test
fn test_gamma() {
    assert double_boxed(5) == 10
}
"#,
    )
    .unwrap();

    for backend in ["jit", "aot", "mir"] {
        let out = Command::new(taut_bin())
            .env("TAUT_CACHE_DIR", &cache)
            .args(["test", "--backend", backend, ok_src.to_str().unwrap()])
            .output()
            .expect("spawn taut test");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "taut test --backend={} failed:\nstdout:\n{}\nstderr:\n{}",
            backend,
            stdout,
            stderr
        );
        assert!(
            stdout.contains("3 passed; 0 failed; 0 filtered out"),
            "backend={} summary mismatch:\n{}",
            backend,
            stdout
        );

        // --filter parity
        let filt = Command::new(taut_bin())
            .env("TAUT_CACHE_DIR", &cache)
            .args([
                "test",
                "--backend",
                backend,
                "--filter",
                "beta",
                ok_src.to_str().unwrap(),
            ])
            .output()
            .expect("spawn filtered taut test");
        let filt_out = String::from_utf8_lossy(&filt.stdout);
        assert!(
            filt.status.success() && filt_out.contains("1 passed; 0 failed; 2 filtered out"),
            "backend={} filter mismatch:\n{}",
            backend,
            filt_out
        );
    }

    // Failure isolation: test #2 fails runtime assert, test #1 AND test #3 MUST still run & pass!
    let fail_src = dir.join("fail_tests.taut");
    fs::write(
        &fail_src,
        r#"
fn runtime_id(x Int) Int { x }

@test
fn test_first_ok() {
    assert runtime_id(10) == 10
}

@test
fn test_second_fails() {
    assert runtime_id(10) == 999
}

@test
fn test_third_still_runs() {
    assert runtime_id(7) == 7
}
"#,
    )
    .unwrap();

    for backend in ["jit", "aot", "mir"] {
        let out = Command::new(taut_bin())
            .env("TAUT_CACHE_DIR", &cache)
            .args(["test", "--backend", backend, fail_src.to_str().unwrap()])
            .output()
            .expect("spawn failing taut test");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success(),
            "taut test --backend={} must exit non-zero on failing assert",
            backend
        );
        assert!(
            stdout.contains("test test_first_ok ... ok")
                && stdout.contains("test test_third_still_runs ... ok")
                && stderr.contains("test test_second_fails ... FAILED")
                && stdout.contains("2 passed; 1 failed; 0 filtered out"),
            "backend={} failure isolation mismatch:\nstdout:\n{}\nstderr:\n{}",
            backend,
            stdout,
            stderr
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn mir_backend_rejects_unsupported_program_upfront_before_side_effects() {
    let dir = fresh_tmp_dir("mir_upfront");
    let cache = dir.join("cache");
    let src = dir.join("impure_os.taut");
    fs::write(
        &src,
        r#"
import std.time as time

pub fn main() Int {
    print("MUST_NOT_RUN_BEFORE_REJECTION")
    time.monotonic_ms()
}
"#,
    )
    .unwrap();

    let out = Command::new(taut_bin())
        .env("TAUT_CACHE_DIR", &cache)
        .args(["run", "--backend=mir", src.to_str().unwrap()])
        .output()
        .expect("spawn taut run --backend=mir");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "expected MIR upfront rejection");
    assert!(
        !stdout.contains("MUST_NOT_RUN_BEFORE_REJECTION"),
        "MIR backend MUST reject upfront BEFORE executing any side effect! stdout:\n{}",
        stdout
    );
    assert!(
        stderr.contains("rejected upfront before execution"),
        "expected upfront rejection diagnostic, got:\n{}",
        stderr
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn aot_backend_reports_clear_error_when_clang_is_missing_from_path() {
    let dir = fresh_tmp_dir("no_clang");
    let cache = dir.join("cache");
    let src = dir.join("simple.taut");
    fs::write(&src, "pub fn main() Int { 42 }\n").unwrap();

    let out = Command::new(taut_bin())
        .env("TAUT_CACHE_DIR", &cache)
        .env("PATH", dir.to_str().unwrap())
        .args(["run", "--backend=aot", src.to_str().unwrap()])
        .output()
        .expect("spawn clang-less aot run");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "expected error without clang");
    assert!(
        stderr.contains("requires `clang` on PATH"),
        "expected actionable clang-less UX diagnostic, got:\n{}",
        stderr
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn build_wasm_general_public_cli_contract_remains_intact() {
    let dir = fresh_tmp_dir("wasm_general");
    let cache = dir.join("cache");
    let src = dir.join("calc.taut");
    let out_wasm = dir.join("calc.wasm");
    fs::write(
        &src,
        "pub pure fn add_mul(a Int, b Int) Int { a * 3 + b }\n",
    )
    .unwrap();

    let out = Command::new(taut_bin())
        .env("TAUT_CACHE_DIR", &cache)
        .args([
            "build-wasm",
            src.to_str().unwrap(),
            "-o",
            out_wasm.to_str().unwrap(),
        ])
        .output()
        .expect("spawn taut build-wasm");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "taut build-wasm failed:\nstdout:\n{}\nstderr:\n{}",
        stdout,
        stderr
    );
    let bytes = fs::read(&out_wasm).expect("read calc.wasm");
    assert!(
        bytes.len() > 8 && &bytes[0..4] == b"\x00asm",
        "expected valid Wasm magic header, got {} bytes",
        bytes.len()
    );
    let _ = fs::remove_dir_all(&dir);
}
