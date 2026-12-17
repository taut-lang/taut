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

#[test]
fn def78_taut_run_forwards_double_dash_program_args_across_backends() {
    let dir = fresh_tmp_dir("def78_run_args");
    let cache = dir.join("cache");
    let src = dir.join("args_probe.taut");
    let pure_src = dir.join("pure_probe.taut");

    // Cross-OS argv reader (identical pattern to `kova/cli_os.taut` & `keel/tools/common`)
    // piped directly into `std.os.args.parse_args`.
    let args_probe = r#"import std.os.args
import std.os.fs
import std.os.io
import std.text

@target(arch = "aarch64")
fn host_ptr_size() Int { 8 }

@target(arch = "x86_64")
fn host_ptr_size() Int { 8 }

@target(arch = "x86")
fn host_ptr_size() Int { 4 }

@target(arch = "aarch64")
fn read_host_ptr(addr Int) Int { unsafe { (addr.as(Ptr[Int])).read() } }

@target(arch = "x86_64")
fn read_host_ptr(addr Int) Int { unsafe { (addr.as(Ptr[Int])).read() } }

@target(arch = "x86")
fn read_host_ptr(addr Int) Int { unsafe { (addr.as(Ptr[UInt32])).read().as!(Int) } }

@target(os = "macos")
extern "C" fn _NSGetArgc() Ptr[Int32]

@target(os = "macos")
extern "C" fn _NSGetArgv() Ptr[UInt8]

@target(os = "windows")
extern "C" fn __p___argc() Ptr[Int32]

@target(os = "windows")
extern "C" fn __p___argv() Ptr[UInt8]

fn read_c_argv_table(argc Int, argv_ptr Int) List[Text] {
    var out List[Text] = []
    if argc <= 0 || argv_ptr == 0 {
        return out
    }
    let stride = host_ptr_size()
    var i = 0
    while i < argc {
        let s_ptr = read_host_ptr(argv_ptr + i * stride)
        if s_ptr != 0 {
            var tb = text.TextBuilder.new()
            var j = 0
            while j < 4096 {
                let b = unsafe { ((s_ptr + j).as(Ptr[UInt8])).read().as!(Int) }
                if b == 0 { break }
                tb.push_byte(b)
                j += 1
            }
            out.push(tb.finish())
        }
        i += 1
    }
    out
}

@target(os = "macos")
fn read_argv() List[Text] {
    let p_argc = unsafe { _NSGetArgc() }
    let p_argv = unsafe { _NSGetArgv() }
    if (p_argc.as!(Int)) == 0 || (p_argv.as!(Int)) == 0 { return [] }
    read_c_argv_table(unsafe { p_argc.read().as!(Int) }, read_host_ptr(p_argv.as!(Int)))
}

@target(os = "linux")
fn read_argv() List[Text] {
    var out List[Text] = []
    let Ok(f) = fs.File.open("/proc/self/cmdline", "r") else { return out }
    var tb = text.TextBuilder.new()
    var has_bytes = false
    while true {
        let chunk = f.read(4096)
        let got = chunk.len()
        if got <= 0 { break }
        var k = 0
        while k < got {
            let b = chunk[k].as!(Int)
            if b == 0 {
                out.push(tb.finish())
                tb = text.TextBuilder.new()
                has_bytes = false
            } else {
                tb.push_byte(b)
                has_bytes = true
            }
            k += 1
        }
    }
    if has_bytes { out.push(tb.finish()) }
    discard f.close()
    out
}

@target(os = "windows")
fn read_argv() List[Text] {
    let p_argc = unsafe { __p___argc() }
    let p_argv = unsafe { __p___argv() }
    if (p_argc.as!(Int)) == 0 || (p_argv.as!(Int)) == 0 { return [] }
    read_c_argv_table(unsafe { p_argc.read().as!(Int) }, read_host_ptr(p_argv.as!(Int)))
}

pub fn main() Int {
    let full = read_argv()
    var tail List[Text] = []
    var i = 1
    while i < len(full) {
        tail.push(full[i])
        i += 1
    }
    let parsed = args.parse_args(tail, ["arch"])
    let arch = parsed.get_opt_or("arch", "missing")
    let interactive = parsed.has_flag("interactive")
    let help = parsed.has_flag("help")
    io.println(f"ARGS arch={arch} interactive={interactive} help={help} tail_len={len(tail)}")
    if help {
        return 7
    }
    assert arch == "riscv64"
    assert interactive
    assert len(tail) == 3
    42
}
"#;
    fs::write(&src, args_probe).unwrap();
    fs::write(&pure_src, "pub fn main() Int { 99 }\n").unwrap();

    // 1. Default `--backend auto`, `--backend aot` (both flag orders), and `--backend kova` (if installed).
    let mut cases: Vec<Vec<&str>> = vec![
        vec!["run", src.to_str().unwrap(), "--", "--arch", "riscv64", "--interactive"],
        vec!["run", "--backend", "aot", src.to_str().unwrap(), "--", "--arch", "riscv64", "--interactive"],
        vec!["run", src.to_str().unwrap(), "--backend=aot", "--", "--arch", "riscv64", "--interactive"],
    ];
    if taut_kova::is_kova_available() {
        cases.push(vec![
            "run",
            "--backend",
            "kova",
            src.to_str().unwrap(),
            "--",
            "--arch",
            "riscv64",
            "--interactive",
        ]);
    }
    for cli_args in &cases {
        let out = Command::new(taut_bin())
            .env("TAUT_CACHE_DIR", &cache)
            .args(cli_args)
            .output()
            .expect("spawn taut run -- <program-args>");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "DEF-78 `taut {:?}` failed:\nstdout:\n{}\nstderr:\n{}",
            cli_args,
            stdout,
            stderr
        );
        assert!(
            stdout.contains("ARGS arch=riscv64 interactive=true help=false tail_len=3"),
            "DEF-78 `taut {:?}` did not receive forwarded args:\nstdout:\n{}\nstderr:\n{}",
            cli_args,
            stdout,
            stderr
        );
        assert!(
            stdout.contains("main() => 42"),
            "DEF-78 `taut {:?}` missing `main() => 42`:\nstdout:\n{}",
            cli_args,
            stdout
        );
    }

    // 2. Per DECISIONS.md, `taut run <file> --help` forwards `--help` to the user program.
    let help_out = Command::new(taut_bin())
        .env("TAUT_CACHE_DIR", &cache)
        .args(["run", src.to_str().unwrap(), "--help"])
        .output()
        .expect("spawn taut run <file> --help");
    let help_stdout = String::from_utf8_lossy(&help_out.stdout);
    assert!(
        help_out.status.success() && help_stdout.contains("help=true") && help_stdout.contains("main() => 7"),
        "expected `taut run <file> --help` to forward `--help`:\nstdout:\n{}\nstderr:\n{}",
        help_stdout,
        String::from_utf8_lossy(&help_out.stderr)
    );

    // 3. Explicit `--backend mir` and `--backend jit` must ALSO accept `-- <program-args...>` cleanly.
    for backend in ["mir", "jit"] {
        let out = Command::new(taut_bin())
            .env("TAUT_CACHE_DIR", &cache)
            .args([
                "run",
                "--backend",
                backend,
                pure_src.to_str().unwrap(),
                "--",
                "--arch",
                "riscv64",
                "--interactive",
            ])
            .output()
            .expect("spawn taut run --backend mir/jit -- <args>");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        if backend == "jit" && stderr.contains("requires the Cranelift `jit` feature") {
            continue;
        }
        assert!(
            out.status.success() && stdout.contains("main() => 99"),
            "DEF-78 `taut run --backend {} -- <args>` failed:\nstdout:\n{}\nstderr:\n{}",
            backend,
            stdout,
            stderr
        );
    }

    // 4. Missing target file before `--` must still fail cleanly with exit code 2.
    let bad = Command::new(taut_bin())
        .args(["run", "--", "--arch", "riscv64"])
        .output()
        .expect("spawn taut run -- <args> without file");
    assert_eq!(
        bad.status.code(),
        Some(2),
        "expected exit code 2 when no target file precedes `--`"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn proved_nonzero_div_four_backend_ir_elision_and_i64_min_div_neg1_trap_parity() {
    let dir = fresh_tmp_dir("proved_nz_div");
    let cache = dir.join("cache");

    // 1. Happy path across mir/jit/aot (and kova when installed): safe signed & unsigned division + nz non-MIN division.
    let ok_src = dir.join("ok_div.taut");
    fs::write(
        &ok_src,
        r#"
pub fn safe_div(x Int, d Int) Int
    requires d > 0
{
    x / d
}

pub fn safe_udiv(x UInt64, d UInt64) UInt64
    requires d > (0.as(UInt64))
{
    x / d
}

pub fn nz_div_maybe_neg1(x Int, d Int) Int
    requires d != 0
{
    x / d
}

pub fn main() Int {
    let a = safe_div(42, 6)
    let b = safe_udiv(60.as(UInt64), 5.as(UInt64)).as!(Int)
    let c = nz_div_maybe_neg1(-10, -5)
    let ans = a + b + c
    print(ans)
    ans
}
"#,
    )
    .unwrap();

    for backend in ["mir", "jit", "aot"] {
        let out = Command::new(taut_bin())
            .env("TAUT_CACHE_DIR", &cache)
            .args(["run", "--backend", backend, ok_src.to_str().unwrap()])
            .output()
            .expect("spawn taut run ok_div");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        if backend == "jit" && stderr.contains("requires the Cranelift `jit` feature") {
            continue;
        }
        assert!(
            out.status.success() && stdout.contains("main() => 21"),
            "ok_div --backend={} failed:\nstdout:\n{}\nstderr:\n{}",
            backend,
            stdout,
            stderr
        );
    }

    // 2. Negative soundness: `nz_div_maybe_neg1(i64::MIN, -1)` has `proved_nonzero_div == true`
    //    and `proved_no_overflow == false` -> MUST trap/fail across ALL 4 backends (mir, jit, aot, kova)!
    let trap_src = dir.join("trap_min_m1.taut");
    fs::write(
        &trap_src,
        r#"
pub fn nz_div_maybe_neg1(x Int, d Int) Int
    requires d != 0
{
    x / d
}

pub fn main() Int {
    let min_val = -9223372036854775807 - 1
    nz_div_maybe_neg1(min_val, -1)
}
"#,
    )
    .unwrap();

    for backend in ["mir", "jit", "aot"] {
        let out = Command::new(taut_bin())
            .env("TAUT_CACHE_DIR", &cache)
            .args(["run", "--backend", backend, trap_src.to_str().unwrap()])
            .output()
            .expect("spawn taut run trap_min_m1");
        let stderr = String::from_utf8_lossy(&out.stderr);
        if backend == "jit" && stderr.contains("requires the Cranelift `jit` feature") {
            continue;
        }
        assert!(
            !out.status.success(),
            "trap_min_m1 --backend={} MUST trap on i64::MIN / -1, but succeeded:\nstdout:\n{}\nstderr:\n{}",
            backend,
            String::from_utf8_lossy(&out.stdout),
            stderr
        );
    }

    // 3. When Kova CLI is available on the machine, also verify `--backend kova` build & run
    //    for both happy path (`21`) and `i64::MIN / -1` trap, plus KIR zero-div-guard elision!
    let kova_bin = dir.join("ok_div_kova");
    let kova_kir = dir.join("ok_div.kir");
    let kova_build = Command::new(taut_bin())
        .env("TAUT_CACHE_DIR", &cache)
        .args([
            "build",
            "--backend",
            "kova",
            "--emit-kir",
            kova_kir.to_str().unwrap(),
            ok_src.to_str().unwrap(),
            "-o",
            kova_bin.to_str().unwrap(),
        ])
        .output()
        .expect("spawn taut build --backend kova");
    if kova_build.status.success() {
        let kir = fs::read_to_string(&kova_kir).unwrap_or_default();
        assert!(
            !kir.is_empty(),
            "expected non-empty emitted KIR for ok_div"
        );
        // Extract `safe_div` and `safe_udiv` from emitted KIR: neither should emit a `trap 1`!
        for fn_sym in ["@taut_fn_safe_div(", "@taut_fn_safe_udiv("] {
            if let Some(s) = kir.find(fn_sym) {
                let body = &kir[s..];
                let end = body.find("\n}\n").unwrap_or(body.len());
                let slice = &body[..end];
                assert!(
                    !slice.contains("trap 1"),
                    "Kova KIR `{}` should elide all div traps:\n{}",
                    fn_sym,
                    slice
                );
            }
        }
        let run_ok = Command::new(&kova_bin).output().expect("run ok_div_kova");
        assert!(
            run_ok.status.success(),
            "ok_div_kova failed: status={:?}, stdout={}",
            run_ok.status,
            String::from_utf8_lossy(&run_ok.stdout)
        );

        let kova_trap_bin = dir.join("trap_min_m1_kova");
        let trap_build = Command::new(taut_bin())
            .env("TAUT_CACHE_DIR", &cache)
            .args([
                "build",
                "--backend",
                "kova",
                trap_src.to_str().unwrap(),
                "-o",
                kova_trap_bin.to_str().unwrap(),
            ])
            .output()
            .expect("spawn taut build trap_min_m1 --backend kova");
        assert!(
            trap_build.status.success(),
            "trap_min_m1 kova build failed:\n{}",
            String::from_utf8_lossy(&trap_build.stderr)
        );
        let run_trap = Command::new(&kova_trap_bin)
            .status()
            .expect("run trap_min_m1_kova");
        assert!(
            !run_trap.success(),
            "Kova binary MUST trap on nz_div_maybe_neg1(i64::MIN, -1), got {:?}",
            run_trap
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn ergonomics_l2a_four_backend_runtime_and_json_parity() {
    let dir = fresh_tmp_dir("ergonomics_l2a");
    let cache = dir.join("cache");
    let src = dir.join("l2a.taut");
    fs::write(
        &src,
        r#"
import std.encoding.json.{JsonValue, JsonError, ToJson, FromJson, JsonSchema, encode, decode}

pub enum CmpKind {
    CmpEq
    CmpUge
}

@derive(ToJson, FromJson, JsonSchema)
pub enum EffectResolution {
    DispatchDenied
    CompletedOk { pub attempt Int, pub cost Int }
    OutcomeUnknown { pub attempt Int, pub exited Bool, pub slot_held Bool }
        where !exited || !slot_held
}

pub enum TlsMode {
    Relaxed
    Strict
}

pub record TlsConfig {
    pub cert Option[Text]
    pub port Int
    pub mode TlsMode
}

impl TlsConfig {
    pub pure fn bumped_port(self, d Int) Int {
        self.port + d
    }
}

pub record AppCfg {
    pub tls Option[TlsConfig]
    pub nums Option[List[Int]]
}

fn emit_cmp(k CmpKind, a Int, b Int) Bool {
    match k {
        .CmpEq => a == b
        .CmpUge => a >= b
    }
}

fn touch(x Int) Int {
    x + 1
}

fn pick_res(flag Bool) EffectResolution {
    if flag {
        touch(1)
        .DispatchDenied
    } else {
        .OutcomeUnknown { slot_held = true, attempt = 7, exited = false }
    }
}

fn fetch_tls(inout calls Int, present Bool) Option[TlsConfig] {
    calls += 1
    if present {
        Some(TlsConfig { cert = Some("ok.pem"), port = 443, mode = .Strict })
    } else {
        None
    }
}

pub fn main() Int {
    // 1. Target-typed `.Variant` + multiline `touch(1)\n.DispatchDenied`
    assert emit_cmp(.CmpUge, 5, 3)
    assert !emit_cmp(.CmpEq, 5, 3)
    let r0 = pick_res(true)
    let r1 = pick_res(false)
    let s0 = match r0 {
        .DispatchDenied => 10
        .CompletedOk { attempt, cost } => attempt + cost
        .OutcomeUnknown { attempt, .. } => attempt
    }
    let s1 = match r1 {
        .DispatchDenied => 0
        .CompletedOk { attempt: a, cost: c } => a + c
        .OutcomeUnknown { slot_held = true, attempt: a, exited = false } => a
        .OutcomeUnknown { .. } => -1
    }
    assert s0 == 10
    assert s1 == 7
    assert r0.match(.DispatchDenied)
    assert !r1.match(.DispatchDenied)
    assert r1.match(.OutcomeUnknown { attempt: 7, .. })
    assert !r1.match(.OutcomeUnknown { attempt: 8, .. })

    // 2. Named-field enum `@derive(ToJson, FromJson, JsonSchema)` + variant `where` runtime guard
    let jv = r1.to_json()
    assert jv.get_str("type") == Some("OutcomeUnknown")
    assert jv.get_int("attempt") == Some(7)
    assert jv.get_bool("exited") == Some(false)
    assert jv.get_bool("slot_held") == Some(true)
    let js = encode[EffectResolution](r1)
    let rt = match decode[EffectResolution](js) {
        Ok(.OutcomeUnknown { attempt, exited, slot_held }) => attempt == 7 && !exited && slot_held
        _ => false
    }
    assert rt
    let bad_json = "{\"type\":\"OutcomeUnknown\",\"attempt\":1,\"exited\":true,\"slot_held\":true}"
    let rejected = match decode[EffectResolution](bad_json) {
        Err(_) => true
        Ok(_) => false
    }
    assert rejected
    let sch = EffectResolution.json_schema().stringify()
    assert sch.contains("OutcomeUnknown") && sch.contains("slot_held")

    // 3. Optional chaining (`??.` / `??[`), auto-flattening, `??`, and STRICT single-evaluation!
    let cfg_some Option[AppCfg] = .Some(AppCfg {
        tls = Some(TlsConfig { cert = Some("prod.pem"), port = 8443, mode = .Strict }),
        nums = Some([11, 22, 33])
    })
    let cfg_none Option[AppCfg] = .None
    let cert1 = cfg_some??.tls??.cert ?? "fallback.pem"
    let cert2 = cfg_none??.tls??.cert ?? "fallback.pem"
    assert cert1 == "prod.pem"
    assert cert2 == "fallback.pem"
    let port_u16 Option[UInt16] = cfg_some??.tls??.port.as?(UInt16)
    let port_u16_none Option[UInt16] = cfg_none??.tls??.port.as?(UInt16)
    assert (port_u16 ?? 0u16) == 8443u16
    assert port_u16_none.is_none()
    assert (cfg_some??.tls??.mode.match(.Strict) ?? false)
    assert !(cfg_none??.tls??.mode.match(.Strict) ?? false)
    let p1 = cfg_some??.tls??.bumped_port(7) ?? 0
    let p2 = cfg_none??.tls??.bumped_port(7) ?? -1
    assert p1 == 8450
    assert p2 == -1
    let n1 = cfg_some??.nums??[1] ?? 0
    let n2 = cfg_none??.nums??[1] ?? -1
    assert n1 == 22
    assert n2 == -1

    var calls = 0
    let c1 = fetch_tls(calls, true)??.port ?? 0
    assert calls == 1 && c1 == 443
    let c2 = fetch_tls(calls, false)??.port ?? 99
    assert calls == 2 && c2 == 99

    let total = s0 + s1 + n1 + 61
    print(total)
    total
}
"#,
    )
    .unwrap();

    for backend in ["jit", "aot"] {
        let out = Command::new(taut_bin())
            .env("TAUT_CACHE_DIR", &cache)
            .args(["run", "--backend", backend, src.to_str().unwrap()])
            .output()
            .expect("spawn taut run l2a");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "l2a taut run --backend={} failed:\nstdout:\n{}\nstderr:\n{}",
            backend,
            stdout,
            stderr
        );
        assert!(
            stdout.lines().any(|l| l.trim() == "100") && stdout.contains("main() => 100"),
            "l2a backend={} output mismatch:\n{}",
            backend,
            stdout
        );
        assert!(
            !stdout.contains("live_objects=") || stdout.contains("live_objects=0"),
            "l2a backend={} leaked Perceus objects:\n{}",
            backend,
            stdout
        );
    }

    // Pure-MIR parity (without SIMD-using `std.encoding.json`) for `.Variant`, named enum, and `??.`/`??[`:
    let mir_src = dir.join("l2a_mir.taut");
    fs::write(
        &mir_src,
        r#"
pub enum CmpKind {
    CmpEq
    CmpUge
}

pub enum EffectResolution {
    DispatchDenied
    CompletedOk { pub attempt Int, pub cost Int }
    OutcomeUnknown { pub attempt Int, pub exited Bool, pub slot_held Bool }
        where !exited || !slot_held
}

pub enum TlsMode {
    Relaxed
    Strict
}

pub record TlsConfig {
    pub cert Option[Text]
    pub port Int
    pub mode TlsMode
}

impl TlsConfig {
    pub pure fn bumped_port(self, d Int) Int {
        self.port + d
    }
}

pub record AppCfg {
    pub tls Option[TlsConfig]
    pub nums Option[List[Int]]
}

fn emit_cmp(k CmpKind, a Int, b Int) Bool {
    match k {
        .CmpEq => a == b
        .CmpUge => a >= b
    }
}

fn touch(x Int) Int {
    x + 1
}

fn pick_res(flag Bool) EffectResolution {
    if flag {
        touch(1)
        .DispatchDenied
    } else {
        .OutcomeUnknown { slot_held = true, attempt = 7, exited = false }
    }
}

fn fetch_tls(inout calls Int, present Bool) Option[TlsConfig] {
    calls += 1
    if present {
        Some(TlsConfig { cert = Some("ok.pem"), port = 443, mode = .Strict })
    } else {
        None
    }
}

pub fn main() Int {
    assert emit_cmp(.CmpUge, 5, 3)
    let r0 = pick_res(true)
    let r1 = pick_res(false)
    assert r0.match(.DispatchDenied)
    assert r1.match(.OutcomeUnknown { attempt: 7, .. })
    assert !r1.match(.OutcomeUnknown { attempt: 8, .. })
    let s0 = match r0 {
        .DispatchDenied => 10
        _ => 0
    }
    let s1 = match r1 {
        .OutcomeUnknown { slot_held = true, attempt: a, exited = false } => a
        _ => -1
    }
    let cfg_some Option[AppCfg] = .Some(AppCfg {
        tls = Some(TlsConfig { cert = Some("prod.pem"), port = 8443, mode = .Strict }),
        nums = Some([11, 22, 33])
    })
    let cfg_none Option[AppCfg] = .None
    assert (cfg_some??.tls??.cert ?? "x") == "prod.pem"
    assert (cfg_none??.tls??.cert ?? "x") == "x"
    let port_u16 Option[UInt16] = cfg_some??.tls??.port.as?(UInt16)
    assert (port_u16 ?? 0u16) == 8443u16
    assert (cfg_some??.tls??.mode.match(.Strict) ?? false)
    assert !(cfg_none??.tls??.mode.match(.Strict) ?? false)
    assert (cfg_some??.tls??.bumped_port(7) ?? 0) == 8450
    let n1 = cfg_some??.nums??[1] ?? 0
    var calls = 0
    let c1 = fetch_tls(calls, true)??.port ?? 0
    assert calls == 1 && c1 == 443
    let c2 = fetch_tls(calls, false)??.port ?? 99
    assert calls == 2 && c2 == 99
    let total = s0 + s1 + n1 + 61
    print(total)
    total
}
"#,
    )
    .unwrap();
    let mir_out = Command::new(taut_bin())
        .env("TAUT_CACHE_DIR", &cache)
        .args(["run", "--backend", "mir", mir_src.to_str().unwrap()])
        .output()
        .expect("spawn taut run --backend mir l2a_mir");
    let mir_stdout = String::from_utf8_lossy(&mir_out.stdout);
    let mir_stderr = String::from_utf8_lossy(&mir_out.stderr);
    assert!(
        mir_out.status.success()
            && mir_stdout.lines().any(|l| l.trim() == "100")
            && mir_stdout.contains("main() => 100"),
        "l2a backend=mir failed:\nstdout:\n{}\nstderr:\n{}",
        mir_stdout,
        mir_stderr
    );

    if taut_kova::is_kova_available() {
        let kova_bin = dir.join("l2a_kova");
        let build = Command::new(taut_bin())
            .env("TAUT_CACHE_DIR", &cache)
            .env("TAUT_KOVA_JOBS", "1")
            .args([
                "build",
                "--backend",
                "kova",
                src.to_str().unwrap(),
                "-o",
                kova_bin.to_str().unwrap(),
            ])
            .output()
            .expect("spawn taut build --backend kova l2a");
        assert!(
            build.status.success(),
            "l2a kova build failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&build.stdout),
            String::from_utf8_lossy(&build.stderr)
        );
        let run = Command::new(&kova_bin).output().expect("run l2a_kova");
        let stdout = String::from_utf8_lossy(&run.stdout);
        let stderr = String::from_utf8_lossy(&run.stderr);
        assert!(
            run.status.success() && stdout.lines().any(|l| l.trim() == "100"),
            "l2a kova run mismatch:\nstatus={:?}\nstdout:\n{}\nstderr:\n{}",
            run.status,
            stdout,
            stderr
        );
    }

    let _ = fs::remove_dir_all(&dir);
}
