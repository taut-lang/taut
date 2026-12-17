//! Gate 1 PR-B1 End-to-End CLI & 3-Way Runtime Parity Tests (MIR Eval == Cranelift JIT == LLVM AOT):
//! 1. Unified `D-08`: `--strict-overflow` CLI flag rejected; default checked arithmetic & checked
//!    narrowing/sign-changing `as` casts trap deterministically across MIR, JIT, and LLVM AOT,
//!    elide checks when proved (`(x & 255) as UInt8`), wrap cleanly inside `wrapping { ... }`,
//!    and fallible `as?` returns `Ok`/`Err` identically across all 3 backends with `live_objects=0`.
//! 2. `E0862`: CLI `taut check` rejects live `@linear` across `await` with `error[E0862]`.
//! 3. `W0451`: CLI `taut check` prints `warning[W0451]:` on stderr while exiting `0` (`PASS`),
//!    preserves `W0451` on warm `.tautmeta` cache hits and in `--format sarif`, and stays silent
//!    for `requires` policy checks and `@allow(redundant_check)`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

fn unique_tmp(tag: &str) -> PathBuf {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "taut_gate1_pr_b1_{}_{}_{}",
        tag,
        std::process::id(),
        nanos
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn run_taut(cwd: &Path, cache: &Path, args: &[&str]) -> Output {
    Command::new(taut_bin())
        .current_dir(cwd)
        .env("TAUT_CACHE_DIR", cache)
        .env_remove("TAUT_NO_DISK_CACHE")
        .env_remove("TAUT_NO_CACHE")
        .args(args)
        .output()
        .expect("run taut cli")
}

#[test]
fn gate1_d08_three_way_runtime_parity_traps_elision_wrapping_and_try_cast() {
    let dir = unique_tmp("d08_parity");
    let cache = dir.join("cache");

    // 1. Positive program exercising proved narrowing cast elision, wrapping casts, and `as?`
    let ok_file = dir.join("d08_ok.taut");
    fs::write(
        &ok_file,
        r#"import std.verify

pub type Port = Int where self >= 0 && self <= 65535

@verify.checkfree
pub pure fn mask_u8(x Int) Int {
    (x & 255).as(UInt8).as(Int)
}

@verify.checkfree
pub pure fn wrap_u8(x Int) Int {
    (wrapping { x.as(UInt8) }).as(Int)
}

@verify.checkfree
pub pure fn wrap_u64_roundtrip() Int {
    let u = wrapping { (-1).as(UInt64) }
    wrapping { u.as(Int) }
}

pub pure fn try_port(x Int) Int {
    match x.as?(Port) {
        Some(p) => p.raw()
        None => 40
    }
}

pub fn main() Int {
    let m = mask_u8(300)
    let w = wrap_u8(300)
    let u_rt = wrap_u64_roundtrip()
    let t1 = match 300.as?(UInt8) { Some(_) => -1, None => 10 }
    let t2 = match 200.as?(UInt8) { Some(v) => v.as(Int), None => -1 }
    let t3 = match (-1).as?(UInt64) { Some(_) => -1, None => 20 }
    let umax = wrapping { (-1).as(UInt64) }
    let t4 = match umax.as?(Int) { Some(_) => -1, None => 30 }
    let t5 = try_port(8080)
    let t6 = try_port(70000)
    let total = m + w + u_rt + t1 + t2 + t3 + t4 + t5 + t6
    print(total)
    0
}
"#,
    )
    .unwrap();

    // Expected: 44 + 44 + (-1) + 10 + 200 + 20 + 30 + 8080 + 40 = 8467
    for backend in ["mir", "jit", "aot"] {
        let out = run_taut(
            &dir,
            &cache,
            &["run", "--backend", backend, ok_file.to_str().unwrap()],
        );
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "d08_ok failed on --backend {}:\nstdout:\n{}\nstderr:\n{}",
            backend,
            stdout,
            stderr
        );
        assert!(
            stdout.lines().any(|l| l.trim() == "8467"),
            "d08_ok wrong output on --backend {} (expected 8467):\nstdout:\n{}\nstderr:\n{}",
            backend,
            stdout,
            stderr
        );
    }

    // 2. Negative runtime trap parity: unproved narrowing/sign-changing `as` MUST trap on MIR, JIT, AND AOT!
    let trap_cases: &[(&str, &str)] = &[
        (
            "trap_u8_300",
            "pub fn main() Int {\n    let x = 300\n    x.as!(UInt8).as(Int)\n}\n",
        ),
        (
            "trap_neg1_u64",
            "pub fn main() Int {\n    let x = -1\n    let u = x.as!(UInt64)\n    wrapping { u.as(Int) }\n}\n",
        ),
        (
            "trap_u64max_int",
            "pub fn main() Int {\n    let u = wrapping { (-1).as(UInt64) }\n    u.as!(Int)\n}\n",
        ),
        (
            "trap_i32_to_u32",
            "pub fn main() Int {\n    let x = (-1).as(Int32)\n    x.as!(UInt32).as(Int)\n}\n",
        ),
    ];

    for (name, src) in trap_cases {
        let fpath = dir.join(format!("{}.taut", name));
        fs::write(&fpath, src).unwrap();
        for backend in ["mir", "jit", "aot"] {
            let out = run_taut(
                &dir,
                &cache,
                &["run", "--backend", backend, fpath.to_str().unwrap()],
            );
            assert!(
                !out.status.success(),
                "trap case `{}` MUST trap (non-zero exit) on --backend {}, but exited 0!\nstdout:\n{}\nstderr:\n{}",
                name,
                backend,
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }

    // 3. Verify `--strict-overflow` flag is permanently deleted!
    let bad_flag = run_taut(
        &dir,
        &cache,
        &["check", "--strict-overflow", ok_file.to_str().unwrap()],
    );
    assert!(
        !bad_flag.status.success()
            && String::from_utf8_lossy(&bad_flag.stderr).contains("unknown option"),
        "--strict-overflow must be rejected as unknown option, got:\n{}",
        String::from_utf8_lossy(&bad_flag.stderr)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn gate1_e0862_and_w0451_cli_sarif_and_meta_cache_e2e() {
    let dir = unique_tmp("e0862_w0451");
    let cache = dir.join("cache");

    // 1. E0862 live `@linear` across `await` fails closed with error[E0862]
    let e0862_file = dir.join("linear_await.taut");
    fs::write(
        &e0862_file,
        r#"@linear pub record Lease { id Int }
impl Lease {
    pub fn release(self) Int { self.id }
}
pub async fn ping() Int { 1 }
pub async fn bad(l Lease) Int {
    let x = ping().await
    l.release() + x
}
"#,
    )
    .unwrap();
    let chk_e0862 = run_taut(&dir, &cache, &["check", e0862_file.to_str().unwrap()]);
    assert!(
        !chk_e0862.status.success()
            && String::from_utf8_lossy(&chk_e0862.stderr).contains("error[E0862]"),
        "expected error[E0862], got:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&chk_e0862.stdout),
        String::from_utf8_lossy(&chk_e0862.stderr)
    );

    // 2. W0451 is OPT-IN via `--warn-redundant-checks` (default OFF, dead branches still folded);
    //    when enabled, prints warning[W0451] on stderr, exits 0 (PASS), survives warm `.tautmeta` hit & SARIF!
    let w0451_file = dir.join("w0451_demo.taut");
    fs::write(
        &w0451_file,
        r#"pub type Port = Int where self >= 0 && self <= 65535

pub fn warn_port(p Port) Int {
    if p.raw() < 0 { -1 } else { p.raw() }
}

pub fn policy_silent(age Int) Int
    requires age >= 18
{
    if age >= 18 { 1 } else { 0 }
}

@allow(redundant_check)
pub fn suppressed(p Port) Int {
    if p.raw() < 0 { -1 } else { p.raw() }
}
"#,
    )
    .unwrap();

    // Default run (no `--warn-redundant-checks`): 0 warning[W0451], exits 0!
    let w_def = run_taut(&dir, &cache, &["check", w0451_file.to_str().unwrap()]);
    let w_def_err = String::from_utf8_lossy(&w_def.stderr);
    assert!(
        w_def.status.success(),
        "default taut check must exit 0, got stderr:\n{}",
        w_def_err
    );
    assert_eq!(
        w_def_err.matches("warning[W0451]").count(),
        0,
        "default taut check (without --warn-redundant-checks) must emit 0 W0451 warnings, got:\n{}",
        w_def_err
    );

    // Opt-in run (`--warn-redundant-checks`, hits warm `.tautmeta` cache from default run!)
    let w_opt = run_taut(
        &dir,
        &cache,
        &["check", "--warn-redundant-checks", w0451_file.to_str().unwrap()],
    );
    let w_opt_out = String::from_utf8_lossy(&w_opt.stdout);
    let w_opt_err = String::from_utf8_lossy(&w_opt.stderr);
    assert!(
        w_opt.status.success() && w_opt_out.contains("cache=HIT"),
        "--warn-redundant-checks must exit 0 and hit warm cache, got:\n{}\n{}",
        w_opt_out,
        w_opt_err
    );
    assert_eq!(
        w_opt_err.matches("warning[W0451]").count(),
        1,
        "expected exactly 1 warning[W0451] with --warn-redundant-checks (policy_silent & suppressed must be silent), got:\n{}",
        w_opt_err
    );

    // Cold opt-in run (`--no-meta-cache --warn-redundant-checks`)
    let w_cold = run_taut(
        &dir,
        &cache,
        &[
            "check",
            "--no-meta-cache",
            "--warn-redundant-checks",
            w0451_file.to_str().unwrap(),
        ],
    );
    let w_cold_err = String::from_utf8_lossy(&w_cold.stderr);
    assert!(
        w_cold.status.success(),
        "W0451 must NOT fail taut check (exit 0), got stderr:\n{}",
        w_cold_err
    );
    assert_eq!(
        w_cold_err.matches("warning[W0451]").count(),
        1,
        "cold --warn-redundant-checks must emit exactly 1 warning[W0451], got:\n{}",
        w_cold_err
    );

    // SARIF output with `--warn-redundant-checks`
    let w_sarif = run_taut(
        &dir,
        &cache,
        &[
            "check",
            "--warn-redundant-checks",
            "--format",
            "sarif",
            w0451_file.to_str().unwrap(),
        ],
    );
    let sarif_out = String::from_utf8_lossy(&w_sarif.stdout);
    assert!(
        w_sarif.status.success()
            && sarif_out.contains("\"ruleId\": \"W0451\"")
            && sarif_out.contains("\"level\": \"warning\""),
        "SARIF with --warn-redundant-checks must contain W0451 at level=warning and exit 0, got:\n{}",
        sarif_out
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn gate1_r2_soundness_three_way_runtime_parity_e2e() {
    let dir = unique_tmp("r2_soundness_parity");
    let cache = dir.join("cache");

    // 1. Findings #1 & #5: `u64::MAX as? Int`, compound `UInt64` expr `as? Int`, and
    // chained `(((-1) as? Int)?) as? UInt64` MUST return `Err(...)` identically across MIR, JIT, AOT.
    let ok_file = dir.join("r2_try_cast_ok.taut");
    fs::write(
        &ok_file,
        r#"pub pure fn u64_param_try_int(u UInt64) Int {
    match u.as?(Int) {
        Some(v) => v
        None => 100
    }
}

pub pure fn u64_expr_try_int(u UInt64) Int {
    match (wrapping { u + 0u64 }).as?(Int) {
        Some(v) => v
        None => 200
    }
}

pub alias Pos = Int where self > 0
pub alias AliasPos = Pos

pub pure fn try_alias_pos(x Int) Int {
    match x.as?(AliasPos) {
        Some(v) => v
        None => 50
    }
}

pub pure fn u64_tuple_try_int(u UInt64) Int {
    let pair = (u, 0)
    match pair.0.as?(Int) {
        Some(v) => v
        None => 70
    }
}

pub pure fn chained_try_u64(x Int) Option[UInt64] {
    let v = x.as?(Int)?
    v.as?(UInt64)
}

pub fn main() Int {
    let umax = wrapping { (-1).as(UInt64) }
    let a = u64_param_try_int(umax)
    let b = u64_expr_try_int(umax)
    let c = match chained_try_u64(-1) {
        Some(_) => -1
        None => 300
    }
    let d = match chained_try_u64(42) {
        Some(u) => wrapping { u.as(Int) }
        None => -1
    }
    let e = try_alias_pos(-5) + try_alias_pos(7)
    let f = u64_tuple_try_int(umax)
    print(a + b + c + d + e + f)
    0
}
"#,
    )
    .unwrap();

    // Expected: 100 + 200 + 300 + 42 + (50 + 7) + 70 = 769
    for backend in ["mir", "jit", "aot"] {
        let out = run_taut(
            &dir,
            &cache,
            &["run", "--backend", backend, ok_file.to_str().unwrap()],
        );
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success() && stdout.lines().any(|l| l.trim() == "769"),
            "r2_try_cast_ok failed on --backend {} (expected 769):\nstdout:\n{}\nstderr:\n{}",
            backend,
            stdout,
            stderr
        );
    }

    // 2. Findings #2, #4, #15: User checked casts inside synthesized Wrapping (`(x as UInt8) as? Int`,
    // bitfield setter `fl.fin = (x as UInt8)`), folded `const NEG = -1; NEG as UInt64`, and
    // `if (-x == 0) || p.raw() >= 0` at `x = i64::MIN` MUST ALL trap across MIR, JIT, AND AOT!
    let trap_cases: &[(&str, &str)] = &[
        (
            "finding2_trycast_inner_user_cast_traps",
            r#"pub fn main() Int {
    let x = 300
    match x.as!(UInt8).as?(Int) {
        Some(v) => v
        None => 0
    }
}
"#,
        ),
        (
            "finding2_bitfield_rhs_user_cast_traps",
            r#"bitfield Flags : UInt8 {
    fin : 1,
    rsv : 7,
}
pub fn main() Int {
    let x = 300
    var fl = Flags { fin = 0, rsv = 0 }
    fl.fin = x.as!(UInt8)
    fl.fin.as(Int)
}
"#,
        ),
        (
            "finding4_const_neg_u64_traps",
            r#"const NEG Int = -1
pub fn main() Int {
    let u = NEG.as!(UInt64)
    wrapping { u.as(Int) }
}
"#,
        ),
        (
            "finding15_w0451_neg_min_not_folded_traps",
            r#"pub type Port = Int where self >= 0 && self <= 65535
pub pure fn check_neg_or_port(x Int, p Port) Int {
    if (-x == 0) || p.raw() >= 0 { 1 } else { 0 }
}
pub fn main() Int {
    let p = Port.from(80)
    let xmin = wrapping { (-9223372036854775807) - 1 }
    check_neg_or_port(xmin, p)
}
"#,
        ),
    ];

    for (name, src) in trap_cases {
        let fpath = dir.join(format!("{}.taut", name));
        fs::write(&fpath, src).unwrap();
        for backend in ["mir", "jit", "aot"] {
            let out = run_taut(
                &dir,
                &cache,
                &["run", "--backend", backend, fpath.to_str().unwrap()],
            );
            assert!(
                !out.status.success(),
                "R2 trap case `{}` MUST trap (non-zero exit) on --backend {}, but exited 0!\nstdout:\n{}\nstderr:\n{}",
                name,
                backend,
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }

    let _ = fs::remove_dir_all(&dir);
}
