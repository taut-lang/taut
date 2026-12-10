//! Three-Tier Cache x Compiler-Options State-Machine Soundness Matrix (D-33).
//!
//! Systematically toggles verification flags (`default`, `--strict-overflow`, `--mir-verify`,
//! `--strict-overflow --mir-verify`) and LLVM AOT build modes (`-O0`, `-O2`, `-O3`, `-O2 -g`,
//! `-Os`, `TAUT_SANITIZE=address,undefined`) on a single shared persistent `TAUT_CACHE_DIR`
//! across a 3-package project (`taut.toml` + `math/` + `probe/` + `main.taut`), asserting
//! exact behavioral equivalence against a fresh `TAUT_NO_CACHE=1 TAUT_NO_DISK_CACHE=1` oracle
//! across all three cache tiers (`verify_v*` + `fn_v*`, per-package `.o`, and `fastbin_v1`).

use std::fs;
use std::path::Path;
use std::process::{Command, Output};

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

fn cached_cmd(shared_cache: &Path) -> Command {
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

fn cold_oracle_cmd() -> Command {
    let mut cmd = Command::new(taut_bin());
    cmd.env("TAUT_NO_CACHE", "1")
        .env("TAUT_NO_DISK_CACHE", "1")
        .env_remove("TAUT_SANITIZE")
        .env_remove("TAUT_TRIGGER_OOB");
    cmd
}

fn run_check_pair(
    proj: &Path,
    entry: &Path,
    shared_cache: &Path,
    extra_args: &[&str],
) -> (Output, Output) {
    let mut c_cached = cached_cmd(shared_cache);
    c_cached
        .current_dir(proj)
        .arg("check")
        .args(extra_args)
        .arg(entry.to_str().unwrap());
    let out_cached = c_cached.output().expect("cached taut check");

    let mut c_cold = cold_oracle_cmd();
    c_cold
        .current_dir(proj)
        .arg("check")
        .args(extra_args)
        .arg(entry.to_str().unwrap());
    let out_cold = c_cold.output().expect("cold oracle taut check");

    assert_eq!(
        out_cached.status.success(),
        out_cold.status.success(),
        "verify cache soundness mismatch for args {:?}!\ncached ok={} stdout:\n{}\nstderr:\n{}\ncold ok={} stdout:\n{}\nstderr:\n{}",
        extra_args,
        out_cached.status.success(),
        String::from_utf8_lossy(&out_cached.stdout),
        String::from_utf8_lossy(&out_cached.stderr),
        out_cold.status.success(),
        String::from_utf8_lossy(&out_cold.stdout),
        String::from_utf8_lossy(&out_cold.stderr),
    );
    (out_cached, out_cold)
}

const C_MATRIX_PROBE: &str = r#"#include <stdint.h>
#include <stdlib.h>

int64_t taut_matrix_probe(int64_t x) {
    unsigned char *buf = (unsigned char *)calloc(1, 8);
    if (!buf) return -1;
    int64_t extra = 0;
    if (getenv("TAUT_TRIGGER_OOB") != NULL) {
        volatile unsigned char *vp = (volatile unsigned char *)buf;
        extra = (int64_t)(vp[8] & 0u);
    }
    free(buf);
    return x + 100 + extra;
}
"#;

#[test]
fn verify_cache_option_matrix_matches_cold_oracle() {
    let ws = std::env::temp_dir().join(format!(
        "taut_verify_cache_matrix_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&ws);
    let proj = ws.join("proj");
    let math_dir = proj.join("math");
    let shared_cache = ws.join("cache");
    fs::create_dir_all(&math_dir).unwrap();

    fs::write(
        proj.join("taut.toml"),
        "[package]\nname = \"vmatrix\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    // `midpoint_unchecked` passes default mode (runtime checked trap allowed)
    // but MUST FAIL under `--strict-overflow` (E0412: `lo + hi` can overflow i64).
    fs::write(
        math_dir.join("arith.taut"),
        r#"pub pure fn safe_double(x Int) Int
    requires 0 <= x && x <= 1000
    ensures result == x * 2
{
    x + x
}

pub pure fn midpoint_unchecked(lo Int, hi Int) Int
    requires 0 <= lo && lo <= hi
    ensures result >= lo && result <= hi
{
    (lo + hi) / 2
}
"#,
    )
    .unwrap();
    let main_path = proj.join("main.taut");
    fs::write(
        &main_path,
        r#"import math

pub fn main() Int {
    math.safe_double(10) + math.midpoint_unchecked(4, 8)
}
"#,
    )
    .unwrap();

    // State transitions on ONE shared cache directory covering the full
    // {default, --mir-verify} x {default, --strict-overflow} 2x2 truth table:
    // 1. default (PASS) -> warms verify_v* & fn_v*
    let (c1, _) = run_check_pair(&proj, &main_path, &shared_cache, &[]);
    assert!(c1.status.success(), "default mode must PASS");

    // 2. --strict-overflow (MUST FAIL with E0412 even though default warmed the cache!)
    let (c2, _) = run_check_pair(&proj, &main_path, &shared_cache, &["--strict-overflow"]);
    assert!(!c2.status.success(), "--strict-overflow must FAIL on midpoint_unchecked");
    assert!(
        String::from_utf8_lossy(&c2.stderr).contains("E0412"),
        "expected E0412 under --strict-overflow, got:\n{}",
        String::from_utf8_lossy(&c2.stderr)
    );

    // 3. --mir-verify (MUST FAIL with M0401 exact two's-complement refutation — no poisoning from step 1!)
    let (c3, _) = run_check_pair(&proj, &main_path, &shared_cache, &["--mir-verify"]);
    assert!(
        !c3.status.success(),
        "--mir-verify must refute overflowing midpoint_unchecked via bitvector CFG"
    );
    assert!(
        String::from_utf8_lossy(&c3.stderr).contains("M0401"),
        "expected M0401 under --mir-verify, got:\n{}",
        String::from_utf8_lossy(&c3.stderr)
    );

    // 4. --mir-verify --strict-overflow (MUST FAIL — no poisoning from steps 1..3!)
    let (c4, _) = run_check_pair(
        &proj,
        &main_path,
        &shared_cache,
        &["--mir-verify", "--strict-overflow"],
    );
    assert!(!c4.status.success(), "--mir-verify --strict-overflow must FAIL");

    // 5. Back to default (PASS again, reusing warm cache)
    let (c5, _) = run_check_pair(&proj, &main_path, &shared_cache, &[]);
    assert!(c5.status.success(), "default mode after strict/MIR fail must PASS");

    // 6. Fix `midpoint_unchecked` to `lo + (hi - lo) / 2`, AND add `raw_sum(a, b) = a + b`
    //    (no `ensures`, so `--mir-verify` PASSES while `--strict-overflow` FAILS!).
    //    This exercises the asymmetric (mir_verify=PASS, strict_overflow=FAIL) cell!
    fs::write(
        math_dir.join("arith.taut"),
        r#"pub pure fn safe_double(x Int) Int
    requires 0 <= x && x <= 1000
    ensures result == x * 2
{
    x + x
}

pub pure fn midpoint_unchecked(lo Int, hi Int) Int
    requires 0 <= lo && lo <= hi && hi <= 1000000000
    ensures result >= lo && result <= hi
{
    lo + (hi - lo) / 2
}

pub pure fn raw_sum(a Int, b Int) Int {
    a + b
}
"#,
    )
    .unwrap();
    let (c6a, _) = run_check_pair(&proj, &main_path, &shared_cache, &["--mir-verify"]);
    assert!(
        c6a.status.success(),
        "fixed midpoint + raw_sum must PASS --mir-verify:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&c6a.stdout),
        String::from_utf8_lossy(&c6a.stderr)
    );
    let (c6b, _) = run_check_pair(
        &proj,
        &main_path,
        &shared_cache,
        &["--mir-verify", "--strict-overflow"],
    );
    assert!(
        !c6b.status.success(),
        "raw_sum must FAIL --mir-verify --strict-overflow even right after --mir-verify PASS!"
    );

    // 7. Now bound `raw_sum` so ALL 4 modes PASS, then add a private helper in `main.taut`
    //    and verify cached parity against cold oracle.
    fs::write(
        math_dir.join("arith.taut"),
        r#"pub pure fn safe_double(x Int) Int
    requires 0 <= x && x <= 1000
    ensures result == x * 2
{
    x + x
}

pub pure fn midpoint_unchecked(lo Int, hi Int) Int
    requires 0 <= lo && lo <= hi && hi <= 1000000000
    ensures result >= lo && result <= hi
{
    lo + (hi - lo) / 2
}

pub pure fn raw_sum(a Int, b Int) Int
    requires 0 <= a && a <= 1000 && 0 <= b && b <= 1000
{
    a + b
}
"#,
    )
    .unwrap();
    let (c6c, _) = run_check_pair(
        &proj,
        &main_path,
        &shared_cache,
        &["--mir-verify", "--strict-overflow"],
    );
    assert!(
        c6c.status.success(),
        "fully bounded math package must PASS --mir-verify --strict-overflow:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&c6c.stdout),
        String::from_utf8_lossy(&c6c.stderr)
    );

    fs::write(
        &main_path,
        r#"import math

pure fn leaf_bonus(z Int) Int
    requires 0 <= z && z <= 100
{
    z + 3
}

pub fn main() Int {
    math.safe_double(10) + math.midpoint_unchecked(4, 8) + leaf_bonus(1)
}
"#,
    )
    .unwrap();
    let (c7, _) = run_check_pair(&proj, &main_path, &shared_cache, &["--strict-overflow"]);
    assert!(c7.status.success(), "leaf helper edit must PASS --strict-overflow");

    let _ = fs::remove_dir_all(&ws);
}

#[cfg(unix)]
#[test]
fn build_cache_option_matrix_matches_cold_oracle() {
    let ws = std::env::temp_dir().join(format!(
        "taut_build_cache_matrix_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&ws);
    let proj = ws.join("proj");
    let math_dir = proj.join("math");
    let probe_dir = proj.join("probe");
    let shared_cache = ws.join("cache");
    fs::create_dir_all(&math_dir).unwrap();
    fs::create_dir_all(&probe_dir).unwrap();

    fs::write(
        proj.join("taut.toml"),
        "[package]\nname = \"bmatrix\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        math_dir.join("ops.taut"),
        r#"pub pure fn clamp_val(x Int) Int {
    if x < 0 { 0 } else if x > 50 { 50 } else { x }
}
"#,
    )
    .unwrap();
    fs::write(probe_dir.join("probe.c"), C_MATRIX_PROBE).unwrap();
    fs::write(
        probe_dir.join("probe.taut"),
        r#"import std.ffi

@ffi.c_src("probe.c")
extern "C" fn taut_matrix_probe(x Int) Int

pub fn eval_probe(x Int) Int {
    unsafe { taut_matrix_probe(x) }
}
"#,
    )
    .unwrap();
    let main_path = proj.join("main.taut");
    fs::write(
        &main_path,
        r#"import math
import probe

pub fn compute(n Int) Int {
    var xs List[Int] = [1, 2, 3]
    xs.push(math.clamp_val(n))
    probe.eval_probe(xs[3])
}

pub fn main() Int {
    compute(27)
}
"#,
    )
    .unwrap();

    // Build matrix across optimization levels, debug info, size opt, and TAUT_SANITIZE
    // all targeting ONE shared cache directory.
    let configs: &[(&str, &[&str], Option<&str>)] = &[
        ("o0", &["--opt", "O0"], None),
        ("o2", &["--opt", "O2"], None),
        ("o3", &["--opt", "O3"], None),
        ("o2_dbg", &["--opt", "O2", "-g"], None),
        ("os", &["--opt", "Os"], None),
        ("o2_asan", &["--opt", "O2"], Some("address,undefined")),
        ("o2_warm_again", &["--opt", "O2"], None),
    ];

    for (label, flags, san_opt) in configs {
        let out_bin = ws.join(format!("bin_{}", label));
        let mut cmd = cached_cmd(&shared_cache);
        cmd.current_dir(&proj)
            .args(["build", "--backend", "llvm"])
            .args(*flags)
            .args(["-o", out_bin.to_str().unwrap(), main_path.to_str().unwrap()]);
        if let Some(san) = san_opt {
            cmd.env("TAUT_SANITIZE", san);
        }
        let b = cmd.output().expect("matrix build");
        assert!(
            b.status.success(),
            "matrix build `{}` failed:\nstdout:\n{}\nstderr:\n{}",
            label,
            String::from_utf8_lossy(&b.stdout),
            String::from_utf8_lossy(&b.stderr)
        );

        let mut run_cmd = Command::new(&out_bin);
        run_cmd.env("TAUT_PRINT_STATS", "1");
        if san_opt.is_some() {
            run_cmd
                .env("ASAN_OPTIONS", "detect_leaks=0:halt_on_error=1")
                .env("UBSAN_OPTIONS", "print_stacktrace=1:halt_on_error=1");
        }
        let r = run_cmd.output().expect("run matrix binary");
        let combined = format!(
            "{}\n{}",
            String::from_utf8_lossy(&r.stdout),
            String::from_utf8_lossy(&r.stderr)
        );
        assert!(
            r.status.success()
                && combined.contains("main() => 127")
                && combined.contains("live_objects=0"),
            "matrix run `{}` failed:\n{}",
            label,
            combined
        );

        // Verify sanitizer binary truly traps OOB while unsanitized binaries do not.
        let mut oob_cmd = Command::new(&out_bin);
        oob_cmd.env("TAUT_TRIGGER_OOB", "1");
        if san_opt.is_some() {
            oob_cmd.env("ASAN_OPTIONS", "detect_leaks=0:halt_on_error=1");
        }
        let oob = oob_cmd.output().expect("run oob probe");
        let oob_out = format!(
            "{}\n{}",
            String::from_utf8_lossy(&oob.stdout),
            String::from_utf8_lossy(&oob.stderr)
        );
        if san_opt.is_some() {
            assert!(
                !oob.status.success() && oob_out.contains("AddressSanitizer"),
                "sanitized config `{}` must trap OOB (no cache poisoning!):\n{}",
                label,
                oob_out
            );
        } else {
            assert!(
                oob.status.success() && oob_out.contains("main() => 127"),
                "unsanitized config `{}` must exit 0 (no ASan leak into normal fastbin!):\n{}",
                label,
                oob_out
            );
        }
    }

    // Mutate upstream `math/ops.taut` and verify cached O2 build matches cold oracle exactly!
    fs::write(
        math_dir.join("ops.taut"),
        r#"pub pure fn clamp_val(x Int) Int {
    if x < 0 { 0 } else if x > 20 { 20 } else { x }
}
"#,
    )
    .unwrap();
    let bin_cached = ws.join("bin_after_edit_cached");
    let bin_cold = ws.join("bin_after_edit_cold");
    let bc = cached_cmd(&shared_cache)
        .current_dir(&proj)
        .args([
            "build",
            "--backend",
            "llvm",
            "--opt",
            "O2",
            "-o",
            bin_cached.to_str().unwrap(),
            main_path.to_str().unwrap(),
        ])
        .output()
        .expect("cached rebuild after upstream edit");
    assert!(bc.status.success());
    let bo = cold_oracle_cmd()
        .current_dir(&proj)
        .args([
            "build",
            "--backend",
            "llvm",
            "--opt",
            "O2",
            "-o",
            bin_cold.to_str().unwrap(),
            main_path.to_str().unwrap(),
        ])
        .output()
        .expect("cold rebuild after upstream edit");
    assert!(bo.status.success());

    let rc = Command::new(&bin_cached).output().expect("run bin_cached");
    let ro = Command::new(&bin_cold).output().expect("run bin_cold");
    assert_eq!(
        String::from_utf8_lossy(&rc.stdout),
        String::from_utf8_lossy(&ro.stdout),
        "cached incremental rebuild must match cold oracle output bit-for-bit"
    );
    assert!(String::from_utf8_lossy(&rc.stdout).contains("main() => 120"));

    let _ = fs::remove_dir_all(&ws);
}
