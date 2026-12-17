//! M5.3c End-to-End Tests for Zero-Z3 Certified LIA/BV SMT Fast-Path (`taut-lean worker`):
//! - Deterministic mock test for pre-M5.3b old-binary compatibility (caches `smt2_unsupported`)
//! - Live true Zero-Z3 verification (`TAUT_SMT_ENGINE=taut-lean` + poisoned `PATH` with NO `z3`!)
//!   for L1 `QF_LIA` (including multi-obligation batches & `--emit-proofs`) AND `QF_BV` bitwise proofs
//! - Live Zero-Z3 counterexample rejection on buggy LIA/BV contracts
//! - Transparent fallback to Z3 on quantified (`forall`) / IEEE-754 float obligations under `auto`
//! - Dual-oracle soundness audit (`TAUT_SMT_ENGINE=both`) and pure Z3 baseline (`TAUT_SMT_ENGINE=z3`)

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static TMP_SEQ: AtomicU64 = AtomicU64::new(1);

fn taut_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_taut"))
}

fn make_temp_dir(tag: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "taut_m53c_smt_e2e_{}_{}_{}",
        tag,
        std::process::id(),
        seq
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn find_live_taut_lean_with_smt2() -> Option<PathBuf> {
    let bin = taut_verify::find_taut_lean_bin()?;
    let probe = taut_verify::lean4::run_taut_lean_solve_smt2(
        &bin,
        "(set-logic QF_LIA)(declare-const x Int)(assert (>= x 0))(assert (< x 0))(check-sat)",
        None,
    );
    taut_verify::shutdown_taut_lean_worker();
    matches!(probe, taut_verify::lean4::TautLeanSmtOutcome::Unsat { .. }).then_some(bin)
}

fn parse_stat(stderr: &str, key: &str) -> Option<usize> {
    let line = stderr
        .lines()
        .find(|l| l.contains("[taut-smt-stats]"))?;
    let needle = format!("{}=", key);
    let rest = line.split(&needle).nth(1)?;
    let tok = rest.split_whitespace().next()?;
    tok.parse::<usize>().ok()
}

#[cfg(unix)]
fn write_mock_sh(dir: &Path, name: &str, body: &str) -> PathBuf {
    use std::os::unix::fs::PermissionsExt;
    let p = dir.join(name);
    fs::write(&p, format!("#!/bin/sh\n{}\n", body)).expect("write mock sh");
    let mut perms = fs::metadata(&p).unwrap().permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&p, perms).unwrap();
    p
}

const ZERO_Z3_LIA_AND_BV_SRC: &str = r#"import std.verify

// Triggers L1 QF_LIA (multi-variable system beyond L0 interval bounds)
pub pure fn solve_linear_system(x Int, y Int) Int
    requires x + y == 100 && x - y >= 20 && x <= 1000 && y >= -1000
    ensures result >= 60
{
    x
}

// Triggers L1 QF_LIA disjunctive case split + multi-obligation batching
@verify.checkfree
pub fn batch_linear_checks(xs List[Int], i Int, j Int, k Int) Int
    requires xs.len() >= 10 && xs.len() <= 1000
    requires i + j == 6 && i >= 1 && j >= 1
    requires k == i + j - 2
    ensures result == 4
{
    let a = xs[i]
    let b = xs[j]
    let c = xs[k]
    let _sum = (a & 1) + (b & 1) + (c & 1)
    assert i < xs.len()
    assert j < xs.len()
    assert k < xs.len()
    k
}

// Triggers L1 QF_BV exact 64-bit bitwise alignment + round-trip pack/unpack
pub pure fn align8(x Int) Int
    requires x >= 0 && x <= 1000000
    ensures (result & 7) == 0 && result >= x && result <= x + 7
{
    (x + 7) & (~7)
}

pub pure fn align16(x Int) Int
    requires x >= 0 && x <= 1000000
    ensures (result & 15) == 0 && result >= x && result <= x + 15
{
    (x + 15) & (~15)
}

pub pure fn pack_arm_fields(opc Int, rn Int, rd Int) Int
    requires 0 <= opc && opc <= 1023
    requires 0 <= rn && rn <= 31
    requires 0 <= rd && rd <= 31
    ensures ((result >> 21) & 1023) == opc
    ensures ((result >> 5) & 31) == rn
    ensures (result & 31) == rd
{
    ((opc & 1023) << 21) | ((rn & 31) << 5) | (rd & 31)
}
"#;

const ZERO_Z3_BUGGY_LIA_SRC: &str = r#"// Buggy L1 QF_LIA contract + bounds violation (must reject with counterexample, 0 Z3!)
pub pure fn broken_linear_system(x Int, y Int) Int
    requires x + y == 100 && x - y >= 10 && x <= 1000 && y >= -1000
    ensures result >= 60
{
    x
}

pub fn broken_bounds(xs List[Int], i Int, j Int) Int
    requires xs.len() == 8
    requires i + j == 10 && i >= 0 && j >= 0
{
    xs[i]
}
"#;

const ZERO_Z3_BUGGY_BV_SRC: &str = r#"// Mutant: swapped rn and rd bit fields -> QF_BV must reject with concrete counterexample, 0 Z3!
pub pure fn broken_pack_fields(opc Int, rn Int, rd Int) Int
    requires 0 <= opc && opc <= 1023
    requires 0 <= rn && rn <= 31
    requires 0 <= rd && rd <= 31
    ensures ((result >> 5) & 31) == rn && (result & 31) == rd
{
    ((opc & 1023) << 21) | ((rd & 31) << 5) | (rn & 31)
}
"#;

const FALLBACK_QUANT_AND_LIA_SRC: &str = r#"// Mixes a QF_LIA obligation (discharged by taut-lean) with a quantified forall obligation (falls back to Z3).
pub pure fn lia_part(x Int, y Int) Int
    requires x + y == 40 && x - y >= 10 && x <= 1000 && y >= -1000
    ensures result >= 25
{
    x
}

pub pure fn quant_part(xs List[Int], idx Int) Int
    requires xs.len() >= 4 && idx >= 0 && idx < xs.len()
    requires forall i in 0..xs.len() { xs[i] >= 10 }
    ensures result >= 10
{
    xs[idx]
}
"#;

#[test]
fn live_true_zero_z3_lia_and_bv_verification_and_proof_recording() {
    let Some(tl_bin) = find_live_taut_lean_with_smt2() else {
        eprintln!("skipping M5.3c live Zero-Z3 test: `taut-lean` with `solve_smt2` not found");
        return;
    };
    let tmp = make_temp_dir("zero_z3_pass");
    let empty_path = tmp.join("no_z3_bin_dir");
    fs::create_dir_all(&empty_path).unwrap();
    let src_file = tmp.join("zero_z3_ok.taut");
    let proofs_dir = tmp.join("proofs_out");
    fs::write(&src_file, ZERO_Z3_LIA_AND_BV_SRC).unwrap();

    // 1. Run `taut check` with `TAUT_SMT_ENGINE=taut-lean` and poisoned PATH (NO z3 binary!)
    let out = Command::new(taut_bin())
        .args(["check", "--profile-proofs", "--emit-proofs"])
        .arg(&proofs_dir)
        .arg(&src_file)
        .env("TAUT_SMT_ENGINE", "taut-lean")
        .env("TAUT_SMT_STATS", "1")
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_LEAN_BIN", &tl_bin)
        .env("PATH", &empty_path)
        .output()
        .expect("run taut check in Zero-Z3 taut-lean mode");

    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "Zero-Z3 taut-lean check MUST PASS with missing z3 on PATH!\nstdout:\n{}\nstderr:\n{}",
        stdout,
        stderr
    );
    assert!(
        stdout.contains("SMT Engine [taut-lean]:"),
        "expected `--profile-proofs` SMT Engine summary:\n{}",
        stdout
    );

    let tl_proved = parse_stat(&stderr, "taut_lean_proved").unwrap_or(0);
    let z3_calls = parse_stat(&stderr, "z3_calls").unwrap_or(usize::MAX);
    let z3_cs = parse_stat(&stderr, "z3_check_sats").unwrap_or(usize::MAX);
    let z3_spawns = parse_stat(&stderr, "z3_spawns").unwrap_or(usize::MAX);
    assert!(
        tl_proved >= 4,
        "expected >=4 L1 obligations discharged by taut-lean, got {} (stderr={})",
        tl_proved,
        stderr
    );
    assert_eq!(z3_calls, 0, "Zero-Z3 mode must make 0 Z3 calls:\n{}", stderr);
    assert_eq!(z3_cs, 0, "Zero-Z3 mode must run 0 Z3 check-sats:\n{}", stderr);
    assert_eq!(z3_spawns, 0, "Zero-Z3 mode must spawn 0 Z3 processes:\n{}", stderr);

    // Proof recorder MUST have exported standalone .smt2 certificates even when proved by taut-lean!
    let manifest = fs::read_to_string(proofs_dir.join("proof_manifest.json"))
        .expect("proof_manifest.json must be exported when taut-lean proves L1 obligations");
    assert!(
        manifest.contains("\"expected\": \"unsat\""),
        "expected recorded unsat proof certificates in manifest:\n{}",
        manifest
    );

    // 2. Also test `auto` mode with poisoned PATH (NO z3!) — all obligations still pass with 0 Z3!
    let out_auto = Command::new(taut_bin())
        .args(["check"])
        .arg(&src_file)
        .env("TAUT_SMT_ENGINE", "auto")
        .env("TAUT_SMT_STATS", "1")
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_LEAN_BIN", &tl_bin)
        .env("PATH", &empty_path)
        .output()
        .expect("run taut check in auto mode without z3");
    let stderr_auto = String::from_utf8_lossy(&out_auto.stderr);
    assert!(
        out_auto.status.success(),
        "auto mode on pure LIA/BV file must succeed with 0 Z3:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out_auto.stdout),
        stderr_auto
    );
    assert_eq!(
        parse_stat(&stderr_auto, "z3_spawns").unwrap_or(usize::MAX),
        0,
        "auto mode on pure LIA/BV file must spawn 0 Z3 processes:\n{}",
        stderr_auto
    );

    // 3. Verify `TAUT_LEAN_SMT_FUEL` overrides default fuel for heavier 64-bit XOR bit-blasting (still 0 Z3!)
    let xor_file = tmp.join("xor_fuel.taut");
    fs::write(
        &xor_file,
        "pub pure fn xor_cancel(x UInt64, y UInt64) UInt64\n    ensures result == x\n{\n    (x ^ y) ^ y\n}\n",
    )
    .unwrap();
    let out_fuel = Command::new(taut_bin())
        .args(["check"])
        .arg(&xor_file)
        .env("TAUT_SMT_ENGINE", "taut-lean")
        .env("TAUT_LEAN_SMT_FUEL", "50000")
        .env("TAUT_SMT_STATS", "1")
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_LEAN_BIN", &tl_bin)
        .env("PATH", &empty_path)
        .output()
        .expect("run xor_cancel with TAUT_LEAN_SMT_FUEL=50000");
    let stderr_fuel = String::from_utf8_lossy(&out_fuel.stderr);
    assert!(
        out_fuel.status.success(),
        "TAUT_LEAN_SMT_FUEL=50000 must discharge 64-bit xor_cancel with 0 Z3:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out_fuel.stdout),
        stderr_fuel
    );
    assert_eq!(parse_stat(&stderr_fuel, "z3_calls").unwrap_or(usize::MAX), 0);

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn live_zero_z3_counterexample_rejection_lia_and_bv() {
    let Some(tl_bin) = find_live_taut_lean_with_smt2() else {
        eprintln!("skipping M5.3c Zero-Z3 counterexample test: `taut-lean` not found");
        return;
    };
    let tmp = make_temp_dir("zero_z3_ce");
    let empty_path = tmp.join("no_z3_bin_dir");
    fs::create_dir_all(&empty_path).unwrap();

    // 1. Buggy LIA contract + bounds violation -> MUST REJECT with 0 Z3 calls!
    let bad_lia = tmp.join("bad_lia.taut");
    fs::write(&bad_lia, ZERO_Z3_BUGGY_LIA_SRC).unwrap();
    let out_lia = Command::new(taut_bin())
        .args(["check"])
        .arg(&bad_lia)
        .env("TAUT_SMT_ENGINE", "taut-lean")
        .env("TAUT_SMT_STATS", "1")
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_LEAN_BIN", &tl_bin)
        .env("PATH", &empty_path)
        .output()
        .expect("run buggy LIA in taut-lean mode");
    let stdout_lia = String::from_utf8_lossy(&out_lia.stdout);
    let stderr_lia = String::from_utf8_lossy(&out_lia.stderr);
    assert!(
        !out_lia.status.success(),
        "buggy LIA file MUST be rejected in taut-lean mode!\nstdout:\n{}\nstderr:\n{}",
        stdout_lia,
        stderr_lia
    );
    assert!(
        stderr_lia.contains("V1004") || stderr_lia.contains("E0410") || stderr_lia.contains("E0412"),
        "expected formal verification error diagnostic:\n{}",
        stderr_lia
    );
    assert!(
        parse_stat(&stderr_lia, "taut_lean_sat").unwrap_or(0) >= 1,
        "expected taut-lean SAT counterexample hit:\n{}",
        stderr_lia
    );
    assert_eq!(
        parse_stat(&stderr_lia, "z3_calls").unwrap_or(usize::MAX),
        0,
        "Zero-Z3 counterexample rejection must make 0 Z3 calls:\n{}",
        stderr_lia
    );

    // 2. Buggy QF_BV bit-packing mutant -> MUST REJECT with concrete counterexample & 0 Z3 calls!
    let bad_bv = tmp.join("bad_bv.taut");
    fs::write(&bad_bv, ZERO_Z3_BUGGY_BV_SRC).unwrap();
    let out_bv = Command::new(taut_bin())
        .args(["check"])
        .arg(&bad_bv)
        .env("TAUT_SMT_ENGINE", "taut-lean")
        .env("TAUT_SMT_STATS", "1")
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_LEAN_BIN", &tl_bin)
        .env("PATH", &empty_path)
        .output()
        .expect("run buggy BV in taut-lean mode");
    let stderr_bv = String::from_utf8_lossy(&out_bv.stderr);
    assert!(
        !out_bv.status.success(),
        "buggy QF_BV mutant MUST be rejected in taut-lean mode!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out_bv.stdout),
        stderr_bv
    );
    assert!(
        parse_stat(&stderr_bv, "taut_lean_sat").unwrap_or(0) >= 1,
        "expected taut-lean QF_BV SAT counterexample:\n{}",
        stderr_bv
    );
    assert_eq!(
        parse_stat(&stderr_bv, "z3_calls").unwrap_or(usize::MAX),
        0,
        "Zero-Z3 QF_BV counterexample rejection must make 0 Z3 calls:\n{}",
        stderr_bv
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn live_transparent_fallback_for_quantifier_and_dual_oracle_and_z3_baseline() {
    let Some(tl_bin) = find_live_taut_lean_with_smt2() else {
        eprintln!("skipping M5.3c fallback/dual-oracle test: `taut-lean` not found");
        return;
    };
    let tmp = make_temp_dir("fallback_both");
    let empty_path = tmp.join("no_z3_bin_dir");
    fs::create_dir_all(&empty_path).unwrap();
    let quant_file = tmp.join("mixed_quant_lia.taut");
    fs::write(&quant_file, FALLBACK_QUANT_AND_LIA_SRC).unwrap();

    // 1. `auto` mode: taut-lean discharges `lia_part`, transparently falls back to Z3 for `quant_part` -> PASS!
    let out_auto = Command::new(taut_bin())
        .args(["check"])
        .arg(&quant_file)
        .env("TAUT_SMT_ENGINE", "auto")
        .env("TAUT_SMT_STATS", "1")
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_LEAN_BIN", &tl_bin)
        .output()
        .expect("run auto mode on mixed quant+lia");
    let stderr_auto = String::from_utf8_lossy(&out_auto.stderr);
    assert!(
        out_auto.status.success(),
        "auto mode must transparently fall back to Z3 on quantified query:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out_auto.stdout),
        stderr_auto
    );
    assert!(
        parse_stat(&stderr_auto, "taut_lean_proved").unwrap_or(0) >= 1,
        "expected taut-lean to discharge lia_part:\n{}",
        stderr_auto
    );
    assert!(
        parse_stat(&stderr_auto, "z3_calls").unwrap_or(0) >= 1,
        "expected Z3 fallback for quant_part:\n{}",
        stderr_auto
    );

    // 2. Strict `taut-lean` mode without Z3: `quant_part` MUST fail closed (never false-green, 0 Z3)!
    let out_strict = Command::new(taut_bin())
        .args(["check"])
        .arg(&quant_file)
        .env("TAUT_SMT_ENGINE", "taut-lean")
        .env("TAUT_SMT_STATS", "1")
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_LEAN_BIN", &tl_bin)
        .env("PATH", &empty_path)
        .output()
        .expect("run taut-lean strict mode on quant_part");
    let stderr_strict = String::from_utf8_lossy(&out_strict.stderr);
    assert!(
        !out_strict.status.success(),
        "strict taut-lean mode must fail closed on unsupported quantified query:\n{}",
        stderr_strict
    );
    assert_eq!(parse_stat(&stderr_strict, "z3_calls").unwrap_or(usize::MAX), 0);

    // 3. Dual-oracle `both` mode on full LIA+BV file -> PASS with dual_checked == dual_agreements >= 4!
    let ok_file = tmp.join("ok_both.taut");
    fs::write(&ok_file, ZERO_Z3_LIA_AND_BV_SRC).unwrap();
    let out_both = Command::new(taut_bin())
        .args(["check"])
        .arg(&ok_file)
        .env("TAUT_SMT_ENGINE", "both")
        .env("TAUT_SMT_STATS", "1")
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_LEAN_BIN", &tl_bin)
        .output()
        .expect("run dual-oracle both mode");
    let stderr_both = String::from_utf8_lossy(&out_both.stderr);
    assert!(
        out_both.status.success(),
        "dual-oracle both mode must pass with 0 soundness contradictions:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out_both.stdout),
        stderr_both
    );
    let dual_checked = parse_stat(&stderr_both, "dual_checked").unwrap_or(0);
    let dual_agreements = parse_stat(&stderr_both, "dual_agreements").unwrap_or(0);
    assert!(
        dual_checked >= 4 && dual_agreements >= 4,
        "expected >=4 dual-oracle agreements, got checked={} agreements={}:\n{}",
        dual_checked,
        dual_agreements,
        stderr_both
    );

    // 4. Pure `z3` baseline bypasses taut-lean completely!
    let out_z3 = Command::new(taut_bin())
        .args(["check"])
        .arg(&ok_file)
        .env("TAUT_SMT_ENGINE", "z3")
        .env("TAUT_SMT_STATS", "1")
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_LEAN_BIN", &tl_bin)
        .output()
        .expect("run pure z3 baseline");
    let stderr_z3 = String::from_utf8_lossy(&out_z3.stderr);
    assert!(out_z3.status.success(), "z3 baseline failed:\n{}", stderr_z3);
    assert_eq!(parse_stat(&stderr_z3, "taut_lean_proved").unwrap_or(usize::MAX), 0);
    assert_eq!(parse_stat(&stderr_z3, "taut_lean_sat").unwrap_or(usize::MAX), 0);
    assert!(parse_stat(&stderr_z3, "z3_calls").unwrap_or(0) >= 1);

    let _ = fs::remove_dir_all(&tmp);
}

#[cfg(unix)]
#[test]
fn mock_old_taut_lean_binary_falls_back_to_z3_and_caches_smt2_unsupported() {
    let tmp = make_temp_dir("old_bin_fallback");
    let req_log = tmp.join("smt2_reqs.log");
    let src_file = tmp.join("multi_lia.taut");
    fs::write(&src_file, ZERO_Z3_LIA_AND_BV_SRC).unwrap();

    // Mimics pre-M5.3b `taut-lean worker`: answers `ping`, returns `ok: false` ("missing `source`") on `solve_smt2`.
    let mock_old = write_mock_sh(
        &tmp,
        "mock-old-taut-lean",
        &format!(
            "if [ \"$1\" = \"worker\" ]; then\n\
  while IFS= read -r line; do\n\
    id=$(printf '%s\\n' \"$line\" | sed -n 's/.*\"id\":\\([0-9][0-9]*\\).*/\\1/p')\n\
    case \"$line\" in\n\
      *'\"cmd\":\"ping\"'*) printf '{{\"id\":%s,\"ok\":true,\"pong\":true}}\\n' \"$id\" ;;\n\
      *'\"cmd\":\"shutdown\"'*) exit 0 ;;\n\
      *) echo \"probe\" >> \"{log}\"; printf '{{\"id\":%s,\"ok\":false,\"error\":\"request must specify `path` or `source`\"}}\\n' \"$id\" ;;\n\
    esac\n\
  done\n\
fi\n\
exit 1",
            log = req_log.display()
        ),
    );

    let out = Command::new(taut_bin())
        .args(["check"])
        .arg(&src_file)
        .env("TAUT_SMT_ENGINE", "auto")
        .env("TAUT_SMT_STATS", "1")
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_LEAN_BIN", &mock_old)
        .output()
        .expect("run taut check against pre-M5.3b mock taut-lean");

    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "pre-M5.3b mock worker must fall back cleanly to Z3 and PASS!\nstdout:\n{}\nstderr:\n{}",
        stdout,
        stderr
    );
    let probes = fs::read_to_string(&req_log).unwrap_or_default().lines().count();
    assert_eq!(
        probes,
        1,
        "old binary must be probed exactly ONCE across parallel threads and cached as smt2_unsupported, got {} probes:\n{}",
        probes,
        stderr
    );
    assert_eq!(parse_stat(&stderr, "taut_lean_proved").unwrap_or(usize::MAX), 0);
    assert!(parse_stat(&stderr, "z3_calls").unwrap_or(0) >= 1);

    let _ = fs::remove_dir_all(&tmp);
}
