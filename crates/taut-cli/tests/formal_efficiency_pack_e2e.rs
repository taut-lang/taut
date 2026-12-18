use std::fs;
use std::path::Path;
use std::process::Command;

fn copy_dir_recursive(src: &Path, dst: &Path) {
    fs::create_dir_all(dst).unwrap();
    for ent in fs::read_dir(src).unwrap() {
        let ent = ent.unwrap();
        let sp = ent.path();
        let dp = dst.join(ent.file_name());
        if sp.is_dir() {
            copy_dir_recursive(&sp, &dp);
        } else {
            fs::copy(&sp, &dp).unwrap();
        }
    }
}

fn extract_proof_counts(stdout: &str) -> Option<&str> {
    let start = stdout.find("proofs: ")?;
    let rest = &stdout[start..];
    let end = rest.find(", ")?;
    // Include both L0 and L1 counts (`proofs: X L0-fast, Y L1-Z3`)
    let after_first = &rest[end + 2..];
    let end2 = after_first.find(", ")?;
    Some(&rest[..end + 2 + end2])
}

#[test]
fn bundled_std_meta_prewarm_hits_on_empty_user_cache_and_matches_cold() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let pid = std::process::id();
    let tmp = std::env::temp_dir().join(format!("taut_std_meta_pos_{}", pid));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    // Minimal self-contained `std/` copy (`std/core`, `std/time`) so prewarm completes in <1s.
    let std_copy = tmp.join("std");
    for sub in ["prelude", "verify", "mem", "core", "random"] {
        copy_dir_recursive(&repo_root.join("std").join(sub), &std_copy.join(sub));
    }
    let std_meta_dir = tmp.join("std_meta");

    // 1. Prewarm bundled `std_meta` via `taut check --prewarm-std-cache <dir>`.
    let prewarm = Command::new(taut_bin)
        .current_dir(repo_root)
        .env("TAUT_STD_DIR", &std_copy)
        .env_remove("TAUT_STD_META_DIR")
        .args([
            "check",
            "--prewarm-std-cache",
            std_meta_dir.to_str().unwrap(),
        ])
        .output()
        .expect("run --prewarm-std-cache");
    let prewarm_out = String::from_utf8_lossy(&prewarm.stdout);
    assert!(
        prewarm.status.success() && prewarm_out.contains("Prewarmed "),
        "--prewarm-std-cache failed:\nstdout={}\nstderr={}",
        prewarm_out,
        String::from_utf8_lossy(&prewarm.stderr)
    );
    let bundle_file = std_meta_dir.join("std_meta.bin");
    assert!(
        bundle_file.is_file() && fs::metadata(&bundle_file).unwrap().len() > 128,
        "expected compact single-file `std_meta.bin` bundle in {}",
        std_meta_dir.display()
    );
    assert!(
        std_meta_dir.join("std_meta_target.txt").is_file(),
        "expected std_meta_target.txt manifest"
    );

    let app_file = tmp.join("app.taut");
    fs::write(
        &app_file,
        r#"
import std.random

pub pure fn bump(x Int where self >= 0 && self <= 1000) Int
    ensures result == x + 1
{
    x + 1
}

pub fn main() Int {
    var r = random.Rng.from_seed(42)
    let v = r.next_non_neg()
    if v >= 0 { bump(41) } else { 0 }
}
"#,
    )
    .unwrap();

    // 2. Cold baseline with all caches disabled (`TAUT_NO_CACHE=1`).
    let cold = Command::new(taut_bin)
        .current_dir(repo_root)
        .env("TAUT_STD_DIR", &std_copy)
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_NO_DISK_CACHE", "1")
        .env("TAUT_STD_META_DIR", &std_meta_dir)
        .args(["check", app_file.to_str().unwrap()])
        .output()
        .expect("run cold check");
    let cold_out = String::from_utf8_lossy(&cold.stdout);
    assert!(
        cold.status.success() && cold_out.contains("PASS"),
        "cold check failed:\nstdout={}\nstderr={}",
        cold_out,
        String::from_utf8_lossy(&cold.stderr)
    );

    // 3. Fresh user with completely EMPTY `TAUT_CACHE_DIR` + bundled `TAUT_STD_META_DIR`:
    //    must get `std_meta=` HITs and exact matching proof counts!
    let empty_user_cache = tmp.join("empty_user_cache");
    fs::create_dir_all(&empty_user_cache).unwrap();
    let bundled = Command::new(taut_bin)
        .current_dir(repo_root)
        .env("TAUT_STD_DIR", &std_copy)
        .env("TAUT_CACHE_DIR", &empty_user_cache)
        .env("TAUT_STD_META_DIR", &std_meta_dir)
        .env_remove("TAUT_NO_CACHE")
        .env_remove("TAUT_NO_DISK_CACHE")
        .env_remove("TAUT_NO_META_CACHE")
        .args(["check", app_file.to_str().unwrap()])
        .output()
        .expect("run bundled std_meta check");
    let bundled_out = String::from_utf8_lossy(&bundled.stdout);
    assert!(
        bundled.status.success()
            && bundled_out.contains("PASS")
            && bundled_out.contains("std_meta="),
        "expected PASS with `std_meta=` HITs from bundled cache:\nstdout={}\nstderr={}",
        bundled_out,
        String::from_utf8_lossy(&bundled.stderr)
    );
    assert_eq!(
        extract_proof_counts(&bundled_out),
        extract_proof_counts(&cold_out),
        "bundled std_meta proof counts must match cold verification verbatim!\nbundled={}\ncold={}",
        bundled_out,
        cold_out
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn bundled_std_meta_fails_closed_on_tampered_meta_and_modified_std_source() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let pid = std::process::id();
    let tmp = std::env::temp_dir().join(format!("taut_std_meta_neg_{}", pid));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    let std_copy = tmp.join("std");
    for sub in ["prelude", "verify", "mem", "core", "random"] {
        copy_dir_recursive(&repo_root.join("std").join(sub), &std_copy.join(sub));
    }
    let std_meta_dir = tmp.join("std_meta");

    let prewarm = Command::new(taut_bin)
        .current_dir(repo_root)
        .env("TAUT_STD_DIR", &std_copy)
        .env_remove("TAUT_STD_META_DIR")
        .args([
            "check",
            "--prewarm-std-cache",
            std_meta_dir.to_str().unwrap(),
        ])
        .output()
        .expect("run --prewarm-std-cache");
    assert!(prewarm.status.success());

    let app_file = tmp.join("app.taut");
    fs::write(
        &app_file,
        "import std.random\npub fn main() Int { var r = random.Rng.from_seed(7); let v = r.next_non_neg(); if v >= 0 { 1 } else { 0 } }\n",
    )
    .unwrap();

    // Negative Case A: Corrupt 1 byte in bundled `std_meta.bin` -> must fail closed
    // (MISS the entire tampered bundle, never hit `std_meta=`, and re-verify cleanly from source).
    let tampered_meta_dir = tmp.join("std_meta_tampered");
    copy_dir_recursive(&std_meta_dir, &tampered_meta_dir);
    let tampered_bundle = tampered_meta_dir.join("std_meta.bin");
    assert!(tampered_bundle.is_file(), "expected std_meta.bin to tamper");
    {
        let mut bytes = fs::read(&tampered_bundle).unwrap();
        let last = bytes.len() - 1;
        bytes[last] ^= 0x5A;
        fs::write(&tampered_bundle, &bytes).unwrap();
    }
    let cache_a = tmp.join("cache_a");
    fs::create_dir_all(&cache_a).unwrap();
    let out_a = Command::new(taut_bin)
        .current_dir(repo_root)
        .env("TAUT_STD_DIR", &std_copy)
        .env("TAUT_CACHE_DIR", &cache_a)
        .env("TAUT_STD_META_DIR", &tampered_meta_dir)
        .env_remove("TAUT_NO_CACHE")
        .env_remove("TAUT_NO_DISK_CACHE")
        .env_remove("TAUT_NO_META_CACHE")
        .args(["check", app_file.to_str().unwrap()])
        .output()
        .expect("run tampered std_meta check");
    let stdout_a = String::from_utf8_lossy(&out_a.stdout);
    assert!(
        out_a.status.success() && !stdout_a.contains("std_meta="),
        "tampered bundled .tautmeta must fail closed (0 std_meta hits, re-verify from source):\nstdout={}\nstderr={}",
        stdout_a,
        String::from_utf8_lossy(&out_a.stderr)
    );

    // Negative Case B: Keep untouched valid `std_meta_dir`, but inject a verification bug into
    // `std/random/rng.taut` -> SHA-256 `source_digest` MUST mismatch, miss bundled cache, and
    // catch the injected bug fail-closed!
    let rng_file = std_copy.join("random/rng.taut");
    let mut rng_src = fs::read_to_string(&rng_file).unwrap();
    rng_src.push_str("\npub pure fn _injected_broken_contract(x Int) Int ensures false { x }\n");
    fs::write(&rng_file, &rng_src).unwrap();

    let cache_b = tmp.join("cache_b");
    fs::create_dir_all(&cache_b).unwrap();
    let out_b = Command::new(taut_bin)
        .current_dir(repo_root)
        .env("TAUT_STD_DIR", &std_copy)
        .env("TAUT_CACHE_DIR", &cache_b)
        .env("TAUT_STD_META_DIR", &std_meta_dir)
        .env_remove("TAUT_NO_CACHE")
        .env_remove("TAUT_NO_DISK_CACHE")
        .env_remove("TAUT_NO_META_CACHE")
        .args(["check", app_file.to_str().unwrap()])
        .output()
        .expect("run source-drift check");
    assert!(
        !out_b.status.success(),
        "modified std/ source must invalidate bundled std_meta and fail closed on injected bug!\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out_b.stdout),
        String::from_utf8_lossy(&out_b.stderr)
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn bundled_std_meta_fails_closed_on_mismatched_or_missing_target_manifest() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let pid = std::process::id();
    let tmp = std::env::temp_dir().join(format!("taut_std_meta_tgt_{}", pid));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    let std_copy = tmp.join("std");
    for sub in ["prelude", "verify", "mem", "core", "random"] {
        copy_dir_recursive(&repo_root.join("std").join(sub), &std_copy.join(sub));
    }
    let std_meta_dir = tmp.join("std_meta");

    // 1. Prewarm package `.tautmeta` + populate bundled `fn_<VER>/std_*.json` entries.
    let prewarm = Command::new(taut_bin)
        .current_dir(repo_root)
        .env("TAUT_STD_DIR", &std_copy)
        .env_remove("TAUT_STD_META_DIR")
        .args([
            "check",
            "--prewarm-std-cache",
            std_meta_dir.to_str().unwrap(),
        ])
        .output()
        .expect("run --prewarm-std-cache");
    assert!(prewarm.status.success());

    let app_file = tmp.join("app.taut");
    fs::write(
        &app_file,
        "import std.random\npub fn main() Int { var r = random.Rng.from_seed(9); let v = r.next_non_neg(); if v >= 0 { 1 } else { 0 } }\n",
    )
    .unwrap();

    // Generate `fn_<VER>/std_*.json` via a normal `--no-meta-cache` run and copy into `std_meta_dir`.
    let seed_cache = tmp.join("seed_cache");
    fs::create_dir_all(&seed_cache).unwrap();
    let seed_out = Command::new(taut_bin)
        .current_dir(repo_root)
        .env("TAUT_STD_DIR", &std_copy)
        .env("TAUT_CACHE_DIR", &seed_cache)
        .env_remove("TAUT_STD_META_DIR")
        .env_remove("TAUT_NO_CACHE")
        .env_remove("TAUT_NO_DISK_CACHE")
        .args(["check", "--no-meta-cache", app_file.to_str().unwrap()])
        .output()
        .expect("seed fn cache");
    assert!(seed_out.status.success());
    let mut copied_fn_dir = false;
    if let Ok(rd) = fs::read_dir(seed_cache.join("verify")) {
        for ent in rd.flatten() {
            let p = ent.path();
            if p.is_dir()
                && ent
                    .file_name()
                    .to_str()
                    .is_some_and(|n| n.starts_with("fn_"))
            {
                copy_dir_recursive(&p, &std_meta_dir.join(ent.file_name()));
                copied_fn_dir = true;
            }
        }
    }
    assert!(copied_fn_dir, "expected verify/fn_* cache dir to be populated");

    // Sanity positive check: matching `std_meta_target.txt` hits BOTH package and function bundled caches.
    let ok_fn_cache = tmp.join("ok_fn_cache");
    fs::create_dir_all(&ok_fn_cache).unwrap();
    let ok_fn_out = Command::new(taut_bin)
        .current_dir(repo_root)
        .env("TAUT_STD_DIR", &std_copy)
        .env("TAUT_CACHE_DIR", &ok_fn_cache)
        .env("TAUT_STD_META_DIR", &std_meta_dir)
        .env_remove("TAUT_NO_CACHE")
        .env_remove("TAUT_NO_DISK_CACHE")
        .args([
            "check",
            "--no-meta-cache",
            "--profile-compile",
            app_file.to_str().unwrap(),
        ])
        .output()
        .expect("bundled fn cache positive check");
    let ok_fn_comb = format!(
        "{}\n{}",
        String::from_utf8_lossy(&ok_fn_out.stdout),
        String::from_utf8_lossy(&ok_fn_out.stderr)
    );
    assert!(
        ok_fn_out.status.success() && ok_fn_comb.contains("fn_cache=HIT:") && !ok_fn_comb.contains("fn_cache=HIT:0/"),
        "expected bundled fn cache HITs when std_meta_target.txt matches:\n{}",
        ok_fn_comb
    );

    // 2. Mismatched `std_meta_target.txt` AND 3. Missing `std_meta_target.txt` MUST fail closed
    //    (MISS on BOTH package `.tautmeta` and bundled `fn_<VER>/std_*.json` caches!).
    let target_file = std_meta_dir.join("std_meta_target.txt");
    for (label, action_mismatch) in [("mismatched", true), ("missing", false)] {
        if action_mismatch {
            fs::write(&target_file, "wrong-target-triple-00\n").unwrap();
        } else {
            fs::remove_file(&target_file).unwrap();
        }

        // Package `.tautmeta` must MISS (no `std_meta=` in output).
        let pkg_cache = tmp.join(format!("pkg_cache_{}", label));
        fs::create_dir_all(&pkg_cache).unwrap();
        let pkg_out = Command::new(taut_bin)
            .current_dir(repo_root)
            .env("TAUT_STD_DIR", &std_copy)
            .env("TAUT_CACHE_DIR", &pkg_cache)
            .env("TAUT_STD_META_DIR", &std_meta_dir)
            .env_remove("TAUT_NO_CACHE")
            .env_remove("TAUT_NO_DISK_CACHE")
            .env_remove("TAUT_NO_META_CACHE")
            .args(["check", app_file.to_str().unwrap()])
            .output()
            .expect("pkg check under bad target manifest");
        let pkg_stdout = String::from_utf8_lossy(&pkg_out.stdout);
        assert!(
            pkg_out.status.success() && !pkg_stdout.contains("std_meta="),
            "{} std_meta_target.txt must fail closed on package std_meta (0 hits):\nstdout={}\nstderr={}",
            label,
            pkg_stdout,
            String::from_utf8_lossy(&pkg_out.stderr)
        );

        // Bundled `fn_<VER>/std_*.json` must ALSO MISS (`fn_cache=HIT:0/`).
        let fn_cache = tmp.join(format!("fn_cache_{}", label));
        fs::create_dir_all(&fn_cache).unwrap();
        let fn_out = Command::new(taut_bin)
            .current_dir(repo_root)
            .env("TAUT_STD_DIR", &std_copy)
            .env("TAUT_CACHE_DIR", &fn_cache)
            .env("TAUT_STD_META_DIR", &std_meta_dir)
            .env_remove("TAUT_NO_CACHE")
            .env_remove("TAUT_NO_DISK_CACHE")
            .args([
                "check",
                "--no-meta-cache",
                "--profile-compile",
                app_file.to_str().unwrap(),
            ])
            .output()
            .expect("fn check under bad target manifest");
        let fn_comb = format!(
            "{}\n{}",
            String::from_utf8_lossy(&fn_out.stdout),
            String::from_utf8_lossy(&fn_out.stderr)
        );
        assert!(
            fn_out.status.success() && fn_comb.contains("fn_cache=HIT:0/"),
            "{} std_meta_target.txt must fail closed on bundled fn cache (`fn_cache=HIT:0/`):\n{}",
            label,
            fn_comb
        );
    }

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn paranoid_dual_kernel_check_passes_valid_and_rejects_tampered_bundle() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let pid = std::process::id();
    let tmp = std::env::temp_dir().join(format!("taut_paranoid_e2e_{}", pid));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    let src_file = tmp.join("paranoid_demo.taut");
    fs::write(
        &src_file,
        r#"
pub pure fn safe_mid(lo Int, hi Int) Int
    requires 0 <= lo && lo < hi && hi <= 1000000
    ensures lo <= result && result < hi
{
    lo + (hi - lo) / 2
}

pub pure fn mask_disjoint(x Int) Int
    requires 0 <= x && x <= 255
    ensures ((result & 240) & (result & 15)) == 0
    ensures (result | 1) != 0
{
    x
}
"#,
    )
    .unwrap();

    let proof_dir = tmp.join("proofs");
    let out = Command::new(taut_bin)
        .current_dir(repo_root)
        .args([
            "check",
            "--paranoid",
            "--emit-proofs",
            proof_dir.to_str().unwrap(),
            src_file.to_str().unwrap(),
        ])
        .output()
        .expect("run taut check --paranoid");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success() && stdout.contains("Paranoid Dual-Kernel Audit: PASS"),
        "`taut check --paranoid` failed:\nstdout={}\nstderr={}",
        stdout,
        stderr
    );
    assert!(proof_dir.join("kernel_proofs.json").is_file());

    let vp_ok = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["verify-proofs", proof_dir.to_str().unwrap(), "--paranoid"])
        .output()
        .expect("run verify-proofs --paranoid");
    let vp_ok_out = String::from_utf8_lossy(&vp_ok.stdout);
    assert!(
        vp_ok.status.success() && vp_ok_out.contains("Paranoid Dual-Kernel Audit: PASS"),
        "`taut verify-proofs --paranoid` failed:\nstdout={}\nstderr={}",
        vp_ok_out,
        String::from_utf8_lossy(&vp_ok.stderr)
    );

    let kp_path = proof_dir.join("kernel_proofs.json");
    let raw = fs::read_to_string(&kp_path).unwrap();
    let tampered = raw.replacen("mask_disjoint", "evil_disjoint", 1);
    assert_ne!(raw, tampered, "expected obligation string to tamper");
    fs::write(&kp_path, tampered).unwrap();

    let vp_bad = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["verify-proofs", proof_dir.to_str().unwrap(), "--paranoid"])
        .output()
        .expect("run tampered verify-proofs --paranoid");
    assert!(
        !vp_bad.status.success(),
        "tampered kernel_proofs.json MUST be rejected fail-closed by `--paranoid`!\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&vp_bad.stdout),
        String::from_utf8_lossy(&vp_bad.stderr)
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn paranoid_dual_kernel_peano_ring_verifies_dep_kernel_certs_and_rejects_tampering() {
    let taut_bin = env!("CARGO_BIN_EXE_taut");
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let pid = std::process::id();
    let tmp = std::env::temp_dir().join(format!("taut_paranoid_peano_{}", pid));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    let proof_dir = tmp.join("proofs");
    let receipt_path = tmp.join("receipt.json");
    let out = Command::new(taut_bin)
        .current_dir(repo_root)
        .args([
            "check",
            "--paranoid",
            "--emit-proofs",
            proof_dir.to_str().unwrap(),
            "--receipt-out",
            receipt_path.to_str().unwrap(),
            "packages/taut-math-proofs/peano_ring.taut",
        ])
        .output()
        .expect("run taut check --paranoid on peano_ring");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success()
            && stdout.contains("Paranoid Dual-Kernel Audit: PASS")
            && !stdout.contains("0/0 dep cert(s)"),
        "`peano_ring` `--paranoid` must PASS with nonzero dep_kernel certs:\nstdout={}\nstderr={}",
        stdout,
        stderr
    );
    let dp_path = proof_dir.join("dep_kernel_proofs.json");
    assert!(dp_path.is_file(), "expected `dep_kernel_proofs.json` exported");

    let receipt_json: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&receipt_path).unwrap()).unwrap();
    let dep_certs = receipt_json["proof_summary"]["dep_kernel_certs"]
        .as_u64()
        .unwrap_or(0);
    let dep_thms = receipt_json["proof_summary"]["dep_kernel_theorems"]
        .as_u64()
        .unwrap_or(0);
    let pa = &receipt_json["paranoid_audit"];
    assert!(
        dep_certs >= 26 && dep_thms >= 26,
        "receipt proof_summary must record nonzero dep_kernel certs & >=26 theorems: {}",
        receipt_json["proof_summary"]
    );
    assert_eq!(pa["ok"].as_bool(), Some(true));
    assert_eq!(pa["dep_total"].as_u64(), Some(dep_certs));
    assert_eq!(pa["dep_verified"].as_u64(), Some(dep_certs));
    assert_eq!(pa["dep_theorems"].as_u64(), Some(dep_thms));
    assert!(
        pa["kernel_verified"].as_u64().unwrap_or(0) > 0
            && pa["kernel_verified"] == pa["kernel_total"],
        "receipt paranoid_audit must verify all kernel certs: {}",
        pa
    );

    // Offline `taut verify-proofs --paranoid` must PASS on exported proof_dir.
    let vp_ok = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["verify-proofs", proof_dir.to_str().unwrap(), "--paranoid"])
        .output()
        .expect("run verify-proofs --paranoid");
    let vp_ok_out = String::from_utf8_lossy(&vp_ok.stdout);
    assert!(
        vp_ok.status.success()
            && vp_ok_out.contains("Paranoid Dual-Kernel Audit: PASS")
            && !vp_ok_out.contains("0/0 dep cert(s)"),
        "`taut verify-proofs --paranoid` on peano_ring failed:\nstdout={}\nstderr={}",
        vp_ok_out,
        String::from_utf8_lossy(&vp_ok.stderr)
    );

    // Negative control 1: tamper a proof term in `dep_kernel_proofs.json` (breaks SHA-256) -> REJECTED!
    let orig_dp = fs::read_to_string(&dp_path).unwrap();
    let tampered_sha = orig_dp.replacen("peano_zero_add", "peano_fake_add", 1);
    assert_ne!(orig_dp, tampered_sha);
    fs::write(&dp_path, &tampered_sha).unwrap();
    let vp_bad_sha = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["verify-proofs", proof_dir.to_str().unwrap(), "--paranoid"])
        .output()
        .expect("run tampered dep_kernel verify-proofs");
    assert!(
        !vp_bad_sha.status.success(),
        "tampered dep_kernel_proofs.json SHA-256 MUST fail closed under --paranoid!\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&vp_bad_sha.stdout),
        String::from_utf8_lossy(&vp_bad_sha.stderr)
    );

    // Negative control 2: forge a re-signed `dep_kernel_proofs.json` with an ILL-TYPED proof term
    // (valid SHA-256, corrupted proof body `val`!) -> MUST be rejected fail-closed by dep_kernel typechecker!
    let mut bundle: taut_verify::dep_kernel::DepKernelCertBundle =
        serde_json::from_str(&orig_dp).expect("parse dep bundle");
    let mut mutated = false;
    for d in &mut bundle.decls {
        if let taut_verify::dep_kernel::KernelDecl::Def(def) = d
            && def.name == "peano_zero_add"
        {
            def.val = taut_verify::dep_kernel::Term::c("Nat.zero");
            mutated = true;
            break;
        }
    }
    assert!(mutated, "expected peano_zero_add def in dep_kernel_proofs.json");
    let payload = serde_json::to_string(&bundle.decls).unwrap();
    bundle.bundle_sha256 = taut_verify::dep_kernel::compute_dep_kernel_bundle_sha256(&payload);
    fs::write(&dp_path, serde_json::to_string_pretty(&bundle).unwrap()).unwrap();
    let vp_bad_term = Command::new(taut_bin)
        .current_dir(repo_root)
        .args(["verify-proofs", proof_dir.to_str().unwrap(), "--paranoid"])
        .output()
        .expect("run re-signed corrupted dep_kernel verify-proofs");
    assert!(
        !vp_bad_term.status.success(),
        "re-signed ill-typed dep_kernel proof term MUST be rejected fail-closed under --paranoid!\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&vp_bad_term.stdout),
        String::from_utf8_lossy(&vp_bad_term.stderr)
    );

    let _ = fs::remove_dir_all(&tmp);
}
