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
    for sub in ["verify", "mem", "core", "random"] {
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
    let meta_files: Vec<_> = fs::read_dir(&std_meta_dir)
        .unwrap()
        .flatten()
        .filter(|e| e.path().extension().is_some_and(|x| x == "tautmeta"))
        .collect();
    assert!(
        meta_files.len() >= 2,
        "expected >= 2 prewarmed std .tautmeta files, got {}",
        meta_files.len()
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
    for sub in ["verify", "mem", "core", "random"] {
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

    // Negative Case A: Corrupt 1 byte in every bundled `.tautmeta` file -> must fail closed
    // (MISS all bundled files, never hit `std_meta=`, and re-verify cleanly from source).
    let tampered_meta_dir = tmp.join("std_meta_tampered");
    copy_dir_recursive(&std_meta_dir, &tampered_meta_dir);
    for ent in fs::read_dir(&tampered_meta_dir).unwrap().flatten() {
        let p = ent.path();
        if p.extension().is_some_and(|x| x == "tautmeta") {
            let mut bytes = fs::read(&p).unwrap();
            let last = bytes.len() - 1;
            bytes[last] ^= 0x5A;
            fs::write(&p, &bytes).unwrap();
        }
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
    for sub in ["verify", "mem", "core", "random"] {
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
