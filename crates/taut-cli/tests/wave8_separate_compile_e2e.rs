//! Wave 8C E2E Suite: True Per-Package Separate Verification Consuming `.tautmeta`.
//!
//! Verifies end-to-end across a 3-package DAG (`base -> mid -> app`):
//! 1. Cold check writes SHA-256-sealed v2 `.tautmeta` for all 3 packages (`meta=0/3 pkgs`).
//! 2. Warm unchanged check hits `.tautmeta` for all 3 packages (`meta=3/3 pkgs`, `cache=HIT`)
//!    with bit-for-bit identical proof counts.
//! 3. Valid edit to a PRIVATE function body in `base` re-verifies `base` while `mid` + `app`
//!    HIT `.tautmeta` (`meta=2/3 pkgs`) and `public_interface_digest(base)` stays invariant.
//! 4. Buggy edit to a PRIVATE function body in `base` FAILS CLOSED (never silently skipped).
//! 5. Editing a `pub` contract (`ensures`) or `pub pure` body in `base` changes
//!    `public_interface_digest(base)`, invalidating BOTH `mid` and `app` fail-closed.
//! 6. Tampering 1 byte in `mid`'s `.tautmeta` fails SHA-256 verification and transparently
//!    re-verifies `mid` from source (healing on pass, failing closed if source is broken).
//! 7. `--no-meta-cache`, `TAUT_NO_META_CACHE=1`, `--strict-overflow` isolation, and
//!    `TAUT_NO_CACHE=1 TAUT_NO_DISK_CACHE=1` hermeticity.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

static TMP_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn unique_tmp(tag: &str) -> PathBuf {
    let id = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "taut_wave8c_{}_{}_{}",
        tag,
        std::process::id(),
        id
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn taut_bin() -> &'static str {
    env!("CARGO_BIN_EXE_taut")
}

fn run_taut_cached(dir: &Path, cache_dir: &Path, args: &[&str]) -> Output {
    Command::new(taut_bin())
        .current_dir(dir)
        .env("TAUT_CACHE_DIR", cache_dir)
        .env_remove("TAUT_NO_CACHE")
        .env_remove("TAUT_NO_DISK_CACHE")
        .env_remove("TAUT_NO_META_CACHE")
        .args(args)
        .output()
        .expect("spawn taut CLI")
}

fn extract_proof_counts(stdout: &str) -> Option<(usize, usize)> {
    let marker = "(proofs: ";
    let pos = stdout.find(marker)?;
    let rest = &stdout[pos + marker.len()..];
    let l0_end = rest.find(" L0-fast, ")?;
    let l0: usize = rest[..l0_end].trim().parse().ok()?;
    let rest2 = &rest[l0_end + " L0-fast, ".len()..];
    let l1_end = rest2.find(" L1-Z3")?;
    let l1: usize = rest2[..l1_end].trim().parse().ok()?;
    Some((l0, l1))
}

fn find_pkg_meta_file(cache_dir: &Path, pkg_prefix: &str) -> Option<PathBuf> {
    let meta_dir = cache_dir.join(format!("pkg_meta_v{}", taut_verify::PKG_META_FORMAT_VERSION));
    let entries = fs::read_dir(&meta_dir).ok()?;
    for ent in entries.flatten() {
        let p = ent.path();
        if p.extension().and_then(|s| s.to_str()) == Some("tautmeta")
            && let Some(fname) = p.file_name().and_then(|s| s.to_str())
            && fname.starts_with(&format!("{}__", pkg_prefix))
        {
            return Some(p);
        }
    }
    None
}

#[test]
fn wave8c_three_package_dag_tautmeta_cold_warm_private_edit_pub_invalidation_and_tamper() {
    let tmp = unique_tmp("dag3");
    let cache = tmp.join("cache");
    let base_dir = tmp.join("base");
    let mid_dir = tmp.join("mid");
    let app_dir = tmp.join("app");
    fs::create_dir_all(&base_dir).unwrap();
    fs::create_dir_all(&mid_dir).unwrap();
    fs::create_dir_all(&app_dir).unwrap();
    fs::write(
        tmp.join("taut.toml"),
        "[package]\nname = \"dag3_ws\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();

    let base_v1 = r#"
pub record Gauge {
    pub val Int where val >= 0
}

fn private_tweak(x Int) Int
    requires x >= 0 && x <= 100
    ensures result >= 1 && result <= 150
{
    x + 1
}

pub fn bounded_step(x Int) Int
    requires x >= 0 && x <= 100
    ensures result >= 1 && result <= 200
{
    let v = private_tweak(x)
    if v >= 1 && v <= 200 { v } else { 1 }
}

pub pure fn scale2(x Int) Int
    requires x >= 0 && x <= 50
{
    x * 2
}
"#;

    let mid_v1 = r#"
import base

pub fn mid_combine(x Int) Int
    requires x >= 0 && x <= 40
    ensures result >= 1
{
    base.bounded_step(x) + base.scale2(x)
}

pub fn mid_gauge(v Int) base.Gauge
    requires v >= 0
{
    base.Gauge { val = v }
}
"#;

    let app_v1 = r#"
import base
import mid

pub fn check_scale(k Int) Int
    requires k >= 0 && k <= 20
    ensures result == k * 2
{
    base.scale2(k)
}

pub fn run_app(k Int) Int
    requires k >= 0 && k <= 20
    ensures result >= 1
{
    let g = mid.mid_gauge(k)
    let m = mid.mid_combine(k)
    m + g.val + check_scale(k)
}

pub fn main() Int {
    run_app(10)
}
"#;

    fs::write(base_dir.join("lib.taut"), base_v1).unwrap();
    fs::write(mid_dir.join("lib.taut"), mid_v1).unwrap();
    fs::write(app_dir.join("main.taut"), app_v1).unwrap();

    // 1. Cold check -> writes `.tautmeta` for all 3 packages (`meta=0/3 pkgs`, `cache=MISS`).
    let out1 = run_taut_cached(&tmp, &cache, &["check", "app/main.taut", "--profile-compile"]);
    let s1 = String::from_utf8_lossy(&out1.stdout);
    let e1 = String::from_utf8_lossy(&out1.stderr);
    assert!(
        out1.status.success(),
        "cold check must pass:\nstdout:\n{}\nstderr:\n{}",
        s1,
        e1
    );
    assert!(
        s1.contains("cache=MISS") && s1.contains("meta=0/3 pkgs"),
        "expected cold cache=MISS and meta=0/3 pkgs:\n{}",
        s1
    );
    let (l0_cold, l1_cold) =
        extract_proof_counts(&s1).expect("expected proof counts in cold output");
    assert!(l0_cold + l1_cold > 0, "expected non-zero proofs on cold check");

    let base_meta_path = find_pkg_meta_file(&cache, "base").expect("base .tautmeta persisted");
    let mid_meta_path = find_pkg_meta_file(&cache, "mid").expect("mid .tautmeta persisted");
    let app_meta_path = find_pkg_meta_file(&cache, "app").expect("app .tautmeta persisted");
    let base_meta_1 = taut_verify::read_pkg_meta_verified(&base_meta_path).expect("verify base meta");
    let mid_meta_1 = taut_verify::read_pkg_meta_verified(&mid_meta_path).expect("verify mid meta");
    let app_meta_1 = taut_verify::read_pkg_meta_verified(&app_meta_path).expect("verify app meta");
    fn find_upstream<'a>(
        m: &'a taut_verify::PackageMetaSummary,
        pkg_name: &str,
    ) -> Option<&'a String> {
        let suffix = format!("/{}", pkg_name);
        m.upstream_iface_digests
            .iter()
            .find(|(k, _)| k.as_str() == pkg_name || k.ends_with(&suffix))
            .map(|(_, v)| v)
    }
    assert_eq!(
        find_upstream(&mid_meta_1, "base"),
        Some(&base_meta_1.public_interface_digest),
        "mid .tautmeta must record base's exact public_interface_digest; keys={:?}",
        mid_meta_1.upstream_iface_digests.keys().collect::<Vec<_>>()
    );
    assert_eq!(
        find_upstream(&app_meta_1, "mid"),
        Some(&mid_meta_1.public_interface_digest),
        "app .tautmeta must record mid's exact public_interface_digest; keys={:?}",
        app_meta_1.upstream_iface_digests.keys().collect::<Vec<_>>()
    );

    // 2. Warm unchanged check -> hits `.tautmeta` for all 3 packages (`meta=3/3 pkgs`, `cache=HIT`),
    //    with 100% identical proof counts!
    let out2 = run_taut_cached(&tmp, &cache, &["check", "app/main.taut", "--profile-compile"]);
    let s2 = String::from_utf8_lossy(&out2.stdout);
    let e2 = String::from_utf8_lossy(&out2.stderr);
    assert!(
        out2.status.success(),
        "warm check must pass:\nstdout:\n{}\nstderr:\n{}",
        s2,
        e2
    );
    assert!(
        s2.contains("cache=HIT") && s2.contains("meta=3/3 pkgs"),
        "expected warm cache=HIT and meta=3/3 pkgs:\n{}",
        s2
    );
    let (l0_warm, l1_warm) =
        extract_proof_counts(&s2).expect("expected proof counts in warm output");
    assert_eq!(
        (l0_warm, l1_warm),
        (l0_cold, l1_cold),
        "warm .tautmeta hit must preserve exact proof counts"
    );

    // 3. Edit PRIVATE function body in `base` (valid edit) -> `base` re-verifies while
    //    `mid` + `app` HIT `.tautmeta` (`meta=2/3 pkgs` skipped!).
    let base_v2 = r#"
pub record Gauge {
    pub val Int where val >= 0
}

// Rewritten private body + brand-new private helper
fn private_tweak(x Int) Int
    requires x >= 0 && x <= 100
    ensures result >= 1 && result <= 150
{
    let boosted = x + 5
    boosted - 2
}

fn unused_private_math(n Int) Int {
    n * 7 + 11
}

pub fn bounded_step(x Int) Int
    requires x >= 0 && x <= 100
    ensures result >= 1 && result <= 200
{
    let v = private_tweak(x)
    if v >= 1 && v <= 200 { v } else { 1 }
}

pub pure fn scale2(x Int) Int
    requires x >= 0 && x <= 50
{
    x * 2
}
"#;
    fs::write(base_dir.join("lib.taut"), base_v2).unwrap();
    let out3 = run_taut_cached(&tmp, &cache, &["check", "app/main.taut", "--profile-compile"]);
    let s3 = String::from_utf8_lossy(&out3.stdout);
    let e3 = String::from_utf8_lossy(&out3.stderr);
    assert!(
        out3.status.success(),
        "valid private body edit must pass:\nstdout:\n{}\nstderr:\n{}",
        s3,
        e3
    );
    assert!(
        s3.contains("cache=MISS") && s3.contains("meta=2/3 pkgs"),
        "private edit in base must skip mid+app via .tautmeta (`meta=2/3 pkgs`):\n{}",
        s3
    );
    let base_meta_2 = taut_verify::read_pkg_meta_verified(&base_meta_path).expect("base meta v2");
    assert_ne!(
        base_meta_2.source_digest, base_meta_1.source_digest,
        "private edit MUST update base source_digest"
    );
    assert_eq!(
        base_meta_2.public_interface_digest, base_meta_1.public_interface_digest,
        "private edit MUST preserve base public_interface_digest"
    );

    // 4. Edit PRIVATE function body in `base` introducing a real contract/bounds bug -> MUST FAIL CLOSED!
    let base_buggy_priv = base_v1.replace("x + 1", "x - 50");
    fs::write(base_dir.join("lib.taut"), &base_buggy_priv).unwrap();
    let out4 = run_taut_cached(&tmp, &cache, &["check", "app/main.taut"]);
    assert!(
        !out4.status.success(),
        "broken private body in base MUST fail closed!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out4.stdout),
        String::from_utf8_lossy(&out4.stderr)
    );

    // 5. Restore valid `base`, then weaken PUBLIC `ensures` contract in `base` ->
    //    `public_interface_digest(base)` changes -> `mid` + `app` invalidate & FAIL CLOSED!
    let base_weak_pub = base_v1.replace(
        "ensures result >= 1 && result <= 200",
        "ensures result >= -50 && result <= 200",
    );
    fs::write(base_dir.join("lib.taut"), &base_weak_pub).unwrap();
    let out5 = run_taut_cached(&tmp, &cache, &["check", "app/main.taut"]);
    assert!(
        !out5.status.success(),
        "weakening public ensures contract in base MUST invalidate mid+app and fail closed!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out5.stdout),
        String::from_utf8_lossy(&out5.stderr)
    );

    // 6. Edit `pub pure` body in `base` (`x * 2` -> `x * 3`) -> invalidates `mid` + `app` -> FAILS CLOSED!
    let base_bad_pure = base_v1.replace("x * 2", "x * 3");
    fs::write(base_dir.join("lib.taut"), &base_bad_pure).unwrap();
    let out6 = run_taut_cached(&tmp, &cache, &["check", "app/main.taut"]);
    assert!(
        !out6.status.success(),
        "changing pub pure body in base MUST invalidate app and fail closed!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out6.stdout),
        String::from_utf8_lossy(&out6.stderr)
    );

    // 7. Restore valid `base_v1`, re-warm (`meta=3/3 pkgs`), then tamper 1 byte in `mid`'s `.tautmeta`!
    fs::write(base_dir.join("lib.taut"), base_v1).unwrap();
    let warm_restore_1 = run_taut_cached(&tmp, &cache, &["check", "app/main.taut"]);
    assert!(warm_restore_1.status.success());
    let warm_restore_2 = run_taut_cached(&tmp, &cache, &["check", "app/main.taut"]);
    let sr2 = String::from_utf8_lossy(&warm_restore_2.stdout);
    assert!(
        warm_restore_2.status.success() && sr2.contains("meta=3/3 pkgs"),
        "expected restored warm meta=3/3 pkgs:\n{}",
        sr2
    );

    // Flip 1 byte in `mid`'s `.tautmeta` payload -> SHA-256 mismatch!
    let mut mid_bytes = fs::read(&mid_meta_path).expect("read mid .tautmeta");
    let last_idx = mid_bytes.len() - 1;
    mid_bytes[last_idx] ^= 0x01;
    fs::write(&mid_meta_path, &mid_bytes).expect("write tampered mid .tautmeta");
    assert!(
        taut_verify::read_pkg_meta_verified(&mid_meta_path)
            .unwrap_err()
            .contains("SHA-256 mismatch"),
        "tampered mid .tautmeta must fail SHA-256 verification"
    );

    // `taut check` must transparently detect tampered `mid`, re-verify `mid` (`meta=2/3 pkgs`),
    // heal `mid`'s `.tautmeta`, and then hit `meta=3/3 pkgs` on the following check!
    let out7 = run_taut_cached(&tmp, &cache, &["check", "app/main.taut", "--profile-compile"]);
    let s7 = String::from_utf8_lossy(&out7.stdout);
    assert!(
        out7.status.success() && s7.contains("cache=MISS") && s7.contains("meta=2/3 pkgs"),
        "tampered mid .tautmeta must miss & re-verify (`meta=2/3 pkgs`):\nstdout:\n{}\nstderr:\n{}",
        s7,
        String::from_utf8_lossy(&out7.stderr)
    );
    assert!(
        taut_verify::read_pkg_meta_verified(&mid_meta_path).is_ok(),
        "passing re-verification should heal tampered mid .tautmeta"
    );
    let out7b = run_taut_cached(&tmp, &cache, &["check", "app/main.taut"]);
    let s7b = String::from_utf8_lossy(&out7b.stdout);
    assert!(
        out7b.status.success() && s7b.contains("cache=HIT") && s7b.contains("meta=3/3 pkgs"),
        "healed mid .tautmeta should hit meta=3/3 pkgs:\n{}",
        s7b
    );

    // 8. `--no-meta-cache` and `TAUT_NO_META_CACHE=1` cleanly bypass `.tautmeta`.
    let out8 = run_taut_cached(&tmp, &cache, &["check", "app/main.taut", "--no-meta-cache"]);
    let s8 = String::from_utf8_lossy(&out8.stdout);
    assert!(
        out8.status.success() && !s8.contains("meta="),
        "--no-meta-cache must bypass .tautmeta:\n{}",
        s8
    );
    let out9 = Command::new(taut_bin())
        .current_dir(&tmp)
        .env("TAUT_CACHE_DIR", &cache)
        .env_remove("TAUT_NO_CACHE")
        .env_remove("TAUT_NO_DISK_CACHE")
        .env("TAUT_NO_META_CACHE", "1")
        .args(["check", "app/main.taut"])
        .output()
        .expect("run with TAUT_NO_META_CACHE=1");
    let s9 = String::from_utf8_lossy(&out9.stdout);
    assert!(
        out9.status.success() && !s9.contains("meta="),
        "TAUT_NO_META_CACHE=1 must bypass .tautmeta:\n{}",
        s9
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn wave8c_checkfree_isolation_and_no_cache_hermeticity() {
    let tmp = unique_tmp("checkfree_ov");
    let cache = tmp.join("cache");
    let src = r#"
pub fn unchecked_sum(a Int, b Int) Int {
    a + b
}
"#;
    let f = tmp.join("ov.taut");
    fs::write(&f, src).unwrap();

    // 1. Default mode PASS -> caches `.tautmeta`.
    let c1 = run_taut_cached(&tmp, &cache, &["check", "ov.taut"]);
    let s1 = String::from_utf8_lossy(&c1.stdout);
    assert!(
        c1.status.success() && s1.contains("meta=0/1 pkgs"),
        "default mode cold check must pass:\n{}",
        s1
    );

    // 2. Warm default mode hits `.tautmeta`.
    let c2 = run_taut_cached(&tmp, &cache, &["check", "ov.taut"]);
    let s2 = String::from_utf8_lossy(&c2.stdout);
    assert!(
        c2.status.success() && s2.contains("meta=1/1 pkgs") && s2.contains("cache=HIT"),
        "default mode warm check must hit meta=1/1 pkgs:\n{}",
        s2
    );

    // 3. Adding `@verify.checkfree` MUST invalidate `.tautmeta` and FAIL CLOSED with E0622!
    fs::write(
        &f,
        "import std.verify\n@verify.checkfree\npub fn unchecked_sum(a Int, b Int) Int {\n    a + b\n}\n",
    )
    .unwrap();
    let c3 = run_taut_cached(&tmp, &cache, &["check", "ov.taut"]);
    assert!(
        !c3.status.success() && String::from_utf8_lossy(&c3.stderr).contains("E0622"),
        "@verify.checkfree must invalidate .tautmeta and fail closed with E0622 on unbounded a + b!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&c3.stdout),
        String::from_utf8_lossy(&c3.stderr)
    );
    fs::write(&f, src).unwrap();

    // 4. `TAUT_NO_CACHE=1 TAUT_NO_DISK_CACHE=1` bypasses `.tautmeta` completely.
    let c4 = Command::new(taut_bin())
        .current_dir(&tmp)
        .env("TAUT_CACHE_DIR", &cache)
        .env("TAUT_NO_CACHE", "1")
        .env("TAUT_NO_DISK_CACHE", "1")
        .args(["check", "ov.taut"])
        .output()
        .expect("run hermetic no-cache check");
    let s4 = String::from_utf8_lossy(&c4.stdout);
    assert!(
        c4.status.success() && s4.contains("cache=MISS") && !s4.contains("meta="),
        "TAUT_NO_CACHE=1 TAUT_NO_DISK_CACHE=1 must bypass .tautmeta:\n{}",
        s4
    );

    let _ = fs::remove_dir_all(&tmp);
}
