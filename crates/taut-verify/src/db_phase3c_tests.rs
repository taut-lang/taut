use super::*;
use crate::checker::{CheckConfig, check_program_with_config};
use std::sync::Mutex;

static ENV_TEST_LOCK: Mutex<()> = Mutex::new(());

struct CacheEnvGuard {
    prev_dir: Option<std::ffi::OsString>,
    prev_no_cache: Option<std::ffi::OsString>,
    prev_no_disk: Option<std::ffi::OsString>,
    prev_no_meta: Option<std::ffi::OsString>,
}

impl CacheEnvGuard {
    fn isolated(cache_dir: &std::path::Path) -> Self {
        let g = Self {
            prev_dir: std::env::var_os("TAUT_CACHE_DIR"),
            prev_no_cache: std::env::var_os("TAUT_NO_CACHE"),
            prev_no_disk: std::env::var_os("TAUT_NO_DISK_CACHE"),
            prev_no_meta: std::env::var_os("TAUT_NO_META_CACHE"),
        };
        unsafe {
            std::env::set_var("TAUT_CACHE_DIR", cache_dir);
            std::env::remove_var("TAUT_NO_CACHE");
            std::env::remove_var("TAUT_NO_DISK_CACHE");
            std::env::remove_var("TAUT_NO_META_CACHE");
        }
        clear_fn_mem_cache();
        g
    }
}

impl Drop for CacheEnvGuard {
    fn drop(&mut self) {
        unsafe {
            match &self.prev_dir {
                Some(v) => std::env::set_var("TAUT_CACHE_DIR", v),
                None => std::env::remove_var("TAUT_CACHE_DIR"),
            }
            match &self.prev_no_cache {
                Some(v) => std::env::set_var("TAUT_NO_CACHE", v),
                None => std::env::remove_var("TAUT_NO_CACHE"),
            }
            match &self.prev_no_disk {
                Some(v) => std::env::set_var("TAUT_NO_DISK_CACHE", v),
                None => std::env::remove_var("TAUT_NO_DISK_CACHE"),
            }
            match &self.prev_no_meta {
                Some(v) => std::env::set_var("TAUT_NO_META_CACHE", v),
                None => std::env::remove_var("TAUT_NO_META_CACHE"),
            }
        }
        clear_fn_mem_cache();
    }
}

#[test]
fn phase3c_impure_diagnostic_string_edit_invalidates_only_edited_fn_and_reanchors_spans() {
    let _lock = ENV_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let uniq = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let ws = std::env::temp_dir().join(format!(
        "taut_phase3c_zero_unrelated_{}_{}",
        std::process::id(),
        uniq
    ));
    let core_dir = ws.join("core");
    let kernel_dir = ws.join("kernel");
    let cache_dir = ws.join("cache");
    for d in [&core_dir, &kernel_dir, &cache_dir] {
        std::fs::create_dir_all(d).unwrap();
    }
    std::fs::write(
        ws.join("taut.toml"),
        "[package]\nname = \"phase3c_demo\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    std::fs::write(
        core_dir.join("core.taut"),
        r#"import std.mem

@mem.no_heap
pub pure fn clamp_page(x Int) Int
    requires x >= 0 && x <= 1024
    ensures result >= 0 && result <= 64
{
    if x > 64 { 64 } else { x }
}

@mem.no_heap
pub pure fn phase1_inferred_double(x Int) Int {
    if x >= 0 && x <= 10 { x + x } else { 0 }
}
"#,
    )
    .unwrap();
    std::fs::write(
        kernel_dir.join("helper.taut"),
        r#"import core
import std.mem

pub pure fn helper_a(x Int) Int
    requires x >= 0 && x <= 100
    ensures result >= 0
{
    core.clamp_page(x) + 1
}

@mem.no_heap
pub fn helper_b(n Int) Int
    requires n >= 0 && n <= 10
    ensures result >= 0
{
    core.phase1_inferred_double(n) + 1
}
"#,
    )
    .unwrap();

    let boot_v1 = r#"import core
import std.mem

pub const KERNEL_CAP Int = core.clamp_page(32)

pub fn above_boot(x Int) Int
    requires x >= 0 && x <= 100
    ensures result >= 1
{
    helper_a(x)
}

pub fn boot_main(x Int) Int
    requires x >= 0 && x <= 10
    ensures result >= 0
{
    let msg = "[BOOT] arch="
    print(msg)
    helper_b(x)
}

@mem.no_heap
pub fn below_boot(x Int) Int
    requires x >= 0 && x <= 100
    ensures result >= 1
{
    let v = core.clamp_page(x)
    v + 1
}

pub fn caller_of_boot_main(x Int) Int
    requires x >= 0 && x <= 10
    ensures result >= 0
{
    boot_main(x)
}
"#;
    // Grow string literal AND add 2 extra lines inside `boot_main`!
    // Every function ABOVE and BELOW `boot_main`, plus `caller_of_boot_main`, plus sibling
    // `helper.taut` functions MUST HIT cache (ONLY `boot_main` misses = 1 miss total!).
    let boot_v2 = boot_v1.replace(
        "let msg = \"[BOOT] arch=\"\n    print(msg)",
        "let msg = \"[BOOT] phase3c_extended_arch_banner=\"\n    // extra line 1\n    // extra line 2\n    print(msg)",
    );

    let _guard = CacheEnvGuard::isolated(&cache_dir);
    let boot_path = kernel_dir.join("boot.taut");
    std::fs::write(&boot_path, boot_v1).unwrap();

    let load = || {
        taut_pkg::load_package_with_overlays(
            &boot_path,
            taut_pkg::LoadMode::Production,
            &BTreeMap::new(),
            &BTreeMap::new(),
        )
        .expect("load phase3c workspace")
    };

    // 1. Cold CLI check (populates `.tautmeta` + `fn_cache`).
    let p1 = load();
    reset_fn_cache_stats();
    let r1 = check_program_with_config(&p1, CheckConfig::for_cli_with_meta(true, true));
    assert!(r1.ok, "cold check failed: {:?}", r1.diagnostics);

    // 2. 1-line diagnostic string edit (+2 lines, longer byte offset!) in `boot_main`:
    //    MUST hit `.tautmeta` on `core`, hit `fn_cache` on every unchanged fn in `kernel`,
    //    and have EXACTLY 1 miss (`boot_main` only)!
    std::fs::write(&boot_path, &boot_v2).unwrap();
    let p2 = load();
    reset_fn_cache_stats();
    let r2 = check_program_with_config(&p2, CheckConfig::for_cli_with_meta(true, true));
    let (hits2, misses2) = fn_cache_stats();
    assert!(r2.ok, "edited check failed: {:?}", r2.diagnostics);
    assert_eq!(
        misses2, 1,
        "1-line impure diagnostic string edit must invalidate ONLY `boot_main` (expected 1 miss, got hits={}, misses={})",
        hits2, misses2
    );

    // 3. Re-anchored proof line numbers for functions BELOW `boot_main` must match a fresh
    //    uncached verification pass bit-for-bit!
    let mut fresh_cfg = CheckConfig::for_cli();
    fresh_cfg.bypass_fn_cache = true;
    let r2_fresh = check_program_with_config(&p2, fresh_cfg);
    assert!(r2_fresh.ok);

    let below_lines_cached: BTreeSet<usize> = r2
        .proofs
        .iter()
        .filter(|p| {
            p.id.fn_name.ends_with("below_boot") || p.id.fn_name.ends_with("caller_of_boot_main")
        })
        .map(|p| p.span.line)
        .collect();
    let below_lines_fresh: BTreeSet<usize> = r2_fresh
        .proofs
        .iter()
        .filter(|p| {
            p.id.fn_name.ends_with("below_boot") || p.id.fn_name.ends_with("caller_of_boot_main")
        })
        .map(|p| p.span.line)
        .collect();
    assert!(
        !below_lines_cached.is_empty(),
        "expected proofs on below_boot / caller_of_boot_main"
    );
    assert_eq!(
        below_lines_cached, below_lines_fresh,
        "span-relative cache re-anchoring must reproduce exact shifted line numbers"
    );

    let _ = std::fs::remove_dir_all(&ws);
}

#[test]
fn phase3c_callee_contract_modifies_purity_and_pure_body_soundness_matrix() {
    let _lock = ENV_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let uniq = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let cache_dir = std::env::temp_dir().join(format!(
        "taut_phase3c_soundness_{}_{}",
        std::process::id(),
        uniq
    ));
    let _guard = CacheEnvGuard::isolated(&cache_dir);

    let base_src = r#"
pub record Counter {
    val Int
}

pub fn impure_bump(inout c Counter, x Int) Int
    requires x >= 0 && x <= 50
    ensures result >= 1
{
    let tag = "ok_v1"
    print(tag)
    x + 1
}

fn priv_pure_inc(x Int) Int {
    x + 1
}

pub pure fn explicit_pure_add(x Int) Int
    requires x >= 0 && x <= 50
{
    x + 2
}

pub fn caller_of_impure(x Int) Int
    requires x >= 0 && x <= 50
    ensures result >= 1
{
    var c = Counter { val = 10 }
    let r = impure_bump(c, x)
    if c.val == 10 { r } else { 0 }
}

pub fn caller_of_priv_pure(x Int) Int
    requires x >= 0 && x <= 50
    ensures result == x + 1
{
    priv_pure_inc(x)
}

pub fn caller_of_explicit_pure(x Int) Int
    requires x >= 0 && x <= 50
    ensures result == x + 2
{
    explicit_pure_add(x)
}

pub fn unrelated_worker(a Int) Int
    requires a >= 0 && a <= 10
    ensures result >= 0
{
    a + 5
}
"#;

    let check_cli = |src: &str| {
        let p = parse(src).expect("parse soundness fixture");
        reset_fn_cache_stats();
        let rep = check_program_with_config(&p, CheckConfig::for_cli());
        let stats = fn_cache_stats();
        (rep, stats)
    };

    // Warm baseline.
    let (r_base, _) = check_cli(base_src);
    assert!(r_base.ok, "base failed: {:?}", r_base.diagnostics);

    // 1. Editing diagnostic string in `impure_bump` (longer string + extra line):
    //    ONLY `impure_bump` misses (1 miss), `caller_of_impure` and `unrelated_worker` HIT!
    let edit_diag = base_src.replace(
        "let tag = \"ok_v1\"",
        "let tag = \"ok_v2_longer_diagnostic\"\n    // extra line",
    );
    assert_ne!(edit_diag, base_src);
    let (r_diag, (h_diag, m_diag)) = check_cli(&edit_diag);
    assert!(r_diag.ok, "diag edit failed: {:?}", r_diag.diagnostics);
    assert_eq!(
        m_diag, 1,
        "impure diagnostic string edit must miss ONLY impure_bump (hits={}, misses={})",
        h_diag, m_diag
    );

    // 2. Weakening `impure_bump` `ensures` (`result >= 1` -> `result >= 0`):
    //    MUST invalidate `caller_of_impure` and FAIL CLOSED with V1004, while `unrelated_worker` HITS!
    let edit_ens = base_src.replace(
        "pub fn impure_bump(inout c Counter, x Int) Int\n    requires x >= 0 && x <= 50\n    ensures result >= 1",
        "pub fn impure_bump(inout c Counter, x Int) Int\n    requires x >= 0 && x <= 50\n    ensures result >= 0",
    );
    assert_ne!(edit_ens, base_src);
    let (r_ens, (h_ens, _)) = check_cli(&edit_ens);
    assert!(
        !r_ens.ok && r_ens.diagnostics.iter().any(|d| d.code == "V1004"),
        "weakening callee ensures MUST fail closed caller_of_impure with V1004, got: {:?}",
        r_ens.diagnostics
    );
    assert!(h_ens >= 4, "unrelated functions must still hit cache on callee ensures edit (hits={})", h_ens);

    // 3. Strengthening `impure_bump` `requires` (`x >= 0` -> `x >= 10`):
    //    MUST invalidate `caller_of_impure` and FAIL CLOSED with E0440!
    let edit_req = base_src.replace(
        "pub fn impure_bump(inout c Counter, x Int) Int\n    requires x >= 0 && x <= 50",
        "pub fn impure_bump(inout c Counter, x Int) Int\n    requires x >= 10 && x <= 50",
    );
    assert_ne!(edit_req, base_src);
    let (r_req, _) = check_cli(&edit_req);
    assert!(
        !r_req.ok && r_req.diagnostics.iter().any(|d| d.code == "E0440"),
        "strengthening callee requires MUST fail closed caller_of_impure with E0440, got: {:?}",
        r_req.diagnostics
    );

    // 4. Changing `impure_bump` `modifies` frame (`c.val = 99` inside body!):
    //    Previously `c.val == 10` held across `impure_bump(inout c, x)` because `impure_bump`
    //    did not modify `c.val`; mutating `c.val` MUST invalidate `caller_of_impure` and FAIL CLOSED!
    let edit_mod = base_src.replace(
        "print(tag)\n    x + 1",
        "print(tag)\n    c.val = 99\n    x + 1",
    );
    assert_ne!(edit_mod, base_src);
    let (r_mod, _) = check_cli(&edit_mod);
    assert!(
        !r_mod.ok && r_mod.diagnostics.iter().any(|d| d.code == "V1004"),
        "mutating inout field in callee body changes `modifies` frame and MUST fail closed caller_of_impure, got: {:?}",
        r_mod.diagnostics
    );

    // 5. Editing private inferred-pure helper `priv_pure_inc` (`x + 1` -> `x + 2`):
    //    MUST invalidate `caller_of_priv_pure` and FAIL CLOSED with V1004!
    let edit_priv_pure = base_src.replace(
        "fn priv_pure_inc(x Int) Int {\n    x + 1\n}",
        "fn priv_pure_inc(x Int) Int {\n    x + 2\n}",
    );
    assert_ne!(edit_priv_pure, base_src);
    let (r_pp, _) = check_cli(&edit_priv_pure);
    assert!(
        !r_pp.ok && r_pp.diagnostics.iter().any(|d| d.code == "V1004"),
        "editing inferred-pure helper body MUST fail closed caller_of_priv_pure with V1004, got: {:?}",
        r_pp.diagnostics
    );

    // 6. Editing explicit `pub pure fn explicit_pure_add` (`x + 2` -> `x + 3`):
    //    MUST invalidate `caller_of_explicit_pure` and FAIL CLOSED with V1004!
    let edit_exp_pure = base_src.replace(
        "pub pure fn explicit_pure_add(x Int) Int\n    requires x >= 0 && x <= 50\n{\n    x + 2\n}",
        "pub pure fn explicit_pure_add(x Int) Int\n    requires x >= 0 && x <= 50\n{\n    x + 3\n}",
    );
    assert_ne!(edit_exp_pure, base_src);
    let (r_ep, _) = check_cli(&edit_exp_pure);
    assert!(
        !r_ep.ok && r_ep.diagnostics.iter().any(|d| d.code == "V1004"),
        "editing pure callee body MUST fail closed caller_of_explicit_pure with V1004, got: {:?}",
        r_ep.diagnostics
    );

    // 7. Turning inferred-pure `priv_pure_inc` impure via side-effecting `print`:
    //    MUST invalidate `caller_of_priv_pure` (eff_pure flips true -> false) and FAIL CLOSED!
    let edit_purity = base_src.replace(
        "fn priv_pure_inc(x Int) Int {\n    x + 1\n}",
        "fn priv_pure_inc(x Int) Int {\n    print(\"side\")\n    x + 1\n}",
    );
    assert_ne!(edit_purity, base_src);
    let (r_pur, _) = check_cli(&edit_purity);
    assert!(
        !r_pur.ok && r_pur.diagnostics.iter().any(|d| d.code == "V1004"),
        "turning inferred-pure callee impure MUST fail closed caller_of_priv_pure with V1004, got: {:?}",
        r_pur.diagnostics
    );

    // 8. Changing `impure_bump` return type (`Int` -> `Int32`):
    //    MUST invalidate `caller_of_impure` and FAIL CLOSED with E0205!
    let edit_ret = base_src.replace(
        "pub fn impure_bump(inout c Counter, x Int) Int\n    requires x >= 0 && x <= 50\n    ensures result >= 1\n{\n    let tag = \"ok_v1\"\n    print(tag)\n    x + 1\n}",
        "pub fn impure_bump(inout c Counter, x Int) Int32\n    requires x >= 0 && x <= 50\n    ensures result >= 1i32\n{\n    let tag = \"ok_v1\"\n    print(tag)\n    1i32\n}",
    );
    assert_ne!(edit_ret, base_src);
    let (r_ret, _) = check_cli(&edit_ret);
    assert!(
        !r_ret.ok && r_ret.diagnostics.iter().any(|d| d.code == "E0205"),
        "changing callee return type MUST fail closed caller_of_impure with E0205, got: {:?}",
        r_ret.diagnostics
    );

    let _ = std::fs::remove_dir_all(&cache_dir);
}

#[test]
fn phase3c_verify_opaque_reveal_soundness_and_non_reveal_isolation() {
    let _lock = ENV_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let uniq = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let cache_dir = std::env::temp_dir().join(format!(
        "taut_phase3c_opaque_{}_{}",
        std::process::id(),
        uniq
    ));
    let _guard = CacheEnvGuard::isolated(&cache_dir);

    let src_v1 = r#"
import std.verify

@verify.opaque
pub pure fn secret_step(x Int) Int
    requires x >= 0 && x <= 10
    ensures result >= 1
{
    x + 1
}

pub fn uses_reveal(x Int) Int
    requires x >= 0 && x <= 10
{
    assert secret_step(x) == x + 1 by {
        reveal(secret_step)
    }
    secret_step(x)
}

pub fn no_reveal_caller(x Int) Int
    requires x >= 0 && x <= 10
    ensures result >= 1
{
    secret_step(x)
}
"#;
    let src_v2 = src_v1.replace("{\n    x + 1\n}", "{\n    x + 2\n}");

    let p1 = parse(src_v1).unwrap();
    let p2 = parse(&src_v2).unwrap();
    let r1 = check_program_with_config(&p1, CheckConfig::for_cli());
    assert!(r1.ok, "opaque v1 failed: {:?}", r1.diagnostics);

    // Editing `@verify.opaque` body MUST invalidate `uses_reveal` (fail closed!) while
    // `no_reveal_caller` keeps its cache key and HITS!
    let env1 = compute_fn_env_index(&p1, &BTreeMap::new());
    let env2 = compute_fn_env_index(&p2, &BTreeMap::new());
    fn find_fn<'a>(p: &'a Program, name: &str) -> &'a Item {
        p.items
            .iter()
            .find(|it| matches!(it, Item::Fn(f) if f.name == name))
            .unwrap()
    }
    assert_eq!(
        compute_fn_item_key_with_opts(&env1, find_fn(&p1, "no_reveal_caller"), &p1, false),
        compute_fn_item_key_with_opts(&env2, find_fn(&p2, "no_reveal_caller"), &p2, false),
        "non-reveal caller of @verify.opaque fn must NOT invalidate when opaque body changes"
    );
    assert_ne!(
        compute_fn_item_key_with_opts(&env1, find_fn(&p1, "uses_reveal"), &p1, false),
        compute_fn_item_key_with_opts(&env2, find_fn(&p2, "uses_reveal"), &p2, false),
        "reveal(...) caller of @verify.opaque fn MUST invalidate when opaque body changes"
    );

    let r2 = check_program_with_config(&p2, CheckConfig::for_cli());
    assert!(
        !r2.ok,
        "editing revealed @verify.opaque body MUST fail closed `assert secret_step(x) == x + 1`!"
    );

    let _ = std::fs::remove_dir_all(&cache_dir);
}
