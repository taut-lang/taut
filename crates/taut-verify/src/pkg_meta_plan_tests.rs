    use super::*;
    use crate::checker::check_program_cli_with_meta;

    static CACHE_ENV_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

    struct CacheEnvGuard {
        _lock: std::sync::MutexGuard<'static, ()>,
        prev_cache_dir: Option<std::ffi::OsString>,
        prev_no_cache: Option<std::ffi::OsString>,
        prev_no_disk: Option<std::ffi::OsString>,
        prev_no_meta: Option<std::ffi::OsString>,
    }

    impl CacheEnvGuard {
        fn enable_isolated(cache_dir: &Path) -> Self {
            let lock = CACHE_ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
            let g = Self {
                _lock: lock,
                prev_cache_dir: std::env::var_os("TAUT_CACHE_DIR"),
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
            g
        }
    }

    impl Drop for CacheEnvGuard {
        fn drop(&mut self) {
            unsafe {
                match &self.prev_cache_dir {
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
        }
    }

    #[test]
    fn pkg_meta_plan_three_pkg_dag_private_edit_pub_invalidation_and_tamper_unit() {
        let tmp = std::env::temp_dir().join(format!(
            "taut_pkg_meta_plan_unit_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp);
        let cache = tmp.join("cache");
        let base_dir = tmp.join("base");
        let mid_dir = tmp.join("mid");
        let app_dir = tmp.join("app");
        std::fs::create_dir_all(&base_dir).unwrap();
        std::fs::create_dir_all(&mid_dir).unwrap();
        std::fs::create_dir_all(&app_dir).unwrap();
        std::fs::write(
            tmp.join("taut.toml"),
            "[package]\nname = \"plan_ws\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();

        let base_v1 = r#"
fn priv_add(x Int) Int
    requires x >= 0 && x <= 100
    ensures result >= 1
{
    x + 1
}

pub fn step(x Int) Int
    requires x >= 0 && x <= 100
    ensures result >= 1
{
    priv_add(x)
}

pub pure fn dbl(x Int) Int
    requires x >= 0 && x <= 50
{
    x * 2
}
"#;
        let mid_src = r#"
import base
pub fn mid_fn(x Int) Int
    requires x >= 0 && x <= 40
    ensures result >= 1
{
    base.step(x) + base.dbl(x)
}
"#;
        let app_src = r#"
import base
import mid
pub fn main() Int {
    let v = mid.mid_fn(10)
    assert v >= 1
    assert base.dbl(10) == 20
    v
}
"#;
        std::fs::write(base_dir.join("lib.taut"), base_v1).unwrap();
        std::fs::write(mid_dir.join("lib.taut"), mid_src).unwrap();
        std::fs::write(app_dir.join("main.taut"), app_src).unwrap();

        let _guard = CacheEnvGuard::enable_isolated(&cache);

        // 1. Cold check: 0/3 hits.
        let p1 = taut_pkg::load_program_with_imports(&app_dir.join("main.taut")).unwrap();
        let r1 = check_program_cli_with_meta(&p1, true, true);
        assert!(r1.ok, "cold check failed: {:?}", r1.diagnostics);
        assert_eq!(r1.meta_stats.user_pkg_hits, 0);
        assert_eq!(r1.meta_stats.user_pkg_total, 3);
        assert!(!r1.meta_stats.all_packages_hit);

        // 2. Warm check: 3/3 hits, exact same proof count.
        let p2 = taut_pkg::load_program_with_imports(&app_dir.join("main.taut")).unwrap();
        let r2 = check_program_cli_with_meta(&p2, true, true);
        assert!(r2.ok);
        assert_eq!(r2.meta_stats.user_pkg_hits, 3);
        assert_eq!(r2.meta_stats.user_pkg_total, 3);
        assert!(r2.meta_stats.all_packages_hit);
        assert_eq!(r2.proofs.len(), r1.proofs.len());
        assert_eq!(r2.summary.l0_fast_proofs, r1.summary.l0_fast_proofs);
        assert_eq!(r2.summary.l1_smt_proofs, r1.summary.l1_smt_proofs);

        // 3. Valid private body edit in `base`: 2/3 hits (`mid` + `app` skipped!).
        let base_v2 = base_v1.replace("x + 1", "x + 2");
        std::fs::write(base_dir.join("lib.taut"), &base_v2).unwrap();
        let p3 = taut_pkg::load_program_with_imports(&app_dir.join("main.taut")).unwrap();
        let r3 = check_program_cli_with_meta(&p3, true, true);
        assert!(r3.ok, "private edit failed: {:?}", r3.diagnostics);
        assert_eq!(r3.meta_stats.user_pkg_hits, 2);
        assert_eq!(r3.meta_stats.user_pkg_total, 3);

        // 4. Buggy private body edit in `base`: FAILS CLOSED!
        let base_bug = base_v1.replace("x + 1", "x - 10");
        std::fs::write(base_dir.join("lib.taut"), &base_bug).unwrap();
        let p4 = taut_pkg::load_program_with_imports(&app_dir.join("main.taut")).unwrap();
        let r4 = check_program_cli_with_meta(&p4, true, true);
        assert!(!r4.ok, "broken private body in base MUST fail closed");

        // 5. Public `ensures` edit in `base`: invalidates `mid` + `app` (0/3 hits) & fails closed!
        let base_weak = base_v1.replace("ensures result >= 1\n{\n    priv_add(x)", "ensures result >= -20\n{\n    priv_add(x)");
        std::fs::write(base_dir.join("lib.taut"), &base_weak).unwrap();
        let p5 = taut_pkg::load_program_with_imports(&app_dir.join("main.taut")).unwrap();
        let r5 = check_program_cli_with_meta(&p5, true, true);
        assert!(!r5.ok, "weakened public ensures in base MUST invalidate mid+app");
        assert_eq!(r5.meta_stats.user_pkg_hits, 0);

        // 6. Restore valid `base`, warm up, tamper 1 byte in `mid` `.tautmeta` -> tampered_count == 1!
        std::fs::write(base_dir.join("lib.taut"), base_v1).unwrap();
        let p6 = taut_pkg::load_program_with_imports(&app_dir.join("main.taut")).unwrap();
        assert!(check_program_cli_with_meta(&p6, true, true).ok);
        let meta_dir = cache.join(format!("pkg_meta_v{}", PKG_META_FORMAT_VERSION));
        let mid_meta = std::fs::read_dir(&meta_dir)
            .unwrap()
            .flatten()
            .map(|e| e.path())
            .find(|p| {
                p.file_name()
                    .and_then(|s| s.to_str())
                    .is_some_and(|n| n.starts_with("mid__") && n.ends_with(".tautmeta"))
            })
            .expect("mid .tautmeta file");
        let mut raw = std::fs::read(&mid_meta).unwrap();
        let last = raw.len() - 1;
        raw[last] ^= 0x01;
        std::fs::write(&mid_meta, &raw).unwrap();

        let p7 = taut_pkg::load_program_with_imports(&app_dir.join("main.taut")).unwrap();
        let r7 = check_program_cli_with_meta(&p7, true, true);
        assert!(r7.ok);
        assert_eq!(r7.meta_stats.tampered_count, 1);
        assert_eq!(r7.meta_stats.user_pkg_hits, 2);

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn pkg_meta_plan_study12_imperative_pub_pure_private_helper_isolated_and_fail_closed() {
        let tmp = std::env::temp_dir().join(format!(
            "taut_pkg_meta_study12_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp);
        let cache = tmp.join("cache");
        let a_dir = tmp.join("codegen_a");
        let b_dir = tmp.join("consumer_b");
        std::fs::create_dir_all(&a_dir).unwrap();
        std::fs::create_dir_all(&b_dir).unwrap();
        std::fs::write(
            tmp.join("taut.toml"),
            "[package]\nname = \"study12_ws\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();

        let a_v1 = r#"
pub record CompiledOut {
    pub total Int
}

// Private helper called ONLY from imperative `pub pure fn compile_pass` (Study §12 pattern).
pure fn slot_disp(slot Int) Int
    requires slot >= 0 && slot <= 100
{
    56 + slot * 16
}

pure fn emit_step(inout acc Int, slot Int)
    requires slot >= 0 && slot <= 100
{
    acc = acc + slot_disp(slot)
}

// Imperative `pub pure fn` returning a `Record` with `var`/`while`/`inout` helper calls:
// never unfolded or Phase-1 summarized for downstream packages.
pub pure fn compile_pass(n Int) CompiledOut
    requires n >= 0 && n <= 10
{
    var acc = 0
    var i = 0
    while i < n {
        emit_step(acc, i)
        i += 1
    }
    CompiledOut { total = acc }
}

// Private pure helper transitively called by unfoldable `pub pure fn scale2`: MUST stay in iface!
fn priv_scale(x Int) Int {
    x * 2
}

pub pure fn scale2(x Int) Int
    requires x >= 0 && x <= 100
{
    priv_scale(x)
}

// Generic `pub fn`: body instantiated downstream -> MUST stay in iface!
pub fn gen_tag[T](x Int, _v T) Int
    requires x >= 0 && x <= 100
    ensures result >= 1
{
    x + 1
}

// Unannotated loop-based `pub pure fn` returning `Int`: Phase-1 infers `result >= 0` -> MUST stay in iface!
pub pure fn count_up(n Int) Int
    requires n >= 0 && n <= 10
{
    var acc = 0
    var i = 0
    while i < n {
        acc += 1
        i += 1
    }
    acc
}
"#;

        let b_src = r#"
import codegen_a

pub fn check_scale() Int
    ensures result == 10
{
    codegen_a.scale2(5)
}

pub fn check_count() Int
    ensures result >= 0
{
    codegen_a.count_up(3)
}

pub fn main() Int {
    let out = codegen_a.compile_pass(3)
    let g = codegen_a.gen_tag[Int](4, 99)
    out.total + g + check_scale() + check_count()
}
"#;

        std::fs::write(a_dir.join("lib.taut"), a_v1).unwrap();
        std::fs::write(b_dir.join("main.taut"), b_src).unwrap();

        let _guard = CacheEnvGuard::enable_isolated(&cache);

        // 1. Cold check: 0/2 hits
        let p1 = taut_pkg::load_program_with_imports(&b_dir.join("main.taut")).unwrap();
        let r1 = check_program_cli_with_meta(&p1, true, true);
        assert!(r1.ok, "cold check failed: {:?}", r1.diagnostics);
        assert_eq!(r1.meta_stats.user_pkg_hits, 0);
        assert_eq!(r1.meta_stats.user_pkg_total, 2);

        // 2. Warm check: 2/2 hits
        let p2 = taut_pkg::load_program_with_imports(&b_dir.join("main.taut")).unwrap();
        let r2 = check_program_cli_with_meta(&p2, true, true);
        assert!(r2.ok);
        assert_eq!(r2.meta_stats.user_pkg_hits, 2);

        // 3. Edit `slot_disp` (`slot * 16` -> `16 * slot`) inside imperative `compile_pass`:
        //    ONLY `codegen_a` misses; downstream `consumer_b` MUST HIT `.tautmeta` (1/2 hits)!
        let a_priv_edit = a_v1.replace("slot * 16", "16 * slot");
        std::fs::write(a_dir.join("lib.taut"), &a_priv_edit).unwrap();
        let p3 = taut_pkg::load_program_with_imports(&b_dir.join("main.taut")).unwrap();
        let r3 = check_program_cli_with_meta(&p3, true, true);
        assert!(r3.ok, "private helper edit failed: {:?}", r3.diagnostics);
        assert_eq!(
            r3.meta_stats.user_pkg_hits, 1,
            "editing private helper called only by non-unfoldable imperative pub pure fn MUST NOT invalidate consumer_b"
        );
        assert_eq!(r3.meta_stats.user_pkg_total, 2);

        // 4. Fail-closed: edit private pure helper `priv_scale` (`x * 2` -> `x * 3`) called by unfoldable
        //    `pub pure fn scale2`: MUST invalidate `consumer_b` (0/2 hits) and reject `ensures result == 10`!
        let a_pure_dep = a_priv_edit.replace("x * 2", "x * 3");
        assert_ne!(a_pure_dep, a_priv_edit, "priv_scale replacement must match");
        std::fs::write(a_dir.join("lib.taut"), &a_pure_dep).unwrap();
        let p4 = taut_pkg::load_program_with_imports(&b_dir.join("main.taut")).unwrap();
        let r4 = check_program_cli_with_meta(&p4, true, true);
        assert_eq!(
            r4.meta_stats.user_pkg_hits, 0,
            "editing priv_scale MUST invalidate consumer_b! stats={:?}",
            r4.meta_stats
        );
        assert!(
            !r4.ok,
            "broken transitively unfolded private pure helper MUST fail closed downstream"
        );

        // Restore valid state & re-warm
        std::fs::write(a_dir.join("lib.taut"), a_v1).unwrap();
        let pw1 = taut_pkg::load_program_with_imports(&b_dir.join("main.taut")).unwrap();
        assert!(check_program_cli_with_meta(&pw1, true, true).ok);

        // 5. Fail-closed: edit `pub fn gen_tag[T]` body -> MUST invalidate `consumer_b` (0/2 hits)!
        let a_gen_edit = a_v1.replace("x + 1", "x + 2");
        std::fs::write(a_dir.join("lib.taut"), &a_gen_edit).unwrap();
        let p5 = taut_pkg::load_program_with_imports(&b_dir.join("main.taut")).unwrap();
        let r5 = check_program_cli_with_meta(&p5, true, true);
        assert!(r5.ok, "valid generic body edit failed: {:?}", r5.diagnostics);
        assert_eq!(
            r5.meta_stats.user_pkg_hits, 0,
            "editing pub generic fn body MUST invalidate downstream consumer_b"
        );

        // Restore valid state & re-warm
        std::fs::write(a_dir.join("lib.taut"), a_v1).unwrap();
        let pw2 = taut_pkg::load_program_with_imports(&b_dir.join("main.taut")).unwrap();
        assert!(check_program_cli_with_meta(&pw2, true, true).ok);

        // 6. Fail-closed: edit loop-based unannotated `pub pure fn count_up` (`acc += 1` -> `acc -= 1`)
        //    so Phase-1 no longer proves `result >= 0` -> MUST invalidate `consumer_b` (0/2 hits) and fail closed!
        let a_p1_edit = a_v1.replace("acc += 1", "acc -= 1");
        std::fs::write(a_dir.join("lib.taut"), &a_p1_edit).unwrap();
        let p6 = taut_pkg::load_program_with_imports(&b_dir.join("main.taut")).unwrap();
        let r6 = check_program_cli_with_meta(&p6, true, true);
        assert_eq!(r6.meta_stats.user_pkg_hits, 0);
        assert!(
            !r6.ok,
            "weakening Phase-1 inferred summary on loop pub pure Int fn MUST fail closed downstream"
        );

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn def54_target_filtered_pkg_fails_closed_across_targets_while_agnostic_pkgs_hit() {
        struct TargetResetGuard;
        impl Drop for TargetResetGuard {
            fn drop(&mut self) {
                taut_syntax::set_active_target_cfg(None);
            }
        }
        let _tgt_guard = TargetResetGuard;
        let uniq = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let tmp = std::env::temp_dir().join(format!(
            "taut_def54_target_meta_{}_{}",
            std::process::id(),
            uniq
        ));
        let common_dir = tmp.join("common");
        let plat_dir = tmp.join("plat");
        let app_dir = tmp.join("app");
        let cache = tmp.join("cache");
        std::fs::create_dir_all(&common_dir).unwrap();
        std::fs::create_dir_all(&plat_dir).unwrap();
        std::fs::create_dir_all(&app_dir).unwrap();

        std::fs::write(
            tmp.join("taut.toml"),
            "[package]\nname = \"def54_demo\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
        std::fs::write(
            common_dir.join("common.taut"),
            "pub pure fn add_two(x Int) Int requires x >= 0 && x <= 100 ensures result == x + 2 { x + 2 }\n",
        )
        .unwrap();
        let plat_buggy = r#"
@target(os = "macos")
pub fn plat_magic() Int
    ensures result > 0
{
    1
}

@target(os = "linux")
pub fn plat_magic() Int
    ensures result > 0
{
    0
}
"#;
        std::fs::write(plat_dir.join("plat.taut"), plat_buggy).unwrap();
        std::fs::write(
            app_dir.join("main.taut"),
            r#"
import common
import plat

pub fn main() Int
    ensures result >= 3
{
    common.add_two(1) + plat.plat_magic() - 1
}
"#,
        )
        .unwrap();

        let _guard = CacheEnvGuard::enable_isolated(&cache);

        // 1. Check under macos-arm64: MUST PASS and populate `.tautmeta` for all 3 packages.
        taut_syntax::set_active_target_cfg(Some(taut_syntax::TargetCfg::from_target_str(
            "macos-arm64",
        )));
        let p_mac = taut_pkg::load_program_with_imports(&app_dir.join("main.taut")).unwrap();
        assert!(
            !p_mac.target_filtered_files.is_empty(),
            "plat.taut must be marked in target_filtered_files"
        );
        let r_mac = check_program_cli_with_meta(&p_mac, true, true);
        assert!(r_mac.ok, "macos-arm64 check must pass: {:?}", r_mac.diagnostics);
        assert_eq!(r_mac.meta_stats.user_pkg_hits, 0);
        assert_eq!(r_mac.meta_stats.user_pkg_total, 3);

        // 2. Switch to linux-x86_64: `plat` has a broken Linux `@target(os="linux")` body!
        //    MUST FAIL CLOSED (`!r_lin.ok`, NEVER false-HIT `plat`!), while target-independent
        //    `common` MUST HIT `.tautmeta`!
        taut_syntax::set_active_target_cfg(Some(taut_syntax::TargetCfg::from_target_str(
            "linux-x86_64",
        )));
        let p_lin = taut_pkg::load_program_with_imports(&app_dir.join("main.taut")).unwrap();
        let r_lin = check_program_cli_with_meta(&p_lin, true, true);
        assert!(
            !r_lin.ok,
            "DEF-54: buggy @target(os=\"linux\") body MUST fail closed, never false-HIT macOS .tautmeta!"
        );
        assert!(
            r_lin.meta_stats.user_pkg_hits >= 1,
            "target-independent `common` pkg should HIT .tautmeta across targets; stats={:?}",
            r_lin.meta_stats
        );

        // 3. Fix `plat.taut`'s Linux branch and verify both linux-x86_64 and subsequent
        //    macos-arm64 checks pass cleanly AND keep separate per-target `.tautmeta` entries!
        let plat_fixed = plat_buggy.replace("\n    0\n", "\n    2\n");
        std::fs::write(plat_dir.join("plat.taut"), &plat_fixed).unwrap();
        let p_lin_ok = taut_pkg::load_program_with_imports(&app_dir.join("main.taut")).unwrap();
        let r_lin_ok = check_program_cli_with_meta(&p_lin_ok, true, true);
        assert!(r_lin_ok.ok, "fixed linux check failed: {:?}", r_lin_ok.diagnostics);

        // Warm macOS again (source changed so macOS refreshes once), then verify both targets
        // coexist in `.tautmeta` with 3/3 hits on alternating checks!
        taut_syntax::set_active_target_cfg(Some(taut_syntax::TargetCfg::from_target_str(
            "macos-arm64",
        )));
        let p_mac2 = taut_pkg::load_program_with_imports(&app_dir.join("main.taut")).unwrap();
        let r_mac2 = check_program_cli_with_meta(&p_mac2, true, true);
        assert!(r_mac2.ok);
        taut_syntax::set_active_target_cfg(Some(taut_syntax::TargetCfg::from_target_str(
            "linux-x86_64",
        )));
        let p_lin2 = taut_pkg::load_program_with_imports(&app_dir.join("main.taut")).unwrap();
        let r_lin2 = check_program_cli_with_meta(&p_lin2, true, true);
        assert!(r_lin2.ok);
        assert_eq!(
            r_lin2.meta_stats.user_pkg_hits, 3,
            "coexisting target-keyed .tautmeta entries must hit 3/3 without thrashing; stats={:?}",
            r_lin2.meta_stats
        );

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn cross_entrypoint_shares_pkg_meta_and_fn_cache_despite_ffi_and_colliding_dir_names() {
        let uniq = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let tmp = std::env::temp_dir().join(format!(
            "taut_cross_entry_meta_{}_{}",
            std::process::id(),
            uniq
        ));
        let core_dir = tmp.join("core");
        let target_arm_dir = tmp.join("target").join("arm32");
        let emit_arm_dir = tmp.join("emit").join("arm32");
        let entry_a_dir = tmp.join("cmd").join("cli");
        let entry_b_dir = tmp.join("libentry");
        let cache = tmp.join("cache");
        for d in [
            &core_dir,
            &target_arm_dir,
            &emit_arm_dir,
            &entry_a_dir,
            &entry_b_dir,
        ] {
            std::fs::create_dir_all(d).unwrap();
        }
        std::fs::write(
            tmp.join("taut.toml"),
            "[package]\nname = \"cross_entry_demo\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
        std::fs::write(
            core_dir.join("core.taut"),
            "pub pure fn clamp_pos(x Int) Int ensures result >= 0 { if x < 0 { 0 } else { x } }\n",
        )
        .unwrap();
        std::fs::write(
            target_arm_dir.join("arm32.taut"),
            "import core\npub fn target_val(x Int) Int ensures result >= 1 { core.clamp_pos(x) + 1 }\n",
        )
        .unwrap();
        std::fs::write(
            emit_arm_dir.join("emit.taut"),
            "import core\npub fn emit_val(x Int) Int ensures result >= 2 { core.clamp_pos(x) + 2 }\n",
        )
        .unwrap();
        // Entry A imports all 3 (creating colliding basename `arm32`!) + defines an unrelated pure fn.
        std::fs::write(
            entry_a_dir.join("main.taut"),
            r#"
import target.arm32
import emit.arm32 as e_arm
import core

pub pure fn clamp_pos(x Int) Int { x + 99 }

pub fn main() Int {
    arm32.target_val(1) + e_arm.emit_val(2) + core.clamp_pos(3)
}
"#,
        )
        .unwrap();
        // Entry B imports ONLY `emit.arm32` + `core` (different order, no colliding sibling `target/arm32`,
        // AND adds `@ffi.export` which changes whole-program `ffi.metadata` comptime_artifact!).
        std::fs::write(
            entry_b_dir.join("lib.taut"),
            r#"
import std.ffi
import emit.arm32
import core

@ffi.export("c_entry_b")
pub fn c_entry_b(x Int) Int {
    arm32.emit_val(x) + core.clamp_pos(x)
}
"#,
        )
        .unwrap();

        let _guard = CacheEnvGuard::enable_isolated(&cache);

        // 1. Cold check Entry A: warms `.tautmeta` + `fn_cache` for `core` and `emit/arm32`.
        let pa = taut_pkg::load_program_with_imports(&entry_a_dir.join("main.taut")).unwrap();
        let ra = check_program_cli_with_meta(&pa, true, true);
        assert!(ra.ok, "entry A failed: {:?}", ra.diagnostics);
        assert_eq!(ra.meta_stats.user_pkg_hits, 0);

        // 2. Immediately check Entry B: BOTH shared packages (`core` + `emit/arm32`) MUST HIT `.tautmeta`!
        let pb = taut_pkg::load_program_with_imports(&entry_b_dir.join("lib.taut")).unwrap();
        let rb = check_program_cli_with_meta(&pb, true, true);
        assert!(rb.ok, "entry B failed: {:?}", rb.diagnostics);
        assert_eq!(
            rb.meta_stats.user_pkg_hits, 2,
            "entry B MUST hit .tautmeta for both shared packages (`core` and `emit/arm32`); stats={:?}",
            rb.meta_stats
        );
        assert_eq!(rb.meta_stats.user_pkg_total, 3);

        // 3. Also verify per-function `fn_cache` hits across entrypoints when `.tautmeta` is bypassed!
        crate::db::reset_fn_cache_stats();
        let rb_no_meta = check_program_cli_with_meta(&pb, false, true);
        assert!(rb_no_meta.ok);
        let (fn_hits, _fn_misses) = crate::db::fn_cache_stats();
        assert!(
            fn_hits >= 2,
            "shared packages (`core` + `emit/arm32`) must hit per-fn cache across entrypoints; hits={}",
            fn_hits
        );

        let _ = std::fs::remove_dir_all(&tmp);
    }
