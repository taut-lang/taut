//! Unit tests for `D-70`: `taut.toml` 3-axis compatibility, bundled `~/.taut/toolchains/`
//! discovery/dispatch, canonical `api/*.txt` grammar round-trip, and Liskov checks.

use crate::api_spec::*;
use crate::api_spec_check::*;
use crate::toolchain::*;
use crate::TautManifest;
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

fn unique_tmp_dir(tag: &str) -> PathBuf {
    static CTR: AtomicU64 = AtomicU64::new(0);
    let id = CTR.fetch_add(1, Ordering::Relaxed);
    let p = std::env::temp_dir().join(format!(
        "taut_d70_unit_{}_{}_{}",
        tag,
        std::process::id(),
        id
    ));
    let _ = fs::remove_dir_all(&p);
    fs::create_dir_all(&p).unwrap();
    p
}

#[test]
fn taut_version_parsing_and_compatibility_ordering() {
    let v06 = TautVersion::parse("0.6").unwrap();
    let v061 = TautVersion::parse("0.6.1").unwrap();
    let v07 = TautVersion::parse("taut0.7").unwrap();
    let v072 = TautVersion::parse("taut-0.7.2").unwrap();
    let v08 = TautVersion::parse("v0.8.0").unwrap();

    assert_eq!(v06.major_minor_string(), "0.6");
    assert!(!v06.has_patch);
    assert!(v061.has_patch);
    assert_eq!(v072.toolchain_tag(), "taut0.7.2");
    assert_eq!(TautVersion::parse_api_filename("taut0.6.txt"), Some(v06));
    assert_eq!(TautVersion::parse_api_filename("taut1.0.txt"), TautVersion::parse("1.0"));
    assert_eq!(TautVersion::parse_api_filename("except.txt"), None);

    // Forward compatibility: 0.8.0 satisfies 0.6, 0.7, 0.7.2; 0.6.1 satisfies 0.6 but rejects 0.7.
    assert!(v08.satisfies_floor(v06));
    assert!(v08.satisfies_floor(v07));
    assert!(v08.satisfies_floor(v072));
    assert!(v061.satisfies_floor(v06));
    assert!(!v061.satisfies_floor(v07));

    // Stdlib API ceiling: package `taut = "0.6"` allows 0.6 APIs but rejects 0.7 APIs.
    assert!(v06.allows_api_introduced_in(v06));
    assert!(!v06.allows_api_introduced_in(v07));
    assert!(v07.allows_api_introduced_in(v06));
}

#[test]
fn manifest_parses_three_axis_compat_and_enforces_forward_floor() {
    let tmp = unique_tmp_dir("manifest_3axis");
    fs::write(
        tmp.join("taut.toml"),
        r#"[package]
name = "demo_pkg"
version = "0.1.0"
taut = "0.6"
toolchain = "taut0.6.1"

[compat]
strict_overflow = true
legacy_check = false
"#,
    )
    .unwrap();

    let m = TautManifest::load_from_dir_unchecked(&tmp).unwrap().unwrap();
    assert_eq!(m.taut.as_deref(), Some("0.6"));
    assert_eq!(m.toolchain.as_deref(), Some("taut0.6.1"));
    assert_eq!(m.compat_bool("strict_overflow"), Some(true));
    assert_eq!(m.compat_bool("legacy_check"), Some(false));
    assert_eq!(m.compat_bool("missing_key"), None);

    // Forward-compat: active 0.8.0 compiles a `taut = "0.6"` package cleanly.
    assert!(m.check_toolchain_version("0.8.0").is_ok());
    assert!(m.check_toolchain_version("0.6.1").is_ok());
    // Active 0.5.9 must fail closed on `taut = "0.6"`.
    let err = m.check_toolchain_version("0.5.9").unwrap_err();
    assert!(
        err.contains("requires `taut = \"0.6\"`"),
        "expected floor error, got: {}",
        err
    );

    // `[module]` + `[toolchain]` alias sections also parse cleanly.
    let tmp2 = unique_tmp_dir("manifest_aliases");
    fs::write(
        tmp2.join("taut.toml"),
        r#"[module]
name = "alt_pkg"
taut = "0.7"

[toolchain]
toolchain = "taut0.7.2"
"#,
    )
    .unwrap();
    let m2 = TautManifest::load_from_dir_unchecked(&tmp2).unwrap().unwrap();
    assert_eq!(m2.taut.as_deref(), Some("0.7"));
    assert_eq!(m2.toolchain.as_deref(), Some("taut0.7.2"));
    assert!(m2.check_toolchain_version("0.8.0").is_ok());
    assert!(m2.check_toolchain_version("0.6.1").is_err());

    let _ = fs::remove_dir_all(&tmp);
    let _ = fs::remove_dir_all(&tmp2);
}

#[test]
fn bundled_toolchains_discovery_and_dispatch_matrix() {
    let tmp = unique_tmp_dir("toolchains");
    let tc_root = tmp.join("toolchains");
    let tc_072 = tc_root.join("taut-0.7.2");
    let tc_080 = tc_root.join("taut-0.8.0");
    let exe_name = if cfg!(windows) { "taut.exe" } else { "taut" };

    for dir in [&tc_072, &tc_080] {
        fs::create_dir_all(dir.join("bin")).unwrap();
        fs::create_dir_all(dir.join("share/taut/std/core")).unwrap();
        fs::create_dir_all(dir.join("share/taut/api")).unwrap();
        fs::write(dir.join("bin").join(exe_name), b"stub").unwrap();
    }

    let listed = list_installed_toolchains_in(&tc_root);
    assert_eq!(listed.len(), 2);
    assert_eq!(listed[0].version.full_string(), "0.7.2");
    assert_eq!(listed[1].version.full_string(), "0.8.0");
    assert!(listed[0].std_dir.is_some());
    assert!(listed[0].api_dir.is_some());

    // Build a manifest requesting `taut = "0.7"` and `toolchain = "taut0.7.2"`.
    let pkg_dir = tmp.join("pkg");
    fs::create_dir_all(&pkg_dir).unwrap();
    fs::write(
        pkg_dir.join("taut.toml"),
        "[package]\nname = \"app\"\ntaut = \"0.7\"\ntoolchain = \"taut0.7.2\"\n",
    )
    .unwrap();
    let m = TautManifest::load_from_dir_unchecked(&pkg_dir).unwrap().unwrap();

    // 1. Local mode never switches.
    assert_eq!(
        resolve_toolchain_dispatch(Some(&m), "0.6.1", &ToolchainMode::Local, Some(&tc_root))
            .unwrap(),
        ToolchainDispatch::UseCurrent
    );

    // 2. Auto mode: active 0.6.1 < 0.7.2 -> switches to bundled `taut-0.7.2` with co-located `std/`.
    let sw = resolve_toolchain_dispatch(Some(&m), "0.6.1", &ToolchainMode::Auto, Some(&tc_root))
        .unwrap();
    match sw {
        ToolchainDispatch::SwitchTo(tc) => {
            assert_eq!(tc.version.full_string(), "0.7.2");
            assert_eq!(tc.std_dir.as_deref(), Some(tc_072.join("share/taut/std").as_path()));
        }
        other => panic!("expected SwitchTo(0.7.2), got {:?}", other),
    }

    // 3. Auto mode: active 0.8.0 already satisfies `max(0.7, 0.7.2)` -> UseCurrent!
    assert_eq!(
        resolve_toolchain_dispatch(Some(&m), "0.8.0", &ToolchainMode::Auto, Some(&tc_root))
            .unwrap(),
        ToolchainDispatch::UseCurrent
    );

    // 4. Pinned mode: switches to exact 0.8.0 even without manifest, fails closed on missing 0.9.9.
    let pin_ok = resolve_toolchain_dispatch(
        None,
        "0.6.1",
        &ToolchainMode::Pinned(TautVersion::parse("0.8.0").unwrap()),
        Some(&tc_root),
    )
    .unwrap();
    assert!(matches!(pin_ok, ToolchainDispatch::SwitchTo(tc) if tc.version.full_string() == "0.8.0"));

    let pin_err = resolve_toolchain_dispatch(
        None,
        "0.6.1",
        &ToolchainMode::Pinned(TautVersion::parse("0.9.9").unwrap()),
        Some(&tc_root),
    )
    .unwrap_err();
    assert!(pin_err.contains("not installed"), "got: {}", pin_err);

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn canonical_api_grammar_round_trips_all_declaration_kinds() {
    let lines = [
        "pkg std.core, const MAX_LEN Int",
        "pkg std.core, distinct type Fd @derive(Eq, Ord) = Int where self >= 0",
        "pkg std.core, type NonNegative = Int where self >= 0",
        "pkg std.core, record OpaqueHandle (opaque)",
        "pkg std.mem, linear record ScratchArena @mem.thread_local { pub cap Int, pub used Int } where self.used <= self.cap",
        "pkg std.core, enum Status @ffi.repr(UInt8) { Ok(Int), Err(Text), Pending }",
        "pkg std.core, trait Reader: Eq { type Output; fn read(inout self, n Int) Int pure requires n >= 0 ensures result >= 0; fn read_all(inout self) Bytes = default }",
        "pkg std.core, fn clamp(x Int, lo Int, hi Int) Int pure @mem.no_heap requires lo <= hi ensures lo <= result && result <= hi",
        "pkg std.collections, method (Bytes) is_empty(self) Bool pure @mem.no_cow ensures result == (bytes_len(self) == 0)",
        "pkg std.core, impl Eq for Fd",
        "pkg std.verify, attr lean(...args Any)",
        "pkg std.core, macro assert_eq(a, b)",
        "pkg std.hw, bitfield Reg : UInt64 { en: 1, mode: 3 }",
        "pkg std.ffi, union Word { pub i Int, pub u UInt64 }",
    ];

    for raw in lines {
        let with_tag = format!("{} #D-70", raw);
        let parsed = parse_api_line(&with_tag)
            .unwrap_or_else(|e| panic!("failed to parse `{}`: {}", with_tag, e))
            .expect("non-empty entry");
        assert_eq!(parsed.canonical_line, raw);
        assert_eq!(parsed.tag.as_deref(), Some("D-70"));
    }
}

#[test]
fn api_compat_checker_handles_alpha_renaming_and_synthetic_oracle() {
    let base_text =
        "pkg std.demo, fn f(x Int) Int pure @mem.no_heap requires x >= 0 ensures result >= x\n";
    let base_entries = parse_api_text(base_text, "base").unwrap();
    let mut baseline = ApiBaseline::default();
    for e in base_entries {
        baseline.effective.insert(e.key.clone(), e);
    }

    // Parameter rename `x` -> `n` with identical semantics must pass with zero SMT calls.
    let renamed = parse_api_text(
        "pkg std.demo, fn f(n Int) Int pure @mem.no_heap requires n >= 0 ensures result >= n\n",
        "live",
    )
    .unwrap();
    let rep = check_api_compat(&baseline, &ApiSpec { entries: renamed }, true, None);
    assert!(rep.ok, "alpha-renamed identical contract should pass: {:?}", rep.violations);
    assert_eq!(rep.liskov_smt_checks, 0);

    // Dropping `@mem.no_heap` must fail closed with GuaranteeDropped.
    let no_heap_dropped = parse_api_text(
        "pkg std.demo, fn f(x Int) Int pure requires x >= 0 ensures result >= x\n",
        "live",
    )
    .unwrap();
    let rep2 = check_api_compat(
        &baseline,
        &ApiSpec {
            entries: no_heap_dropped,
        },
        false,
        None,
    );
    assert!(!rep2.ok);
    assert!(rep2
        .violations
        .iter()
        .any(|v| v.kind == ApiBreakKind::GuaranteeDropped));

    // Verify `alpha_rename_expr` preserves field names (`self.x` stays `self.x` when renaming `x`).
    let mut map = BTreeMap::new();
    map.insert("x".to_string(), "__p0".to_string());
    assert_eq!(alpha_rename_expr("x >= 0 && self.x <= x", &map), "__p0 >= 0 && self.x <= __p0");
}
