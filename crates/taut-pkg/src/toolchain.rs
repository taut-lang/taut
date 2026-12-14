//! Go-style 3-axis compatibility & bundled toolchain manager (`D-70`).
//!
//! Supports:
//! - Per-package `taut = "X.Y"` forward-compatible language/stdlib API ceiling.
//! - Per-package `toolchain = "tautX.Y.Z"` minimum/preferred toolchain auto-switch target.
//! - Per-package `[compat]` key-value overrides (e.g. `strict_overflow = false`).
//! - Pre-installed bundled toolchains under `~/.taut/toolchains/taut-X.Y.Z/` with co-located
//!   `bin/taut` + `share/taut/std/` + optional `share/taut/api/`.

use crate::TautManifest;
use std::cmp::Ordering;
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};

/// Parsed Taut language or toolchain version (`major.minor[.patch]`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct TautVersion {
    pub major: u64,
    pub minor: u64,
    pub patch: u64,
    pub has_patch: bool,
}

impl TautVersion {
    /// Parses `"0.7"`, `"0.7.2"`, `"v0.7.2"`, `"taut0.7.2"`, `"taut-0.7.2"`, or `"0.7.2-rc1"`.
    pub fn parse(raw: &str) -> Option<Self> {
        let s = raw.trim();
        let s = s
            .strip_prefix("taut-")
            .or_else(|| s.strip_prefix("taut"))
            .or_else(|| s.strip_prefix('v'))
            .unwrap_or(s);
        let core = s.split(['-', '+']).next()?.trim();
        if core.is_empty() {
            return None;
        }
        let mut parts = core.split('.');
        let major = parts.next()?.parse::<u64>().ok()?;
        let minor = parts.next()?.parse::<u64>().ok()?;
        let (patch, has_patch) = match parts.next() {
            Some(p) => (p.parse::<u64>().ok()?, true),
            None => (0, false),
        };
        if parts.next().is_some() {
            return None;
        }
        Some(Self {
            major,
            minor,
            patch,
            has_patch,
        })
    }

    /// Parses an `api/taut<major>.<minor>[.<patch>].txt` filename into its version.
    pub fn parse_api_filename(filename: &str) -> Option<Self> {
        let stem = filename.strip_prefix("taut")?.strip_suffix(".txt")?;
        Self::parse(stem)
    }

    /// Canonical `(major, minor, patch)` ordering tuple.
    #[inline]
    pub fn as_tuple(self) -> (u64, u64, u64) {
        (self.major, self.minor, self.patch)
    }

    /// Canonical `major.minor` API-ceiling string (e.g. `"0.7"`).
    pub fn major_minor_string(self) -> String {
        format!("{}.{}", self.major, self.minor)
    }

    /// Canonical `major.minor.patch` SemVer string.
    pub fn full_string(self) -> String {
        if self.has_patch {
            format!("{}.{}.{}", self.major, self.minor, self.patch)
        } else {
            format!("{}.{}.0", self.major, self.minor)
        }
    }

    /// Canonical toolchain selector tag (e.g. `"taut0.7.2"`).
    pub fn toolchain_tag(self) -> String {
        if self.has_patch {
            format!("taut{}.{}.{}", self.major, self.minor, self.patch)
        } else {
            format!("taut{}.{}", self.major, self.minor)
        }
    }

    /// Returns `true` when `self` satisfies a declared ceiling/floor `required` on the
    /// `(major, minor)` axis (or full patch when `required.has_patch`).
    pub fn satisfies_floor(self, required: Self) -> bool {
        if required.has_patch {
            self.as_tuple() >= required.as_tuple()
        } else {
            (self.major, self.minor) >= (required.major, required.minor)
        }
    }

    /// Returns `true` when an API symbol introduced in `introduced` is available to a package
    /// declaring `taut = self` (`introduced <= self`).
    pub fn allows_api_introduced_in(self, introduced: Self) -> bool {
        if self.has_patch || introduced.has_patch {
            self.as_tuple() >= introduced.as_tuple()
        } else {
            (self.major, self.minor) >= (introduced.major, introduced.minor)
        }
    }
}

impl Ord for TautVersion {
    fn cmp(&self, other: &Self) -> Ordering {
        self.as_tuple().cmp(&other.as_tuple())
    }
}

impl PartialOrd for TautVersion {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for TautVersion {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.has_patch {
            write!(f, "{}.{}.{}", self.major, self.minor, self.patch)
        } else {
            write!(f, "{}.{}", self.major, self.minor)
        }
    }
}

/// Mode parsed from `TAUT_TOOLCHAIN` (default: `Local`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ToolchainMode {
    /// Never auto-switch; execute strictly with the active `taut` binary.
    Local,
    /// Switch to a matching bundled toolchain in `~/.taut/toolchains/` when `taut.toml`
    /// requests a newer `toolchain` or `taut` version than the active binary.
    Auto,
    /// Explicitly pinned toolchain selector (e.g. `TAUT_TOOLCHAIN=taut0.7.2`).
    Pinned(TautVersion),
}

impl ToolchainMode {
    /// Parses `TAUT_TOOLCHAIN` env value (`local`, `auto`, `tautX.Y.Z`, or empty -> `Local`).
    pub fn parse(raw: Option<&str>) -> Result<Self, String> {
        let Some(v) = raw.map(str::trim).filter(|s| !s.is_empty()) else {
            return Ok(Self::Local);
        };
        if v.eq_ignore_ascii_case("local") {
            return Ok(Self::Local);
        }
        if v.eq_ignore_ascii_case("auto") {
            return Ok(Self::Auto);
        }
        if let Some(ver) = TautVersion::parse(v) {
            return Ok(Self::Pinned(ver));
        }
        Err(format!(
            "invalid `TAUT_TOOLCHAIN={}` (expected `local`, `auto`, or a version like `taut0.7.2`)",
            v
        ))
    }

    pub fn from_env() -> Result<Self, String> {
        let raw = std::env::var("TAUT_TOOLCHAIN").ok();
        Self::parse(raw.as_deref())
    }

    pub fn as_display(&self) -> String {
        match self {
            Self::Local => "local".to_string(),
            Self::Auto => "auto".to_string(),
            Self::Pinned(v) => v.toolchain_tag(),
        }
    }
}

/// An installed bundled toolchain discovered under `~/.taut/toolchains/taut-<ver>/`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InstalledToolchain {
    pub version: TautVersion,
    pub dir_name: String,
    pub root_dir: PathBuf,
    pub bin_path: PathBuf,
    pub std_dir: Option<PathBuf>,
    pub api_dir: Option<PathBuf>,
}

/// Returns the root directory for bundled toolchains:
/// `TAUT_TOOLCHAINS_DIR` > `$TAUT_HOME/toolchains` > `$HOME/.taut/toolchains`.
pub fn toolchains_root() -> Option<PathBuf> {
    if let Some(dir) = std::env::var_os("TAUT_TOOLCHAINS_DIR") {
        let p = PathBuf::from(dir);
        if !p.as_os_str().is_empty() {
            return Some(p);
        }
    }
    if let Some(home) = std::env::var_os("TAUT_HOME") {
        let p = PathBuf::from(home);
        if !p.as_os_str().is_empty() {
            return Some(p.join("toolchains"));
        }
    }
    let home = std::env::var_os("HOME").or_else(|| std::env::var_os("USERPROFILE"))?;
    Some(PathBuf::from(home).join(".taut").join("toolchains"))
}

fn find_toolchain_bin(dir: &Path) -> Option<PathBuf> {
    let exe = if cfg!(windows) { "taut.exe" } else { "taut" };
    let candidates = [dir.join("bin").join(exe), dir.join(exe)];
    for c in candidates {
        if c.is_file() {
            return Some(c);
        }
    }
    None
}

fn find_toolchain_std(dir: &Path) -> Option<PathBuf> {
    let candidates = [
        dir.join("share").join("taut").join("std"),
        dir.join("lib").join("taut").join("std"),
        dir.join("std"),
    ];
    for c in candidates {
        if crate::loader::is_valid_std_dir(&c) {
            return Some(c);
        }
    }
    None
}

fn find_toolchain_api(dir: &Path) -> Option<PathBuf> {
    let candidates = [
        dir.join("share").join("taut").join("api"),
        dir.join("lib").join("taut").join("api"),
        dir.join("api"),
    ];
    for c in candidates {
        if c.is_dir() {
            return Some(c);
        }
    }
    None
}

/// Lists all valid bundled toolchains inside `root`, sorted ascending by version.
pub fn list_installed_toolchains_in(root: &Path) -> Vec<InstalledToolchain> {
    let Ok(entries) = fs::read_dir(root) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for entry in entries.flatten() {
        let path = entry.path();
        if !path.is_dir() {
            continue;
        }
        let Some(dir_name) = path.file_name().and_then(|s| s.to_str()).map(String::from) else {
            continue;
        };
        if !(dir_name.starts_with("taut-") || dir_name.starts_with("taut")) {
            continue;
        }
        let Some(version) = TautVersion::parse(&dir_name) else {
            continue;
        };
        let Some(bin_path) = find_toolchain_bin(&path) else {
            continue;
        };
        let std_dir = find_toolchain_std(&path);
        let api_dir = find_toolchain_api(&path);
        out.push(InstalledToolchain {
            version,
            dir_name,
            root_dir: path,
            bin_path,
            std_dir,
            api_dir,
        });
    }
    out.sort_by(|a, b| a.version.cmp(&b.version).then_with(|| a.dir_name.cmp(&b.dir_name)));
    out
}

/// Lists all valid bundled toolchains in the active user/env `toolchains_root()`.
pub fn list_installed_toolchains() -> Vec<InstalledToolchain> {
    toolchains_root()
        .map(|r| list_installed_toolchains_in(&r))
        .unwrap_or_default()
}

/// Finds an exact or best-matching installed toolchain for `requested`:
/// - Exact version match (`major.minor.patch`, or highest patch when `requested` omits patch)
/// - Otherwise (when `allow_newer == true`), the lowest installed toolchain `>= requested`.
pub fn find_installed_toolchain_in(
    root: &Path,
    requested: TautVersion,
    allow_newer: bool,
) -> Option<InstalledToolchain> {
    let all = list_installed_toolchains_in(root);
    if requested.has_patch {
        if let Some(exact) = all.iter().find(|t| t.version.as_tuple() == requested.as_tuple()) {
            return Some(exact.clone());
        }
    } else if let Some(best_minor) = all
        .iter()
        .filter(|t| t.version.major == requested.major && t.version.minor == requested.minor)
        .max_by_key(|t| t.version)
    {
        return Some(best_minor.clone());
    }
    if allow_newer {
        all.into_iter().find(|t| t.version.satisfies_floor(requested))
    } else {
        None
    }
}

/// Outcome of deciding whether to re-exec into a bundled toolchain under `~/.taut/toolchains/`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ToolchainDispatch {
    /// Continue executing in the current `taut` process.
    UseCurrent,
    /// Re-exec into the resolved bundled toolchain binary (with its bundled `std/`).
    SwitchTo(InstalledToolchain),
}

/// Pure, side-effect-free toolchain resolution engine for startup dispatch and unit tests.
pub fn resolve_toolchain_dispatch(
    manifest: Option<&TautManifest>,
    active_version_str: &str,
    mode: &ToolchainMode,
    toolchains_dir: Option<&Path>,
) -> Result<ToolchainDispatch, String> {
    let active = TautVersion::parse(active_version_str)
        .ok_or_else(|| format!("invalid active taut version `{}`", active_version_str))?;

    match mode {
        ToolchainMode::Local => Ok(ToolchainDispatch::UseCurrent),
        ToolchainMode::Pinned(target) => {
            if target.has_patch && active.as_tuple() == target.as_tuple() {
                return Ok(ToolchainDispatch::UseCurrent);
            }
            if !target.has_patch && (active.major, active.minor) == (target.major, target.minor) {
                return Ok(ToolchainDispatch::UseCurrent);
            }
            let root = toolchains_dir.ok_or_else(|| {
                format!(
                    "`TAUT_TOOLCHAIN={}` requested, but toolchain directory could not be determined",
                    target.toolchain_tag()
                )
            })?;
            let found = find_installed_toolchain_in(root, *target, false).ok_or_else(|| {
                format!(
                    "toolchain `{}` not installed under `{}` (install it under `{}/taut-{}/bin/taut` or set `TAUT_TOOLCHAIN=local`)",
                    target.toolchain_tag(),
                    root.display(),
                    root.display(),
                    target.full_string(),
                )
            })?;
            Ok(ToolchainDispatch::SwitchTo(found))
        }
        ToolchainMode::Auto => {
            let Some(m) = manifest else {
                return Ok(ToolchainDispatch::UseCurrent);
            };
            let req_taut = match m.taut.as_deref() {
                Some(s) => Some(TautVersion::parse(s).ok_or_else(|| {
                    format!(
                        "`{}/taut.toml`: invalid `taut = \"{}\"` (expected `major.minor` or `major.minor.patch`, e.g. `0.7`)",
                        m.root_dir.display(),
                        s
                    )
                })?),
                None => None,
            };
            let req_tc = match m.toolchain.as_deref() {
                Some(s) if s.eq_ignore_ascii_case("local") || s.eq_ignore_ascii_case("default") => {
                    None
                }
                Some(s) => Some(TautVersion::parse(s).ok_or_else(|| {
                    format!(
                        "`{}/taut.toml`: invalid `toolchain = \"{}\"` (expected e.g. `taut0.7.2`)",
                        m.root_dir.display(),
                        s
                    )
                })?),
                None => None,
            };

            // Determine minimum required version for auto-switch:
            // Go-style semantics: active toolchain satisfies `taut` and `toolchain` if
            // active >= max(taut, toolchain). Only switch when a newer version is needed.
            let desired = match (req_taut, req_tc) {
                (Some(a), Some(b)) => Some(a.max(b)),
                (Some(a), None) => Some(a),
                (None, Some(b)) => Some(b),
                (None, None) => None,
            };
            let Some(target) = desired else {
                return Ok(ToolchainDispatch::UseCurrent);
            };
            if active.satisfies_floor(target) {
                return Ok(ToolchainDispatch::UseCurrent);
            }
            let Some(root) = toolchains_dir else {
                return Err(format!(
                    "`{}/taut.toml` requires `{}`, active toolchain is `taut {}`, and no `~/.taut/toolchains/` directory was found",
                    m.root_dir.display(),
                    target.toolchain_tag(),
                    active_version_str
                ));
            };
            let found = find_installed_toolchain_in(root, target, true).ok_or_else(|| {
                format!(
                    "`{}/taut.toml` requires `{}` (active toolchain is `taut {}`), but no matching toolchain was found under `{}`",
                    m.root_dir.display(),
                    target.toolchain_tag(),
                    active_version_str,
                    root.display()
                )
            })?;
            Ok(ToolchainDispatch::SwitchTo(found))
        }
    }
}

/// Discovers the canonical `api/` directory containing frozen `taut<X>.<Y>.txt` API specs.
/// Priority:
/// 1. `TAUT_API_DIR` env override
/// 2. Sibling `api/` next to discovered `std/` root (`<std_root>/../api`)
/// 3. Installed release layout relative to `current_exe` (`<prefix>/share/taut/api`)
/// 4. Compile-time repo fallback (`CARGO_MANIFEST_DIR/../../api`)
pub fn discover_api_dir(start: &Path) -> Option<PathBuf> {
    if let Some(env_dir) = std::env::var_os("TAUT_API_DIR") {
        let cand = PathBuf::from(env_dir);
        if cand.is_dir() {
            return Some(cand);
        }
    }
    if let Some(std_root) = crate::discover_std_root(start) {
        if let Some(parent) = std_root.parent() {
            let cand = parent.join("api");
            if cand.is_dir() {
                return Some(cand);
            }
        }
    }
    if let Ok(exe) = std::env::current_exe() {
        let resolved_exe = fs::canonicalize(&exe).unwrap_or(exe);
        if let Some(exe_dir) = resolved_exe.parent() {
            let mut cands = vec![exe_dir.join("api")];
            if let Some(prefix) = exe_dir.parent() {
                cands.push(prefix.join("api"));
                cands.push(prefix.join("share").join("taut").join("api"));
                cands.push(prefix.join("lib").join("taut").join("api"));
            }
            for cand in cands {
                if cand.is_dir() {
                    return Some(cand);
                }
            }
        }
    }
    let repo_api = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .map(|r| r.join("api"));
    if let Some(a) = repo_api {
        if a.is_dir() {
            return Some(a);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::TautManifest;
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
        assert_eq!(
            TautVersion::parse_api_filename("taut1.0.txt"),
            TautVersion::parse("1.0")
        );
        assert_eq!(TautVersion::parse_api_filename("except.txt"), None);

        assert!(v08.satisfies_floor(v06));
        assert!(v08.satisfies_floor(v07));
        assert!(v08.satisfies_floor(v072));
        assert!(v061.satisfies_floor(v06));
        assert!(!v061.satisfies_floor(v07));

        assert!(v06.allows_api_introduced_in(v06));
        assert!(!v06.allows_api_introduced_in(v07));
        assert!(v07.allows_api_introduced_in(v06));
    }

    #[test]
    fn manifest_parses_three_axis_compat_and_enforces_forward_floor() {
        let tmp = unique_tmp_dir("manifest_3axis");
        fs::write(
            tmp.join("taut.toml"),
            "[package]\nname = \"demo_pkg\"\nversion = \"0.1.0\"\ntaut = \"0.6\"\ntoolchain = \"taut0.6.1\"\n\n[compat]\nstrict_overflow = true\nlegacy_check = false\n",
        )
        .unwrap();

        let m = TautManifest::load_from_dir_unchecked(&tmp).unwrap().unwrap();
        assert_eq!(m.taut.as_deref(), Some("0.6"));
        assert_eq!(m.toolchain.as_deref(), Some("taut0.6.1"));
        assert_eq!(m.compat_bool("strict_overflow"), Some(true));
        assert_eq!(m.compat_bool("legacy_check"), Some(false));
        assert_eq!(m.compat_bool("missing_key"), None);

        assert!(m.check_toolchain_version("0.8.0").is_ok());
        assert!(m.check_toolchain_version("0.6.1").is_ok());
        let err = m.check_toolchain_version("0.5.9").unwrap_err();
        assert!(err.contains("requires `taut = \"0.6\"`"), "got: {}", err);

        let tmp2 = unique_tmp_dir("manifest_aliases");
        fs::write(
            tmp2.join("taut.toml"),
            "[module]\nname = \"alt_pkg\"\ntaut = \"0.7\"\n\n[toolchain]\ntoolchain = \"taut0.7.2\"\n",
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

        let pkg_dir = tmp.join("pkg");
        fs::create_dir_all(&pkg_dir).unwrap();
        fs::write(
            pkg_dir.join("taut.toml"),
            "[package]\nname = \"app\"\ntaut = \"0.7\"\ntoolchain = \"taut0.7.2\"\n",
        )
        .unwrap();
        let m = TautManifest::load_from_dir_unchecked(&pkg_dir).unwrap().unwrap();

        assert_eq!(
            resolve_toolchain_dispatch(Some(&m), "0.6.1", &ToolchainMode::Local, Some(&tc_root))
                .unwrap(),
            ToolchainDispatch::UseCurrent
        );
        let sw = resolve_toolchain_dispatch(Some(&m), "0.6.1", &ToolchainMode::Auto, Some(&tc_root))
            .unwrap();
        match sw {
            ToolchainDispatch::SwitchTo(tc) => {
                assert_eq!(tc.version.full_string(), "0.7.2");
                assert_eq!(
                    tc.std_dir.as_deref(),
                    Some(tc_072.join("share/taut/std").as_path())
                );
            }
            other => panic!("expected SwitchTo(0.7.2), got {:?}", other),
        }
        assert_eq!(
            resolve_toolchain_dispatch(Some(&m), "0.8.0", &ToolchainMode::Auto, Some(&tc_root))
                .unwrap(),
            ToolchainDispatch::UseCurrent
        );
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
}
