use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock};
use taut_syntax::ast::*;
use taut_syntax::parser::parse_with_file_id;
use taut_syntax::{ParseError, Span};

pub mod embed;
pub use embed::resolve_embedded_assets;

/// Load a `.taut` source file or package directory and recursively resolve all imports
/// (`import pkg.subpkg [as alias]`, `import pkg.subpkg.*`,
/// `import pkg.subpkg.{A, B as C}`), then run `taut_syntax::expand_program`.
pub fn load_program_with_imports(entry: &Path) -> Result<Program, String> {
    load_package(entry, LoadMode::Production)
}

/// Load a `.taut` source file or package directory in test mode (including `*_test.taut` and `@test fn`
/// for the root package while loading imported dependencies in production mode).
pub fn load_program_for_test(entry: &Path) -> Result<Program, String> {
    load_package(entry, LoadMode::Test)
}

/// Locate the canonical `std/` standard library root directory starting from `start`,
/// honoring `TAUT_STD_DIR`, `TAUT_HOME/std`, enclosing workspace dirs, installed release layouts,
/// and compile-time fallback.
pub fn discover_std_root(start: &Path) -> Option<PathBuf> {
    loader::find_std_root(start)
}

#[cfg(target_os = "macos")]
fn pkg_rss_checkpoint(label: &str) {
    static ON: OnceLock<bool> = OnceLock::new();
    if !*ON.get_or_init(|| std::env::var_os("TAUT_PROFILE_RSS").is_some()) {
        return;
    }
    unsafe extern "C" {
        static mach_task_self_: u32;
        fn task_info(t: u32, f: i32, out: *mut u32, cnt: *mut u32) -> i32;
        fn getrusage(who: i32, usage: *mut u64) -> i32;
    }
    let mut vm_info = [0u32; 93];
    let mut count = 93u32;
    let (mut res, mut foot) = (0u64, 0u64);
    unsafe {
        if task_info(mach_task_self_, 22, vm_info.as_mut_ptr(), &mut count) == 0 {
            let ptr = vm_info.as_ptr() as *const u8;
            res = std::ptr::read_unaligned(ptr.add(16) as *const u64);
            foot = std::ptr::read_unaligned(ptr.add(144) as *const u64);
        }
    }
    let mut ru = [0u64; 18];
    let mut maxrss = 0u64;
    unsafe {
        if getrusage(0, ru.as_mut_ptr()) == 0 {
            maxrss = ru[4];
        }
    }
    eprintln!(
        "[rss] {:<42} res={:6.1} MB  foot={:6.1} MB  maxrss={:6.1} MB",
        label,
        res as f64 / (1024.0 * 1024.0),
        foot as f64 / (1024.0 * 1024.0),
        maxrss as f64 / (1024.0 * 1024.0),
    );
}

#[cfg(not(target_os = "macos"))]
fn pkg_rss_checkpoint(_label: &str) {}

static AST_CACHE: OnceLock<Mutex<HashMap<(u32, [u8; 32]), Program>>> = OnceLock::new();

pub(crate) const MAX_PARSED_AST_CACHE_ENTRIES: usize = 256;

/// Releases any in-memory parsed file ASTs retained by `taut-pkg` (e.g. after single-shot CLI loading).
pub fn clear_parsed_ast_cache() {
    if let Some(cache) = AST_CACHE.get() {
        if let Ok(mut guard) = cache.lock() {
            guard.clear();
            guard.shrink_to_fit();
        }
    }
}

pub(crate) fn parse_with_file_id_cached(
    src: &str,
    file_id: u32,
    use_cache: bool,
) -> Result<Program, ParseError> {
    if !use_cache || std::env::var_os("TAUT_NO_CACHE").is_some() {
        return parse_with_file_id(src, file_id);
    }
    let mut hasher = Sha256::new();
    hasher.update(src.as_bytes());
    let digest: [u8; 32] = hasher.finalize().into();
    let key = (file_id, digest);
    let cache = AST_CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    if let Ok(guard) = cache.lock() {
        if let Some(hit) = guard.get(&key) {
            return Ok(hit.clone());
        }
    }
    let parsed = parse_with_file_id(src, file_id)?;
    if let Ok(mut guard) = cache.lock() {
        if guard.len() >= MAX_PARSED_AST_CACHE_ENTRIES {
            guard.clear();
        }
        guard.insert(key, parsed.clone());
    }
    Ok(parsed)
}

/// Compilation mode controlling test file (`*_test.taut`) & `test fn` inclusion (Loom-aligned).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LoadMode {
    /// Production build/run/check: excludes `*_test.taut` files and strips `test fn` items.
    Production,
    /// Test execution: includes `*_test.taut` and `test fn` items for the root package only;
    /// all imported dependency packages are still loaded strictly in `Production` mode.
    Test,
}

#[derive(Debug, Clone, Default)]
pub struct RegistryConfig {
    pub url: String,
    pub auth_env: Option<String>,
}

#[derive(Debug, Clone, Default)]
pub struct DepSpec {
    pub path: String,
    pub git: Option<String>,
    pub rev: Option<String>,
    pub branch: Option<String>,
    pub tag: Option<String>,
    pub subdir: Option<String>,
    pub version: Option<String>,
    pub registry: Option<String>,
    /// Optional environment variable name holding a private Git/HTTP bearer/basic token.
    /// Credentials are NEVER stored in `taut.toml` or `taut.lock`.
    pub auth_env: Option<String>,
    pub configuration: BTreeMap<String, String>,
}

impl DepSpec {
    /// Returns the requested Git reference selector in deterministic precedence order
    /// (`rev` > `tag` > `branch`).
    pub fn git_ref_label(&self) -> Option<&str> {
        self.rev
            .as_deref()
            .or(self.tag.as_deref())
            .or(self.branch.as_deref())
    }
}

/// Parsed `taut.toml` module manifest (Loom-style minimal TOML without external crates).
#[derive(Debug, Clone, Default)]
pub struct TautManifest {
    pub name: String,
    pub version: String,
    pub root_dir: PathBuf,
    /// When true (`private = true` or `publish = false`), refuses accidental publish to public registries.
    pub private: bool,
    /// Optional allow-list of named registries permitted to receive publishes of this package.
    pub publish_registries: Vec<String>,
    /// Optional extra relative file paths to bundle during `taut pkg publish`.
    pub include: Vec<String>,
    /// Per-package forward-compatible language & stdlib API ceiling (`taut = "0.7"`, `D-70`).
    pub taut: Option<String>,
    /// Minimum/preferred bundled toolchain auto-switch target (`toolchain = "taut0.7.2"`, `D-70`).
    pub toolchain: Option<String>,
    /// Explicit per-package compatibility overrides declared under `[compat]` (e.g. `strict_overflow = false`, `D-70`).
    pub compat: BTreeMap<String, String>,
    /// Optional minimum required `taut` compiler SemVer (`min_taut_version = "0.4.0"`).
    pub min_taut_version: Option<String>,
    /// Optional exact pinned `taut` compiler SemVer (`taut_version = "0.4.0"`).
    pub taut_version: Option<String>,
    pub dependencies: BTreeMap<String, DepSpec>,
    /// Named private/public registries declared under `[registries.<name>]`.
    pub registries: BTreeMap<String, RegistryConfig>,
    /// Monorepo workspace member directories declared under `[workspace] members = [...]`.
    pub workspace_members: Vec<String>,
    /// Root/workspace-scoped dependency overrides declared under `[patch.<dep_name>]`.
    pub patches: BTreeMap<String, DepSpec>,
    pub configuration: BTreeMap<String, String>,
}

impl TautManifest {
    pub fn parse(src: &str, root_dir: PathBuf) -> Result<Self, String> {
        let mut manifest = TautManifest {
            root_dir,
            ..Default::default()
        };
        enum Section {
            Root,
            Module,
            Toolchain,
            Compat,
            Workspace,
            Configuration,
            Registry(String),
            Dependencies,
            Dep(String),
            DepConfig(String),
            Patches,
            Patch(String),
        }
        let mut sec = Section::Root;
        let mut raw_lines: Vec<(usize, String)> = Vec::new();
        let mut pending_key_val: Option<(usize, String)> = None;
        for (idx, raw_line) in src.lines().enumerate() {
            let line = strip_toml_comment(raw_line).trim();
            if line.is_empty() {
                continue;
            }
            if let Some((start_idx, mut acc)) = pending_key_val.take() {
                acc.push(' ');
                acc.push_str(line);
                if toml_brackets_balanced(&acc) {
                    raw_lines.push((start_idx, acc));
                } else {
                    pending_key_val = Some((start_idx, acc));
                }
                continue;
            }
            if !line.starts_with('[') && line.contains('=') && !toml_brackets_balanced(line) {
                pending_key_val = Some((idx, line.to_string()));
                continue;
            }
            raw_lines.push((idx, line.to_string()));
        }
        if let Some((start_idx, acc)) = pending_key_val {
            raw_lines.push((start_idx, acc));
        }
        for (idx, line_owned) in raw_lines {
            let line = line_owned.as_str();
            if line.starts_with('[') && line.ends_with(']') {
                let header = line[1..line.len() - 1].trim();
                if header == "module" || header == "package" {
                    sec = Section::Module;
                } else if header == "toolchain" {
                    sec = Section::Toolchain;
                } else if header == "compat" {
                    sec = Section::Compat;
                } else if header == "workspace" {
                    sec = Section::Workspace;
                } else if header == "configuration" || header == "config" {
                    sec = Section::Configuration;
                } else if header == "dependencies" {
                    sec = Section::Dependencies;
                } else if header == "patch" {
                    sec = Section::Patches;
                } else if let Some(reg_name) = header.strip_prefix("registries.") {
                    sec = Section::Registry(reg_name.trim().to_string());
                } else if let Some(patch_dep) = header.strip_prefix("patch.") {
                    sec = Section::Patch(unquote_toml_str(patch_dep.trim()));
                } else if let Some(rest) = header.strip_prefix("dependencies.") {
                    if let Some(dep_name) = rest.strip_suffix(".configuration") {
                        sec = Section::DepConfig(unquote_toml_str(dep_name.trim()));
                    } else if let Some(dep_name) = rest.strip_suffix(".config") {
                        sec = Section::DepConfig(unquote_toml_str(dep_name.trim()));
                    } else {
                        sec = Section::Dep(unquote_toml_str(rest.trim()));
                    }
                } else {
                    sec = Section::Root;
                }
                continue;
            }
            let Some((k, v_raw)) = line.split_once('=') else {
                return Err(format!("taut.toml:{}: expected `key = value`", idx + 1));
            };
            let key = k.trim();
            let v_trimmed = v_raw.trim();
            let val = unquote_toml_str(v_trimmed);
            match &sec {
                Section::Module => match key {
                    "name" => manifest.name = val,
                    "version" => manifest.version = val,
                    "private" => manifest.private = val == "true",
                    "publish" => {
                        if val == "false" {
                            manifest.private = true;
                        } else if v_trimmed.starts_with('[') {
                            manifest.publish_registries = parse_toml_str_array(v_trimmed);
                        }
                    }
                    "publish_registries" => {
                        manifest.publish_registries = parse_toml_str_array(v_trimmed);
                    }
                    "include" => {
                        manifest.include = parse_toml_str_array(v_trimmed);
                    }
                    "taut" => {
                        if !val.is_empty() {
                            manifest.taut = Some(val);
                        }
                    }
                    "toolchain" => {
                        if !val.is_empty() {
                            manifest.toolchain = Some(val);
                        }
                    }
                    "min_taut_version" => {
                        if !val.is_empty() {
                            manifest.min_taut_version = Some(val);
                        }
                    }
                    "taut_version" => {
                        if !val.is_empty() {
                            manifest.taut_version = Some(val);
                        }
                    }
                    _ => {}
                },
                Section::Toolchain => match key {
                    "taut" => {
                        if !val.is_empty() {
                            manifest.taut = Some(val);
                        }
                    }
                    "toolchain" => {
                        if !val.is_empty() {
                            manifest.toolchain = Some(val);
                        }
                    }
                    "min_taut_version" | "min_version" => {
                        if !val.is_empty() {
                            manifest.min_taut_version = Some(val);
                        }
                    }
                    "taut_version" | "version" => {
                        if !val.is_empty() {
                            manifest.taut_version = Some(val);
                        }
                    }
                    _ => {}
                },
                Section::Compat => {
                    manifest.compat.insert(key.to_string(), val);
                }
                Section::Workspace => {
                    if key == "members" {
                        manifest.workspace_members = parse_toml_str_array(v_trimmed);
                    }
                }
                Section::Registry(rname) => {
                    let entry = manifest.registries.entry(rname.clone()).or_default();
                    match key {
                        "url" | "index" => entry.url = val,
                        "auth_env" => entry.auth_env = Some(val),
                        _ => {}
                    }
                }
                Section::Configuration => {
                    manifest.configuration.insert(key.to_string(), val);
                }
                Section::Dependencies => {
                    let dep_name = unquote_toml_str(key);
                    let spec = parse_dep_spec_value(v_trimmed, idx + 1)?;
                    manifest.dependencies.insert(dep_name, spec);
                }
                Section::Patches => {
                    let dep_name = unquote_toml_str(key);
                    let spec = parse_dep_spec_value(v_trimmed, idx + 1)?;
                    manifest.patches.insert(dep_name, spec);
                }
                Section::Dep(dep) => {
                    let entry = manifest.dependencies.entry(dep.clone()).or_default();
                    apply_dep_spec_field(entry, key, v_trimmed, idx + 1)?;
                }
                Section::Patch(dep) => {
                    let entry = manifest.patches.entry(dep.clone()).or_default();
                    apply_dep_spec_field(entry, key, v_trimmed, idx + 1)?;
                }
                Section::DepConfig(dep) => {
                    let entry = manifest.dependencies.entry(dep.clone()).or_default();
                    entry.configuration.insert(key.to_string(), val);
                }
                Section::Root => {
                    if key == "name" && manifest.name.is_empty() {
                        manifest.name = val;
                    }
                }
            }
        }
        Ok(manifest)
    }

    /// Loads `taut.toml` from `dir` without checking the active toolchain version
    /// (used during startup `TAUT_TOOLCHAIN=auto` dispatch before delegating to a newer toolchain).
    pub fn load_from_dir_unchecked(dir: &Path) -> Result<Option<Self>, String> {
        let toml_path = dir.join("taut.toml");
        if !toml_path.is_file() {
            return Ok(None);
        }
        let src = fs::read_to_string(&toml_path)
            .map_err(|e| format!("failed to read `{}`: {}", toml_path.display(), e))?;
        let canon_dir = fs::canonicalize(dir).unwrap_or_else(|_| dir.to_path_buf());
        let manifest = Self::parse(&src, canon_dir)?;
        Ok(Some(manifest))
    }

    pub fn load_from_dir(dir: &Path) -> Result<Option<Self>, String> {
        let Some(manifest) = Self::load_from_dir_unchecked(dir)? else {
            return Ok(None);
        };
        manifest.check_toolchain_version(env!("CARGO_PKG_VERSION"))?;
        Ok(Some(manifest))
    }

    /// Parses a boolean override from `[compat]` (e.g. `strict_overflow = true|false`).
    pub fn compat_bool(&self, key: &str) -> Option<bool> {
        match self.compat.get(key).map(|s| s.trim().to_ascii_lowercase()).as_deref() {
            Some("true" | "1" | "yes" | "on") => Some(true),
            Some("false" | "0" | "no" | "off") => Some(false),
            _ => None,
        }
    }

    /// Parses the forward-compatible `taut = "X.Y"` ceiling if declared.
    pub fn parsed_taut_version(&self) -> Result<Option<toolchain::TautVersion>, String> {
        match self.taut.as_deref() {
            None => Ok(None),
            Some(raw) => toolchain::TautVersion::parse(raw).map(Some).ok_or_else(|| {
                format!(
                    "`{}/taut.toml`: invalid `taut = \"{}\"` (expected `major.minor` or SemVer, e.g. `0.7`)",
                    self.root_dir.display(),
                    raw
                )
            }),
        }
    }

    /// Fail-closed SemVer verification of 3-axis `taut`/`toolchain` (`D-70`) and legacy
    /// `min_taut_version`/`taut_version` declared in `taut.toml`.
    pub fn check_toolchain_version(&self, current_ver: &str) -> Result<(), String> {
        let cur = toolchain::TautVersion::parse(current_ver)
            .ok_or_else(|| format!("invalid current taut version `{}`", current_ver))?;
        if let Some(req_v) = self.parsed_taut_version()? {
            if !cur.satisfies_floor(req_v) {
                let tc_hint = self
                    .toolchain
                    .as_deref()
                    .map(|tc| format!(" (or set `TAUT_TOOLCHAIN=auto` to switch to `{}`)", tc))
                    .unwrap_or_else(|| {
                        " (upgrade your toolchain or set `TAUT_TOOLCHAIN=auto` with a bundled `~/.taut/toolchains/` install)".to_string()
                    });
                return Err(format!(
                    "`{}/taut.toml` requires `taut = \"{}\"` (forward-compatible floor), but active toolchain is `taut {}`{}",
                    self.root_dir.display(),
                    req_v,
                    current_ver,
                    tc_hint
                ));
            }
        }
        if let Some(ref tc) = self.toolchain {
            if !tc.eq_ignore_ascii_case("local")
                && !tc.eq_ignore_ascii_case("default")
                && toolchain::TautVersion::parse(tc).is_none()
            {
                return Err(format!(
                    "`{}/taut.toml`: invalid `toolchain = \"{}\"` (expected e.g. `taut0.7.2`, `0.7.2`, or `local`)",
                    self.root_dir.display(),
                    tc
                ));
            }
        }
        if let Some(ref req) = self.min_taut_version {
            let min_v = toolchain::TautVersion::parse(req).ok_or_else(|| {
                format!(
                    "`{}/taut.toml`: invalid `min_taut_version = \"{}\"` (expected SemVer e.g. `0.4.0`)",
                    self.root_dir.display(),
                    req
                )
            })?;
            if cur < min_v {
                return Err(format!(
                    "`{}/taut.toml` requires `taut >= {}` (`min_taut_version`), but active toolchain is `taut {}`",
                    self.root_dir.display(),
                    req,
                    current_ver
                ));
            }
        }
        if let Some(ref pinned) = self.taut_version {
            let pin_v = toolchain::TautVersion::parse(pinned).ok_or_else(|| {
                format!(
                    "`{}/taut.toml`: invalid `taut_version = \"{}\"` (expected SemVer e.g. `0.4.0`)",
                    self.root_dir.display(),
                    pinned
                )
            })?;
            if cur.as_tuple() != pin_v.as_tuple() {
                return Err(format!(
                    "`{}/taut.toml` pins exact toolchain `taut_version = \"{}\"` , but active toolchain is `taut {}`",
                    self.root_dir.display(),
                    pinned,
                    current_ver
                ));
            }
        }
        Ok(())
    }

    /// Resolves a named registry alias (from `[registries.<alias>]`) or returns the raw URL/path.
    pub fn resolve_registry<'a>(&'a self, name_or_url: &'a str) -> (&'a str, Option<&'a str>) {
        if let Some(cfg) = self.registries.get(name_or_url) {
            (&cfg.url, cfg.auth_env.as_deref())
        } else {
            (name_or_url, None)
        }
    }
}

pub(crate) fn parse_toml_str_array(raw: &str) -> Vec<String> {
    let inner = raw.trim().trim_start_matches('[').trim_end_matches(']');
    inner
        .split(',')
        .map(|s| unquote_toml_str(s.trim()))
        .filter(|s| !s.is_empty())
        .collect()
}

pub(crate) fn toml_brackets_balanced(s: &str) -> bool {
    let mut in_dq = false;
    let mut in_sq = false;
    let mut esc = false;
    let mut brack: i32 = 0;
    let mut brace: i32 = 0;
    for ch in s.chars() {
        if esc {
            esc = false;
            continue;
        }
        if in_dq {
            if ch == '\\' {
                esc = true;
            } else if ch == '"' {
                in_dq = false;
            }
            continue;
        }
        if in_sq {
            if ch == '\'' {
                in_sq = false;
            }
            continue;
        }
        match ch {
            '"' => in_dq = true,
            '\'' => in_sq = true,
            '[' => brack += 1,
            ']' => brack -= 1,
            '{' => brace += 1,
            '}' => brace -= 1,
            _ => {}
        }
    }
    brack <= 0 && brace <= 0
}

fn parse_toml_inline_table(raw: &str, line_no: usize) -> Result<Vec<(String, String)>, String> {
    let trimmed = raw.trim();
    if !trimmed.starts_with('{') || !trimmed.ends_with('}') {
        return Err(format!(
            "taut.toml:{}: malformed inline table `{}` (expected `{{ key = value, ... }}`)",
            line_no, trimmed
        ));
    }
    let inner = &trimmed[1..trimmed.len() - 1];
    let mut parts: Vec<&str> = Vec::new();
    let mut start = 0usize;
    let mut in_dq = false;
    let mut in_sq = false;
    let mut esc = false;
    let mut brace = 0i32;
    let mut brack = 0i32;
    for (i, ch) in inner.char_indices() {
        if esc {
            esc = false;
            continue;
        }
        if in_dq {
            if ch == '\\' {
                esc = true;
            } else if ch == '"' {
                in_dq = false;
            }
            continue;
        }
        if in_sq {
            if ch == '\'' {
                in_sq = false;
            }
            continue;
        }
        match ch {
            '"' => in_dq = true,
            '\'' => in_sq = true,
            '{' => brace += 1,
            '}' => brace -= 1,
            '[' => brack += 1,
            ']' => brack -= 1,
            ',' if brace == 0 && brack == 0 => {
                parts.push(&inner[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    parts.push(&inner[start..]);

    let mut out = Vec::new();
    for part in parts {
        let p = part.trim();
        if p.is_empty() {
            continue;
        }
        let Some((k, v)) = p.split_once('=') else {
            return Err(format!(
                "taut.toml:{}: expected `key = value` inside inline table, found `{}`",
                line_no, p
            ));
        };
        out.push((unquote_toml_str(k.trim()), v.trim().to_string()));
    }
    Ok(out)
}

fn apply_dep_spec_field(
    entry: &mut DepSpec,
    key: &str,
    v_trimmed: &str,
    line_no: usize,
) -> Result<(), String> {
    let val = unquote_toml_str(v_trimmed);
    match key {
        "path" => entry.path = val,
        "git" => {
            if !val.is_empty() {
                entry.git = Some(val);
            }
        }
        "rev" => {
            if !val.is_empty() {
                entry.rev = Some(val);
            }
        }
        "branch" => {
            if !val.is_empty() {
                entry.branch = Some(val);
            }
        }
        "tag" => {
            if !val.is_empty() {
                entry.tag = Some(val);
            }
        }
        "subdir" => {
            if !val.is_empty() {
                entry.subdir = Some(val);
            }
        }
        "version" => {
            if !val.is_empty() {
                entry.version = Some(val);
            }
        }
        "registry" => {
            if !val.is_empty() {
                entry.registry = Some(val);
            }
        }
        "auth_env" => {
            if !val.is_empty() {
                entry.auth_env = Some(val);
            }
        }
        "configuration" | "config" if v_trimmed.starts_with('{') => {
            for (ck, cv) in parse_toml_inline_table(v_trimmed, line_no)? {
                entry.configuration.insert(ck, unquote_toml_str(&cv));
            }
        }
        _ => {}
    }
    Ok(())
}

fn parse_dep_spec_value(v_trimmed: &str, line_no: usize) -> Result<DepSpec, String> {
    let mut spec = DepSpec::default();
    if v_trimmed.starts_with('{') {
        for (k, v) in parse_toml_inline_table(v_trimmed, line_no)? {
            apply_dep_spec_field(&mut spec, &k, &v, line_no)?;
        }
    } else {
        let ver = unquote_toml_str(v_trimmed);
        if !ver.is_empty() {
            spec.version = Some(ver);
        }
    }
    Ok(spec)
}

/// Walk upward from `start` to find an enclosing workspace manifest (`[workspace] members = [...]`).
pub fn find_enclosing_workspace(start: &Path) -> Result<Option<TautManifest>, String> {
    let base = if start.is_file() {
        start.parent().unwrap_or_else(|| Path::new("."))
    } else {
        start
    };
    let mut cur = fs::canonicalize(base).unwrap_or_else(|_| base.to_path_buf());
    for _ in 0..16 {
        if let Some(m) = TautManifest::load_from_dir(&cur)? {
            if !m.workspace_members.is_empty() || !m.patches.is_empty() {
                return Ok(Some(m));
            }
        }
        if !cur.pop() {
            break;
        }
    }
    Ok(None)
}

/// Resolve all member package directories declared in the enclosing `[workspace] members = [...]`
/// manifest (supports exact relative paths as well as `dir/*` wildcard suffixes).
pub fn resolve_workspace_member_dirs(start: &Path) -> Result<Vec<PathBuf>, String> {
    let ws = find_enclosing_workspace(start)?.ok_or_else(|| {
        format!(
            "no `[workspace]` manifest with `members` found enclosing `{}`",
            start.display()
        )
    })?;
    if ws.workspace_members.is_empty() {
        return Err(format!(
            "workspace manifest `{}` declares no `members`",
            ws.root_dir.join("taut.toml").display()
        ));
    }
    let mut out = Vec::new();
    for pat in &ws.workspace_members {
        if let Some(prefix) = pat.strip_suffix("/*") {
            let parent = ws.root_dir.join(prefix);
            let mut subdirs: Vec<PathBuf> = fs::read_dir(&parent)
                .map_err(|e| format!("failed to read workspace glob `{}`: {}", parent.display(), e))?
                .flatten()
                .map(|e| e.path())
                .filter(|p| p.is_dir() && p.join("taut.toml").is_file())
                .collect();
            subdirs.sort();
            for d in subdirs {
                let canon = fs::canonicalize(&d).unwrap_or(d);
                if !out.contains(&canon) {
                    out.push(canon);
                }
            }
        } else {
            let mdir = ws.root_dir.join(pat);
            if !mdir.is_dir() {
                return Err(format!(
                    "workspace member `{}` does not exist (`{}`)",
                    pat,
                    mdir.display()
                ));
            }
            let canon = fs::canonicalize(&mdir).unwrap_or(mdir);
            if !out.contains(&canon) {
                out.push(canon);
            }
        }
    }
    Ok(out)
}

pub(crate) fn strip_toml_comment(line: &str) -> &str {
    let mut in_str = false;
    let mut escaped = false;
    for (i, ch) in line.char_indices() {
        if escaped {
            escaped = false;
            continue;
        }
        if ch == '\\' && in_str {
            escaped = true;
            continue;
        }
        if ch == '"' {
            in_str = !in_str;
            continue;
        }
        if ch == '#' && !in_str {
            return &line[..i];
        }
    }
    line
}

pub(crate) fn unquote_toml_str(s: &str) -> String {
    let s = s.trim();
    if s.len() >= 2 && s.starts_with('"') && s.ends_with('"') {
        s[1..s.len() - 1]
            .replace("\\\"", "\"")
            .replace("\\\\", "\\")
            .replace("\\n", "\n")
    } else if s.len() >= 2 && s.starts_with('\'') && s.ends_with('\'') {
        s[1..s.len() - 1].to_string()
    } else {
        s.to_string()
    }
}

/// Walk upward from `start` to find the nearest enclosing `taut.toml` module manifest
/// without rejecting newer `taut`/`toolchain` requirements (for `TAUT_TOOLCHAIN=auto` dispatch).
pub fn find_enclosing_manifest_unchecked(start: &Path) -> Result<Option<TautManifest>, String> {
    let base = if start.is_file() {
        start.parent().unwrap_or_else(|| Path::new("."))
    } else {
        start
    };
    let mut cur = fs::canonicalize(base).unwrap_or_else(|_| base.to_path_buf());
    for _ in 0..16 {
        if let Some(m) = TautManifest::load_from_dir_unchecked(&cur)? {
            if m.name.is_empty() && !m.workspace_members.is_empty() {
                if !cur.pop() {
                    break;
                }
                continue;
            }
            return Ok(Some(m));
        }
        if !cur.pop() {
            break;
        }
    }
    Ok(None)
}

/// Walk upward from `start` to find the nearest enclosing `taut.toml` module manifest.
pub fn find_enclosing_manifest(start: &Path) -> Result<Option<TautManifest>, String> {
    let base = if start.is_file() {
        start.parent().unwrap_or_else(|| Path::new("."))
    } else {
        start
    };
    let mut cur = fs::canonicalize(base).unwrap_or_else(|_| base.to_path_buf());
    for _ in 0..16 {
        if let Some(m) = TautManifest::load_from_dir(&cur)? {
            // Skip pure workspace-root manifests (`[workspace]` without `[package] name`):
            // those are resolved by `find_enclosing_workspace` and must NOT turn unrelated
            // standalone `.taut` files (e.g. `examples/*.taut`) into directory packages!
            if m.name.is_empty() && !m.workspace_members.is_empty() {
                if !cur.pop() {
                    break;
                }
                continue;
            }
            return Ok(Some(m));
        }
        if !cur.pop() {
            break;
        }
    }
    Ok(None)
}

pub fn is_test_source_file(path: &Path) -> bool {
    path.file_name()
        .and_then(|n| n.to_str())
        .is_some_and(|n| n.ends_with("_test.taut") || n.ends_with("_test.taut.md"))
}

pub(crate) fn is_package_source_file(path: &Path) -> bool {
    path.is_file()
        && (path.extension().and_then(|e| e.to_str()) == Some("taut")
            || taut_syntax::literate::is_literate_module_path(path))
}

/// Discover all Taut package directories recursively under `root`, stopping at nested
/// `taut.toml` module boundaries (and ignoring `.git`, `target`, `node_modules`, hidden dirs),
/// matching Loom's `test_packages` discovery model.
pub fn discover_test_packages(root: &Path) -> Result<Vec<PathBuf>, String> {
    let mut out = Vec::new();
    discover_packages_rec(root, true, &mut out)?;
    out.sort();
    Ok(out)
}

pub(crate) fn discover_packages_rec(dir: &Path, is_root: bool, out: &mut Vec<PathBuf>) -> Result<(), String> {
    if !dir.is_dir() {
        if dir.is_file()
            && (dir.extension().and_then(|e| e.to_str()) == Some("taut")
                || taut_syntax::literate::is_markdown_path(dir))
        {
            out.push(dir.to_path_buf());
        }
        return Ok(());
    }
    if !is_root && dir.join("taut.toml").is_file() {
        // Nested module boundary: still discover packages inside it only when explicitly requested
        // or treat it as its own root boundary.
        return Ok(());
    }
    let mut has_tn = false;
    let mut subdirs = Vec::new();
    let entries = fs::read_dir(dir)
        .map_err(|e| format!("failed to list `{}`: {}", dir.display(), e))?;
    for entry in entries {
        let entry = entry.map_err(|e| e.to_string())?;
        let path = entry.path();
        let name = entry.file_name().to_string_lossy().into_owned();
        if name.starts_with('.') || name == "target" || name == "node_modules" {
            continue;
        }
        if is_package_source_file(&path) {
            has_tn = true;
        } else if path.is_dir() {
            subdirs.push(path);
        }
    }
    if has_tn {
        out.push(dir.to_path_buf());
    }
    subdirs.sort();
    for sub in subdirs {
        discover_packages_rec(&sub, false, out)?;
    }
    Ok(())
}

/// Export table for a loaded package/module.
#[derive(Debug, Clone, Default)]
pub(crate) struct PackageExports {
    #[allow(dead_code)]
    pub(crate) package_id: u32,
    /// Package root ID (shared across all subpackages under the same `taut.toml` or `std/` root).
    pub(crate) pkg_root_id: u32,
    /// All package IDs whose files belong to this logical package (includes preloaded sibling files).
    pub(crate) included_pkgs: BTreeSet<u32>,
    pub(crate) stem: String,
    /// Publicly exported symbol name -> actual lowered/resolved symbol name in merged `Program`.
    pub(crate) pub_symbols: BTreeMap<String, String>,
    /// Package-private (`pub(pkg)`) symbol name -> actual lowered/resolved symbol name.
    pub(crate) pkg_symbols: BTreeMap<String, String>,
    /// Publicly exported symbol name -> defining package ID(s) for strict visibility checking.
    pub(crate) pub_symbol_pkgs: BTreeMap<String, BTreeSet<u32>>,
    /// All top-level symbol names defined in this package (pub + pub(pkg) + private) for clearer diagnostics.
    pub(crate) all_symbols: BTreeSet<String>,
    /// Publicly exported attribute short name -> canonical resolved attribute ID
    /// (e.g. `"get" -> "std.web.app.get"` or `"kernel" -> "gpu.kernel"`).
    pub(crate) pub_attrs: BTreeMap<String, String>,
    /// Package-private (`pub(pkg)`) attribute short name -> canonical resolved attribute ID.
    pub(crate) pkg_attrs: BTreeMap<String, String>,
    /// All attribute short names declared in this package (pub + pub(pkg) + private) for `E0105` privacy checks.
    pub(crate) all_attrs: BTreeSet<String>,
}

impl PackageExports {
    pub(crate) fn effective_for_caller(&self, caller_root_id: u32) -> Self {
        let mut out = self.clone();
        if caller_root_id != 0 && self.pkg_root_id == caller_root_id {
            for (k, v) in &self.pkg_symbols {
                out.pub_symbols.entry(k.clone()).or_insert_with(|| v.clone());
            }
            for (k, v) in &self.pkg_attrs {
                out.pub_attrs.entry(k.clone()).or_insert_with(|| v.clone());
            }
        }
        out
    }

    pub(crate) fn included_pkgs_vec(&self) -> Vec<u32> {
        let mut out: Vec<u32> = self.included_pkgs.iter().copied().collect();
        if out.is_empty() && self.package_id != 0 {
            out.push(self.package_id);
        }
        out
    }

    pub(crate) fn pkgs_for_symbol(&self, sym: &str) -> Vec<u32> {
        if let Some(ps) = self.pub_symbol_pkgs.get(sym) {
            if !ps.is_empty() {
                return ps.iter().copied().collect();
            }
        }
        self.included_pkgs_vec()
    }
}

/// Per-file namespace bindings created by its `import` statements.
#[derive(Debug, Clone, Default)]
pub(crate) struct LocalBindings {
    /// Namespace alias (e.g. `math` from `import demo.math` or `m` from `import demo.math as m`)
    /// -> `(stem, pub_symbol_map, all_symbols)`
    pub(crate) namespaces: BTreeMap<String, PackageExports>,
    /// Direct unqualified symbol aliases (from `import pkg.{A as B}` or collision-mangled imports):
    /// local_name -> (target_name, allowed_pkg_ids; empty = same-package collision rename)
    pub(crate) direct_aliases: BTreeMap<String, (String, Vec<u32>)>,
    /// Direct unqualified attributes visible in this file (from same package, `import pkg.*`,
    /// `import pkg.{attr}`, or `import pkg.{attr as local}`): local_name -> canonical_attr_id.
    pub(crate) direct_attrs: BTreeMap<String, String>,
    /// Unqualified symbol names that are ambiguous in this file because multiple wildcard `.*`
    /// imports export colliding signatures: `sym -> sorted package names`.
    pub(crate) ambiguous_locals: BTreeMap<String, Vec<String>>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum PackageKey {
    Dir(PathBuf),
    /// Standalone single-file CLI script entrypoint (outside any package directory).
    Script(PathBuf),
}

pub(crate) struct ProjectLoader {
    pub(crate) visited: BTreeMap<PackageKey, PackageExports>,
    pub(crate) loading: BTreeSet<PackageKey>,
    pub(crate) loading_stack: Vec<PackageKey>,
    pub(crate) loaded_files: BTreeSet<PathBuf>,
    pub(crate) source_files: Vec<String>,
    pub(crate) file_packages: Vec<u32>,
    pub(crate) file_pkg_roots: Vec<u32>,
    pub(crate) pkg_root_ids: BTreeMap<PathBuf, u32>,
    pub(crate) test_file_ids: Vec<u32>,
    pub(crate) file_visibility: Vec<FileVisibility>,
    pub(crate) next_package_id: u32,
    /// Tracks already-claimed global function overload signatures in `out_items` so distinct
    /// packages defining identical `(fn_name, erased_param_sig)` don't collide at codegen time,
    /// while intra-package and complementary cross-package overloads (e.g. `abs(Int)` + `abs(Float)`)
    /// merge cleanly without mangling!
    pub(crate) global_fn_sigs: BTreeMap<String, BTreeSet<String>>,
    pub(crate) global_const_names: BTreeSet<String>,
    pub(crate) global_extern_names: BTreeSet<String>,
    pub(crate) global_type_aliases: BTreeMap<String, TypeAliasDecl>,
    pub(crate) global_type_alias_names: BTreeSet<String>,
    pub(crate) global_type_names: BTreeSet<String>,
    pub(crate) out_items: Vec<Item>,
    pub(crate) build_config: BTreeMap<String, String>,
    pub(crate) file_overlays: BTreeMap<PathBuf, String>,
    /// Root & workspace-level `[patch.<dep>]` overrides (applied transitively across all deps).
    pub(crate) root_patches: BTreeMap<String, (PathBuf, DepSpec)>,
    /// Workspace member name -> directory map (for zero-config monorepo imports).
    pub(crate) workspace_members_map: BTreeMap<String, PathBuf>,
    /// Diagnostics collected during module-qualified attribute resolution (`E0216` / `E0105`).
    pub(crate) attr_diagnostics: Vec<ComptimeDiagnostic>,
    /// File IDs whose source contained any `@cfg(...)` or `@target(...)` attribute (`DEF-54`).
    pub(crate) target_filtered_files: BTreeSet<u32>,
}

/// Load a `.taut` file OR a Taut package directory in `Production` or `Test` mode, resolving all
/// legacy string imports, Go-style dotted imports (`import pkg.subpkg [as alias]`),
/// wildcard imports (`import pkg.subpkg.*`), and selective imports (`import pkg.subpkg.{A, B as C}`),
/// then running `@cfg`, `comptime` + macros, and `@derive(...)`.
pub fn load_package(entry: &Path, mode: LoadMode) -> Result<Program, String> {
    load_package_with_config(entry, mode, &BTreeMap::new())
}

pub fn load_package_with_config(
    entry: &Path,
    mode: LoadMode,
    extra_config: &BTreeMap<String, String>,
) -> Result<Program, String> {
    load_package_with_overlays(entry, mode, extra_config, &BTreeMap::new())
}

pub fn load_package_with_overlays(
    entry: &Path,
    mode: LoadMode,
    extra_config: &BTreeMap<String, String>,
    overlays: &BTreeMap<PathBuf, String>,
) -> Result<Program, String> {
    let manifest = find_enclosing_manifest(entry)?;
    if let Some(ref m) = manifest {
        dep_graph::check_manifest_dep_cycles(&m.root_dir)?;
    }
    let ws_manifest = find_enclosing_workspace(entry)?;
    let mut build_config = manifest
        .as_ref()
        .map(|m| m.configuration.clone())
        .unwrap_or_default();
    for (k, v) in extra_config {
        build_config.insert(k.clone(), v.clone());
    }
    let mut root_patches: BTreeMap<String, (PathBuf, DepSpec)> = BTreeMap::new();
    let mut workspace_members_map: BTreeMap<String, PathBuf> = BTreeMap::new();
    if let Some(ws) = &ws_manifest {
        for (dep, spec) in &ws.patches {
            root_patches.insert(dep.clone(), (ws.root_dir.clone(), spec.clone()));
        }
        for mem in &ws.workspace_members {
            let mdir = ws.root_dir.join(mem);
            if let Ok(Some(mm)) = TautManifest::load_from_dir(&mdir) {
                if !mm.name.is_empty() {
                    workspace_members_map.insert(mm.name.clone(), mm.root_dir);
                }
            }
        }
    }
    if let Some(m) = &manifest {
        for (dep, spec) in &m.patches {
            root_patches.insert(dep.clone(), (m.root_dir.clone(), spec.clone()));
        }
    }
    let mut canon_overlays = BTreeMap::new();
    for (p, text) in overlays {
        let cp = fs::canonicalize(p).unwrap_or_else(|_| p.clone());
        canon_overlays.insert(cp, text.clone());
    }

    let mut loader = ProjectLoader {
        visited: BTreeMap::new(),
        loading: BTreeSet::new(),
        loading_stack: Vec::new(),
        loaded_files: BTreeSet::new(),
        source_files: vec!["<inline>".to_string()],
        file_packages: vec![0],
        file_pkg_roots: vec![0],
        pkg_root_ids: BTreeMap::new(),
        test_file_ids: Vec::new(),
        file_visibility: vec![FileVisibility::default()],
        next_package_id: 1,
        global_fn_sigs: BTreeMap::new(),
        global_const_names: BTreeSet::new(),
        global_extern_names: BTreeSet::new(),
        global_type_aliases: BTreeMap::new(),
        global_type_alias_names: BTreeSet::new(),
        global_type_names: BTreeSet::new(),
        out_items: Vec::new(),
        build_config,
        file_overlays: canon_overlays,
        root_patches,
        workspace_members_map,
        attr_diagnostics: Vec::new(),
        target_filtered_files: BTreeSet::new(),
    };

    if entry.is_dir() {
        let canon = fs::canonicalize(entry).unwrap_or_else(|_| entry.to_path_buf());
        loader.load_dir_package(&canon, mode, manifest.as_ref(), true)?;
    } else {
        let canon = fs::canonicalize(entry).unwrap_or_else(|_| entry.to_path_buf());
        let parent = canon.parent().unwrap_or_else(|| Path::new("."));
        // If the user explicitly passed a `*_test.taut` file (e.g. `taut check main_test.taut`),
        // automatically include test files so the explicitly requested file is NEVER silently skipped!
        let is_explicit_test_file = is_test_source_file(&canon);
        let eff_mode = if is_explicit_test_file {
            LoadMode::Test
        } else {
            mode
        };
        // If this file sits inside a `taut.toml`-governed package directory (or is a `*_test.taut`
        // file in a directory with sibling production `.taut` files), load the whole package directory
        // so sibling files share private declarations (Loom directory-as-package semantics!).
        let is_virtual_overlay = loader.file_overlays.contains_key(&canon) && !canon.exists();
        let has_manifest_in_parent = manifest.is_some();
        let parent_canon = fs::canonicalize(parent).unwrap_or_else(|_| parent.to_path_buf());
        let parent_has_prod = dir_has_prod_tn_files(&parent_canon);
        let in_std_pkg_dir = !is_virtual_overlay
            && parent_has_prod
            && find_std_root(&canon).is_some_and(|sr| {
                let sr_c = fs::canonicalize(&sr).unwrap_or(sr);
                parent_canon != sr_c && parent_canon.starts_with(&sr_c)
            });
        // Only treat an explicit `*_test.taut` outside a `taut.toml` package as a directory-package
        // test entry when the directory actually contains production package files (white-box test).
        // Standalone test scripts (e.g. `std/stdlib_r3_test.taut`, `examples/systems_test.taut`)
        // load as isolated single-file scripts so they do not merge unrelated sibling tests.
        let is_test_pkg_entry =
            mode == LoadMode::Test && is_explicit_test_file && !is_virtual_overlay && parent_has_prod;
        let in_manifest_pkg_dir = has_manifest_in_parent
            && (parent_has_prod || !is_explicit_test_file || count_test_tn_files(&parent_canon) <= 1);
        let is_standalone_md = taut_syntax::literate::is_markdown_path(&canon)
            && !taut_syntax::literate::is_literate_module_path(&canon);
        if !is_standalone_md
            && !is_virtual_overlay
            && (in_manifest_pkg_dir || in_std_pkg_dir || is_test_pkg_entry)
        {
            loader.load_dir_package(&parent_canon, eff_mode, manifest.as_ref(), true)?;
        } else {
            loader.load_single_file(&canon, eff_mode, manifest.as_ref(), true)?;
        }
        // Fail-closed guard: an explicitly requested source file must never be silently omitted.
        if !is_standalone_md && !loader.loaded_files.contains(&canon) {
            return Err(format!(
                "explicitly requested file `{}` was not loaded by package loader",
                canon.display()
            ));
        }
    }

    pkg_rss_checkpoint("pkg:after_load_files");
    let mut prog = Program {
        items: loader.out_items,
        source_files: loader.source_files,
        file_packages: loader.file_packages,
        file_pkg_roots: loader.file_pkg_roots,
        test_file_ids: loader.test_file_ids,
        file_visibility: loader.file_visibility,
        build_config: loader.build_config,
        comptime_items: Vec::new(),
        comptime_diagnostics: loader.attr_diagnostics,
        comptime_artifacts: BTreeMap::new(),
        node_provenance: Default::default(),
        target_cfg: taut_syntax::active_target_cfg(),
        target_filtered_files: loader.target_filtered_files,
        embedded_assets: Vec::new(),
        embedded_dir_consts: BTreeMap::new(),
    };
    drop(loader.visited);
    drop(loader.loading);
    drop(loader.loading_stack);
    drop(loader.loaded_files);
    drop(loader.pkg_root_ids);
    drop(loader.global_fn_sigs);
    drop(loader.global_const_names);
    drop(loader.global_extern_names);
    drop(loader.global_type_aliases);
    drop(loader.global_type_alias_names);
    drop(loader.global_type_names);
    drop(loader.file_overlays);
    drop(loader.root_patches);
    drop(loader.workspace_members_map);
    prog.items.shrink_to_fit();
    pkg_rss_checkpoint("pkg:after_drop_loader");
    embed::resolve_embedded_assets(&mut prog);
    taut_syntax::expand_program(&mut prog)?;
    embed::verify_post_expansion_embed_hygiene(&mut prog);
    // Enforce per-package `taut = "X.Y"` stdlib API version ceilings (`E0236`, `D-70`).
    enforce_std_api_ceilings(&mut prog, entry, manifest.as_ref())?;
    prog.items.shrink_to_fit();
    pkg_rss_checkpoint("pkg:after_expand_program");
    Ok(prog)
}

fn enforce_std_api_ceilings(
    prog: &mut Program,
    entry: &Path,
    root_manifest: Option<&TautManifest>,
) -> Result<(), String> {
    let mut dir_cache: BTreeMap<PathBuf, Option<(toolchain::TautVersion, String)>> = BTreeMap::new();
    let mut file_ceilings: BTreeMap<u32, (toolchain::TautVersion, String)> = BTreeMap::new();
    let root_dir_canon = root_manifest.map(|m| m.root_dir.clone());
    let root_ceiling = match root_manifest {
        Some(m) => m
            .parsed_taut_version()?
            .map(|v| (v, m.root_dir.join("taut.toml").display().to_string())),
        None => None,
    };

    for (fid, path_str) in prog.source_files.iter().enumerate() {
        if fid == 0 || path_str.starts_with('<') {
            continue;
        }
        let norm = path_str.replace('\\', "/");
        if norm.contains("/std/") || norm.starts_with("std/") {
            continue;
        }
        let p = Path::new(path_str);
        let dir = p.parent().unwrap_or_else(|| Path::new(".")).to_path_buf();
        let entry_val = if let Some(cached) = dir_cache.get(&dir) {
            cached.clone()
        } else {
            let computed = if root_dir_canon
                .as_ref()
                .is_some_and(|rd| dir == *rd || dir.starts_with(rd))
            {
                root_ceiling.clone()
            } else {
                match find_enclosing_manifest(&dir)? {
                    Some(m) => m
                        .parsed_taut_version()?
                        .map(|v| (v, m.root_dir.join("taut.toml").display().to_string())),
                    None => None,
                }
            };
            dir_cache.insert(dir, computed.clone());
            computed
        };
        if let Some(ceiling) = entry_val {
            file_ceilings.insert(fid as u32, ceiling);
        }
    }

    if file_ceilings.is_empty() {
        return Ok(());
    }
    let Some(api_dir) = toolchain::discover_api_dir(entry) else {
        return Ok(());
    };
    let Ok(version_index) = api_version_index::load_std_api_version_index(&api_dir) else {
        return Ok(());
    };
    api_version_index::check_program_std_api_version(prog, &file_ceilings, &version_index);
    Ok(())
}

pub(crate) enum ResolvedImportTarget {
    Dir(PathBuf),
    /// Dotted import where the last segment is an exported item inside the resolved directory
    /// package (e.g. `import std.text.contains` or `import std.collections.HashMap`).
    ItemInDir { dir: PathBuf, item: String },
}

pub(crate) fn canonical_attr_id(a: &AttrDecl, file_path: &Path, manifest: Option<&TautManifest>) -> String {
    for ma in &a.attrs {
        if ma.name == "builtin_attr" {
            if let Some(arg) = ma.args.first() {
                if let ExprKind::Str(s) = &arg.value.kind {
                    return s.clone();
                }
            }
        }
    }
    if a.name.contains('.') {
        return a.name.clone();
    }
    let dir_path = file_path.parent().unwrap_or(file_path);
    let rel_dir_dotted = |base: &Path, dp: &Path| -> Option<String> {
        let rel = dp.strip_prefix(base).ok()?;
        let s = rel.to_string_lossy().replace('\\', "/");
        let dotted = s.trim_matches('/').replace('/', ".");
        Some(dotted)
    };
    if let Some(std_root) = find_std_root(file_path) {
        let std_canon = fs::canonicalize(&std_root).unwrap_or(std_root);
        let dir_canon = fs::canonicalize(dir_path).unwrap_or_else(|_| dir_path.to_path_buf());
        if let Some(d) = rel_dir_dotted(&std_canon, &dir_canon) {
            return if d.is_empty() {
                format!("std.{}", a.name)
            } else {
                format!("std.{}.{}", d, a.name)
            };
        }
    }
    if let Some(m) = manifest {
        if !m.name.is_empty() {
            let m_canon = fs::canonicalize(&m.root_dir).unwrap_or_else(|_| m.root_dir.clone());
            let dir_canon = fs::canonicalize(dir_path).unwrap_or_else(|_| dir_path.to_path_buf());
            if let Some(d) = rel_dir_dotted(&m_canon, &dir_canon) {
                return if d.is_empty() {
                    format!("{}.{}", m.name, a.name)
                } else {
                    format!("{}.{}.{}", m.name, d, a.name)
                };
            }
        }
    }
    let stem = source_file_stem(file_path);
    if !stem.is_empty() {
        format!("{}.{}", stem, a.name)
    } else {
        a.name.clone()
    }
}

pub(crate) fn source_file_stem(path: &Path) -> String {
    if let Some(name) = path.file_name().and_then(|s| s.to_str()) {
        if let Some(base) = name.strip_suffix(".taut.md") {
            return base.to_string();
        }
    }
    path.file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("")
        .to_string()
}


pub mod api_version_index;
pub mod dep_graph;
mod loader;
mod pkg_ops;
mod rewrite;
pub mod toolchain;

pub use api_version_index::*;
pub use dep_graph::*;
pub use pkg_ops::*;
pub use toolchain::*;
use loader::*;
use rewrite::*;


#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use taut_syntax::parse;

    #[test]
    fn resolves_recursive_imports_utf8_and_loop_control() {
        let dir = std::env::temp_dir().join(format!("taut_import_test_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("mylib")).unwrap();
        fs::write(
            dir.join("mylib/base.taut"),
            "pure fn internal_greet() Text { \"你好 Taut\" }\npub fn greet() Text { internal_greet() }\n",
        )
        .unwrap();
        fs::write(
            dir.join("mylib/helper.taut"),
            "pub fn count_to(n Int) Int {\n  let _s = internal_greet()\n  var i = 0\n  while i < n {\n    i += 1\n    if i == 2 { continue }\n    if i == 5 { break }\n  }\n  i\n}\n",
        )
        .unwrap();
        let entry = dir.join("app.taut");
        fs::write(
            &entry,
            "import mylib\npub fn main() Int { mylib.count_to(10) }\n",
        )
        .unwrap();

        let prog = load_program_with_imports(&entry).expect("should load with directory package import");
        // Negative control: file-level import `import mylib.base` MUST fail closed with E0110!
        fs::write(&entry, "import mylib.base\npub fn main() Int { 0 }\n").unwrap();
        let file_imp_err = load_program_with_imports(&entry)
            .expect_err("file-level import must fail closed with E0110 under D-26");
        assert!(
            file_imp_err.contains("E0110"),
            "expected E0110 for file-level import, got: {}",
            file_imp_err
        );
        let _ = fs::remove_dir_all(&dir);
        assert_eq!(prog.items.len(), 4);
        if let Item::Fn(f) = &prog.items[0] {
            assert_eq!(f.name, "internal_greet");
            if let Some(tail) = &f.body.tail {
                assert_eq!(tail.kind, ExprKind::Str("你好 Taut".into()));
            } else {
                panic!("expected tail str");
            }
        } else {
            panic!("expected internal_greet first");
        }
    }

    #[test]
    fn loads_directory_packages_and_discovers_tests() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .join("examples/modules_demo");
        let pkgs = discover_test_packages(&root).expect("discover_test_packages must succeed");
        assert_eq!(pkgs.len(), 2, "expected app & util packages under root boundary; got {:?}", pkgs);
        let nested_pkgs = discover_test_packages(&root.join("mathlib"))
            .expect("nested mathlib module discovery must succeed");
        assert_eq!(nested_pkgs.len(), 1, "expected mathlib package; got {:?}", nested_pkgs);

        let prod = load_package(&root.join("app"), LoadMode::Production)
            .expect("production load of modules_demo/app must succeed");
        assert!(
            !prod.items.iter().any(|i| matches!(i, Item::Fn(f) if f.is_test)),
            "production mode must strip inline test fns"
        );
        assert!(prod.items.iter().any(|i| matches!(i, Item::Fn(f) if f.name == "main")));

        let test_prog = load_package(&root.join("mathlib"), LoadMode::Test)
            .expect("test load of modules_demo/mathlib must succeed");
        assert!(!test_prog.test_file_ids.is_empty(), "mathlib_test.taut must be marked as test file");
        assert!(
            test_prog.items.iter().any(|i| matches!(i, Item::Fn(f) if f.is_test)),
            "test mode must load test fn items"
        );
    }

    #[test]
    fn binary_package_bundle_private_git_auth_and_workspace_members() {
        let ws_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../..");
        let members = resolve_workspace_member_dirs(&ws_root)
            .expect("workspace member dirs must resolve cleanly");
        assert!(
            members.len() >= 4,
            "expected at least 4 ecosystem workspace members, got {:?}",
            members
        );

        let bearer = build_git_auth_args("https://git.corp.internal/org/repo.git", Some("ghp_secret123"));
        assert_eq!(bearer, vec!["-c", "http.extraHeader=Authorization: Bearer ghp_secret123"]);
        let basic = build_git_auth_args("https://git.corp.internal/org/repo.git", Some("x-access-token:tok"));
        assert_eq!(basic.len(), 2);
        assert!(basic[1].starts_with("http.extraHeader=Authorization: Basic "));
        assert!(build_git_auth_args("git@git.corp.internal:org/repo.git", Some("tok")).is_empty());
        assert!(build_git_auth_args("https://git.corp.internal/org/repo.git", None).is_empty());

        let tmp = std::env::temp_dir().join(format!("taut_bin_pkg_test_{}", std::process::id()));
        let src_dir = tmp.join("src_pkg");
        let dst_dir = tmp.join("dst_pkg");
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(src_dir.join("assets")).unwrap();
        std::fs::write(
            src_dir.join("taut.toml"),
            "[package]\nname = \"binpkg\"\nversion = \"0.1.0\"\ninclude = [\"assets/blob.bin\"]\n",
        )
        .unwrap();
        std::fs::write(src_dir.join("lib.taut"), "pub pure fn id(x Int) Int { x }\n").unwrap();
        let raw_bin: Vec<u8> = vec![0x89, 0x50, 0x4E, 0x47, 0x00, 0xFF, 0xFE, 0x42, 0x13, 0x37];
        std::fs::write(src_dir.join("assets/blob.bin"), &raw_bin).unwrap();

        let (digest, bundle_json) = pack_package_json(&src_dir, "binpkg", "0.1.0")
            .expect("pack_package_json must encode binary assets via base64");
        assert!(bundle_json.contains("\"encoding\": \"base64\""));
        let unpacked_digest = unpack_package_json(bundle_json.as_bytes(), &dst_dir, Some(&digest))
            .expect("unpack_package_json must decode binary assets and verify SHA-256");
        assert_eq!(unpacked_digest, digest);
        assert_eq!(std::fs::read(dst_dir.join("assets/blob.bin")).unwrap(), raw_bin);

        assert!(unpack_package_json(bundle_json.as_bytes(), &dst_dir, Some("0000000000000000")).is_err());
        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn structured_quote_splicing_and_pure_taut_generic_enum_and_json_derives() {
        let quote_src = r#"
pub record Point {
    x Int
    y Int
}

comptime fn gen_accessor(info TypeInfo) QuoteItems {
    let T = type_of(info.name)
    let f0 = info.fields[0].name
    let f1 = info.fields[1].name
    let sum_e = quote expr { unquote_field(p, f0) + unquote_field(p, f1) }
    let items_a = quote items {
        pub pure fn point_sum(p T) Int {
            unquote(sum_e)
        }
    }
    let items_b = quote items {
        pub pure fn point_field_count() Int {
            var n = 0
            comptime for f in info.fields {
                n = n + 1
            }
            n
        }
    }
    items_a ++ items_b
}

comptime {
    gen_accessor(type_info[Point]())
}
"#;
        let qprog = parse(quote_src).expect("structured quote splicing must parse & expand");
        let fn_names: Vec<_> = qprog
            .items
            .iter()
            .filter_map(|it| match it {
                Item::Fn(f) => Some(f.name.as_str()),
                _ => None,
            })
            .collect();
        assert!(fn_names.contains(&"point_sum"), "expected point_sum in {:?}", fn_names);
        assert!(fn_names.contains(&"point_field_count"), "expected point_field_count in {:?}", fn_names);

        let tmp = std::env::temp_dir().join(format!("taut_pure_derive_test_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();
        let entry = tmp.join("main.taut");
        std::fs::write(
            &entry,
            r#"import std.core as ops
import std.core.{Positive}
import std.encoding.serde
import std.encoding.json

@derive(Eq, Hash, Display)
pub record Pair[A, B] {
    first A
    second B
}

@derive(Eq, Hash, Display, ToJson, FromJson)
@serde.tag("kind")
pub enum Shape {
    Empty
    Circle(Int)
}

@derive(ToJson, FromJson, JsonSchema)
pub record Config {
    @serde.rename("max_retries")
    @doc("Retry cap")
    retries Positive
    @serde.skip_if_none
    label Option[Text]
}
"#,
        )
        .unwrap();
        let loaded = load_package(&entry, LoadMode::Production).expect("pure-Taut derives must load cleanly");
        let has_impl = |target_prefix: &str, iface: &str| {
            loaded.items.iter().any(|it| match it {
                Item::Impl(imp) => {
                    imp.target_ty.display_name().starts_with(target_prefix)
                        && imp.interface.as_ref().is_some_and(|i| i.display_name() == iface)
                }
                _ => false,
            })
        };
        assert!(has_impl("Pair[A, B]", "Eq"));
        assert!(has_impl("Pair[A, B]", "Hash"));
        assert!(has_impl("Pair[A, B]", "Display"));
        assert!(has_impl("Shape", "Eq"));
        assert!(has_impl("Shape", "Hash"));
        assert!(has_impl("Shape", "Display"));
        assert!(has_impl("Shape", "ToJson"));
        assert!(has_impl("Shape", "FromJson"));
        assert!(has_impl("Config", "ToJson"));
        assert!(has_impl("Config", "FromJson"));
        assert!(has_impl("Config", "JsonSchema"));
        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn package_audit_passes_workspace_and_rejects_leaked_git_secret_or_missing_asset() {
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();
        let members = resolve_workspace_member_dirs(repo_root).expect("workspace members");
        assert!(members.len() >= 4, "expected all 4 ecosystem packages");
        for m in &members {
            let report = audit_package(m).expect("workspace package audit");
            assert!(
                report.ok && report.errors.is_empty(),
                "workspace package `{}` failed audit: {:?}",
                report.package,
                report.errors
            );
        }

        let tmp = std::env::temp_dir().join(format!(
            "taut_audit_test_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();
        std::fs::write(
            tmp.join("taut.toml"),
            r#"[package]
name = "leaky_pkg"
version = "0.1.0"
include = ["missing_native.c"]

[registries.corp]
url = "https://bot:ghp_supersecret123@registry.example.com"

[dependencies.priv_dep]
git = "https://oauth2:glpat-secret999@gitlab.example.com/team/priv.git"
"#,
        )
        .unwrap();
        std::fs::write(tmp.join("lib.taut"), "pub fn ok() Int { 1 }\n").unwrap();
        std::fs::write(tmp.join("taut.lock"), "version = 1\n# tampered\n").unwrap();

        let bad = audit_package(&tmp).expect("audit report");
        assert!(!bad.ok, "expected audit failure on secret/asset/lockfile violations");
        assert!(bad.errors.iter().any(|e| e.contains("missing_native.c")));
        assert!(bad.errors.iter().any(|e| e.contains("[registries.corp].url")));
        assert!(bad.errors.iter().any(|e| e.contains("priv_dep")));
        assert!(bad.errors.iter().any(|e| e.contains("taut.lock")));
        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn split_repo_export_bundles_all_workspace_packages_with_native_shims_and_lockfiles() {
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();
        let members = resolve_workspace_member_dirs(repo_root).expect("workspace members");
        let tmp = std::env::temp_dir().join(format!(
            "taut_split_export_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp);
        for m in &members {
            let folder = m.file_name().unwrap();
            let dst = tmp.join(folder);
            let (pkg_name, locked, digest) =
                export_standalone_package_repo(m, &dst).expect("standalone export must succeed");
            assert!(!pkg_name.is_empty() && locked >= 1 && digest.len() == 64);
            assert!(dst.join("taut.toml").is_file());
            assert!(dst.join("taut.lock").is_file());
            let lock_txt = std::fs::read_to_string(dst.join("taut.lock")).unwrap();
            assert!(
                lock_txt.contains("source = \"path:.\""),
                "exported taut.lock must use portable `path:.` root source, got:\n{}",
                lock_txt
            );
            let relocated = tmp.join(format!("{}_relocated", folder.to_string_lossy()));
            std::fs::rename(&dst, &relocated).unwrap();
            assert!(
                verify_lockfile(&relocated).is_ok(),
                "exported taut.lock must verify after relocating directory"
            );
            std::fs::rename(&relocated, &dst).unwrap();
            if pkg_name == "taut_desktop" {
                assert!(dst.join("webview_linux.c").is_file());
                assert!(dst.join("webview_windows.c").is_file());
                assert!(dst.join("webview_macos.m").is_file());
            }
            if pkg_name == "taut_ai" {
                assert!(dst.join("nccl_shim.c").is_file());
            }
        }
        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn literate_markdown_loads_directly_and_supports_taut_md_module_imports() {
        let tmp = std::env::temp_dir().join(format!(
            "taut_literate_import_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(tmp.join("calc")).unwrap();

        let lib_md = tmp.join("calc/calc.taut.md");
        std::fs::write(
            &lib_md,
            "# Calc Library\n\nProse before code.\n\n```taut\npub pure fn triple(x Int) Int { x * 3 }\n```\n",
        )
        .unwrap();

        let app_md = tmp.join("guide.md");
        std::fs::write(
            &app_md,
            "# Guide\n\n```bash\necho hello\n```\n\n```taut\nimport calc\npub fn main() Int { calc.triple(14) }\n```\n\n```taut,compile_fail\nthis is not valid syntax @@@\n```\n",
        )
        .unwrap();

        let prog = load_program_with_imports(&app_md).expect("literate .md importing .taut.md must load");
        let fns: Vec<(&str, usize)> = prog
            .items
            .iter()
            .filter_map(|it| match it {
                Item::Fn(f) => Some((f.name.as_str(), f.span.line)),
                _ => None,
            })
            .collect();
        assert!(fns.contains(&("triple", 6)), "expected triple at line 6, got {:?}", fns);
        assert!(fns.contains(&("main", 9)), "expected main at line 9, got {:?}", fns);

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn kova_p1_taut_toml_toolchain_version_lock() {
        let tmp = std::env::temp_dir().join(format!(
            "taut_ver_lock_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();

        // 1. Satisfied min_taut_version & taut_version
        let cur = env!("CARGO_PKG_VERSION");
        let ok_toml = format!(
            "[package]\nname = \"kova_ok\"\nversion = \"0.1.0\"\nmin_taut_version = \"0.4.0\"\ntaut_version = \"{}\"\n",
            cur
        );
        std::fs::write(tmp.join("taut.toml"), &ok_toml).unwrap();
        let m = TautManifest::load_from_dir(&tmp)
            .expect("matching version lock must load")
            .expect("manifest present");
        assert_eq!(m.min_taut_version.as_deref(), Some("0.4.0"));
        assert_eq!(m.taut_version.as_deref(), Some(cur));

        // 2. Unsatisfied min_taut_version -> fail closed!
        std::fs::write(
            tmp.join("taut.toml"),
            "[package]\nname = \"kova_future\"\nversion = \"0.1.0\"\nmin_taut_version = \"99.0.0\"\n",
        )
        .unwrap();
        let err_min = TautManifest::load_from_dir(&tmp).unwrap_err();
        assert!(
            err_min.contains("min_taut_version") && err_min.contains("99.0.0"),
            "unexpected min_taut_version error: {}",
            err_min
        );

        // 3. Mismatched exact taut_version -> fail closed!
        std::fs::write(
            tmp.join("taut.toml"),
            "[toolchain]\ntaut_version = \"0.2.0\"\n",
        )
        .unwrap();
        let err_pin = TautManifest::load_from_dir(&tmp).unwrap_err();
        assert!(
            err_pin.contains("taut_version") && err_pin.contains("0.2.0"),
            "unexpected taut_version error: {}",
            err_pin
        );

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn round5_a1_explicit_test_file_a2_cross_module_comptime_and_b2_cycle_error() {
        let pid = std::process::id();
        let tmp = std::env::temp_dir().join(format!("taut_round5_pkg_{}", pid));
        let _ = std::fs::remove_dir_all(&tmp);

        // A1: explicit `*_test.taut` inside a `taut.toml`-governed package MUST be loaded (never skipped!).
        let a1 = tmp.join("a1_pkg");
        std::fs::create_dir_all(&a1).unwrap();
        std::fs::write(a1.join("taut.toml"), "[package]\nname = \"a1_pkg\"\nversion = \"0.1.0\"\n").unwrap();
        std::fs::write(a1.join("main.taut"), "pub fn ok() Int { 1 }\n").unwrap();
        std::fs::write(
            a1.join("main_test.taut"),
            "@test fn broken_test() { assert missing_fn_xyz() == 1 }\n",
        )
        .unwrap();
        let prog_a1 = load_program_with_imports(&a1.join("main_test.taut"))
            .expect("explicit main_test.taut must load");
        assert!(
            prog_a1.items.iter().any(|it| matches!(it, Item::Fn(f) if f.name == "broken_test")),
            "explicitly passed main_test.taut MUST NOT be silently skipped under taut.toml!"
        );

        // A2: cross-module `comptime { ... }` generated `pub` functions (including dynamic
        // `unquote_ident(nm)` declaration names!) MUST be visible to importers in Stage-1!
        let a2 = tmp.join("a2_pkg");
        std::fs::create_dir_all(a2.join("gen")).unwrap();
        std::fs::write(a2.join("taut.toml"), "[package]\nname = \"a2_pkg\"\nversion = \"0.1.0\"\n").unwrap();
        std::fs::write(
            a2.join("gen/enc.taut"),
            r#"
comptime fn emit_enc(nm Text, bias Int) Any {
    quote items {
        pub pure fn unquote_ident(nm)(a Int, b Int) Int {
            a + b + unquote(bias)
        }
    }
}
comptime { emit_enc("enc_add", 0) }
comptime { emit_enc("enc_add_bias", 10) }
"#,
        )
        .unwrap();
        std::fs::write(
            a2.join("main.taut"),
            "import gen\npub fn main() Int { gen.enc_add(20, 12) + gen.enc_add_bias(0, 0) }\n",
        )
        .unwrap();
        let prog_a2 = load_program_with_imports(&a2.join("main.taut"))
            .expect("cross-module comptime-generated pub fn with unquote_ident must load cleanly");
        assert!(
            prog_a2.items.iter().any(|it| matches!(it, Item::Fn(f) if f.name == "enc_add"))
                && prog_a2.items.iter().any(|it| matches!(it, Item::Fn(f) if f.name == "enc_add_bias")),
            "comptime-generated `enc_add` & `enc_add_bias` via unquote_ident must be exported across modules"
        );

        // B2: circular package dependency MUST report explicit cycle chain instead of silent empty exports!
        let b2 = tmp.join("b2_pkg");
        std::fs::create_dir_all(b2.join("alpha")).unwrap();
        std::fs::create_dir_all(b2.join("beta")).unwrap();
        std::fs::write(b2.join("taut.toml"), "[package]\nname = \"b2_pkg\"\nversion = \"0.1.0\"\n").unwrap();
        std::fs::write(b2.join("alpha/a.taut"), "import beta\npub fn fa() Int { beta.fb() }\n").unwrap();
        std::fs::write(b2.join("beta/b.taut"), "import alpha\npub fn fb() Int { alpha.fa() }\n").unwrap();
        let err_cycle = load_program_with_imports(&b2.join("alpha/a.taut"))
            .expect_err("circular package dependency must fail closed");
        assert!(
            err_cycle.contains("circular package dependency:")
                && err_cycle.contains("alpha")
                && err_cycle.contains("beta"),
            "expected explicit circular package dependency chain, got: {}",
            err_cycle
        );

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn wave6a_parallel_per_file_parse_matches_serial_deterministically() {
        struct SerialParseEnvGuard(Option<std::ffi::OsString>);
        impl SerialParseEnvGuard {
            fn set_serial(enable: bool) -> Self {
                let prev = std::env::var_os("TAUT_SERIAL_PARSE");
                unsafe {
                    if enable {
                        std::env::set_var("TAUT_SERIAL_PARSE", "1");
                    } else {
                        std::env::remove_var("TAUT_SERIAL_PARSE");
                    }
                }
                Self(prev)
            }
        }
        impl Drop for SerialParseEnvGuard {
            fn drop(&mut self) {
                unsafe {
                    match &self.0 {
                        Some(v) => std::env::set_var("TAUT_SERIAL_PARSE", v),
                        None => std::env::remove_var("TAUT_SERIAL_PARSE"),
                    }
                }
            }
        }

        let tmp = std::env::temp_dir().join(format!(
            "taut_wave6a_par_parse_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp);
        let pkg = tmp.join("bigpkg");
        std::fs::create_dir_all(&pkg).unwrap();
        std::fs::write(
            pkg.join("taut.toml"),
            "[package]\nname = \"bigpkg\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
        for i in 0..12 {
            std::fs::write(
                pkg.join(format!("m{:02}.taut", i)),
                format!(
                    "pub record R{i} {{ val Int }}\npub pure fn f{i}(x Int) Int ensures result == x + {i} {{ x + {i} }}\n"
                ),
            )
            .unwrap();
        }

        let par_prog = {
            let _g = SerialParseEnvGuard::set_serial(false);
            load_package(&pkg, LoadMode::Production).expect("parallel package load")
        };
        let ser_prog = {
            let _g = SerialParseEnvGuard::set_serial(true);
            load_package(&pkg, LoadMode::Production).expect("serial package load")
        };
        assert_eq!(par_prog.source_files, ser_prog.source_files);
        assert_eq!(par_prog.file_packages, ser_prog.file_packages);
        assert_eq!(par_prog.items.len(), ser_prog.items.len());
        assert_eq!(format!("{:?}", par_prog.items), format!("{:?}", ser_prog.items));

        // Deterministic error ordering: syntax errors in BOTH `m02` and `m09` must always report `m02` first.
        std::fs::write(pkg.join("m02.taut"), "pub fn broken( { }\n").unwrap();
        std::fs::write(pkg.join("m09.taut"), "pub fn also_broken( { }\n").unwrap();
        let par_err = {
            let _g = SerialParseEnvGuard::set_serial(false);
            load_package(&pkg, LoadMode::Production).expect_err("expected parse error")
        };
        let ser_err = {
            let _g = SerialParseEnvGuard::set_serial(true);
            load_package(&pkg, LoadMode::Production).expect_err("expected parse error")
        };
        assert_eq!(par_err, ser_err);
        assert!(par_err.contains("m02.taut"), "expected m02.taut error first, got: {}", par_err);

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn cross_package_trait_name_collision_mangles_cleanly() {
        let tmp = std::env::temp_dir().join(format!(
            "taut_trait_collision_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(tmp.join("alpha")).unwrap();
        std::fs::create_dir_all(tmp.join("beta")).unwrap();

        std::fs::write(
            tmp.join("alpha/alpha.taut"),
            "pub trait Writer {\n    fn write_a(self) Int\n}\npub record A { x Int }\nimpl Writer for A {\n    pub fn write_a(self) Int { self.x }\n}\n",
        )
        .unwrap();
        std::fs::write(
            tmp.join("beta/beta.taut"),
            "pub trait Writer {\n    fn write_b(self) Int\n}\npub record B { y Int }\nimpl Writer for B {\n    pub fn write_b(self) Int { self.y }\n}\npub fn call_b[W Writer](w W) Int { w.write_b() }\n",
        )
        .unwrap();
        std::fs::write(
            tmp.join("main.taut"),
            "import alpha\nimport beta\npub fn main() Int {\n    let a = alpha.A { x = 10 }\n    let b = beta.B { y = 32 }\n    a.write_a() + beta.call_b(b)\n}\n",
        )
        .unwrap();

        let prog = load_program_with_imports(&tmp.join("main.taut"))
            .expect("colliding trait names across packages must load cleanly");
        let trait_names: Vec<String> = prog
            .items
            .iter()
            .filter_map(|it| match it {
                Item::Interface(i) => Some(i.name.clone()),
                _ => None,
            })
            .collect();
        assert_eq!(
            trait_names.len(),
            2,
            "expected both colliding traits to survive distinct mangling, got {:?}",
            trait_names
        );
        assert_ne!(
            trait_names[0], trait_names[1],
            "colliding traits across packages must have distinct names: {:?}",
            trait_names
        );
        assert!(
            trait_names.iter().any(|n| n == "Writer")
                && trait_names.iter().any(|n| n.ends_with("__Writer")),
            "expected unmangled + __pN__Writer mangled pair, got {:?}",
            trait_names
        );

        let _ = std::fs::remove_dir_all(&tmp);
    }
}
