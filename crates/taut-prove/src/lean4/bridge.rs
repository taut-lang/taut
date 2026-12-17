//! Seamless, Zero-Split-Brain `@verify.lean(...)` Bridge, Incremental Cert Cache & Scaffolding.
//!
//! Connects Taut's verifier (`taut check` / `taut build` / `taut test`) directly to Lean 4:
//! 1. Single-source named propositions (`TautObligation.<fn>_ensures*`) exported directly from Taut AST.
//! 2. Supports BOTH inline tactics (`@verify.lean(by = "...")`) and external proof files
//!    (`@verify.lean(proof = "proofs/lemmas.lean", theorem = "...")`).
//! 3. Anti-split-brain audit stub (`_root_.TautObligation.<fn>_ensures` + `#print axioms`)
//!    enforcing 0 `sorryAx`, 0 custom axioms, 0 `unsafe`/`implemented_by`/`native_decide`.
//! 4. Content-addressed persistent disk certificate cache (`<cache_root>/lean_certs/<sha256>.json`),
//!    giving 0 ms cache hits on unchanged specs/proofs and automatic fail-closed re-verification
//!    whenever either the `.taut` spec/cone OR the `.lean` proof file changes.

use super::*;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

pub const LEAN4_BRIDGE_CERT_FORMAT: &str = "taut-lean4-bridge-cert-v1";

pub static ALLOWED_LEAN4_AXIOMS: &[&str] = &["propext", "Classical.choice", "Quot.sound"];

pub(super) static BRIDGE_TMP_SEQ: AtomicU64 = AtomicU64::new(1);

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VerifyLeanSpec {
    Inline {
        tactic: String,
        span: Span,
    },
    External {
        proof_path: String,
        theorem: Option<String>,
        span: Span,
        /// True when authored with unified positional syntax `@verify.lean("path/to/File.lean#thm")`.
        positional: bool,
    },
}

#[derive(Debug, Clone)]
pub struct Lean4FnObligationInfo {
    pub fn_name: String,
    pub lean_fn_name: String,
    pub emitted_def: bool,
    pub has_unsafe_or_extern_dep: bool,
    pub unsafe_reason: Option<String>,
    pub clause_prop_names: Vec<String>,
    pub combined_prop_name: String,
}

#[derive(Debug, Clone)]
pub struct Lean4BridgeSpecOutput {
    pub module_name: String,
    pub spec_lean: String,
    pub fn_obligations: BTreeMap<String, Lean4FnObligationInfo>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Lean4BridgeCert {
    pub format: String,
    pub vc_key: String,
    pub fn_name: String,
    pub lean_version: String,
    pub spec_sha256: String,
    pub proof_sha256: String,
    pub axioms: Vec<String>,
    pub cert_sha256: String,
}

#[derive(Debug, Clone)]
pub struct Lean4BridgeOutcome {
    pub vc_key: String,
    pub cached: bool,
    pub axioms: Vec<String>,
    pub elapsed_ms: f64,
    pub proof_target: String,
}

pub fn is_verify_lean_attr_name(name: &str) -> bool {
    name == "verify.lean" || name == "lean" || name.ends_with(".verify.lean")
}

pub fn is_verify_pin_attr_name(name: &str) -> bool {
    name == "verify.pin" || name.ends_with(".verify.pin")
}

pub fn has_verify_lean_attr(f: &FnDecl) -> bool {
    f.attrs.iter().any(|a| is_verify_lean_attr_name(&a.name))
}

/// Parses `@verify.pin("path/to/File.lean#thm")` or `@verify.pin(proof = "path/to/File.lean", theorem = "thm")`
/// when it references a `.lean` proof file, returning `None` for non-Lean pin references.
pub fn parse_verify_pin_lean_spec(f: &FnDecl) -> Option<VerifyLeanSpec> {
    for attr in &f.attrs {
        if !is_verify_pin_attr_name(&attr.name) {
            continue;
        }
        if attr.args.len() == 1 && attr.args[0].key.is_none() {
            if let ExprKind::Str(ref raw) = attr.args[0].value.kind {
                let trimmed = raw.trim();
                let (file_part, thm_part) = match trimmed.split_once('#') {
                    Some((fp, tp)) => (fp.trim(), Some(tp.trim())),
                    None => (trimmed, None),
                };
                if file_part.ends_with(".lean") {
                    let theorem = thm_part
                        .filter(|t| !t.is_empty())
                        .map(ToString::to_string);
                    return Some(VerifyLeanSpec::External {
                        proof_path: file_part.to_string(),
                        theorem,
                        span: attr.span,
                        positional: true,
                    });
                }
            }
            continue;
        }
        let mut proof_val: Option<String> = None;
        let mut theorem_val: Option<String> = None;
        for arg in &attr.args {
            let Some(ref key) = arg.key else {
                continue;
            };
            let ExprKind::Str(ref s) = arg.value.kind else {
                continue;
            };
            match key.as_str() {
                "proof" => proof_val = Some(s.trim().to_string()),
                "theorem" => {
                    let t = s.trim();
                    if !t.is_empty() {
                        theorem_val = Some(t.to_string());
                    }
                }
                _ => {}
            }
        }
        if let Some(proof_path) = proof_val
            && proof_path.ends_with(".lean")
        {
            return Some(VerifyLeanSpec::External {
                proof_path,
                theorem: theorem_val,
                span: attr.span,
                positional: false,
            });
        }
    }
    None
}

pub fn has_lean_verify_pin_attr(f: &FnDecl) -> bool {
    parse_verify_pin_lean_spec(f).is_some()
}

pub fn program_has_verify_lean(program: &Program) -> bool {
    program.items.iter().any(|it| match it {
        Item::Fn(f) => has_verify_lean_attr(f),
        Item::Impl(imp) => imp.methods.iter().any(has_verify_lean_attr),
        _ => false,
    })
}

pub fn program_has_verify_lean_or_pin(program: &Program) -> bool {
    program.items.iter().any(|it| match it {
        Item::Fn(f) => has_verify_lean_attr(f) || has_lean_verify_pin_attr(f),
        Item::Impl(imp) => imp
            .methods
            .iter()
            .any(|m| has_verify_lean_attr(m) || has_lean_verify_pin_attr(m)),
        _ => false,
    })
}

/// Parses and validates `@verify.lean(...)` on a function declaration.
/// Accepts:
/// - `@verify.lean("proofs/lean4/Foo.lean#theorem_name")` (unified shorthand matching `@verify.pin`)
/// - `@verify.lean(by = "<tactic>")`
/// - `@verify.lean(proof = "<rel_path>", theorem = "<opt_name>")`
pub fn parse_verify_lean_attr(f: &FnDecl) -> Result<Option<VerifyLeanSpec>, (String, Span)> {
    let mut found: Option<VerifyLeanSpec> = None;
    for attr in &f.attrs {
        if !is_verify_lean_attr_name(&attr.name) {
            continue;
        }
        if found.is_some() {
            return Err((
                format!(
                    "duplicate `@verify.lean` attribute on `{}` (at most one is allowed)",
                    f.name
                ),
                attr.span,
            ));
        }
        if attr.args.len() == 1 && attr.args[0].key.is_none() {
            let ExprKind::Str(ref raw) = attr.args[0].value.kind else {
                return Err((
                    "`@verify.lean(...)` positional argument must be a string literal (e.g. `@verify.lean(\"proofs/lean4/Foo.lean#thm\")`)".to_string(),
                    attr.args[0].value.span,
                ));
            };
            let trimmed = raw.trim();
            if trimmed.is_empty() {
                return Err((
                    "`@verify.lean(...)` proof reference cannot be empty".to_string(),
                    attr.args[0].value.span,
                ));
            }
            let (proof_path, theorem) = if let Some((fp, tp)) = trimmed.split_once('#') {
                let fp = fp.trim();
                let tp = tp.trim();
                if fp.is_empty() {
                    return Err((
                        "`@verify.lean(\"...#...\")` requires a `.lean` file path before `#`".to_string(),
                        attr.args[0].value.span,
                    ));
                }
                if tp.is_empty() {
                    return Err((
                        "`@verify.lean(\"...#...\")` requires a theorem name after `#`".to_string(),
                        attr.args[0].value.span,
                    ));
                }
                (fp.to_string(), Some(tp.to_string()))
            } else {
                (trimmed.to_string(), None)
            };
            found = Some(VerifyLeanSpec::External {
                proof_path,
                theorem,
                span: attr.span,
                positional: true,
            });
            continue;
        }
        let mut by_val: Option<String> = None;
        let mut proof_val: Option<String> = None;
        let mut theorem_val: Option<String> = None;
        for arg in &attr.args {
            let Some(ref key) = arg.key else {
                return Err((
                    "`@verify.lean` accepts either a single positional `\"path/to/File.lean#thm\"` string or named arguments (`by = \"...\"` or `proof = \"...\", theorem = \"...\"`)".to_string(),
                    arg.value.span,
                ));
            };
            let ExprKind::Str(ref s) = arg.value.kind else {
                return Err((
                    format!(
                        "`@verify.lean` argument `{}` must be a string literal",
                        key
                    ),
                    arg.value.span,
                ));
            };
            match key.as_str() {
                "by" => {
                    if by_val.is_some() {
                        return Err((
                            "duplicate `by` argument in `@verify.lean`".to_string(),
                            arg.value.span,
                        ));
                    }
                    by_val = Some(s.clone());
                }
                "proof" => {
                    if proof_val.is_some() {
                        return Err((
                            "duplicate `proof` argument in `@verify.lean`".to_string(),
                            arg.value.span,
                        ));
                    }
                    proof_val = Some(s.clone());
                }
                "theorem" => {
                    if theorem_val.is_some() {
                        return Err((
                            "duplicate `theorem` argument in `@verify.lean`".to_string(),
                            arg.value.span,
                        ));
                    }
                    theorem_val = Some(s.clone());
                }
                other => {
                    return Err((
                        format!(
                            "unknown `@verify.lean` argument `{}` (expected `by`, `proof`, or `theorem`)",
                            other
                        ),
                        arg.value.span,
                    ));
                }
            }
        }
        match (by_val, proof_val, theorem_val) {
            (Some(tactic), None, None) => {
                if tactic.trim().is_empty() {
                    return Err((
                        "`@verify.lean(by = \"...\")` tactic script cannot be empty".to_string(),
                        attr.span,
                    ));
                }
                found = Some(VerifyLeanSpec::Inline {
                    tactic,
                    span: attr.span,
                });
            }
            (Some(_), Some(_), _) | (Some(_), _, Some(_)) => {
                return Err((
                    "`@verify.lean` cannot combine inline `by = \"...\"` with external `proof` / `theorem`".to_string(),
                    attr.span,
                ));
            }
            (None, Some(proof_path), theorem) => {
                if proof_path.trim().is_empty() {
                    return Err((
                        "`@verify.lean(proof = \"...\")` path cannot be empty".to_string(),
                        attr.span,
                    ));
                }
                if let Some(ref thm) = theorem
                    && thm.trim().is_empty()
                {
                    return Err((
                        "`@verify.lean(theorem = \"...\")` theorem name cannot be empty".to_string(),
                        attr.span,
                    ));
                }
                found = Some(VerifyLeanSpec::External {
                    proof_path,
                    theorem,
                    span: attr.span,
                    positional: false,
                });
            }
            (None, None, _) => {
                return Err((
                    "`@verify.lean` requires `\"path/to/File.lean#thm\"`, `by = \"<tactic>\"`, or `proof = \"<path.lean>\"`".to_string(),
                    attr.span,
                ));
            }
        }
    }
    Ok(found)
}

/// Finds the nearest ancestor directory containing `taut.toml`.
pub fn find_workspace_root_for_file(file_path: &Path) -> Option<PathBuf> {
    let start = if file_path.is_dir() {
        file_path
    } else {
        file_path.parent()?
    };
    let mut cur = start;
    loop {
        if cur.join("taut.toml").is_file() {
            return Some(cur.to_path_buf());
        }
        let Some(parent) = cur.parent() else {
            return None;
        };
        if parent == cur {
            return None;
        }
        cur = parent;
    }
}

/// Resolves an external `@verify.lean(proof = "...")` path deterministically relative to the
/// `.taut` source file directory or workspace root (`taut.toml`).
pub fn resolve_lean_proof_path(program: &Program, file_id: u32, rel_proof: &str) -> PathBuf {
    let p = Path::new(rel_proof);
    if p.is_absolute() {
        return p.to_path_buf();
    }
    let src_path = program
        .source_files
        .get(file_id as usize)
        .filter(|s| !s.is_empty() && !s.starts_with('<'))
        .map(|s| {
            let pb = PathBuf::from(s);
            if pb.is_absolute() {
                pb
            } else {
                std::env::current_dir()
                    .ok()
                    .map(|cwd| cwd.join(&pb))
                    .unwrap_or(pb)
            }
        });
    let src_dir = src_path
        .as_deref()
        .and_then(|sp| sp.parent())
        .filter(|d| !d.as_os_str().is_empty())
        .map(Path::to_path_buf);
    let pkg_root = src_path.as_deref().and_then(find_workspace_root_for_file);

    let cand_src = src_dir.as_ref().map(|d| d.join(p));
    let cand_ws = pkg_root.as_ref().map(|d| d.join(p));

    if let Some(ref c) = cand_src
        && c.is_file()
    {
        return c.clone();
    }
    if let Some(ref c) = cand_ws
        && c.is_file()
    {
        return c.clone();
    }
    let norm = rel_proof.replace('\\', "/");
    if norm.starts_with("proofs/")
        && let Some(c) = cand_ws
    {
        return c;
    }
    cand_src
        .or(cand_ws)
        .unwrap_or_else(|| PathBuf::from(rel_proof))
}

/// Computes the canonical read-only `.taut/lean/<pkg>/TautSpec.lean` output path for a file
/// when a source path exists on disk.
pub fn default_taut_lean_spec_path(program: &Program, file_id: u32) -> Option<PathBuf> {
    let src_str = program.source_files.get(file_id as usize)?;
    if src_str.is_empty() || src_str == "<memory>" || src_str == "<stdin>" {
        return None;
    }
    let src_path = Path::new(src_str);
    let ws_root = find_workspace_root_for_file(src_path);
    let (base_dir, pkg_slug) = if let Some(root) = ws_root {
        let slug = root
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("pkg")
            .to_string();
        (root, sanitize_slug(&slug))
    } else {
        let parent = src_path.parent()?.to_path_buf();
        if parent.as_os_str().is_empty() {
            return None;
        }
        let slug = src_path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("module")
            .to_string();
        (parent, sanitize_slug(&slug))
    };
    Some(base_dir.join(".taut").join("lean").join(pkg_slug).join("TautSpec.lean"))
}

pub fn module_ident_for_program_file(program: &Program, file_id: u32) -> String {
    let stem = program
        .source_files
        .get(file_id as usize)
        .and_then(|s| Path::new(s).file_stem())
        .and_then(|s| s.to_str())
        .unwrap_or("TautModule");
    let slug = sanitize_slug(stem);
    format!("TautSpec_{}", slug)
}

fn sanitize_slug(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() || out.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        format!("m_{}", out)
    } else {
        out
    }
}

/// Returns the cached `lean --version` first line (memoized in-process and on disk via
/// `worker::resolve_lean_binary_and_version`, avoiding repeated `elan` proxy overhead).
pub fn lean_version_tag() -> String {
    #[cfg(target_arch = "wasm32")]
    {
        return "wasm32-unavailable".to_string();
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        super::worker::resolve_lean_binary_and_version(None)
            .map(|(_, ver)| ver)
            .unwrap_or_else(|| "lean-unavailable".to_string())
    }
}

/// Strips Lean 4 line comments (`-- ...`), nested block comments (`/- ... -/`), string literals,
/// raw string literals (`r#*"..."#*`), and char literals, preserving newlines and guillemets.
pub fn strip_lean_comments_and_strings(src: &str) -> String {
    super::audit::strip_lean_comments_ex(src, true)
}

/// Fail-closed static scanner rejecting incomplete or unsound Lean 4 constructs in user proofs.
pub fn contains_unsound_bridge_token(src: &str) -> Option<&'static str> {
    super::audit::contains_unsound_lean_token(src)
}

/// Parses Lean 4's `#print axioms <thm_name>` output fail-closed, rejecting any axiom outside
/// `{propext, Classical.choice, Quot.sound}` (specifically rejecting `sorryAx`,
/// `Lean.ofReduceBool`, `Lean.trustCompiler`, and any user-declared `axiom`).
pub fn parse_and_validate_print_axioms(stdout: &str, thm_name: &str) -> Result<Vec<String>, String> {
    let no_axioms_pat = format!("'{}' does not depend on any axioms", thm_name);
    if stdout.contains(&no_axioms_pat) {
        return Ok(Vec::new());
    }
    let dep_prefix = format!("'{}' depends on axioms: [", thm_name);
    for line in stdout.lines() {
        if let Some(rest) = line.split(&dep_prefix).nth(1)
            && let Some(inner) = rest.split(']').next()
        {
            let mut axioms: Vec<String> = inner
                .split(',')
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
                .collect();
            axioms.sort();
            let disallowed: Vec<&str> = axioms
                .iter()
                .map(|a| a.as_str())
                .filter(|a| !ALLOWED_LEAN4_AXIOMS.contains(a))
                .collect();
            if !disallowed.is_empty() {
                return Err(format!(
                    "Lean 4 proof depends on disallowed axiom(s): [{}] (only standard Lean kernel axioms {:?} are permitted)",
                    disallowed.join(", "),
                    ALLOWED_LEAN4_AXIOMS
                ));
            }
            return Ok(axioms);
        }
    }
    Err(format!(
        "missing `#print axioms {}` output from Lean 4 kernel (fail-closed):\n{}",
        thm_name, stdout
    ))
}

/// Computes the deterministic content-addressed verification cache key for a `@verify.lean` function.
pub fn compute_lean_vc_key(
    spec_lean: &str,
    lean_version: &str,
    proof_payload: &str,
    theorem_name: &str,
) -> String {
    let mut h = Sha256::new();
    h.update(LEAN4_BRIDGE_CERT_FORMAT.as_bytes());
    h.update(b"\n--SPEC--\n");
    h.update(spec_lean.as_bytes());
    h.update(b"\n--LEAN_VER--\n");
    h.update(lean_version.as_bytes());
    h.update(b"\n--THEOREM--\n");
    h.update(theorem_name.as_bytes());
    h.update(b"\n--PROOF--\n");
    h.update(proof_payload.as_bytes());
    format!("{:x}", h.finalize())
}

fn compute_cert_seal(cert: &Lean4BridgeCert) -> String {
    let mut h = Sha256::new();
    h.update(cert.format.as_bytes());
    h.update(b"|");
    h.update(cert.vc_key.as_bytes());
    h.update(b"|");
    h.update(cert.fn_name.as_bytes());
    h.update(b"|");
    h.update(cert.lean_version.as_bytes());
    h.update(b"|");
    h.update(cert.spec_sha256.as_bytes());
    h.update(b"|");
    h.update(cert.proof_sha256.as_bytes());
    h.update(b"|");
    h.update(cert.axioms.join(",").as_bytes());
    format!("{:x}", h.finalize())
}

#[cfg(not(target_arch = "wasm32"))]
fn lean_certs_cache_dir() -> PathBuf {
    taut_syntax::cache::cache_root().join("lean_certs")
}

#[cfg(not(target_arch = "wasm32"))]
fn load_cached_lean_cert(
    vc_key: &str,
    fn_name: &str,
    lean_version: &str,
    spec_sha256: &str,
    proof_sha256: &str,
) -> Option<Lean4BridgeCert> {
    if taut_syntax::cache::disk_cache_disabled() {
        return None;
    }
    let path = lean_certs_cache_dir().join(format!("{}.json", vc_key));
    let raw = fs::read_to_string(&path).ok()?;
    let cert: Lean4BridgeCert = serde_json::from_str(&raw).ok()?;
    if cert.format != LEAN4_BRIDGE_CERT_FORMAT
        || cert.vc_key != vc_key
        || cert.fn_name != fn_name
        || cert.lean_version != lean_version
        || cert.spec_sha256 != spec_sha256
        || cert.proof_sha256 != proof_sha256
    {
        return None;
    }
    if cert
        .axioms
        .iter()
        .any(|a| !ALLOWED_LEAN4_AXIOMS.contains(&a.as_str()))
    {
        return None;
    }
    if cert.cert_sha256 != compute_cert_seal(&cert) {
        return None;
    }
    taut_syntax::cache::touch_if_stale(&path);
    Some(cert)
}

#[cfg(not(target_arch = "wasm32"))]
fn store_cached_lean_cert(cert: &Lean4BridgeCert) {
    if taut_syntax::cache::disk_cache_disabled() {
        return;
    }
    let dir = lean_certs_cache_dir();
    if fs::create_dir_all(&dir).is_err() {
        return;
    }
    let target = dir.join(format!("{}.json", cert.vc_key));
    let tmp = dir.join(format!(
        "{}.{}.{}.tmp",
        cert.vc_key,
        std::process::id(),
        BRIDGE_TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    if let Ok(json) = serde_json::to_string_pretty(cert)
        && fs::write(&tmp, json).is_ok()
    {
        let _ = fs::rename(&tmp, &target);
    }
}

/// Writes `content` to `path` only if `path` does not exist or its bytes differ, keeping mtime stable
/// for IDE watchers (VS Code Lean 4 Infoview).
pub fn write_file_if_changed(path: &Path, content: &str) -> Result<bool, String> {
    if let Ok(existing) = fs::read_to_string(path)
        && existing == content
    {
        return Ok(false);
    }
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create `{}`: {}", parent.display(), e))?;
    }
    let tmp = path.with_extension(format!(
        "lean.{}.{}.tmp",
        std::process::id(),
        BRIDGE_TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    fs::write(&tmp, content)
        .map_err(|e| format!("failed to write `{}`: {}", path.display(), e))?;
    fs::rename(&tmp, path)
        .map_err(|e| format!("failed to rename `{}`: {}", path.display(), e))?;
    Ok(true)
}

/// Syncs `.taut/lean/<pkg>/TautSpec.lean` for IDE/Infoview consumption whenever a workspace exists.
pub fn sync_workspace_taut_spec_lean(program: &Program, file_id: u32) -> Result<Option<PathBuf>, String> {
    let Some(spec_path) = default_taut_lean_spec_path(program, file_id) else {
        return Ok(None);
    };
    let mod_name = module_ident_for_program_file(program, file_id);
    let out = export::export_verify_lean_bridge_spec(program, &mod_name, None);
    let header = "-- AUTO-GENERATED BY taut prove --lean / taut check; DO NOT EDIT\n";
    let full = format!("{}{}", header, out.spec_lean);
    let _ = write_file_if_changed(&spec_path, &full)?;
    Ok(Some(spec_path))
}

/// Non-destructively creates or appends a missing theorem skeleton in an external `.lean` proof file.
/// Preserves 100% of existing user-written proofs and comments!
/// Returns `Ok(true)` if the file was created or a new theorem skeleton was appended.
pub fn scaffold_external_proof_file(
    proof_path: &Path,
    mod_ident: &str,
    thm_name: &str,
    obl_prop_name: &str,
) -> Result<bool, String> {
    scaffold_external_proof_file_with_import(proof_path, "TautSpec", mod_ident, thm_name, obl_prop_name)
}

/// Non-destructively creates or appends a missing theorem skeleton importing `import_mod`
/// (e.g. `TautSpecDefs` for `taut lean sync` or `TautSpec` for `taut prove --lean`).
pub fn scaffold_external_proof_file_with_import(
    proof_path: &Path,
    import_mod: &str,
    mod_ident: &str,
    thm_name: &str,
    obl_prop_name: &str,
) -> Result<bool, String> {
    if proof_path.is_file() {
        let existing = fs::read_to_string(proof_path)
            .map_err(|e| format!("failed to read `{}`: {}", proof_path.display(), e))?;
        let cleaned = strip_lean_comments_and_strings(&existing);
        let decl_thm = format!("theorem {}", thm_name);
        let decl_lem = format!("lemma {}", thm_name);
        let decl_def = format!("def {}", thm_name);
        let has_decl = cleaned.lines().any(|l| {
            let t = l.trim_start();
            t.starts_with(&decl_thm)
                || t.starts_with(&decl_lem)
                || t.starts_with(&decl_def)
                || t.starts_with(&format!("private {}", decl_thm))
                || t.starts_with(&format!("protected {}", decl_thm))
        });
        if has_decl {
            return Ok(false);
        }
        let mut updated = existing;
        if !updated.ends_with('\n') {
            updated.push('\n');
        }
        updated.push_str(&format!(
            "\ntheorem {} : TautObligation.{} := by\n  sorry\n",
            thm_name, obl_prop_name
        ));
        fs::write(proof_path, updated)
            .map_err(|e| format!("failed to append skeleton to `{}`: {}", proof_path.display(), e))?;
        return Ok(true);
    }
    if let Some(parent) = proof_path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create `{}`: {}", parent.display(), e))?;
    }
    let skeleton = format!(
        "-- Lean 4 proofs for Taut `@verify.lean` obligations.\n\
         -- Edit freely; `taut lean sync` / `taut prove --lean` never overwrites existing proofs.\n\
         import {}\n\
         open {}\n\n\
         theorem {} : TautObligation.{} := by\n  sorry\n",
        import_mod, mod_ident, thm_name, obl_prop_name
    );
    fs::write(proof_path, skeleton)
        .map_err(|e| format!("failed to create `{}`: {}", proof_path.display(), e))?;
    Ok(true)
}

/// Splits user `.lean` proof source into `(hoisted_non_tautspec_imports, body_without_imports)`.
/// Supports multi-module lines (`import TautSpecDefs HelperA`), Lean 4.22+/4.36 module-system
/// prefixes (`public`/`private`/`meta`/`import all`), and header block comments (`/- ... -/`).
pub(super) fn split_user_lean_imports(user_src: &str) -> (Vec<String>, String) {
    let mut hoisted = Vec::new();
    let mut body_lines = Vec::new();
    let mut in_header = true;
    let mut block_comment_depth = 0usize;
    for line in user_src.lines() {
        let trimmed = line.trim();
        if in_header && block_comment_depth == 0 {
            let code_part = trimmed.split("--").next().unwrap_or("").trim();
            let mut toks = code_part.split_whitespace().peekable();
            let mut prefixes: Vec<&str> = Vec::new();
            while let Some(&tok) = toks.peek() {
                if matches!(tok, "public" | "private" | "meta") {
                    prefixes.push(tok);
                    toks.next();
                } else {
                    break;
                }
            }
            if toks.next() == Some("import") {
                if toks.peek() == Some(&"all") {
                    prefixes.push("import");
                    prefixes.push("all");
                    toks.next();
                } else {
                    prefixes.push("import");
                }
                let kept: Vec<&str> = toks
                    .filter(|t| {
                        let m = t.trim_end_matches(';');
                        !(m == "TautSpec"
                            || m.ends_with(".TautSpec")
                            || m == "TautSpecDefs"
                            || m.ends_with(".TautSpecDefs"))
                    })
                    .collect();
                if !kept.is_empty() {
                    hoisted.push(format!("{} {}", prefixes.join(" "), kept.join(" ")));
                }
                continue;
            }
        }
        // Track nested `/- ... -/` header comments so imports after a doc header are still hoisted.
        if in_header {
            let bytes = trimmed.as_bytes();
            let mut i = 0;
            let mut saw_code = false;
            while i < bytes.len() {
                if block_comment_depth == 0 && i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
                    break;
                }
                if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                    block_comment_depth += 1;
                    i += 2;
                    continue;
                }
                if block_comment_depth > 0 && i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                    block_comment_depth -= 1;
                    i += 2;
                    continue;
                }
                if block_comment_depth == 0 && !bytes[i].is_ascii_whitespace() {
                    saw_code = true;
                }
                i += 1;
            }
            if saw_code {
                in_header = false;
            }
        }
        body_lines.push(line);
    }
    (hoisted, body_lines.join("\n"))
}

pub(super) fn find_lake_project_root(start: &Path) -> Option<PathBuf> {
    let mut cur = if start.is_dir() { start } else { start.parent()? };
    loop {
        if cur.join("lakefile.toml").is_file() || cur.join("lakefile.lean").is_file() {
            return Some(cur.to_path_buf());
        }
        let parent = cur.parent()?;
        if parent == cur {
            return None;
        }
        cur = parent;
    }
}

/// Builds the complete anti-split-brain Lean 4 verification file combining the authoritative
/// compiler-generated `TautSpec.lean`, the inline tactic or external proof, and the kernel
/// `#print axioms _taut_audit_check` audit stub.
pub(super) fn assemble_audit_lean_file(
    spec_out: &Lean4BridgeSpecOutput,
    info: &Lean4FnObligationInfo,
    spec: &VerifyLeanSpec,
    external_user_src: Option<&str>,
) -> String {
    assemble_audit_lean_file_inner(spec_out, info, spec, external_user_src, true)
}

/// Assembles the same anti-split-brain verification file targeting native `taut-lean`
/// (adapting the verbatim unused core prelude lines and omitting Lean 4's `_root_.` prefix).
pub(super) fn assemble_audit_lean_file_for_taut_lean(
    spec_out: &Lean4BridgeSpecOutput,
    info: &Lean4FnObligationInfo,
    spec: &VerifyLeanSpec,
    external_user_src: Option<&str>,
) -> String {
    assemble_audit_lean_file_inner(spec_out, info, spec, external_user_src, false)
}

fn assemble_audit_lean_file_inner(
    spec_out: &Lean4BridgeSpecOutput,
    info: &Lean4FnObligationInfo,
    spec: &VerifyLeanSpec,
    external_user_src: Option<&str>,
    use_root_prefix: bool,
) -> String {
    let obl_prefix = if use_root_prefix {
        "_root_.TautObligation."
    } else {
        "TautObligation."
    };
    let thm_prefix = if use_root_prefix { "@_root_." } else { "@" };
    let mut out = String::with_capacity(spec_out.spec_lean.len() + 2048);
    let mut body_without_imports = String::new();
    if let Some(usrc) = external_user_src {
        let (hoisted, body) = split_user_lean_imports(usrc);
        for imp in hoisted {
            out.push_str(&imp);
            out.push('\n');
        }
        body_without_imports = body;
    }
    if use_root_prefix {
        out.push_str(&spec_out.spec_lean);
    } else {
        out.push_str(&super::taut_lean::prepare_lean_source_for_taut_lean(
            &spec_out.spec_lean,
        ));
    }
    out.push('\n');

    match spec {
        VerifyLeanSpec::Inline { tactic, .. } => {
            let trimmed = tactic.trim();
            let user_handles_intro = trimmed.starts_with("intro")
                || trimmed.starts_with("rintro")
                || trimmed.starts_with("fun ")
                || trimmed.starts_with("unfold ")
                || trimmed.starts_with("dsimp ");
            let indented_tactic = trimmed
                .lines()
                .map(|l| format!("    {}", l))
                .collect::<Vec<_>>()
                .join("\n");
            if info.clause_prop_names.len() == 1 || user_handles_intro {
                let unfold_list = {
                    let mut names = vec![format!("{}{}", obl_prefix, info.combined_prop_name)];
                    for c in &info.clause_prop_names {
                        names.push(format!("{}{}", obl_prefix, c));
                    }
                    if !user_handles_intro {
                        names.push(info.lean_fn_name.clone());
                    }
                    names.join(", ")
                };
                out.push_str(&format!(
                    "theorem _taut_audit_check : {}{} := by\n",
                    obl_prefix, info.combined_prop_name
                ));
                out.push_str(&format!("  try dsimp only [{}]\n", unfold_list));
                if user_handles_intro {
                    for l in trimmed.lines() {
                        out.push_str("  ");
                        out.push_str(l);
                        out.push('\n');
                    }
                } else {
                    out.push_str("  all_goals (\n    intros\n");
                    out.push_str(&indented_tactic);
                    out.push_str("\n  )\n");
                }
            } else {
                // Multi-clause inline tactic: prove each clause independently and conjoin.
                for (idx, cname) in info.clause_prop_names.iter().enumerate() {
                    out.push_str(&format!(
                        "theorem _taut_inline_clause_{} : {}{} := by\n",
                        idx, obl_prefix, cname
                    ));
                    out.push_str(&format!(
                        "  try dsimp only [{}{}, {}]\n",
                        obl_prefix, cname, info.lean_fn_name
                    ));
                    out.push_str("  all_goals (\n    intros\n");
                    out.push_str(&indented_tactic);
                    out.push_str("\n  )\n\n");
                }
                let mut conj = format!("_taut_inline_clause_{}", info.clause_prop_names.len() - 1);
                for idx in (0..info.clause_prop_names.len() - 1).rev() {
                    conj = format!("⟨_taut_inline_clause_{}, {}⟩", idx, conj);
                }
                out.push_str(&format!(
                    "theorem _taut_audit_check : {}{} :=\n  {}\n",
                    obl_prefix, info.combined_prop_name, conj
                ));
            }
            out.push_str("#print axioms _taut_audit_check\n");
        }
        VerifyLeanSpec::External { theorem, .. } => {
            let thm_name = theorem
                .as_deref()
                .unwrap_or(&info.combined_prop_name)
                .trim();
            out.push_str(&body_without_imports);
            out.push_str("\n\n-- Taut Anti-Split-Brain Audit Stub (machine-generated)\n");
            out.push_str(&format!(
                "theorem _taut_audit_check : {}{} := {}{}\n",
                obl_prefix, info.combined_prop_name, thm_prefix, thm_name
            ));
            out.push_str("#print axioms _taut_audit_check\n");
        }
    }
    out
}

/// Exports the single-source Lean 4 specification (`TautSpec.lean` + `namespace TautObligation`)
/// for either one target function (`Some`) or all `@verify.lean` functions (`None`) in `program`.
pub fn export_verify_lean_bridge_spec(
    program: &Program,
    module_name: &str,
    target_fns: Option<&BTreeSet<String>>,
) -> Lean4BridgeSpecOutput {
    export::export_verify_lean_bridge_spec(program, module_name, target_fns)
}

/// Verifies a single `@verify.lean(...)` function against Lean 4 with content-addressed incremental
/// disk caching (`<cache_root>/lean_certs/<vc_key>.json`) and strictly fail-closed axiom auditing.
pub fn verify_fn_with_lean4_bridge(
    program: &Program,
    f: &FnDecl,
    spec: &VerifyLeanSpec,
) -> Result<Lean4BridgeOutcome, String> {
    let t0 = std::time::Instant::now();
    if f.is_unsafe {
        return Err(format!(
            "`@verify.lean` cannot verify `unsafe fn {}` (fail-closed safety boundary)",
            f.name
        ));
    }
    if super::block_has_unsafe_or_raw_ptr(&f.body) {
        return Err(format!(
            "`@verify.lean` cannot verify `{}` because its body contains `unsafe {{ ... }}` or raw pointer operations (fail-closed safety boundary)",
            f.name
        ));
    }
    if f.ensures.is_empty() {
        return Err(format!(
            "`@verify.lean` on `{}` requires at least one `ensures` postcondition to prove",
            f.name
        ));
    }
    if f.params.iter().any(|p| p.is_inout) {
        return Err(format!(
            "`@verify.lean` on `{}` does not support `inout` parameters; extract a pure kernel helper",
            f.name
        ));
    }

    let mod_name = module_ident_for_program_file(program, f.span.file_id);
    let mut target_set = BTreeSet::new();
    target_set.insert(f.name.clone());
    let spec_out = export::export_verify_lean_bridge_spec(program, &mod_name, Some(&target_set));
    let Some(info) = spec_out.fn_obligations.get(&f.name) else {
        return Err(format!(
            "`@verify.lean` failed to export `{}` into Lean 4 specification (fail-closed)",
            f.name
        ));
    };
    if info.has_unsafe_or_extern_dep {
        return Err(format!(
            "`@verify.lean` cannot verify `{}`: {}",
            f.name,
            info.unsafe_reason
                .as_deref()
                .unwrap_or("depends on `unsafe` or `extern \"C\"` symbol")
        ));
    }
    if !info.emitted_def {
        return Err(format!(
            "`@verify.lean` cannot model `{}` in Lean 4 (body contains unmodeled imperative/impure/extern construct)",
            f.name
        ));
    }

    let (proof_payload, external_src, theorem_name, proof_target, lake_hint_path) = match spec {
        VerifyLeanSpec::Inline { tactic, .. } => {
            if let Some(bad) = contains_unsound_bridge_token(tactic) {
                return Err(format!(
                    "`@verify.lean(by = ...)` on `{}` contains forbidden incomplete/unsound Lean 4 token `{}`",
                    f.name, bad
                ));
            }
            (
                format!("inline::{}", tactic),
                None,
                info.combined_prop_name.clone(),
                "inline".to_string(),
                program
                    .source_files
                    .get(f.span.file_id as usize)
                    .map(PathBuf::from),
            )
        }
        VerifyLeanSpec::External {
            proof_path,
            theorem,
            ..
        } => {
            let resolved = resolve_lean_proof_path(program, f.span.file_id, proof_path);
            let thm = theorem
                .clone()
                .unwrap_or_else(|| info.combined_prop_name.clone());
            let raw = fs::read_to_string(&resolved).map_err(|_| {
                format!(
                    "missing external Lean 4 proof file `{}` referenced by `@verify.lean` on `{}` (run `taut prove --lean` to scaffold `TautSpec.lean` and `{}`)",
                    resolved.display(),
                    f.name,
                    proof_path
                )
            })?;
            if let Some(bad) = contains_unsound_bridge_token(&raw) {
                return Err(format!(
                    "external Lean 4 proof `{}` (theorem `{}`) for `{}` contains forbidden incomplete/unsound token `{}`",
                    resolved.display(),
                    thm,
                    f.name,
                    bad
                ));
            }
            let target_desc = format!("{}::{}", resolved.display(), thm);
            (
                format!("external::{}::{}", thm, raw),
                Some(raw),
                thm,
                target_desc,
                Some(resolved),
            )
        }
    };

    let lean_ver = lean_version_tag();
    let spec_sha = sha256_hex(&spec_out.spec_lean);
    let proof_sha = sha256_hex(&proof_payload);
    let vc_key = compute_lean_vc_key(&spec_out.spec_lean, &lean_ver, &proof_payload, &theorem_name);

    #[cfg(not(target_arch = "wasm32"))]
    if let Some(cert) = load_cached_lean_cert(&vc_key, &f.name, &lean_ver, &spec_sha, &proof_sha) {
        return Ok(Lean4BridgeOutcome {
            vc_key,
            cached: true,
            axioms: cert.axioms,
            elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
            proof_target,
        });
    }

    #[cfg(target_arch = "wasm32")]
    {
        return Err(format!(
            "`@verify.lean` on `{}` requires native Lean 4 kernel execution (unavailable on wasm32)",
            f.name
        ));
    }

    #[cfg(not(target_arch = "wasm32"))]
    {
        if lean_ver == "lean-unavailable" {
            return Err(format!(
                "`@verify.lean` on `{}` requires `lean` (Lean 4) on PATH, but `lean` was not found (fail-closed)",
                f.name
            ));
        }

        // Keep `.taut/lean/<pkg>/TautSpec.lean` in sync on cache miss when a workspace exists so
        // VS Code Lean 4 Infoview always sees the exact latest `TautObligation.*` propositions.
        if program
            .source_files
            .get(f.span.file_id as usize)
            .is_some_and(|sf| find_workspace_root_for_file(Path::new(sf)).is_some())
        {
            let _ = sync_workspace_taut_spec_lean(program, f.span.file_id);
        }

        let audit_src = assemble_audit_lean_file(&spec_out, info, spec, external_src.as_deref());
        let lake_root = lake_hint_path
            .as_deref()
            .and_then(find_lake_project_root);
        let check_res = if let Some(ref lroot) = lake_root {
            let tmp_dir = std::env::temp_dir().join(format!(
                "taut_lean4_bridge_{}_{}",
                std::process::id(),
                BRIDGE_TMP_SEQ.fetch_add(1, Ordering::Relaxed)
            ));
            fs::create_dir_all(&tmp_dir)
                .map_err(|e| format!("failed to create Lean 4 temp dir: {}", e))?;
            let audit_file = tmp_dir.join("AuditCheck.lean");
            fs::write(&audit_file, &audit_src)
                .map_err(|e| format!("failed to write `{}`: {}", audit_file.display(), e))?;
            let lake_try = std::process::Command::new("lake")
                .args(["env", "lean"])
                .arg(&audit_file)
                .current_dir(lroot)
                .output();
            let _ = fs::remove_dir_all(&tmp_dir);
            match lake_try {
                Ok(o) => Ok(super::worker::LeanWorkerCheckResult {
                    ok: o.status.success(),
                    stdout: String::from_utf8_lossy(&o.stdout).into_owned(),
                    stderr: String::from_utf8_lossy(&o.stderr).into_owned(),
                    elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
                    via_worker: false,
                }),
                Err(_) => super::worker::check_lean4_source_auto(&audit_src, None, None, Some(lroot)),
            }
        } else {
            super::worker::check_lean4_source_auto(&audit_src, None, None, None)
        };

        let out = check_res.map_err(|e| {
            format!(
                "failed to run `lean` for `@verify.lean` on `{}`: {}",
                f.name, e
            )
        })?;
        if !out.ok {
            return Err(format!(
                "Lean 4 kernel rejected `@verify.lean` proof for `{}` ({}):\nstdout:\n{}\nstderr:\n{}",
                f.name,
                proof_target,
                out.stdout.trim(),
                out.stderr.trim()
            ));
        }
        let axioms = parse_and_validate_print_axioms(&out.stdout, "_taut_audit_check")
            .map_err(|e| format!("Lean 4 axiom audit failed for `{}` ({}): {}", f.name, proof_target, e))?;

        let mut cert = Lean4BridgeCert {
            format: LEAN4_BRIDGE_CERT_FORMAT.to_string(),
            vc_key: vc_key.clone(),
            fn_name: f.name.clone(),
            lean_version: lean_ver,
            spec_sha256: spec_sha,
            proof_sha256: proof_sha,
            axioms: axioms.clone(),
            cert_sha256: String::new(),
        };
        cert.cert_sha256 = compute_cert_seal(&cert);
        store_cached_lean_cert(&cert);

        Ok(Lean4BridgeOutcome {
            vc_key,
            cached: false,
            axioms,
            elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
            proof_target,
        })
    }
}

/// Verifies a single `@verify.lean(...)` function (inline tactic or external proof) using the
/// requested `LeanSyncEngine` (`auto`, `taut-lean`, `lean4`, or `both`).
pub fn verify_fn_with_lean4_bridge_with_engine(
    program: &Program,
    f: &FnDecl,
    spec: &VerifyLeanSpec,
    engine: super::taut_lean::LeanSyncEngine,
) -> Result<(Lean4BridgeOutcome, &'static str), String> {
    use super::taut_lean::{LeanSyncEngine, verify_fn_inline_or_external_with_taut_lean};

    match engine {
        LeanSyncEngine::Lean4 => {
            let out = verify_fn_with_lean4_bridge(program, f, spec)?;
            Ok((out, "lean4"))
        }
        LeanSyncEngine::TautLean => {
            let out = verify_fn_inline_or_external_with_taut_lean(program, f, spec, false)?;
            Ok((out, "taut-lean"))
        }
        LeanSyncEngine::Both => {
            let tl_out = verify_fn_inline_or_external_with_taut_lean(program, f, spec, false)?;
            let lean_out = verify_fn_with_lean4_bridge(program, f, spec)?;
            Ok((
                Lean4BridgeOutcome {
                    vc_key: lean_out.vc_key,
                    cached: lean_out.cached,
                    axioms: lean_out.axioms,
                    elapsed_ms: tl_out.elapsed_ms + lean_out.elapsed_ms,
                    proof_target: lean_out.proof_target,
                },
                "taut-lean+lean4",
            ))
        }
        LeanSyncEngine::Auto => {
            if super::taut_lean::find_taut_lean_bin().is_some() {
                match verify_fn_inline_or_external_with_taut_lean(program, f, spec, false) {
                    Ok(out) => return Ok((out, "taut-lean")),
                    Err(tl_err) => {
                        if super::taut_lean::is_hard_soundness_error(&tl_err) {
                            return Err(tl_err);
                        }
                        if lean_version_tag() != "lean-unavailable" {
                            let out = verify_fn_with_lean4_bridge(program, f, spec)?;
                            return Ok((out, "lean4"));
                        }
                        return Err(tl_err);
                    }
                }
            }
            let out = verify_fn_with_lean4_bridge(program, f, spec)?;
            Ok((out, "lean4"))
        }
    }
}
