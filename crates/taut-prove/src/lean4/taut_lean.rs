//! Native `taut-lean` Pure-Taut Lean 4.x Formal Engine Adapter (`M5.1`).
//!
//! Integrates the standalone compiled `taut-lean` CLI (`taut-lean verify-file`) into:
//! - `taut verify-proofs <dir> --solver taut-lean [--cross-check-lean]`
//! - `taut lean sync --engine auto|taut-lean|lean4|both`
//! - `.taut/lean4_receipt.json` (`taut-lean4-receipt-v1`) sealing & verification
//!
//! Reuses existing fail-closed manifest SHA-256 verification (`audit.rs`), static forbidden-token
//! / syntax-hijack checks (`audit.rs` / `bridge.rs`), and `.taut/lean4_receipt.json` schema
//! (`receipt.rs`) with zero duplicated verification logic and zero hardcoded user paths.

use super::audit::{
    contains_forbidden_lean_interpolator_or_meta_import, contains_forbidden_lean_syntax_command,
    contains_unsound_lean_token, contains_unsound_lean_token_in_stripped,
    load_and_validate_lean4_manifest, run_static_lean4_spec_audit, strip_lean_comments_ex,
};
use super::bridge::{
    ALLOWED_LEAN4_AXIOMS, Lean4BridgeOutcome, Lean4BridgeSpecOutput, Lean4FnObligationInfo,
    VerifyLeanSpec, assemble_audit_lean_file_for_taut_lean, contains_unsound_bridge_token,
    lean_version_tag, module_ident_for_program_file, resolve_lean_proof_path,
    split_user_lean_imports,
};
use super::receipt::{
    LEAN4_RECEIPT_FORMAT, Lean4Receipt, Lean4ReceiptEntry, seal_lean4_receipt,
    verify_external_theorem_with_kernel, write_lean4_receipt_atomic,
};
use super::*;
use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

/// Receipt engine tag written into `Lean4Receipt::lean_version` when certified by `taut-lean`
/// in default (certified LIA/BV solver) mode.
pub const TAUT_LEAN_ENGINE_TAG: &str = "taut-lean (lean4-native)";

/// Receipt engine tag written into `Lean4Receipt::lean_version` when certified by `taut-lean`
/// in strict zero-axiom mode (`--strict`).
pub const TAUT_LEAN_STRICT_ENGINE_TAG: &str = "taut-lean (lean4-native, strict-zero-axiom)";

/// Permitted axioms when running `taut-lean` in non-strict (certified solver) mode:
/// standard Lean 4 core axioms plus `taut-lean`'s internal certified LIA/BV solver bridges.
pub static ALLOWED_TAUT_LEAN_AXIOMS: &[&str] = &[
    "propext",
    "Classical.choice",
    "Quot.sound",
    "Taut.CertifiedOmega",
    "Taut.CertifiedBv",
];

static TAUT_LEAN_TMP_SEQ: AtomicU64 = AtomicU64::new(1);

/// Execution engine selector for `taut lean sync --engine <mode>`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum LeanSyncEngine {
    /// Default: try `taut-lean` first when available for sub-20ms verification; fall back to
    /// official `lean` if `taut-lean` is absent OR cannot elaborate an external/advanced construct.
    #[default]
    Auto,
    /// Strictly fail-closed native `taut-lean` only (zero fallback to official `lean`).
    TautLean,
    /// Preserve exact legacy official `lean` / `lake` path.
    Lean4,
    /// Dual-oracle parity: run BOTH `taut-lean` AND official `lean` and require both to pass.
    Both,
}

impl LeanSyncEngine {
    pub fn parse_cli(raw: &str) -> Result<Self, String> {
        match raw.trim() {
            "auto" => Ok(Self::Auto),
            "taut-lean" => Ok(Self::TautLean),
            "lean4" | "lean" => Ok(Self::Lean4),
            "both" => Ok(Self::Both),
            other => Err(format!(
                "invalid `--engine` value `{}` (expected `auto`, `taut-lean`, `lean4`, or `both`)",
                other
            )),
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Auto => "auto",
            Self::TautLean => "taut-lean",
            Self::Lean4 => "lean4",
            Self::Both => "both",
        }
    }
}

/// Strictly parsed result of a single `taut-lean verify-file` invocation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TautLeanVerifyResult {
    pub mode: String,
    pub decls: usize,
    pub thms: usize,
    pub defs: usize,
    pub inds: usize,
    pub axioms: usize,
    pub certified: usize,
    pub transitive_axioms: Vec<String>,
    pub theorem_axioms: BTreeMap<String, Vec<String>>,
    pub elapsed_ms: Option<u64>,
}

/// Outcome of verifying an external `@verify.lean` theorem via `verify_external_theorem_with_engine`.
#[derive(Debug, Clone)]
pub struct LeanEngineTheoremOutcome {
    pub axioms: Vec<String>,
    pub elapsed_ms: f64,
    pub engine_used: &'static str,
    pub lean_version: String,
}

/// Returns `true` when `p`'s filename clearly identifies a `taut-lean` native verifier binary
/// (used by `worker.rs` and `audit.rs` so `TAUT_LEAN_BIN=/path/to/taut-lean` does not hijack
/// official `lean` binary resolution during dual-oracle cross-checking or fallback).
pub(super) fn is_likely_taut_lean_bin_path(p: &Path) -> bool {
    let Some(name) = p.file_name().and_then(|s| s.to_str()) else {
        return false;
    };
    let lower = name.to_ascii_lowercase();
    lower.contains("taut-lean") || lower.contains("taut_lean")
}

/// Returns `true` when `p` is literally the legacy official Lean 4 executable name (`lean` / `lean.exe`).
fn is_official_lean_bin_name(p: &Path) -> bool {
    let Some(name) = p.file_name().and_then(|s| s.to_str()) else {
        return false;
    };
    let lower = name.to_ascii_lowercase();
    lower == "lean" || lower == "lean.exe"
}

/// Returns `true` if a `Lean4Receipt::lean_version` string was produced by `taut-lean`
/// (including dual-oracle `taut-lean+lean4` receipts).
pub fn is_taut_lean_receipt_version(lean_version: &str) -> bool {
    lean_version.starts_with("taut-lean")
}

/// Returns the permitted axiom allowlist for a sealed `Lean4Receipt::lean_version`.
/// - Official Lean 4 receipts: strictly `{propext, Classical.choice, Quot.sound}`.
/// - `taut-lean` strict-zero-axiom receipts: strictly `{}` (zero axioms).
/// - `taut-lean` standard receipts: `{propext, Classical.choice, Quot.sound, Taut.CertifiedOmega, Taut.CertifiedBv}`.
pub fn allowed_axioms_for_receipt_version(lean_version: &str) -> &'static [&'static str] {
    if lean_version == TAUT_LEAN_STRICT_ENGINE_TAG {
        &[]
    } else if is_taut_lean_receipt_version(lean_version) {
        ALLOWED_TAUT_LEAN_AXIOMS
    } else {
        ALLOWED_LEAN4_AXIOMS
    }
}

fn find_executable_in_path_env(path_env: &OsStr, names: &[&str]) -> Option<PathBuf> {
    for dir in std::env::split_paths(path_env) {
        for name in names {
            let cand = dir.join(name);
            if cand.is_file() {
                return Some(cand);
            }
        }
    }
    None
}

/// Testable binary discovery core for `taut-lean`:
/// 1. `TAUT_LEAN_BIN` env var (ignoring literal official `lean`/`lean.exe` overrides),
/// 2. Sibling `taut-lean` / `taut-lean.exe` next to `current_exe`,
/// 3. `taut-lean` / `taut-lean.exe` on `PATH`.
pub(super) fn find_taut_lean_bin_with(
    env_override: Option<&OsStr>,
    current_exe: Option<&Path>,
    path_env: Option<&OsStr>,
) -> Option<PathBuf> {
    let bin_names: &[&str] = if cfg!(windows) {
        &["taut-lean.exe", "taut-lean"]
    } else {
        &["taut-lean"]
    };

    // (a) `TAUT_LEAN_BIN` environment variable
    if let Some(raw) = env_override
        && !raw.is_empty()
    {
        let pb = PathBuf::from(raw);
        if !is_official_lean_bin_name(&pb) {
            if pb.is_file() {
                return Some(pb);
            }
            if pb.components().count() == 1
                && let Some(pe) = path_env
                && let Some(s) = pb.to_str()
                && let Some(found) = find_executable_in_path_env(pe, &[s])
            {
                return Some(found);
            }
        }
    }

    // (b) Sibling `taut-lean` / `taut-lean.exe` next to current executable
    if let Some(exe) = current_exe
        && let Some(parent) = exe.parent()
    {
        for name in bin_names {
            let sib = parent.join(name);
            if sib.is_file() {
                return Some(sib);
            }
        }
    }

    // (c) `taut-lean` on `PATH`
    if let Some(pe) = path_env
        && let Some(found) = find_executable_in_path_env(pe, bin_names)
    {
        return Some(found);
    }

    None
}

/// Discovers the native `taut-lean` binary without hardcoded paths:
/// (a) `TAUT_LEAN_BIN` env var, (b) sibling next to `std::env::current_exe()`, (c) `PATH`.
pub fn find_taut_lean_bin() -> Option<PathBuf> {
    #[cfg(target_arch = "wasm32")]
    {
        None
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        let env_override = std::env::var_os("TAUT_LEAN_BIN");
        let cur_exe = std::env::current_exe().ok();
        let path_env = std::env::var_os("PATH");
        find_taut_lean_bin_with(
            env_override.as_deref(),
            cur_exe.as_deref(),
            path_env.as_deref(),
        )
    }
}

/// Resolves `taut-lean` fail-closed with an actionable error message when unavailable.
pub fn resolve_taut_lean_bin_strict() -> Result<PathBuf, String> {
    #[cfg(target_arch = "wasm32")]
    {
        Err("`taut-lean` native formal engine is unavailable on wasm32".to_string())
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        if let Some(raw) = std::env::var_os("TAUT_LEAN_BIN").filter(|v| !v.is_empty()) {
            let pb = PathBuf::from(&raw);
            if !is_official_lean_bin_name(&pb) && !pb.is_file() && pb.components().count() > 1 {
                return Err(format!(
                    "`TAUT_LEAN_BIN` points to nonexistent `taut-lean` binary `{}` (fail-closed)",
                    pb.display()
                ));
            }
        }
        find_taut_lean_bin().ok_or_else(|| {
            "`taut-lean` binary was not found (checked `TAUT_LEAN_BIN`, sibling of `taut`, and `PATH`); cannot run native `taut-lean` verification (fail-closed)".to_string()
        })
    }
}

/// Strictly parses a bracketed quoted axiom list emitted by `taut-lean`, e.g.:
/// `[]` or `['Taut.CertifiedOmega', 'propext']`. Fails closed on unclosed brackets,
/// unquoted/empty entries, or trailing characters.
fn parse_taut_lean_axiom_list(raw: &str) -> Result<Vec<String>, String> {
    let trimmed = raw.trim();
    let Some(inner) = trimmed.strip_prefix('[').and_then(|s| s.strip_suffix(']')) else {
        return Err(format!(
            "malformed or truncated `taut-lean` axiom list: `{}`",
            raw
        ));
    };
    if inner.contains('[') || inner.contains(']') {
        return Err(format!(
            "malformed nested brackets in `taut-lean` axiom list: `{}`",
            raw
        ));
    }
    let inner_trim = inner.trim();
    if inner_trim.is_empty() {
        return Ok(Vec::new());
    }
    let mut axioms = Vec::new();
    for part in inner_trim.split(',') {
        let tok = part.trim();
        let name = if let Some(unq) = tok.strip_prefix('\'').and_then(|s| s.strip_suffix('\'')) {
            unq.trim()
        } else if let Some(unq) = tok.strip_prefix('"').and_then(|s| s.strip_suffix('"')) {
            unq.trim()
        } else {
            return Err(format!(
                "unquoted or malformed axiom token `{}` in `taut-lean` output `{}`",
                tok, raw
            ));
        };
        if name.is_empty()
            || name.contains('\'')
            || name.contains('"')
            || name.chars().any(char::is_whitespace)
        {
            return Err(format!(
                "invalid axiom identifier `{}` in `taut-lean` output `{}`",
                name, raw
            ));
        }
        axioms.push(name.to_string());
    }
    axioms.sort();
    axioms.dedup();
    Ok(axioms)
}

/// Strictly parses stdout/stderr/exit_code from `taut-lean verify-file`, failing closed on:
/// - Non-zero exit code,
/// - Any `REJECTED` line on stdout or stderr,
/// - Missing, duplicate-conflicting, or truncated `VERIFIED [lean4-native, mode=...]` header,
/// - Missing required `decls=`, `thms=`, or `transitive_axioms=[...]` fields,
/// - Malformed `#print axioms <name>: [...]` verbose lines.
pub fn parse_taut_lean_verify_output(
    stdout: &str,
    stderr: &str,
    exit_code: i32,
) -> Result<TautLeanVerifyResult, String> {
    if exit_code != 0 {
        let detail = if !stderr.trim().is_empty() {
            stderr.trim()
        } else if !stdout.trim().is_empty() {
            stdout.trim()
        } else {
            "empty output"
        };
        return Err(format!(
            "`taut-lean verify-file` rejected proof (exit {}): {}",
            exit_code, detail
        ));
    }
    if stderr.lines().any(|l| l.trim_start().starts_with("REJECTED"))
        || stdout.lines().any(|l| l.trim_start().starts_with("REJECTED"))
    {
        return Err(format!(
            "`taut-lean verify-file` emitted REJECTED despite exit 0 (fail-closed): stderr=`{}` stdout=`{}`",
            stderr.trim(),
            stdout.trim()
        ));
    }

    const PREFIX: &str = "VERIFIED [lean4-native, mode=";
    let mut verified_line: Option<&str> = None;
    let mut theorem_axioms: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut elapsed_ms: Option<u64> = None;

    for raw_line in stdout.lines() {
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }
        if line.starts_with(PREFIX) {
            if verified_line.is_some() {
                return Err("duplicate `VERIFIED [lean4-native, ...]` lines in `taut-lean` output (fail-closed)".to_string());
            }
            verified_line = Some(line);
            continue;
        }
        if let Some(rest) = line.strip_prefix("elapsed=").and_then(|s| s.strip_suffix("ms")) {
            if let Ok(ms) = rest.trim().parse::<u64>() {
                elapsed_ms = Some(ms);
            }
            continue;
        }
        if let Some(rest) = line.strip_prefix("#print axioms ") {
            let Some((decl_part, list_part)) = rest.split_once(':') else {
                return Err(format!(
                    "malformed `#print axioms` line in `taut-lean` output: `{}`",
                    line
                ));
            };
            let decl_name = decl_part.trim();
            if decl_name.is_empty() {
                return Err(format!(
                    "empty declaration name in `taut-lean` `#print axioms` line: `{}`",
                    line
                ));
            }
            let axs = parse_taut_lean_axiom_list(list_part)?;
            theorem_axioms.insert(decl_name.to_string(), axs);
        }
    }

    let Some(vline) = verified_line else {
        return Err(format!(
            "missing `VERIFIED [lean4-native, mode=...]` line from `taut-lean` output (fail-closed): stdout=`{}` stderr=`{}`",
            stdout.trim(),
            stderr.trim()
        ));
    };

    let after_prefix = &vline[PREFIX.len()..];
    let Some((mode_str, rest_after_bracket)) = after_prefix.split_once(']') else {
        return Err(format!(
            "truncated `VERIFIED [lean4-native, ...]` header: `{}`",
            vline
        ));
    };
    let mode = mode_str.trim().to_string();
    if !matches!(
        mode.as_str(),
        "strict" | "strict-zero-axiom" | "compatible"
    ) {
        return Err(format!(
            "unrecognized `taut-lean` verification mode `{}` in `{}`",
            mode, vline
        ));
    }

    let Some((kv_prefix, ax_part)) = rest_after_bracket.split_once("transitive_axioms=") else {
        return Err(format!(
            "missing `transitive_axioms=[...]` in `taut-lean` output (truncated): `{}`",
            vline
        ));
    };
    let transitive_axioms = parse_taut_lean_axiom_list(ax_part)?;

    let mut decls: Option<usize> = None;
    let mut thms: Option<usize> = None;
    let mut defs: usize = 0;
    let mut inds: usize = 0;
    let mut axioms: usize = 0;
    let mut certified: usize = 0;

    for tok in kv_prefix.split_whitespace() {
        let Some((k, v)) = tok.split_once('=') else {
            return Err(format!(
                "malformed metadata token `{}` in `taut-lean` output `{}`",
                tok, vline
            ));
        };
        let parsed_val = v.parse::<usize>().map_err(|_| {
            format!(
                "non-integer value `{}` for `{}` in `taut-lean` output `{}`",
                v, k, vline
            )
        })?;
        match k {
            "decls" => decls = Some(parsed_val),
            "thms" => thms = Some(parsed_val),
            "defs" => defs = parsed_val,
            "inds" => inds = parsed_val,
            "axioms" => axioms = parsed_val,
            "certified" => certified = parsed_val,
            _ => {}
        }
    }

    let Some(decls) = decls else {
        return Err(format!("missing `decls=` in `taut-lean` output: `{}`", vline));
    };
    let Some(thms) = thms else {
        return Err(format!("missing `thms=` in `taut-lean` output: `{}`", vline));
    };

    Ok(TautLeanVerifyResult {
        mode,
        decls,
        thms,
        defs,
        inds,
        axioms,
        certified,
        transitive_axioms,
        theorem_axioms,
        elapsed_ms,
    })
}

/// Validates reported transitive axioms fail-closed:
/// - Unconditionally rejects `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, and `._native.`
/// - In `strict` (zero-axiom) mode, rejects ANY axiom dependency.
/// - In non-strict mode, rejects any axiom outside `allowed`.
pub fn validate_taut_lean_axioms(
    axioms: &[String],
    allowed: &[&str],
    strict: bool,
) -> Result<(), String> {
    let mut bad: Vec<&str> = Vec::new();
    for a in axioms {
        let s = a.as_str();
        let always_forbidden = s == "sorryAx"
            || s == "Lean.ofReduceBool"
            || s == "Lean.trustCompiler"
            || s.contains("._native.");
        if always_forbidden || strict || !allowed.contains(&s) {
            bad.push(s);
        }
    }
    if !bad.is_empty() {
        return Err(format!(
            "`taut-lean` reported unpermitted transitive axiom(s): [{}] (strict={}, allowed={:?})",
            bad.join(", "),
            strict,
            if strict { &[][..] } else { allowed }
        ));
    }
    Ok(())
}

/// Alpha-equivalent core prelude for `taut-lean` when the verbatim Taut-exported
/// `LEAN4_CORE_PRELUDE` is present and `tautIdx`/`TautGet`/`tautGet` are unused in the file.
/// Explicit `{K V : Type}` / `{K : Type}` binders match Lean 4's `autoImplicit` elaboration 1:1.
const TAUT_LEAN_COMPAT_CORE_PRELUDE: &str = r#"-- Taut Standard & Ghost Collection Prelude (pure total Lean 4 encodings)
abbrev Bytes := List UInt8
abbrev BytesSlice := List UInt8
abbrev TautGhostMap (K V : Type) := K → V
abbrev TautGhostSet (K : Type) := K → Prop
abbrev TautGhostMultiset (K : Type) := K → Int
abbrev Map (K V : Type) := TautGhostMap K V
abbrev Set (K : Type) := TautGhostSet K
inductive TautResult (T E : Type) where
  | Ok : T → TautResult T E
  | Err : E → TautResult T E
  deriving Inhabited
open TautResult
def tautMapGet {K V : Type} (m : TautGhostMap K V) (k : K) : V := m k
def tautMapInsert {K V : Type} [DecidableEq K] (m : TautGhostMap K V) (k : K) (v : V) : TautGhostMap K V :=
  fun x => if x = k then v else m x
def tautSetContains {K : Type} (s : TautGhostSet K) (k : K) : Prop := s k
def tautSetInsert {K : Type} (s : TautGhostSet K) (k : K) : TautGhostSet K := fun x => x = k ∨ s x
def tautSetUnion {K : Type} (a b : TautGhostSet K) : TautGhostSet K := fun x => a x ∨ b x
def tautMsetCount {K : Type} (m : TautGhostMultiset K) (k : K) : Int := m k
def tautWrapAdd (a b : Int) : Int := (BitVec.ofInt 64 a + BitVec.ofInt 64 b).toInt
def tautWrapSub (a b : Int) : Int := (BitVec.ofInt 64 a - BitVec.ofInt 64 b).toInt
def tautWrapMul (a b : Int) : Int := (BitVec.ofInt 64 a * BitVec.ofInt 64 b).toInt

"#;

fn stripped_uses_ident(stripped: &str, needle: &str) -> bool {
    stripped
        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .any(|tok| tok == needle)
}

/// Adapts ONLY the exact verbatim `LEAN4_CORE_PRELUDE` block emitted by Taut's own exporter when
/// `tautIdx`/`TautGet`/`tautGet` are unused in the remainder of the file. User declarations,
/// theorems, and proof scripts are NEVER modified. Static SHA-256 and forbidden-token checks
/// ALWAYS run on the unmodified on-disk file before calling this helper.
pub(super) fn prepare_lean_source_for_taut_lean(raw_src: &str) -> String {
    let prelude = super::prelude::LEAN4_CORE_PRELUDE;
    let Some(pos) = raw_src.find(prelude) else {
        return raw_src.to_string();
    };
    let before = &raw_src[..pos];
    let after = &raw_src[pos + prelude.len()..];
    let stripped_rest = format!(
        "{}\n{}",
        strip_lean_comments_ex(before, true),
        strip_lean_comments_ex(after, true)
    );
    if stripped_uses_ident(&stripped_rest, "tautIdx")
        || stripped_uses_ident(&stripped_rest, "TautGet")
        || stripped_uses_ident(&stripped_rest, "tautGet")
    {
        return raw_src.to_string();
    }
    let mut out = String::with_capacity(raw_src.len());
    out.push_str(before);
    out.push_str(TAUT_LEAN_COMPAT_CORE_PRELUDE);
    out.push_str(after);
    out
}

/// Returns `true` when an error represents a hard soundness/hygiene violation (`sorry`, `admit`,
/// `axiom`, `unsafe`, `native_decide`, `implemented_by`, missing proof file, tampered SHA-256)
/// where `--engine auto` MUST fail closed immediately instead of falling back to official `lean`.
pub(super) fn is_hard_soundness_error(err: &str) -> bool {
    err.contains("forbidden soundness token")
        || err.contains("forbidden incomplete/unsound")
        || err.contains("forbidden syntax/notation")
        || err.contains("disallowed Lean 4")
        || err.contains("FrontSorryRejected")
        || err.contains("FrontAxiomViolation")
        || err.contains("unpermitted transitive axiom")
        || err.contains("tampered")
        || err.contains("anti-spoofing")
        || err.contains("cannot read Lean 4 proof file")
        || err.contains("missing external Lean 4 proof file")
}

/// Checks anti-spoofing invariants on user `.lean` proof source before appending
/// `theorem _taut_audit_check : TautObligation.<comb> := @<thm>` for `taut-lean`:
/// rejects shadowing `TautObligation` / `_taut_audit_check`, unbalanced `namespace ... end`,
/// or non-stdlib external `import`s that `taut-lean`'s single-file frontend does not load from disk.
fn validate_user_lean_for_taut_lean_stub(user_src: &str, proof_label: &str) -> Result<(), String> {
    let stripped = strip_lean_comments_ex(user_src, true);
    if let Some(bad) = contains_unsound_bridge_token(user_src)
        .or_else(|| contains_unsound_lean_token(user_src))
    {
        return Err(format!(
            "Lean 4 proof `{}` contains forbidden soundness token `{}` (fail-closed)",
            proof_label, bad
        ));
    }
    if let Some(bad_cmd) = contains_forbidden_lean_syntax_command(&stripped) {
        return Err(format!(
            "Lean 4 proof `{}` contains forbidden syntax/notation command `{}` (fail-closed)",
            proof_label, bad_cmd
        ));
    }

    let (hoisted, _) = split_user_lean_imports(user_src);
    for imp_line in &hoisted {
        let mut iter = imp_line.split_whitespace().peekable();
        while let Some(&tok) = iter.peek() {
            if matches!(tok, "public" | "private" | "meta" | "import" | "all") {
                iter.next();
            } else {
                break;
            }
        }
        for mod_name in iter {
            let m = mod_name.trim_end_matches(';');
            if m != "Init" && !m.starts_with("Init.") && m != "Std" && !m.starts_with("Std.") {
                return Err(format!(
                    "`taut-lean` cannot load external imported module `{}` in `{}` (use `--engine auto` or `--engine lean4` for Lake multi-module imports)",
                    m, proof_label
                ));
            }
        }
    }

    // Reject shadowing of `TautObligation` / `_taut_audit_check` and unbalanced namespaces.
    let mut ns_depth: i32 = 0;
    for raw_line in stripped.lines() {
        let toks: Vec<&str> = raw_line.split_whitespace().collect();
        if toks.is_empty() {
            continue;
        }
        let mut idx = 0usize;
        while idx < toks.len()
            && matches!(toks[idx], "private" | "protected" | "noncomputable")
        {
            idx += 1;
        }
        if idx >= toks.len() {
            continue;
        }
        let kw = toks[idx];
        let name = toks.get(idx + 1).copied().unwrap_or("");
        if kw == "namespace" {
            ns_depth += 1;
            if name == "TautObligation" || name.starts_with("TautObligation.") {
                return Err(format!(
                    "anti-spoofing: `{}` must not declare `namespace TautObligation`",
                    proof_label
                ));
            }
        } else if kw == "section" {
            ns_depth += 1;
        } else if kw == "end" {
            ns_depth -= 1;
            if ns_depth < 0 {
                return Err(format!(
                    "anti-spoofing: `{}` has unbalanced `end` outside any namespace/section",
                    proof_label
                ));
            }
        } else if matches!(kw, "theorem" | "lemma" | "def" | "abbrev" | "structure" | "inductive")
            && (name == "_taut_audit_check"
                || name == "TautObligation"
                || name.starts_with("TautObligation."))
        {
            return Err(format!(
                "anti-spoofing: `{}` must not shadow `{}`",
                proof_label, name
            ));
        }
    }
    if ns_depth != 0 {
        return Err(format!(
            "anti-spoofing: `{}` has unclosed `namespace`/`section` (depth={})",
            proof_label, ns_depth
        ));
    }
    Ok(())
}

/// Runs `<bin> verify-file` on `lean_file` with strict output parsing and axiom allowlist checking.
pub fn run_taut_lean_verify_file(
    bin: &Path,
    lean_file: &Path,
    allow_axioms: &[&str],
    strict: bool,
) -> Result<TautLeanVerifyResult, String> {
    #[cfg(target_arch = "wasm32")]
    {
        let _ = (bin, lean_file, allow_axioms, strict);
        Err("`taut-lean` subprocess execution is unavailable on wasm32".to_string())
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        let effective_allowed: &[&str] = if strict {
            &[]
        } else if allow_axioms.is_empty() {
            ALLOWED_TAUT_LEAN_AXIOMS
        } else {
            allow_axioms
        };

        let mut cmd = std::process::Command::new(bin);
        cmd.arg("verify-file");
        if strict {
            cmd.arg("--strict");
        } else {
            for ax in effective_allowed {
                cmd.arg("--allow-axiom").arg(ax);
            }
        }
        cmd.arg("--verbose").arg(lean_file);

        let out = cmd.output().map_err(|e| {
            format!(
                "failed to launch `taut-lean` (`{}`) on `{}`: {}",
                bin.display(),
                lean_file.display(),
                e
            )
        })?;
        let exit_code = out.status.code().unwrap_or(-1);
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        let parsed = parse_taut_lean_verify_output(&stdout, &stderr, exit_code)?;

        if strict && parsed.mode != "strict-zero-axiom" {
            return Err(format!(
                "`taut-lean` strict zero-axiom check expected `mode=strict-zero-axiom`, got `mode={}`",
                parsed.mode
            ));
        }
        validate_taut_lean_axioms(&parsed.transitive_axioms, effective_allowed, strict)?;
        for (thm, axs) in &parsed.theorem_axioms {
            validate_taut_lean_axioms(axs, effective_allowed, strict).map_err(|e| {
                format!("theorem `{}` failed axiom audit: {}", thm, e)
            })?;
        }
        Ok(parsed)
    }
}

/// Audits a standalone `.lean` file with static soundness checks + `taut-lean verify-file`.
pub fn verify_standalone_lean_file_with_taut_lean(
    lean_file: &Path,
    allow_axioms: &[&str],
    strict: bool,
) -> Result<TautLeanVerifyResult, String> {
    let raw_src = fs::read_to_string(lean_file)
        .map_err(|e| format!("failed to read `{}`: {}", lean_file.display(), e))?;
    let stripped = strip_lean_comments_ex(&raw_src, true);
    if let Some(bad) = contains_unsound_lean_token_in_stripped(&stripped) {
        return Err(format!(
            "`{}` contains forbidden incomplete/unsound Lean 4 token `{}`",
            lean_file.display(),
            bad
        ));
    }
    if let Some(bad_interp) = contains_forbidden_lean_interpolator_or_meta_import(&stripped) {
        return Err(format!(
            "`{}` contains disallowed Lean 4 string-interpolation/meta construct `{}`",
            lean_file.display(),
            bad_interp
        ));
    }
    if let Some(bad_cmd) = contains_forbidden_lean_syntax_command(&stripped) {
        return Err(format!(
            "`{}` contains forbidden syntax/notation command `{}`",
            lean_file.display(),
            bad_cmd
        ));
    }

    let bin = resolve_taut_lean_bin_strict()?;
    let prepared = prepare_lean_source_for_taut_lean(&raw_src);
    if prepared == raw_src {
        return run_taut_lean_verify_file(&bin, lean_file, allow_axioms, strict);
    }

    #[cfg(not(target_arch = "wasm32"))]
    {
        let seq = TAUT_LEAN_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp_dir = std::env::temp_dir().join(format!(
            "taut_lean_file_{}_{}",
            std::process::id(),
            seq
        ));
        fs::create_dir_all(&tmp_dir)
            .map_err(|e| format!("failed to create temp dir: {}", e))?;
        let tmp_file = tmp_dir.join("Verify.lean");
        let write_res = fs::write(&tmp_file, &prepared)
            .map_err(|e| format!("failed to write temp Lean file: {}", e));
        let res = write_res.and_then(|_| run_taut_lean_verify_file(&bin, &tmp_file, allow_axioms, strict));
        let _ = fs::remove_dir_all(&tmp_dir);
        res
    }
    #[cfg(target_arch = "wasm32")]
    {
        let _ = (bin, allow_axioms, strict);
        Err("`taut-lean` native formal engine is unavailable on wasm32".to_string())
    }
}

/// Fail-closed native `taut-lean` directory auditor (`taut verify-proofs <dir> --solver taut-lean`):
/// 1. Runs the exact same manifest SHA-256 + static hygiene checks as `audit.rs` (`run_static_lean4_spec_audit`),
/// 2. Executes `taut-lean verify-file` on every exported `.lean` file in `dir`,
/// 3. Fails closed if `taut-lean` is unavailable, exits non-zero, truncates output, misses any
///    manifest theorem, or reports any unpermitted transitive axiom.
pub fn audit_lean4_dir_with_taut_lean(
    dir: &Path,
    allow_axioms: &[&str],
    strict: bool,
) -> Result<ProofAuditReport, String> {
    let manifest = load_and_validate_lean4_manifest(dir)?;
    let spec_path = dir.join(&manifest.spec_file);
    if dir.join("lean4_certs.json").is_file() && !spec_path.is_file() {
        return Err(
            "`--solver taut-lean` requires exported `.lean` files, not static `lean4_certs.json` alone (fail-closed)"
                .to_string(),
        );
    }
    let static_check = run_static_lean4_spec_audit(dir, &manifest)?;
    if !static_check.failed.is_empty() {
        return Ok(build_static_failed_report(
            "taut-lean",
            manifest.obligations.len(),
            static_check.failed,
            static_check.static_hit_sorry,
            static_check.static_hit_external,
        ));
    }

    let bin = resolve_taut_lean_bin_strict()?;
    audit_lean4_dir_with_taut_lean_loaded(dir, &manifest, static_check, &bin, allow_axioms, strict)
}

/// Deterministic test/explicit-binary entrypoint for `audit_lean4_dir_with_taut_lean`.
pub fn audit_lean4_dir_with_taut_lean_bin(
    dir: &Path,
    bin: &Path,
    allow_axioms: &[&str],
    strict: bool,
) -> Result<ProofAuditReport, String> {
    let manifest = load_and_validate_lean4_manifest(dir)?;
    let static_check = run_static_lean4_spec_audit(dir, &manifest)?;
    if !static_check.failed.is_empty() {
        return Ok(build_static_failed_report(
            "taut-lean",
            manifest.obligations.len(),
            static_check.failed,
            static_check.static_hit_sorry,
            static_check.static_hit_external,
        ));
    }
    audit_lean4_dir_with_taut_lean_loaded(dir, &manifest, static_check, bin, allow_axioms, strict)
}

fn build_static_failed_report(
    solver: &str,
    total: usize,
    failed: Vec<String>,
    hit_sorry: bool,
    hit_external: bool,
) -> ProofAuditReport {
    let lean_state = if hit_sorry {
        crate::diag::LeanReceiptState::Pending
    } else if hit_external {
        crate::diag::LeanReceiptState::ExternalAssumptions
    } else if total == 0 {
        crate::diag::LeanReceiptState::NotGenerated
    } else {
        crate::diag::LeanReceiptState::Pending
    };
    ProofAuditReport {
        solver: solver.to_string(),
        total,
        verified: 0,
        failed,
        ok: false,
        lean_state,
        theorem_axioms: BTreeMap::new(),
    }
}

fn audit_lean4_dir_with_taut_lean_loaded(
    dir: &Path,
    manifest: &Lean4Manifest,
    static_check: super::audit::Lean4StaticDirCheck,
    bin: &Path,
    allow_axioms: &[&str],
    strict: bool,
) -> Result<ProofAuditReport, String> {
    #[cfg(target_arch = "wasm32")]
    {
        let _ = (dir, manifest, static_check, bin, allow_axioms, strict);
        Err("`taut-lean` native formal engine is unavailable on wasm32".to_string())
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        let total = manifest.obligations.len();
        let effective_allowed: &[&str] = if strict {
            &[]
        } else if allow_axioms.is_empty() {
            ALLOWED_TAUT_LEAN_AXIOMS
        } else {
            allow_axioms
        };

        let mut failed: Vec<String> = Vec::new();
        let mut theorem_axioms: BTreeMap<String, crate::diag::TheoremAxiomAudit> = BTreeMap::new();
        let mut hit_sorry = false;
        let mut hit_external = false;

        // Collect all additional `.lean` files in `dir` besides `manifest.spec_file` so every
        // exported `.lean` file in the directory is audited fail-closed.
        let mut extra_lean_files: Vec<PathBuf> = Vec::new();
        let canon_spec = fs::canonicalize(&static_check.spec_path)
            .unwrap_or_else(|_| static_check.spec_path.clone());
        if let Ok(entries) = fs::read_dir(dir) {
            for ent in entries.flatten() {
                let p = ent.path();
                if p.is_file()
                    && p.extension().and_then(|e| e.to_str()) == Some("lean")
                    && !p
                        .file_name()
                        .and_then(|s| s.to_str())
                        .is_some_and(|n| n.starts_with('.'))
                {
                    let cp = fs::canonicalize(&p).unwrap_or_else(|_| p.clone());
                    if cp != canon_spec {
                        extra_lean_files.push(p);
                    }
                }
            }
        }
        extra_lean_files.sort();

        for extra_path in &extra_lean_files {
            let extra_src = fs::read_to_string(extra_path).map_err(|e| {
                format!("failed to read `{}`: {}", extra_path.display(), e)
            })?;
            let stripped = strip_lean_comments_ex(&extra_src, true);
            if let Some(bad) = contains_unsound_lean_token_in_stripped(&stripped) {
                if matches!(bad, "sorry" | "admit" | "sorryAx") {
                    hit_sorry = true;
                } else {
                    hit_external = true;
                }
                failed.push(format!(
                    "{}: contains forbidden incomplete/unsound Lean 4 token `{}`",
                    extra_path.display(),
                    bad
                ));
            }
            if let Some(bad_interp) =
                contains_forbidden_lean_interpolator_or_meta_import(&stripped)
            {
                hit_external = true;
                failed.push(format!(
                    "{}: contains disallowed Lean 4 string-interpolation/meta construct `{}`",
                    extra_path.display(),
                    bad_interp
                ));
            }
            if let Some(bad_cmd) = contains_forbidden_lean_syntax_command(&stripped) {
                hit_external = true;
                failed.push(format!(
                    "{}: contains forbidden syntax/notation command `{}`",
                    extra_path.display(),
                    bad_cmd
                ));
            }
        }
        if !failed.is_empty() {
            return Ok(build_static_failed_report(
                "taut-lean",
                total,
                failed,
                hit_sorry,
                hit_external,
            ));
        }

        // Prepare `manifest.spec_file` with `#print axioms <thm_ref>` per manifest obligation so
        // `taut-lean verify-file --verbose` proves both elaboration + exact per-theorem axiom closure.
        struct TempDirGuard(PathBuf);
        impl Drop for TempDirGuard {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }
        let seq = TAUT_LEAN_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp_dir = std::env::temp_dir().join(format!(
            "taut_lean_dir_audit_{}_{}",
            std::process::id(),
            seq
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        fs::create_dir_all(&tmp_dir)
            .map_err(|e| format!("failed to create temp dir `{}`: {}", tmp_dir.display(), e))?;
        let _guard = TempDirGuard(tmp_dir.clone());

        let mut verify_src = prepare_lean_source_for_taut_lean(&static_check.lean_src);
        if !verify_src.ends_with('\n') {
            verify_src.push('\n');
        }
        for (_obl_id, thm_ref, _) in &static_check.expected_kernel_checks {
            verify_src.push_str(&format!("#print axioms {}\n", thm_ref));
        }
        let spec_tmp = tmp_dir.join(&manifest.spec_file);
        if let Some(parent) = spec_tmp.parent() {
            let _ = fs::create_dir_all(parent);
        }
        fs::write(&spec_tmp, &verify_src)
            .map_err(|e| format!("failed to write temp Lean spec `{}`: {}", spec_tmp.display(), e))?;

        match run_taut_lean_verify_file(bin, &spec_tmp, allow_axioms, strict) {
            Ok(parsed) => {
                if parsed.thms < total {
                    failed.push(format!(
                        "{}: `taut-lean` verified only {} theorem(s), expected at least {} from manifest",
                        manifest.spec_file, parsed.thms, total
                    ));
                }
                for (obl_id, thm_ref, _) in &static_check.expected_kernel_checks {
                    let thm_axs = if !parsed.theorem_axioms.is_empty() {
                        match parsed.theorem_axioms.get(thm_ref) {
                            Some(axs) => axs.clone(),
                            None => {
                                failed.push(format!(
                                    "{}: `taut-lean` `#print axioms` did not report `{}`",
                                    obl_id, thm_ref
                                ));
                                continue;
                            }
                        }
                    } else {
                        parsed.transitive_axioms.clone()
                    };
                    let audit = crate::diag::TheoremAxiomAudit::from_axioms_with_allowlist(
                        thm_ref.clone(),
                        thm_axs,
                        effective_allowed,
                    );
                    if audit.uses_sorry {
                        hit_sorry = true;
                        failed.push(format!("{}: `taut-lean` reported `sorryAx` on `{}`", obl_id, thm_ref));
                    } else if !audit.extra_axioms.is_empty() {
                        hit_external = true;
                        failed.push(format!(
                            "{}: `taut-lean` reported unpermitted axiom(s) [{}] on `{}`",
                            obl_id,
                            audit.extra_axioms.join(", "),
                            thm_ref
                        ));
                    }
                    theorem_axioms.insert(thm_ref.clone(), audit);
                }
            }
            Err(e) => {
                if e.contains("sorry") || e.contains("FrontSorryRejected") {
                    hit_sorry = true;
                } else if e.contains("axiom") || e.contains("FrontAxiomViolation") {
                    hit_external = true;
                }
                failed.push(format!("{}: {}", manifest.spec_file, e));
            }
        }

        // Audit any additional `.lean` files in `dir`.
        for (idx, extra_path) in extra_lean_files.iter().enumerate() {
            let extra_src = fs::read_to_string(extra_path).map_err(|e| {
                format!("failed to read `{}`: {}", extra_path.display(), e)
            })?;
            let prep = prepare_lean_source_for_taut_lean(&extra_src);
            let extra_tmp = tmp_dir.join(format!("extra_{}.lean", idx));
            fs::write(&extra_tmp, &prep).map_err(|e| {
                format!("failed to write temp file `{}`: {}", extra_tmp.display(), e)
            })?;
            if let Err(e) = run_taut_lean_verify_file(bin, &extra_tmp, allow_axioms, strict) {
                if e.contains("sorry") || e.contains("FrontSorryRejected") {
                    hit_sorry = true;
                } else if e.contains("axiom") || e.contains("FrontAxiomViolation") {
                    hit_external = true;
                }
                failed.push(format!("{}: {}", extra_path.display(), e));
            }
        }

        let ok = failed.is_empty();
        let verified = if ok { total } else { 0 };
        let lean_state = if total == 0 && ok {
            crate::diag::LeanReceiptState::NotGenerated
        } else if hit_sorry {
            crate::diag::LeanReceiptState::Pending
        } else if hit_external {
            crate::diag::LeanReceiptState::ExternalAssumptions
        } else if ok && verified == total {
            crate::diag::LeanReceiptState::Verified
        } else {
            crate::diag::LeanReceiptState::Pending
        };

        Ok(ProofAuditReport {
            solver: "taut-lean".to_string(),
            total,
            verified,
            failed,
            ok,
            lean_state,
            theorem_axioms,
        })
    }
}

/// Dual-oracle cross-check auditor (`--solver taut-lean --cross-check-lean` / `--solver all`):
/// runs BOTH native `taut-lean` AND official `lean` kernel (`require_kernel = true`), failing
/// closed if either oracle rejects OR if their verdicts diverge.
pub fn audit_lean4_dir_cross_check(
    dir: &Path,
    allow_axioms: &[&str],
    strict: bool,
) -> Result<ProofAuditReport, String> {
    let tl_rep = audit_lean4_dir_with_taut_lean(dir, allow_axioms, strict)?;
    let lean_rep = super::audit::verify_lean4_certificates_dir_with_opts(dir, true)?;

    let mut failed: Vec<String> = Vec::new();
    if tl_rep.ok != lean_rep.ok {
        failed.push(format!(
            "CROSS-CHECK DIVERGENCE: `taut-lean` ok={} vs `lean4-kernel` ok={}",
            tl_rep.ok, lean_rep.ok
        ));
    }
    for f in &tl_rep.failed {
        failed.push(format!("[taut-lean] {}", f));
    }
    for f in &lean_rep.failed {
        failed.push(format!("[lean4-kernel] {}", f));
    }
    let ok = failed.is_empty() && tl_rep.ok && lean_rep.ok;
    let total = tl_rep.total.max(lean_rep.total);
    let verified = if ok { total } else { 0 };
    let lean_state = if ok
        && tl_rep.lean_state == crate::diag::LeanReceiptState::Verified
        && lean_rep.lean_state == crate::diag::LeanReceiptState::Verified
    {
        crate::diag::LeanReceiptState::Verified
    } else if total == 0 && ok {
        crate::diag::LeanReceiptState::NotGenerated
    } else if tl_rep.lean_state == crate::diag::LeanReceiptState::ExternalAssumptions
        || lean_rep.lean_state == crate::diag::LeanReceiptState::ExternalAssumptions
    {
        crate::diag::LeanReceiptState::ExternalAssumptions
    } else {
        crate::diag::LeanReceiptState::Pending
    };

    // Prefer official Lean 4's per-theorem axiom audit when populated, supplemented by `taut-lean`.
    let mut theorem_axioms = tl_rep.theorem_axioms;
    for (k, v) in lean_rep.theorem_axioms {
        theorem_axioms.insert(k, v);
    }

    Ok(ProofAuditReport {
        solver: "taut-lean+lean4-kernel".to_string(),
        total,
        verified,
        failed,
        ok,
        lean_state,
        theorem_axioms,
    })
}

/// Verifies an external `@verify.lean` theorem directly through native `taut-lean`
/// (assembling single-source `TautSpec` + user proof + `_taut_audit_check` type-equality stub +
/// `#print axioms _taut_audit_check`). Strictly fail-closed with zero fallback.
pub fn verify_external_theorem_with_taut_lean(
    _lean_dir: &Path,
    proof_path: &Path,
    spec_out: &Lean4BridgeSpecOutput,
    info: &Lean4FnObligationInfo,
    theorem_name: &str,
    strict: bool,
) -> Result<LeanEngineTheoremOutcome, String> {
    #[cfg(target_arch = "wasm32")]
    {
        let _ = (proof_path, spec_out, info, theorem_name, strict);
        Err("`taut-lean` native formal engine is unavailable on wasm32".to_string())
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        let t0 = std::time::Instant::now();
        let user_src = fs::read_to_string(proof_path).map_err(|e| {
            format!(
                "cannot read Lean 4 proof file `{}`: {}",
                proof_path.display(),
                e
            )
        })?;
        validate_user_lean_for_taut_lean_stub(&user_src, &proof_path.display().to_string())?;

        let thm_clean = theorem_name.trim();
        if thm_clean.is_empty() {
            return Err("empty Lean 4 theorem name".to_string());
        }

        let bin = resolve_taut_lean_bin_strict()?;
        let spec = VerifyLeanSpec::External {
            proof_path: proof_path.to_string_lossy().to_string(),
            theorem: Some(thm_clean.to_string()),
            span: Span::default(),
            positional: true,
        };
        let audit_src =
            assemble_audit_lean_file_for_taut_lean(spec_out, info, &spec, Some(&user_src));

        let seq = TAUT_LEAN_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp_dir = std::env::temp_dir().join(format!(
            "taut_lean_ext_{}_{}",
            std::process::id(),
            seq
        ));
        fs::create_dir_all(&tmp_dir)
            .map_err(|e| format!("failed to create temp dir: {}", e))?;
        let audit_file = tmp_dir.join("AuditCheck.lean");
        let run_res = fs::write(&audit_file, &audit_src)
            .map_err(|e| format!("failed to write `{}`: {}", audit_file.display(), e))
            .and_then(|_| run_taut_lean_verify_file(&bin, &audit_file, &[], strict));
        let _ = fs::remove_dir_all(&tmp_dir);

        let parsed = run_res.map_err(|e| {
            format!(
                "`taut-lean` rejected theorem `{}` in `{}` against `TautObligation.{}`: {}",
                thm_clean,
                proof_path.display(),
                info.combined_prop_name,
                e
            )
        })?;

        let axioms = if let Some(axs) = parsed.theorem_axioms.get("_taut_audit_check") {
            axs.clone()
        } else if parsed.thms >= 1 {
            parsed.transitive_axioms.clone()
        } else {
            return Err(format!(
                "`taut-lean` did not certify `_taut_audit_check` for `{}` in `{}` (fail-closed)",
                thm_clean,
                proof_path.display()
            ));
        };

        let effective_allowed = if strict {
            &[][..]
        } else {
            ALLOWED_TAUT_LEAN_AXIOMS
        };
        validate_taut_lean_axioms(&axioms, effective_allowed, strict)?;

        Ok(LeanEngineTheoremOutcome {
            axioms,
            elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
            engine_used: "taut-lean",
            lean_version: if strict {
                TAUT_LEAN_STRICT_ENGINE_TAG.to_string()
            } else {
                TAUT_LEAN_ENGINE_TAG.to_string()
            },
        })
    }
}

/// Verifies an external `@verify.lean` theorem using the requested `LeanSyncEngine`:
/// - `Auto`: tries `taut-lean` first when available; falls back to official `lean` if `taut-lean`
///   is absent OR cannot elaborate an external/advanced Lean 4 construct (NEVER falls back on
///   hard soundness violations like `sorry` / `axiom` / missing file!).
/// - `TautLean`: strictly fail-closed native `taut-lean` (zero fallback).
/// - `Lean4`: preserves exact legacy official-Lean path.
/// - `Both`: dual-oracle parity (runs BOTH `taut-lean` AND official `lean`, failing closed if either fails).
pub fn verify_external_theorem_with_engine(
    lean_dir: &Path,
    spec_defs_path: &Path,
    proof_path: &Path,
    spec_out: &Lean4BridgeSpecOutput,
    info: &Lean4FnObligationInfo,
    theorem_name: &str,
    engine: LeanSyncEngine,
) -> Result<LeanEngineTheoremOutcome, String> {
    match engine {
        LeanSyncEngine::TautLean => verify_external_theorem_with_taut_lean(
            lean_dir,
            proof_path,
            spec_out,
            info,
            theorem_name,
            false,
        ),
        LeanSyncEngine::Lean4 => {
            let t0 = std::time::Instant::now();
            let axioms = verify_external_theorem_with_kernel(
                lean_dir,
                spec_defs_path,
                proof_path,
                spec_out,
                info,
                theorem_name,
            )?;
            Ok(LeanEngineTheoremOutcome {
                axioms,
                elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
                engine_used: "lean4",
                lean_version: lean_version_tag(),
            })
        }
        LeanSyncEngine::Both => {
            let tl = verify_external_theorem_with_taut_lean(
                lean_dir,
                proof_path,
                spec_out,
                info,
                theorem_name,
                false,
            )?;
            let t1 = std::time::Instant::now();
            let lean_axioms = verify_external_theorem_with_kernel(
                lean_dir,
                spec_defs_path,
                proof_path,
                spec_out,
                info,
                theorem_name,
            )?;
            Ok(LeanEngineTheoremOutcome {
                axioms: lean_axioms,
                elapsed_ms: tl.elapsed_ms + t1.elapsed().as_secs_f64() * 1000.0,
                engine_used: "taut-lean+lean4",
                lean_version: format!("taut-lean+lean4 ({})", lean_version_tag()),
            })
        }
        LeanSyncEngine::Auto => {
            if find_taut_lean_bin().is_some() {
                match verify_external_theorem_with_taut_lean(
                    lean_dir,
                    proof_path,
                    spec_out,
                    info,
                    theorem_name,
                    false,
                ) {
                    Ok(out) => return Ok(out),
                    Err(tl_err) => {
                        if is_hard_soundness_error(&tl_err) {
                            return Err(tl_err);
                        }
                        if lean_version_tag() != "lean-unavailable" {
                            let t1 = std::time::Instant::now();
                            let axioms = verify_external_theorem_with_kernel(
                                lean_dir,
                                spec_defs_path,
                                proof_path,
                                spec_out,
                                info,
                                theorem_name,
                            )?;
                            return Ok(LeanEngineTheoremOutcome {
                                axioms,
                                elapsed_ms: t1.elapsed().as_secs_f64() * 1000.0,
                                engine_used: "lean4 (fallback)",
                                lean_version: lean_version_tag(),
                            });
                        }
                        return Err(tl_err);
                    }
                }
            }
            let t0 = std::time::Instant::now();
            let axioms = verify_external_theorem_with_kernel(
                lean_dir,
                spec_defs_path,
                proof_path,
                spec_out,
                info,
                theorem_name,
            )?;
            Ok(LeanEngineTheoremOutcome {
                axioms,
                elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
                engine_used: "lean4",
                lean_version: lean_version_tag(),
            })
        }
    }
}

/// Verifies an inline (`@verify.lean(by = "...")`) or external `@verify.lean` function through
/// native `taut-lean` (used by `bridge::verify_fn_with_lean4_bridge_with_engine`).
pub(super) fn verify_fn_inline_or_external_with_taut_lean(
    program: &Program,
    f: &FnDecl,
    spec: &VerifyLeanSpec,
    strict: bool,
) -> Result<Lean4BridgeOutcome, String> {
    #[cfg(target_arch = "wasm32")]
    {
        let _ = (program, f, spec, strict);
        Err("`taut-lean` native formal engine is unavailable on wasm32".to_string())
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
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

        let (external_src, proof_target, theorem_name) = match spec {
            VerifyLeanSpec::Inline { tactic, .. } => {
                if let Some(bad) = contains_unsound_bridge_token(tactic) {
                    return Err(format!(
                        "`@verify.lean(by = ...)` on `{}` contains forbidden incomplete/unsound Lean 4 token `{}`",
                        f.name, bad
                    ));
                }
                (None, "inline".to_string(), info.combined_prop_name.clone())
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
                        "missing external Lean 4 proof file `{}` referenced by `@verify.lean` on `{}`",
                        resolved.display(),
                        f.name
                    )
                })?;
                validate_user_lean_for_taut_lean_stub(&raw, &resolved.display().to_string())?;
                (Some(raw), format!("{}::{}", resolved.display(), thm), thm)
            }
        };

        let bin = resolve_taut_lean_bin_strict()?;
        let audit_src = assemble_audit_lean_file_for_taut_lean(
            &spec_out,
            info,
            spec,
            external_src.as_deref(),
        );

        let seq = TAUT_LEAN_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp_dir = std::env::temp_dir().join(format!(
            "taut_lean_bridge_{}_{}",
            std::process::id(),
            seq
        ));
        fs::create_dir_all(&tmp_dir)
            .map_err(|e| format!("failed to create temp dir: {}", e))?;
        let audit_file = tmp_dir.join("AuditCheck.lean");
        let run_res = fs::write(&audit_file, &audit_src)
            .map_err(|e| format!("failed to write `{}`: {}", audit_file.display(), e))
            .and_then(|_| run_taut_lean_verify_file(&bin, &audit_file, &[], strict));
        let _ = fs::remove_dir_all(&tmp_dir);

        let parsed = run_res.map_err(|e| {
            format!(
                "`taut-lean` rejected `@verify.lean` proof for `{}` ({}): {}",
                f.name, proof_target, e
            )
        })?;
        let axioms = if let Some(axs) = parsed.theorem_axioms.get("_taut_audit_check") {
            axs.clone()
        } else if parsed.thms >= 1 {
            parsed.transitive_axioms.clone()
        } else {
            return Err(format!(
                "`taut-lean` did not certify `_taut_audit_check` for `{}` (fail-closed)",
                f.name
            ));
        };
        let effective_allowed = if strict {
            &[][..]
        } else {
            ALLOWED_TAUT_LEAN_AXIOMS
        };
        validate_taut_lean_axioms(&axioms, effective_allowed, strict)?;

        let engine_ver = if strict {
            TAUT_LEAN_STRICT_ENGINE_TAG
        } else {
            TAUT_LEAN_ENGINE_TAG
        };
        let vc_key = super::bridge::compute_lean_vc_key(
            &spec_out.spec_lean,
            engine_ver,
            &proof_target,
            &theorem_name,
        );
        Ok(Lean4BridgeOutcome {
            vc_key,
            cached: false,
            axioms,
            elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
            proof_target,
        })
    }
}

/// Seals and atomically writes a canonical `.taut/lean4_receipt.json` recording engine metadata
/// cleanly in `Lean4Receipt::lean_version` without altering the `taut-lean4-receipt-v1` schema.
pub fn seal_and_write_lean4_receipt(
    receipt_path: &Path,
    lean_version: String,
    spec_defs_path: String,
    spec_defs_sha256: String,
    entries: Vec<Lean4ReceiptEntry>,
) -> Result<Lean4Receipt, String> {
    let mut receipt = Lean4Receipt {
        format: LEAN4_RECEIPT_FORMAT.to_string(),
        lean_version,
        spec_defs_path,
        spec_defs_sha256,
        entries,
        theorem_axioms: BTreeMap::new(),
        receipt_sha256: String::new(),
    };
    seal_lean4_receipt(&mut receipt);
    write_lean4_receipt_atomic(receipt_path, &receipt)?;
    Ok(receipt)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::diag::LeanReceiptState;
    use crate::lean4::receipt::{
        Lean4ReceiptVerdict, compute_canonical_fn_contract_sha256, load_and_validate_lean4_receipt,
        verify_fn_against_lean4_receipt,
    };

    fn make_temp_dir(tag: &str) -> PathBuf {
        let seq = TAUT_LEAN_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "taut_lean_unit_{}_{}_{}",
            tag,
            std::process::id(),
            seq
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        dir
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn write_mock_executable(dir: &Path, stem: &str, body_unix: &str, body_win: &str) -> PathBuf {
        #[cfg(windows)]
        {
            let _ = body_unix;
            let p = dir.join(format!("{}.cmd", stem));
            fs::write(&p, body_win).expect("write mock cmd");
            p
        }
        #[cfg(not(windows))]
        {
            let _ = body_win;
            use std::os::unix::fs::PermissionsExt;
            let p = dir.join(stem);
            fs::write(&p, format!("#!/bin/sh\n{}\n", body_unix)).expect("write mock sh");
            let mut perms = fs::metadata(&p).unwrap().permissions();
            perms.set_mode(0o755);
            fs::set_permissions(&p, perms).unwrap();
            p
        }
    }

    #[test]
    fn binary_discovery_precedence_and_official_lean_isolation() {
        let tmp = make_temp_dir("discover");
        let env_dir = tmp.join("env_bin");
        let sib_dir = tmp.join("sib_bin");
        let path_dir = tmp.join("path_bin");
        fs::create_dir_all(&env_dir).unwrap();
        fs::create_dir_all(&sib_dir).unwrap();
        fs::create_dir_all(&path_dir).unwrap();

        let exe_name = if cfg!(windows) {
            "taut-lean.exe"
        } else {
            "taut-lean"
        };
        let env_bin = env_dir.join("custom-taut-lean");
        let official_lean = env_dir.join(if cfg!(windows) { "lean.exe" } else { "lean" });
        let sib_bin = sib_dir.join(exe_name);
        let sib_taut = sib_dir.join(if cfg!(windows) { "taut.exe" } else { "taut" });
        let path_bin = path_dir.join(exe_name);
        for p in [&env_bin, &official_lean, &sib_bin, &sib_taut, &path_bin] {
            fs::write(p, b"stub").unwrap();
        }

        // (a) `TAUT_LEAN_BIN` beats sibling and PATH
        let got = find_taut_lean_bin_with(
            Some(env_bin.as_os_str()),
            Some(&sib_taut),
            Some(path_dir.as_os_str()),
        );
        assert_eq!(got.as_deref(), Some(env_bin.as_path()));

        // Official `lean` filename in `TAUT_LEAN_BIN` is ignored by `find_taut_lean_bin_with`,
        // falling through cleanly to (b) sibling `taut-lean`!
        let got_sib = find_taut_lean_bin_with(
            Some(official_lean.as_os_str()),
            Some(&sib_taut),
            Some(path_dir.as_os_str()),
        );
        assert_eq!(got_sib.as_deref(), Some(sib_bin.as_path()));

        // (c) PATH lookup when neither env nor sibling exists
        let fake_exe = tmp.join("other_dir").join("taut");
        let got_path = find_taut_lean_bin_with(None, Some(&fake_exe), Some(path_dir.as_os_str()));
        assert_eq!(got_path.as_deref(), Some(path_bin.as_path()));

        // Missing everywhere -> None
        let empty_dir = tmp.join("empty");
        fs::create_dir_all(&empty_dir).unwrap();
        assert_eq!(
            find_taut_lean_bin_with(None, Some(&fake_exe), Some(empty_dir.as_os_str())),
            None
        );

        // `is_likely_taut_lean_bin_path` distinguishes `taut-lean` from official `lean`
        assert!(is_likely_taut_lean_bin_path(Path::new("/tmp/taut-lean-m5-test")));
        assert!(is_likely_taut_lean_bin_path(Path::new("taut_lean.exe")));
        assert!(!is_likely_taut_lean_bin_path(Path::new("/opt/homebrew/bin/lean")));

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn parser_accepts_valid_outputs_and_rejects_malformed_or_disallowed() {
        // 1. Valid verbose strict output with certified omega
        let out_ok = "\
VERIFIED [lean4-native, mode=strict] decls=16 thms=3 defs=10 inds=3 axioms=0 certified=3 transitive_axioms=['Taut.CertifiedOmega']
  elapsed=9ms
  #print axioms sample.t1: ['Taut.CertifiedOmega']
  #print axioms sample.t2: []
";
        let res = parse_taut_lean_verify_output(out_ok, "", 0).expect("valid output");
        assert_eq!(res.mode, "strict");
        assert_eq!(res.decls, 16);
        assert_eq!(res.thms, 3);
        assert_eq!(res.defs, 10);
        assert_eq!(res.inds, 3);
        assert_eq!(res.certified, 3);
        assert_eq!(res.elapsed_ms, Some(9));
        assert_eq!(res.transitive_axioms, vec!["Taut.CertifiedOmega"]);
        assert_eq!(
            res.theorem_axioms.get("sample.t1"),
            Some(&vec!["Taut.CertifiedOmega".to_string()])
        );
        assert_eq!(res.theorem_axioms.get("sample.t2"), Some(&vec![]));

        // Allowed in non-strict mode, rejected in strict zero-axiom mode!
        assert!(validate_taut_lean_axioms(&res.transitive_axioms, ALLOWED_TAUT_LEAN_AXIOMS, false).is_ok());
        assert!(validate_taut_lean_axioms(&res.transitive_axioms, ALLOWED_TAUT_LEAN_AXIOMS, true).is_err());

        // 2. Valid zero-axiom strict mode
        let out_zero = "VERIFIED [lean4-native, mode=strict-zero-axiom] decls=3 thms=1 defs=1 inds=1 axioms=0 certified=0 transitive_axioms=[]\n";
        let res_zero = parse_taut_lean_verify_output(out_zero, "", 0).expect("zero-axiom output");
        assert_eq!(res_zero.mode, "strict-zero-axiom");
        assert!(res_zero.transitive_axioms.is_empty());
        assert!(validate_taut_lean_axioms(&res_zero.transitive_axioms, &[], true).is_ok());

        // 3. Truncated stdout MUST fail closed
        assert!(
            parse_taut_lean_verify_output(
                "VERIFIED [lean4-native, mode=strict] decls=3 thms=1 transitive_axioms=['Taut.Cert",
                "",
                0
            )
            .is_err()
        );
        assert!(
            parse_taut_lean_verify_output(
                "VERIFIED [lean4-native, mode=strict] decls=3",
                "",
                0
            )
            .is_err()
        );
        assert!(parse_taut_lean_verify_output("", "", 0).is_err());

        // 4. Non-zero exit code MUST fail closed even if stdout looks valid
        assert!(parse_taut_lean_verify_output(out_zero, "REJECTED error", 1).is_err());

        // 5. REJECTED in stderr despite exit 0 MUST fail closed
        assert!(
            parse_taut_lean_verify_output(
                out_zero,
                "REJECTED [FrontSorryRejected] sorry forbidden",
                0
            )
            .is_err()
        );

        // 6. Disallowed custom axiom & sorryAx MUST always fail closed
        assert!(
            validate_taut_lean_axioms(
                &["MyEvil.axiom".to_string()],
                ALLOWED_TAUT_LEAN_AXIOMS,
                false
            )
            .is_err()
        );
        assert!(
            validate_taut_lean_axioms(&["sorryAx".to_string()], &["sorryAx"], false).is_err()
        );
        assert!(
            validate_taut_lean_axioms(
                &["Lean.ofReduceBool".to_string()],
                &["Lean.ofReduceBool"],
                false
            )
            .is_err()
        );
    }

    #[test]
    fn receipt_verification_accepts_taut_lean_and_rejects_tampering_or_sorry() {
        let tmp = make_temp_dir("receipt");
        let lean_dir = tmp.join("proofs").join("lean4");
        fs::create_dir_all(&lean_dir).unwrap();
        fs::write(tmp.join("taut.toml"), "[package]\nname = \"demo\"\nversion = \"0.1.0\"\n")
            .unwrap();

        let src = r#"pub pure fn inc_pos(x Int) Int
    requires x >= 0
    ensures result > x
{
    x + 1
}
"#;
        let src_path = tmp.join("main.taut");
        fs::write(&src_path, src).unwrap();
        let mut prog = taut_syntax::parser::parse_with_file_id(src, 0).expect("parse");
        prog.source_files = vec![src_path.to_string_lossy().to_string()];
        let f = match &prog.items[0] {
            taut_syntax::Item::Fn(f) => f.clone(),
            _ => unreachable!(),
        };

        let mod_name = module_ident_for_program_file(&prog, 0);
        let mut set = BTreeSet::new();
        set.insert(f.name.clone());
        let spec_out = export::export_verify_lean_bridge_spec(&prog, &mod_name, Some(&set));
        let info = spec_out.fn_obligations.get(&f.name).unwrap();

        let defs_path = lean_dir.join("TautSpecDefs.lean");
        fs::write(&defs_path, &spec_out.spec_lean).unwrap();
        let proof_path = lean_dir.join("Proofs.lean");
        let proof_src = "import TautSpecDefs\ntheorem inc_pos_ok : TautObligation.inc_pos_ensures := by\n  intro x h\n  dsimp only [inc_pos]\n  omega\n";
        fs::write(&proof_path, proof_src).unwrap();

        let entry = Lean4ReceiptEntry {
            fn_name: f.name.clone(),
            source_file: "main.taut".into(),
            taut_fn_sha256: compute_canonical_fn_contract_sha256(&f),
            obligation_prop: format!("TautObligation.{}", info.combined_prop_name),
            obligation_spec_sha256: sha256_hex(&spec_out.spec_lean),
            lean_file: "proofs/lean4/Proofs.lean".into(),
            lean_file_sha256: sha256_hex(proof_src),
            imported_lean_files: vec![],
            theorem: "inc_pos_ok".into(),
            axioms_used: vec!["Taut.CertifiedOmega".into()],
            extra_axioms: vec![],
            axioms_clean: true,
            kernel_type_checked: true,
            state: LeanReceiptState::Verified,
            entry_sha256: String::new(),
        };
        let receipt_path = tmp.join(".taut").join("lean4_receipt.json");
        let sealed = seal_and_write_lean4_receipt(
            &receipt_path,
            TAUT_LEAN_ENGINE_TAG.to_string(),
            "proofs/lean4/TautSpecDefs.lean".into(),
            sha256_hex(&spec_out.spec_lean),
            vec![entry.clone()],
        )
        .expect("write taut-lean receipt");
        assert_eq!(sealed.entries[0].state, LeanReceiptState::Verified);
        assert!(sealed.entries[0].axioms_clean);
        assert!(load_and_validate_lean4_receipt(&receipt_path).is_ok());

        // Live verifier accepts taut-lean receipt!
        match verify_fn_against_lean4_receipt(
            &prog,
            &f,
            "proofs/lean4/Proofs.lean",
            Some("inc_pos_ok"),
        ) {
            Lean4ReceiptVerdict::Verified { entry: e, .. } => {
                assert_eq!(e.axioms_used, vec!["Taut.CertifiedOmega"]);
            }
            other => panic!("expected Verified for taut-lean receipt, got {:?}", other),
        }

        // Official Lean 4 receipt MUST STILL reject `Taut.CertifiedOmega`!
        let bad_official = seal_and_write_lean4_receipt(
            &receipt_path,
            "Lean (version 4.36.0)".to_string(),
            "proofs/lean4/TautSpecDefs.lean".into(),
            sha256_hex(&spec_out.spec_lean),
            vec![entry.clone()],
        )
        .expect("write official receipt");
        assert_eq!(
            bad_official.entries[0].state,
            LeanReceiptState::ExternalAssumptions
        );
        assert!(matches!(
            verify_fn_against_lean4_receipt(&prog, &f, "proofs/lean4/Proofs.lean", Some("inc_pos_ok")),
            Lean4ReceiptVerdict::Drifted { .. }
        ));

        // Restore valid taut-lean receipt, then tamper `.lean` file with `sorry` -> MUST fail closed!
        seal_and_write_lean4_receipt(
            &receipt_path,
            TAUT_LEAN_ENGINE_TAG.to_string(),
            "proofs/lean4/TautSpecDefs.lean".into(),
            sha256_hex(&spec_out.spec_lean),
            vec![entry],
        )
        .unwrap();
        fs::write(&proof_path, "theorem inc_pos_ok : True := by sorry\n").unwrap();
        match verify_fn_against_lean4_receipt(
            &prog,
            &f,
            "proofs/lean4/Proofs.lean",
            Some("inc_pos_ok"),
        ) {
            Lean4ReceiptVerdict::Drifted { reason, .. } => {
                assert!(reason.contains("sorry"), "unexpected reason: {}", reason);
            }
            other => panic!("expected Drifted on sorry tamper, got {:?}", other),
        }

        let _ = fs::remove_dir_all(&tmp);
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn mock_script_audit_end_to_end_and_adversarial_rejection() {
        let tmp = make_temp_dir("mock");
        let export_dir = tmp.join("exported");
        let src = r#"pub pure fn add_pos(x Int, y Int) Int
    requires x >= 0 && y >= 0
    ensures result >= x
{
    x + y
}
"#;
        let prog = taut_syntax::parse(src).expect("parse");
        let manifest = write_lean4_export_dir(&export_dir, &prog, "mockmod").expect("export");
        assert_eq!(manifest.obligations.len(), 1);

        // 1. Happy-path mock script
        let mock_ok = write_mock_executable(
            &tmp,
            "mock_taut_lean_ok",
            "echo \"VERIFIED [lean4-native, mode=compatible] decls=5 thms=1 defs=3 inds=1 axioms=0 certified=1 transitive_axioms=['Taut.CertifiedOmega']\"\nexit 0",
            "@echo off\r\necho VERIFIED [lean4-native, mode=compatible] decls=5 thms=1 defs=3 inds=1 axioms=0 certified=1 transitive_axioms=['Taut.CertifiedOmega']\r\nexit /b 0\r\n",
        );
        let rep = audit_lean4_dir_with_taut_lean_bin(&export_dir, &mock_ok, &[], false)
            .expect("mock ok run");
        assert!(rep.ok, "expected PASS, failed: {:?}", rep.failed);
        assert_eq!(rep.solver, "taut-lean");
        assert_eq!(rep.verified, 1);
        assert_eq!(rep.lean_state, LeanReceiptState::Verified);

        // 2. Disallowed custom axiom in mock output -> FAIL closed
        let mock_bad_ax = write_mock_executable(
            &tmp,
            "mock_taut_lean_bad_ax",
            "echo \"VERIFIED [lean4-native, mode=compatible] decls=5 thms=1 defs=3 inds=1 axioms=1 certified=0 transitive_axioms=['Evil.ForgedAxiom']\"\nexit 0",
            "@echo off\r\necho VERIFIED [lean4-native, mode=compatible] decls=5 thms=1 defs=3 inds=1 axioms=1 certified=0 transitive_axioms=['Evil.ForgedAxiom']\r\nexit /b 0\r\n",
        );
        let rep_ax = audit_lean4_dir_with_taut_lean_bin(&export_dir, &mock_bad_ax, &[], false)
            .expect("mock bad ax run");
        assert!(!rep_ax.ok, "disallowed axiom must fail closed");
        assert_eq!(rep_ax.verified, 0);

        // 3. Truncated stdout -> FAIL closed
        let mock_trunc = write_mock_executable(
            &tmp,
            "mock_taut_lean_trunc",
            "echo \"VERIFIED [lean4-native, mode=strict] decls=5 thms=1\"\nexit 0",
            "@echo off\r\necho VERIFIED [lean4-native, mode=strict] decls=5 thms=1\r\nexit /b 0\r\n",
        );
        let rep_trunc = audit_lean4_dir_with_taut_lean_bin(&export_dir, &mock_trunc, &[], false)
            .expect("mock trunc run");
        assert!(!rep_trunc.ok, "truncated output must fail closed");

        // 4. Non-zero exit code -> FAIL closed
        let mock_fail = write_mock_executable(
            &tmp,
            "mock_taut_lean_fail",
            "echo \"REJECTED [FrontTacticError] omega failed\" >&2\nexit 1",
            "@echo off\r\necho REJECTED [FrontTacticError] omega failed 1>&2\r\nexit /b 1\r\n",
        );
        let rep_fail = audit_lean4_dir_with_taut_lean_bin(&export_dir, &mock_fail, &[], false)
            .expect("mock fail run");
        assert!(!rep_fail.ok, "non-zero exit must fail closed");

        // 5. Tampered `TautSpec.lean` with `sorry` -> rejected BEFORE invoking mock!
        let spec_path = export_dir.join(&manifest.spec_file);
        let orig_spec = fs::read_to_string(&spec_path).unwrap();
        fs::write(&spec_path, format!("{}\ntheorem sneak : False := by sorry\n", orig_spec))
            .unwrap();
        let rep_sorry = audit_lean4_dir_with_taut_lean_bin(&export_dir, &mock_ok, &[], false)
            .expect("sorry tamper check");
        assert!(!rep_sorry.ok, "sorry must be caught by static hygiene");
        assert_eq!(rep_sorry.lean_state, LeanReceiptState::Pending);
        fs::write(&spec_path, &orig_spec).unwrap();

        // 6. Corrupted `statement_sha256` in `lean4_manifest.json` -> rejected fail-closed!
        let mpath = export_dir.join("lean4_manifest.json");
        let orig_m = fs::read_to_string(&mpath).unwrap();
        let tampered_m = orig_m.replace(&manifest.obligations[0].statement_sha256, "deadbeef");
        fs::write(&mpath, tampered_m).unwrap();
        let rep_sha = audit_lean4_dir_with_taut_lean_bin(&export_dir, &mock_ok, &[], false)
            .expect("tampered sha check");
        assert!(!rep_sha.ok, "corrupted manifest SHA-256 must fail closed");
        assert!(
            rep_sha.failed.iter().any(|f| f.contains("tampered")),
            "expected tampered error, got {:?}",
            rep_sha.failed
        );

        let _ = fs::remove_dir_all(&tmp);
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn live_taut_lean_binary_e2e_when_env_configured() {
        let Some(raw_bin) = std::env::var_os("TAUT_LEAN_BIN").filter(|v| !v.is_empty()) else {
            return;
        };
        let bin = PathBuf::from(raw_bin);
        if is_official_lean_bin_name(&bin) || !bin.is_file() {
            return;
        }

        let tmp = make_temp_dir("live_e2e");
        let export_dir = tmp.join("exported");
        let src = r#"pub record Pair {
    pub a Int
    pub b Int
}

pub enum Color {
    Red,
    Green,
    Blue,
}

pub pure fn add_pos(x Int, y Int) Int
    requires x >= 0 && y >= 0
    ensures result >= x && result >= y
{
    x + y
}

pub pure fn pair_sum(p Pair) Int
    requires p.a >= 0 && p.b >= 0
    ensures result >= p.a
{
    p.a + p.b
}

pub pure fn color_code(c Color) Int
    ensures result >= 0 && result <= 2
{
    match c {
        Color.Red => 0,
        Color.Green => 1,
        Color.Blue => 2,
    }
}
"#;
        let prog = taut_syntax::parse(src).expect("parse");
        let manifest = write_lean4_export_dir(&export_dir, &prog, "live_demo").expect("export");
        assert_eq!(manifest.obligations.len(), 3);

        let t0 = std::time::Instant::now();
        let rep = audit_lean4_dir_with_taut_lean_bin(&export_dir, &bin, &[], false)
            .expect("live taut-lean audit");
        let ms = t0.elapsed().as_secs_f64() * 1000.0;
        eprintln!(
            "[live_taut_lean_e2e] verified {}/{} in {:.2}ms (axioms={:?})",
            rep.verified, rep.total, ms, rep.theorem_axioms
        );
        assert!(rep.ok, "live taut-lean audit failed: {:?}", rep.failed);
        assert_eq!(rep.verified, 3);
        assert_eq!(rep.lean_state, LeanReceiptState::Verified);

        // Negative control 1: `1 = 2 := by omega` MUST fail closed in real `taut-lean`!
        let bad_omega = tmp.join("bad_omega.lean");
        fs::write(&bad_omega, "theorem bogus : 1 = 2 := by omega\n").unwrap();
        assert!(
            run_taut_lean_verify_file(&bin, &bad_omega, &[], false).is_err(),
            "false omega goal must fail closed in live taut-lean"
        );

        // Negative control 2: custom `axiom` MUST fail closed in real `taut-lean`!
        let bad_ax = tmp.join("bad_ax.lean");
        fs::write(&bad_ax, "axiom forged : False\ntheorem cheat : False := forged\n").unwrap();
        assert!(
            run_taut_lean_verify_file(&bin, &bad_ax, &[], false).is_err(),
            "custom axiom must fail closed in live taut-lean"
        );

        let _ = fs::remove_dir_all(&tmp);
    }
}
