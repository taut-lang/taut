//! Native compiler `@verify.pin` & Marmot-style source token-hash pin auditor + Lean 4 `#print axioms` gate.
//!
//! Replaces per-repo duplicated `tools/check_pins` / `tools/verify_lean4` scripts with a single
//! canonical compiler-native engine (`taut verify-proofs --pins <verify/pins.txt>`) backed by
//! `taut_syntax::lexer::lex`, strict Lean 4 axiom allowlisting, and `D-53` non-conflating JSON receipts.

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use taut_syntax::ast::{Attr, ExprKind, Item};
use taut_syntax::lexer::{lex, TokenKind};

/// Parsed `@verify.pin(...)` attribute specification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PinAttrSpec {
    pub proof_ref: String,
    pub lean_file: Option<String>,
    pub lean_theorem: Option<String>,
}

/// Parses `@verify.pin("proofs/lean4/Foo.lean#theorem_name")` or
/// `@verify.pin(proof = "proofs/lean4/Foo.lean", theorem = "theorem_name")`.
pub fn parse_verify_pin_attr(attr: &Attr) -> Result<PinAttrSpec, String> {
    if attr.args.is_empty() {
        return Err(
            "`@verify.pin(...)` requires a proof reference string (e.g. `@verify.pin(\"proofs/lean4/Foo.lean#thm\")`)"
                .into(),
        );
    }
    if attr.args.len() == 1 && attr.args[0].key.is_none() {
        let ExprKind::Str(ref raw) = attr.args[0].value.kind else {
            return Err("`@verify.pin(...)` positional argument must be a string literal".into());
        };
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            return Err("`@verify.pin(...)` proof reference must not be empty".into());
        }
        return Ok(split_pin_ref(trimmed));
    }
    let mut proof: Option<String> = None;
    let mut theorem: Option<String> = None;
    for arg in &attr.args {
        let Some(ref k) = arg.key else {
            return Err(
                "`@verify.pin(...)` accepts either a single positional string or named `proof = \"...\", theorem = \"...\"`"
                    .into(),
            );
        };
        let ExprKind::Str(ref v) = arg.value.kind else {
            return Err(format!("`@verify.pin` argument `{}` must be a string literal", k));
        };
        let v = v.trim();
        if v.is_empty() {
            return Err(format!("`@verify.pin` argument `{}` must not be empty", k));
        }
        match k.as_str() {
            "proof" => proof = Some(v.to_string()),
            "theorem" => theorem = Some(v.to_string()),
            other => return Err(format!("unknown `@verify.pin` argument `{}`", other)),
        }
    }
    let proof_file = proof
        .ok_or_else(|| "`@verify.pin(...)` named form requires `proof = \"...\"`".to_string())?;
    let proof_ref = match &theorem {
        Some(thm) => format!("{}#{}", proof_file, thm),
        None => proof_file.clone(),
    };
    let lean_file = if proof_file.ends_with(".lean") {
        Some(proof_file)
    } else {
        None
    };
    Ok(PinAttrSpec {
        proof_ref,
        lean_file,
        lean_theorem: theorem,
    })
}

fn split_pin_ref(raw: &str) -> PinAttrSpec {
    if let Some((file_part, thm_part)) = raw.split_once('#') {
        let f = file_part.trim();
        let t = thm_part.trim();
        let lean_file = if f.ends_with(".lean") {
            Some(f.to_string())
        } else {
            None
        };
        let lean_theorem = if !t.is_empty() {
            Some(t.to_string())
        } else {
            None
        };
        PinAttrSpec {
            proof_ref: raw.to_string(),
            lean_file,
            lean_theorem,
        }
    } else {
        let lean_file = if raw.ends_with(".lean") {
            Some(raw.to_string())
        } else {
            None
        };
        PinAttrSpec {
            proof_ref: raw.to_string(),
            lean_file,
            lean_theorem: None,
        }
    }
}

/// Computes a comment- and whitespace-insensitive SHA-256 canonical lexer-token hash
/// for function or method `fn_name` in Taut source `src`.
///
/// Any comment or formatting change preserves the exact SHA-256 digest; any 1-token
/// semantic change to the signature, contracts, or body immediately alters the digest.
pub fn hash_fn_canonical_tokens(src: &str, fn_name: &str) -> Result<String, String> {
    let tokens = lex(src).map_err(|e| format!("lex error while pinning `{}`: {}", fn_name, e))?;
    let stream: Vec<&TokenKind> = tokens
        .iter()
        .map(|t| &t.kind)
        .filter(|k| !matches!(k, TokenKind::Newline | TokenKind::Eof))
        .collect();

    let mut i = 0usize;
    while i + 1 < stream.len() {
        if matches!(stream[i], TokenKind::Fn)
            && matches!(stream[i + 1], TokenKind::Ident(n) if n == fn_name)
        {
            // Scan forward from `fn <name>` through the balanced `{ ... }` body.
            let mut j = i;
            let mut brace_depth: i32 = 0;
            let mut saw_body_open = false;
            let mut canonical = String::new();
            while j < stream.len() {
                if !canonical.is_empty() {
                    canonical.push('\x1f');
                }
                canonical.push_str(&format!("{:?}", stream[j]));
                match stream[j] {
                    TokenKind::LBrace => {
                        brace_depth += 1;
                        saw_body_open = true;
                    }
                    TokenKind::RBrace => {
                        brace_depth -= 1;
                        if saw_body_open && brace_depth == 0 {
                            let mut hasher = Sha256::new();
                            hasher.update(canonical.as_bytes());
                            return Ok(format!("{:x}", hasher.finalize()));
                        }
                    }
                    _ => {}
                }
                j += 1;
            }
            return Err(format!("unbalanced braces while hashing function `{}`", fn_name));
        }
        i += 1;
    }
    Err(format!("function `{}` not found in source", fn_name))
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DiscoveredPin {
    pub file_path: String,
    pub fn_name: String,
    pub spec: PinAttrSpec,
}

fn collect_taut_files(path: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    if path.is_file() {
        if path.extension().and_then(|e| e.to_str()) == Some("taut") {
            out.push(path.to_path_buf());
        }
        return Ok(());
    }
    if path.is_dir() {
        let mut entries: Vec<PathBuf> = std::fs::read_dir(path)
            .map_err(|e| format!("failed to read dir `{}`: {}", path.display(), e))?
            .filter_map(|e| e.ok().map(|de| de.path()))
            .collect();
        entries.sort();
        for p in entries {
            let name = p.file_name().and_then(|s| s.to_str()).unwrap_or("");
            if name.starts_with('.') || name == "target" || name == "build" || name == "node_modules"
            {
                continue;
            }
            collect_taut_files(&p, out)?;
        }
    }
    Ok(())
}

/// Scans `.taut` source files/directories for `@verify.pin(...)` attributes on functions & methods.
pub fn discover_annotated_pins(
    root: &Path,
    scan_paths: &[PathBuf],
) -> Result<Vec<DiscoveredPin>, String> {
    let mut files = Vec::new();
    for sp in scan_paths {
        let abs = if sp.is_absolute() {
            sp.clone()
        } else {
            root.join(sp)
        };
        collect_taut_files(&abs, &mut files)?;
    }
    files.sort();
    files.dedup();
    let mut found = Vec::new();
    for file in files {
        let src = std::fs::read_to_string(&file)
            .map_err(|e| format!("failed to read `{}`: {}", file.display(), e))?;
        if !src.contains("verify.pin") && !src.contains("@pin") {
            continue;
        }
        let prog = taut_syntax::parse(&src)
            .map_err(|e| format!("parse error in `{}`: {}", file.display(), e))?;
        let rel = file
            .strip_prefix(root)
            .unwrap_or(&file)
            .to_string_lossy()
            .replace('\\', "/");
        for item in &prog.items {
            match item {
                Item::Fn(f) => {
                    for attr in &f.attrs {
                        if attr.name == "verify.pin" {
                            let spec = parse_verify_pin_attr(attr)?;
                            found.push(DiscoveredPin {
                                file_path: rel.clone(),
                                fn_name: f.name.clone(),
                                spec,
                            });
                        }
                    }
                }
                Item::Impl(imp) => {
                    for m in &imp.methods {
                        for attr in &m.attrs {
                            if attr.name == "verify.pin" {
                                let spec = parse_verify_pin_attr(attr)?;
                                found.push(DiscoveredPin {
                                    file_path: rel.clone(),
                                    fn_name: m.name.clone(),
                                    spec,
                                });
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
    Ok(found)
}

/// Strips Lean 4 line comments (`-- ...`) and nested block comments (`/- ... -/`).
pub fn strip_lean4_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    let mut block_depth: i32 = 0;
    let mut in_string = false;
    while i < bytes.len() {
        let b = bytes[i];
        if block_depth > 0 {
            if i + 1 < bytes.len() && b == b'/' && bytes[i + 1] == b'-' {
                block_depth += 1;
                i += 2;
            } else if i + 1 < bytes.len() && b == b'-' && bytes[i + 1] == b'/' {
                block_depth -= 1;
                i += 2;
            } else {
                if b == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
            continue;
        }
        if in_string {
            out.push(b as char);
            if b == b'\\' && i + 1 < bytes.len() {
                out.push(bytes[i + 1] as char);
                i += 2;
                continue;
            }
            if b == b'"' {
                in_string = false;
            }
            i += 1;
            continue;
        }
        if b == b'"' {
            in_string = true;
            out.push('"');
            i += 1;
            continue;
        }
        if i + 1 < bytes.len() && b == b'-' && bytes[i + 1] == b'-' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if i + 1 < bytes.len() && b == b'/' && bytes[i + 1] == b'-' {
            block_depth = 1;
            i += 2;
            continue;
        }
        out.push(b as char);
        i += 1;
    }
    out
}

fn find_forbidden_lean4_token(clean_src: &str) -> Option<&'static str> {
    const FORBIDDEN: &[&str] = &[
        "sorry",
        "admit",
        "axiom",
        "unsafe",
        "implemented_by",
        "native_decide",
    ];
    let mut tok = String::new();
    for ch in clean_src.chars().chain(std::iter::once(' ')) {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            tok.push(ch);
        } else if !tok.is_empty() {
            if let Some(&bad) = FORBIDDEN.iter().find(|&&f| f == tok) {
                return Some(bad);
            }
            tok.clear();
        }
    }
    None
}

fn lean_source_declares_theorem(clean_src: &str, thm: &str) -> bool {
    let mut prev_was_kw = false;
    let mut tok = String::new();
    for ch in clean_src.chars().chain(std::iter::once(' ')) {
        if ch.is_ascii_alphanumeric() || ch == '_' || ch == '.' {
            tok.push(ch);
        } else if !tok.is_empty() {
            if prev_was_kw && (tok == thm || tok.ends_with(&format!(".{}", thm))) {
                return true;
            }
            prev_was_kw = tok == "theorem" || tok == "lemma";
            tok.clear();
        }
    }
    false
}

fn is_allowed_lean_axiom(ax: &str) -> bool {
    matches!(ax, "propext" | "Classical.choice" | "Quot.sound")
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Lean4FileAudit {
    pub path: String,
    pub ok: bool,
    pub theorems_checked: Vec<String>,
    pub axioms_used: Vec<String>,
    pub errors: Vec<String>,
}

/// Audits a `.lean` proof file statically (rejecting `sorry`/`admit`/`axiom`/`unsafe`/
/// `implemented_by`/`native_decide`, verifying referenced theorem declarations) and optionally
/// live via `lean` (`#print axioms` allowlist `{propext, Classical.choice, Quot.sound}`).
pub fn audit_lean4_proof_file(
    lean_path: &Path,
    required_theorems: &[String],
    run_lean: bool,
) -> Lean4FileAudit {
    let path_str = lean_path.to_string_lossy().to_string();
    let mut errors = Vec::new();
    let mut axioms_set = BTreeSet::new();

    let raw = match std::fs::read_to_string(lean_path) {
        Ok(s) => s,
        Err(e) => {
            return Lean4FileAudit {
                path: path_str,
                ok: false,
                theorems_checked: required_theorems.to_vec(),
                axioms_used: Vec::new(),
                errors: vec![format!("cannot read Lean 4 proof file: {}", e)],
            };
        }
    };
    let clean = strip_lean4_comments(&raw);
    if let Some(bad) = find_forbidden_lean4_token(&clean) {
        errors.push(format!(
            "forbidden Lean 4 soundness token `{}` found in `{}`",
            bad, path_str
        ));
    }
    for thm in required_theorems {
        if !lean_source_declares_theorem(&clean, thm) {
            errors.push(format!(
                "pinned theorem `{}` not declared in `{}`",
                thm, path_str
            ));
        }
    }
    if run_lean && errors.is_empty() {
        // Append `#print axioms <thm>` for each required theorem into a temporary wrapper check
        // only if the file doesn't already print axioms for it, otherwise run `lean` directly.
        let mut temp_path: Option<PathBuf> = None;
        let target_path = if required_theorems.is_empty() {
            lean_path.to_path_buf()
        } else {
            let mut augmented = raw.clone();
            augmented.push('\n');
            for thm in required_theorems {
                if !clean.contains(&format!("#print axioms {}", thm)) {
                    augmented.push_str(&format!("#print axioms {}\n", thm));
                }
            }
            let tmp = std::env::temp_dir().join(format!(
                "taut_pin_lean_{}_{}.lean",
                std::process::id(),
                required_theorems.len()
            ));
            if let Err(e) = std::fs::write(&tmp, &augmented) {
                errors.push(format!("failed to write temporary Lean audit file: {}", e));
                lean_path.to_path_buf()
            } else {
                temp_path = Some(tmp.clone());
                tmp
            }
        };

        if errors.is_empty() {
            match std::process::Command::new("lean").arg(&target_path).output() {
                Ok(out) => {
                    let stdout = String::from_utf8_lossy(&out.stdout);
                    let stderr = String::from_utf8_lossy(&out.stderr);
                    if !out.status.success() {
                        errors.push(format!(
                            "`lean` rejected `{}` (exit {:?}):\n{}\n{}",
                            path_str,
                            out.status.code(),
                            stdout.trim(),
                            stderr.trim()
                        ));
                    } else {
                        for line in stdout.lines() {
                            let l = line.trim();
                            if let Some((_, rest)) = l.split_once("depends on axioms: [") {
                                let inner = rest.trim_end_matches(']');
                                for ax in inner.split(',').map(|s| s.trim()).filter(|s| !s.is_empty())
                                {
                                    if !is_allowed_lean_axiom(ax) {
                                        errors.push(format!(
                                            "disallowed Lean 4 axiom `{}` in `{}` ({})",
                                            ax, path_str, l
                                        ));
                                    } else {
                                        axioms_set.insert(ax.to_string());
                                    }
                                }
                            }
                        }
                    }
                }
                Err(e) => {
                    errors.push(format!(
                        "failed to execute `lean` for `{}` (fail-closed): {}",
                        path_str, e
                    ));
                }
            }
        }
        if let Some(tmp) = temp_path {
            let _ = std::fs::remove_file(tmp);
        }
    }

    Lean4FileAudit {
        path: path_str,
        ok: errors.is_empty(),
        theorems_checked: required_theorems.to_vec(),
        axioms_used: axioms_set.into_iter().collect(),
        errors,
    }
}

#[derive(Debug, Clone)]
pub struct PinsAuditOptions {
    pub pins_file: PathBuf,
    pub root_dir: PathBuf,
    pub scan_paths: Vec<PathBuf>,
    pub update_pins: bool,
    pub lean_files: Vec<PathBuf>,
    pub run_lean: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PinItemResult {
    pub key: String,
    pub file_path: String,
    pub fn_name: String,
    pub proof_ref: String,
    pub expected_sha256: Option<String>,
    pub actual_sha256: Option<String>,
    pub status: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PinsAuditReport {
    pub ok: bool,
    pub updated: bool,
    pub verified: usize,
    pub drifted: usize,
    pub missing: usize,
    pub total: usize,
    pub items: Vec<PinItemResult>,
    pub lean4_audits: Vec<Lean4FileAudit>,
    pub errors: Vec<String>,
}

/// Runs canonical token-hash pin verification/update + Lean 4 `#print axioms` audit.
pub fn run_pins_audit(opts: &PinsAuditOptions) -> Result<PinsAuditReport, String> {
    let mut manifest_entries: Vec<(String, String, String, String)> = Vec::new(); // (file, fn, expected_hash, proof_ref)
    let mut seen_keys: BTreeSet<String> = BTreeSet::new();

    if opts.pins_file.exists() {
        let raw = std::fs::read_to_string(&opts.pins_file)
            .map_err(|e| format!("failed to read pins manifest `{}`: {}", opts.pins_file.display(), e))?;
        for (lno, line) in raw.lines().enumerate() {
            let trimmed = line.trim();
            if trimmed.is_empty() || trimmed.starts_with('#') {
                continue;
            }
            let parts: Vec<&str> = trimmed.split_whitespace().collect();
            if parts.len() < 2 {
                return Err(format!(
                    "malformed pin entry at `{}:{}` (expected `<file>::<fn> <sha256> [proof_ref]`)",
                    opts.pins_file.display(),
                    lno + 1
                ));
            }
            let Some((fpath, fname)) = parts[0].split_once("::") else {
                return Err(format!(
                    "malformed pin key `{}` at `{}:{}` (expected `<file>::<fn>`)",
                    parts[0],
                    opts.pins_file.display(),
                    lno + 1
                ));
            };
            let key = parts[0].to_string();
            let proof_ref = if parts.len() >= 3 {
                parts[2..].join(" ")
            } else {
                "Pinned".into()
            };
            if seen_keys.insert(key) {
                manifest_entries.push((
                    fpath.to_string(),
                    fname.to_string(),
                    parts[1].to_string(),
                    proof_ref,
                ));
            }
        }
    } else if !opts.update_pins && opts.scan_paths.is_empty() {
        return Err(format!(
            "pins manifest `{}` does not exist (pass `--update-pins` to generate)",
            opts.pins_file.display()
        ));
    }

    // Merge `@verify.pin(...)` declarations discovered in `--scan` paths.
    let discovered = discover_annotated_pins(&opts.root_dir, &opts.scan_paths)?;
    for dp in &discovered {
        let key = format!("{}::{}", dp.file_path, dp.fn_name);
        if seen_keys.insert(key) {
            manifest_entries.push((
                dp.file_path.clone(),
                dp.fn_name.clone(),
                String::new(), // missing from manifest -> fails closed unless --update-pins!
                dp.spec.proof_ref.clone(),
            ));
        }
    }

    let mut file_cache: BTreeMap<String, String> = BTreeMap::new();
    let mut items = Vec::with_capacity(manifest_entries.len());
    let mut errors = Vec::new();
    let mut verified = 0usize;
    let mut drifted = 0usize;
    let mut missing = 0usize;
    let mut updated_lines: Vec<String> = Vec::new();
    let mut lean_reqs: BTreeMap<PathBuf, Vec<String>> = BTreeMap::new();

    for lf in &opts.lean_files {
        let abs = if lf.is_absolute() {
            lf.clone()
        } else {
            opts.root_dir.join(lf)
        };
        lean_reqs.entry(abs).or_default();
    }

    for (fpath, fname, expected_hash, proof_ref) in &manifest_entries {
        let key = format!("{}::{}", fpath, fname);
        let parsed_ref = split_pin_ref(proof_ref);
        if let Some(ref lf) = parsed_ref.lean_file {
            let lf_path = Path::new(lf);
            let abs = if lf_path.is_absolute() {
                lf_path.to_path_buf()
            } else {
                let root_cand = opts.root_dir.join(lf_path);
                if root_cand.exists() {
                    root_cand
                } else {
                    let src_abs = {
                        let p = Path::new(fpath);
                        if p.is_absolute() {
                            p.to_path_buf()
                        } else {
                            opts.root_dir.join(p)
                        }
                    };
                    if let Some(src_dir) = src_abs.parent()
                        && src_dir.join(lf_path).exists()
                    {
                        src_dir.join(lf_path)
                    } else if let Some(found_sp) = opts
                        .scan_paths
                        .iter()
                        .map(|sp| {
                            if sp.is_absolute() {
                                sp.join(lf_path)
                            } else {
                                opts.root_dir.join(sp).join(lf_path)
                            }
                        })
                        .find(|p| p.exists())
                    {
                        found_sp
                    } else {
                        root_cand
                    }
                }
            };
            let entry = lean_reqs.entry(abs).or_default();
            if let Some(ref thm) = parsed_ref.lean_theorem
                && !entry.contains(thm)
            {
                entry.push(thm.clone());
            }
        }

        let src = if let Some(cached) = file_cache.get(fpath) {
            Ok(cached.as_str())
        } else {
            let abs = opts.root_dir.join(fpath);
            match std::fs::read_to_string(&abs) {
                Ok(s) => {
                    file_cache.insert(fpath.clone(), s);
                    Ok(file_cache.get(fpath).unwrap().as_str())
                }
                Err(e) => Err(format!("cannot read `{}`: {}", abs.display(), e)),
            }
        };

        match src.and_then(|s| hash_fn_canonical_tokens(s, fname)) {
            Ok(actual_hash) => {
                if opts.update_pins {
                    verified += 1;
                    updated_lines.push(format!("{} {} {}", key, actual_hash, proof_ref));
                    items.push(PinItemResult {
                        key,
                        file_path: fpath.clone(),
                        fn_name: fname.clone(),
                        proof_ref: proof_ref.clone(),
                        expected_sha256: Some(actual_hash.clone()),
                        actual_sha256: Some(actual_hash),
                        status: "updated".into(),
                    });
                } else if expected_hash.is_empty() {
                    missing += 1;
                    errors.push(format!(
                        "PIN MISSING (FAIL-CLOSED): `{}` annotated with `@verify.pin` is absent from `{}`",
                        key,
                        opts.pins_file.display()
                    ));
                    items.push(PinItemResult {
                        key,
                        file_path: fpath.clone(),
                        fn_name: fname.clone(),
                        proof_ref: proof_ref.clone(),
                        expected_sha256: None,
                        actual_sha256: Some(actual_hash),
                        status: "missing".into(),
                    });
                } else if actual_hash == *expected_hash {
                    verified += 1;
                    items.push(PinItemResult {
                        key,
                        file_path: fpath.clone(),
                        fn_name: fname.clone(),
                        proof_ref: proof_ref.clone(),
                        expected_sha256: Some(expected_hash.clone()),
                        actual_sha256: Some(actual_hash),
                        status: "verified".into(),
                    });
                } else {
                    drifted += 1;
                    errors.push(format!(
                        "PIN MISMATCH (FAIL-CLOSED): `{}` [{}] drifted (expected {}, actual {})",
                        key, proof_ref, expected_hash, actual_hash
                    ));
                    items.push(PinItemResult {
                        key,
                        file_path: fpath.clone(),
                        fn_name: fname.clone(),
                        proof_ref: proof_ref.clone(),
                        expected_sha256: Some(expected_hash.clone()),
                        actual_sha256: Some(actual_hash),
                        status: "drifted".into(),
                    });
                }
            }
            Err(e) => {
                missing += 1;
                errors.push(format!("PIN ERROR (FAIL-CLOSED): `{}`: {}", key, e));
                items.push(PinItemResult {
                    key,
                    file_path: fpath.clone(),
                    fn_name: fname.clone(),
                    proof_ref: proof_ref.clone(),
                    expected_sha256: if expected_hash.is_empty() {
                        None
                    } else {
                        Some(expected_hash.clone())
                    },
                    actual_sha256: None,
                    status: "error".into(),
                });
            }
        }
    }

    if opts.update_pins && errors.is_empty() {
        if let Some(parent) = opts.pins_file.parent()
            && !parent.as_os_str().is_empty()
        {
            let _ = std::fs::create_dir_all(parent);
        }
        let mut out = String::from(
            "# Taut Compiler Native Source Token-Hash Pins (generated by `taut verify-proofs --update-pins`)\n\
             # Format: <file_path>::<fn_name> <sha256_canonical_tokens> <proof_ref>\n",
        );
        for ln in &updated_lines {
            out.push_str(ln);
            out.push('\n');
        }
        std::fs::write(&opts.pins_file, out).map_err(|e| {
            format!(
                "failed to write pins manifest `{}`: {}",
                opts.pins_file.display(),
                e
            )
        })?;
    }

    let mut lean4_audits = Vec::new();
    for (lf_path, req_thms) in &lean_reqs {
        let audit = audit_lean4_proof_file(lf_path, req_thms, opts.run_lean);
        if !audit.ok {
            errors.extend(audit.errors.iter().cloned());
        }
        lean4_audits.push(audit);
    }

    Ok(PinsAuditReport {
        ok: errors.is_empty(),
        updated: opts.update_pins,
        verified,
        drifted,
        missing,
        total: manifest_entries.len(),
        items,
        lean4_audits,
        errors,
    })
}

/// Emits a strict `D-53` non-conflating machine-readable JSON verification receipt combining
/// pin audits, Lean 4 theorem audits, and optional proof-certificate replays without ever
/// summing heterogeneous verification layers.
pub fn render_verify_proofs_d53_json(
    pins: Option<&PinsAuditReport>,
    certs: Option<&crate::ProofAuditReport>,
) -> String {
    let pins_ok = pins.map(|p| p.ok).unwrap_or(true);
    let certs_ok = certs.map(|c| c.ok).unwrap_or(true);
    let lean_files_checked = pins.map(|p| p.lean4_audits.len()).unwrap_or(0);
    let lean_theorems_checked: usize = pins
        .map(|p| {
            p.lean4_audits
                .iter()
                .filter(|a| a.ok)
                .map(|a| a.theorems_checked.len())
                .sum()
        })
        .unwrap_or(0);
    let mut lean_axioms: BTreeSet<String> = BTreeSet::new();
    if let Some(p) = pins {
        for a in &p.lean4_audits {
            for ax in &a.axioms_used {
                lean_axioms.insert(ax.clone());
            }
        }
    }
    let payload = serde_json::json!({
        "schema": "taut-verify-proofs-v1",
        "d53_non_conflating": true,
        "ok": pins_ok && certs_ok,
        "layers": {
            "source_token_pins": pins.map(|p| serde_json::json!({
                "ok": p.ok,
                "verified": p.verified,
                "drifted": p.drifted,
                "missing": p.missing,
                "total": p.total,
                "items": p.items,
            })),
            "lean4_proof_audit": pins.map(|p| serde_json::json!({
                "files_checked": lean_files_checked,
                "theorems_checked": lean_theorems_checked,
                "axioms_used": lean_axioms.into_iter().collect::<Vec<_>>(),
                "files": p.lean4_audits,
            })),
            "proof_certificates": certs.map(|c| serde_json::json!({
                "ok": c.ok,
                "solver": c.solver,
                "verified": c.verified,
                "total": c.total,
                "failed": c.failed,
            })),
        }
    });
    serde_json::to_string_pretty(&payload).unwrap_or_else(|_| "{}".into())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_token_hash_is_comment_whitespace_invariant_and_catches_1_token_drift() {
        let src_a = "// leading comment\npub pure fn add(a Int, b Int) Int {\n    a + b // inline\n}\n";
        let src_b = "pub pure fn add(a Int,b Int) Int{a+b}";
        let src_mut = "pub pure fn add(a Int, b Int) Int { a - b }";

        let ha = hash_fn_canonical_tokens(src_a, "add").unwrap();
        let hb = hash_fn_canonical_tokens(src_b, "add").unwrap();
        let hm = hash_fn_canonical_tokens(src_mut, "add").unwrap();

        assert_eq!(ha, hb, "comments & whitespace must not change canonical token SHA-256");
        assert_ne!(ha, hm, "1-token semantic edit (`+` -> `-`) must change canonical token SHA-256");
    }

    #[test]
    fn lean4_static_audit_rejects_sorry_admit_and_axiom_while_ignoring_comments() {
        let dir = std::env::temp_dir().join(format!("taut_pin_lean_unit_{}", std::process::id()));
        let _ = std::fs::create_dir_all(&dir);
        let ok_file = dir.join("ok.lean");
        std::fs::write(
            &ok_file,
            "-- sorry in comment\n/- nested /- admit axiom -/ -/\ntheorem add_comm_ok (a b : Nat) : a + b = b + a := by omega\n",
        )
        .unwrap();
        let rep_ok = audit_lean4_proof_file(&ok_file, &["add_comm_ok".into()], false);
        assert!(rep_ok.ok, "expected clean static Lean audit: {:?}", rep_ok);

        let bad_file = dir.join("bad.lean");
        std::fs::write(&bad_file, "theorem broken : 1 = 2 := by sorry\n").unwrap();
        let rep_bad = audit_lean4_proof_file(&bad_file, &["broken".into()], false);
        assert!(!rep_bad.ok && rep_bad.errors.iter().any(|e| e.contains("sorry")));
        let _ = std::fs::remove_dir_all(&dir);
    }
}
