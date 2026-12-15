//! Native compiler `@verify.pin` & Marmot-style source token-hash pin auditor + Lean 4 `#print axioms` gate.
//!
//! Replaces per-repo duplicated `tools/check_pins` / `tools/verify_lean4` scripts with a single
//! canonical compiler-native engine (`taut verify-proofs --pins <verify/pins.txt>`) backed by
//! `taut_syntax::lexer::lex`, strict Lean 4 axiom allowlisting, and `D-53` non-conflating JSON receipts.

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::{Path, PathBuf};
use taut_syntax::ast::{Attr, Block, Expr, ExprKind, FnDecl, Item, Program, Stmt, TypeExpr};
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

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct UnwiredPinFinding {
    pub fn_name: String,
    pub span: taut_syntax::Span,
    pub proof_ref: String,
}

fn type_head_name_pins(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Named { name, .. } => name.clone(),
        _ => ty.display_name(),
    }
}

fn has_runtime_entrypoint_attr(attrs: &[Attr]) -> bool {
    attrs.iter().any(|a| {
        matches!(
            a.name.as_str(),
            "ffi.export"
                | "codegen.used"
                | "gpu.kernel"
                | "web.get"
                | "web.post"
                | "web.put"
                | "web.delete"
                | "web.patch"
                | "web.route"
                | "web.ws"
        )
    })
}

fn collect_runtime_calls_expr(
    expr: &Expr,
    known_fns: &BTreeSet<String>,
    known_methods: &BTreeSet<String>,
    out_edges: &mut BTreeSet<String>,
) {
    match &expr.kind {
        ExprKind::Call { callee, args } => {
            collect_callee_targets(callee, known_fns, known_methods, out_edges);
            for a in args {
                collect_runtime_calls_expr(&a.value, known_fns, known_methods, out_edges);
            }
        }
        ExprKind::Ident(name) => {
            if known_fns.contains(name) {
                out_edges.insert(name.clone());
            }
        }
        ExprKind::Field { target, field } => {
            if let ExprKind::Ident(t) = &target.kind {
                let qual_dot = format!("{}.{}", t, field);
                let qual_col = format!("{}::{}", t, field);
                if known_fns.contains(&qual_dot) {
                    out_edges.insert(qual_dot);
                }
                if known_fns.contains(&qual_col) {
                    out_edges.insert(qual_col);
                }
            }
            collect_runtime_calls_expr(target, known_fns, known_methods, out_edges);
        }
        ExprKind::GenericInst { expr: inner, .. } => {
            collect_runtime_calls_expr(inner, known_fns, known_methods, out_edges);
        }
        ExprKind::Binary { left, right, .. } => {
            collect_runtime_calls_expr(left, known_fns, known_methods, out_edges);
            collect_runtime_calls_expr(right, known_fns, known_methods, out_edges);
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::Try(inner)
        | ExprKind::Await(inner)
        | ExprKind::Old(inner)
        | ExprKind::TupleIndex { target: inner, .. } => {
            collect_runtime_calls_expr(inner, known_fns, known_methods, out_edges);
        }
        ExprKind::Index { target, index } => {
            collect_runtime_calls_expr(target, known_fns, known_methods, out_edges);
            collect_runtime_calls_expr(index, known_fns, known_methods, out_edges);
        }
        ExprKind::List(xs) | ExprKind::Tuple(xs) => {
            for e in xs {
                collect_runtime_calls_expr(e, known_fns, known_methods, out_edges);
            }
        }
        ExprKind::ArrayRepeat { value, .. } => {
            collect_runtime_calls_expr(value, known_fns, known_methods, out_edges);
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                collect_runtime_calls_expr(v, known_fns, known_methods, out_edges);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            collect_runtime_calls_expr(base, known_fns, known_methods, out_edges);
            for (_, v) in fields {
                collect_runtime_calls_expr(v, known_fns, known_methods, out_edges);
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            collect_runtime_calls_expr(cond, known_fns, known_methods, out_edges);
            collect_runtime_calls_block(then_block, known_fns, known_methods, out_edges);
            if let Some(eb) = else_branch {
                collect_runtime_calls_expr(eb, known_fns, known_methods, out_edges);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_runtime_calls_expr(scrutinee, known_fns, known_methods, out_edges);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    collect_runtime_calls_expr(g, known_fns, known_methods, out_edges);
                }
                collect_runtime_calls_expr(&arm.body, known_fns, known_methods, out_edges);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
            collect_runtime_calls_block(b, known_fns, known_methods, out_edges);
        }
        ExprKind::Lambda { body, .. } => {
            collect_runtime_calls_expr(body, known_fns, known_methods, out_edges);
        }
        ExprKind::Range { start, end } => {
            collect_runtime_calls_expr(start, known_fns, known_methods, out_edges);
            collect_runtime_calls_expr(end, known_fns, known_methods, out_edges);
        }
        _ => {}
    }
}

fn collect_callee_targets(
    callee: &Expr,
    known_fns: &BTreeSet<String>,
    known_methods: &BTreeSet<String>,
    out_edges: &mut BTreeSet<String>,
) {
    match &callee.kind {
        ExprKind::Ident(name) => {
            out_edges.insert(name.clone());
            if let Some(short) = name.rsplit('.').next() {
                if short != name {
                    out_edges.insert(short.to_string());
                }
            }
        }
        ExprKind::GenericInst { expr: inner, .. } => {
            collect_callee_targets(inner, known_fns, known_methods, out_edges);
        }
        ExprKind::Field { target, field } => {
            if let ExprKind::Ident(t) = &target.kind {
                out_edges.insert(format!("{}::{}", t, field));
                out_edges.insert(format!("{}.{}", t, field));
            } else if let ExprKind::GenericInst { expr: inner, .. } = &target.kind {
                if let ExprKind::Ident(t) = &inner.kind {
                    out_edges.insert(format!("{}::{}", t, field));
                }
            }
            if known_methods.contains(field) || known_fns.contains(field) {
                out_edges.insert(field.clone());
            }
            collect_runtime_calls_expr(target, known_fns, known_methods, out_edges);
        }
        _ => {
            collect_runtime_calls_expr(callee, known_fns, known_methods, out_edges);
        }
    }
}

fn collect_runtime_calls_block(
    block: &Block,
    known_fns: &BTreeSet<String>,
    known_methods: &BTreeSet<String>,
    out_edges: &mut BTreeSet<String>,
) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let { value, .. } => {
                collect_runtime_calls_expr(value, known_fns, known_methods, out_edges);
            }
            Stmt::LetTuple { value, .. } | Stmt::LetRecord { value, .. } => {
                collect_runtime_calls_expr(value, known_fns, known_methods, out_edges);
            }
            Stmt::Assign { target, value, .. } => {
                collect_runtime_calls_expr(target, known_fns, known_methods, out_edges);
                collect_runtime_calls_expr(value, known_fns, known_methods, out_edges);
            }
            Stmt::Expr { expr, .. } => {
                collect_runtime_calls_expr(expr, known_fns, known_methods, out_edges);
            }
            Stmt::Return { value: Some(v), .. } => {
                collect_runtime_calls_expr(v, known_fns, known_methods, out_edges);
            }
            Stmt::Break { value: Some(v), .. } => {
                collect_runtime_calls_expr(v, known_fns, known_methods, out_edges);
            }
            Stmt::While { cond, body, .. } => {
                collect_runtime_calls_expr(cond, known_fns, known_methods, out_edges);
                collect_runtime_calls_block(body, known_fns, known_methods, out_edges);
            }
            Stmt::For { iter, step, body, .. } => {
                collect_runtime_calls_expr(iter, known_fns, known_methods, out_edges);
                if let Some(st) = step {
                    collect_runtime_calls_expr(st, known_fns, known_methods, out_edges);
                }
                collect_runtime_calls_block(body, known_fns, known_methods, out_edges);
            }
            Stmt::Defer { body, .. } | Stmt::Phase { body, .. } => {
                collect_runtime_calls_block(body, known_fns, known_methods, out_edges);
            }
            // Deliberately ignore `Stmt::Ghost` and `Stmt::Assert` — ghost/spec-only references
            // are NOT runtime call sites and must never satisfy `@verify.pin` reachability!
            Stmt::Ghost { .. } | Stmt::Assert { .. } | Stmt::Return { value: None, .. } | Stmt::Break { value: None, .. } | Stmt::Continue { .. } => {}
        }
    }
    if let Some(tail) = &block.tail {
        collect_runtime_calls_expr(tail, known_fns, known_methods, out_edges);
    }
}

fn is_std_file(program: &Program, fid: u32) -> bool {
    if fid == 0 {
        return false;
    }
    program
        .source_files
        .get(fid as usize)
        .is_some_and(|p| p.starts_with("std/") || p.contains("/std/") || p.starts_with("std\\") || p.contains("\\std\\"))
}

/// Returns `true` if `fid` belongs to an imported external dependency package whose
/// package root (`file_pkg_roots[fid]`) differs from the compiled entry/root package
/// (`file_pkg_roots[1]`). `E0762` (`DEF-111`) scopes reachability strictly to the root
/// package's own files so binaries/doctests importing verified external libraries (e.g.
/// `taut-kit`) are never forced to call every `@verify.pin` function in those libraries.
fn is_external_pkg_file(program: &Program, fid: u32, root_pkg_root: Option<u32>) -> bool {
    let Some(root_id) = root_pkg_root else {
        return false;
    };
    if fid == 0 {
        return false;
    }
    program
        .file_pkg_roots
        .get(fid as usize)
        .copied()
        .is_some_and(|r| r != 0 && r != root_id)
}

/// Computes runtime call-graph reachability from entrypoints (`main`, `@ffi.export`,
/// `@codegen.used`, `@gpu.kernel`, plus `pub` items in library mode unless `strict_wired`)
/// and returns every root-package (non-`std/`, non-external-dependency, non-`ghost`,
/// non-`@test`) `@verify.pin` function/method with 0 reachable runtime call sites
/// (`D-67` / `DEF-86b` / `DEF-111`).
pub fn find_unwired_verify_pins(program: &Program, strict_wired: bool) -> Vec<UnwiredPinFinding> {
    struct NodeInfo {
        key: String,
        short_name: String,
        is_method: bool,
        is_pub: bool,
        is_entrypoint_attr: bool,
        is_std: bool,
        is_external_pkg: bool,
        is_test: bool,
        is_ghost: bool,
        pin_ref: Option<(String, taut_syntax::Span)>,
    }

    let root_pkg_root: Option<u32> = program
        .file_pkg_roots
        .get(1)
        .copied()
        .filter(|&r| r != 0);

    let mut nodes: Vec<NodeInfo> = Vec::new();
    let mut known_fns: BTreeSet<String> = BTreeSet::new();
    let mut known_methods: BTreeSet<String> = BTreeSet::new();
    let mut bodies: BTreeMap<String, &FnDecl> = BTreeMap::new();
    let mut has_main = false;

    for item in &program.items {
        match item {
            Item::Fn(f) => {
                let fid = f.span.file_id;
                let std_f = is_std_file(program, fid);
                let ext_f = is_external_pkg_file(program, fid, root_pkg_root);
                let short = f.name.rsplit('.').next().unwrap_or(f.name.as_str()).to_string();
                if !std_f && !ext_f && !f.is_test && !f.is_ghost && (f.name == "main" || short == "main") {
                    has_main = true;
                }
                let pin_ref = f
                    .attrs
                    .iter()
                    .find(|a| a.name == "verify.pin")
                    .map(|a| {
                        let r = parse_verify_pin_attr(a)
                            .map(|s| s.proof_ref)
                            .unwrap_or_else(|_| "pinned".into());
                        (r, a.span)
                    });
                known_fns.insert(f.name.clone());
                known_fns.insert(short.clone());
                bodies.insert(f.name.clone(), f);
                nodes.push(NodeInfo {
                    key: f.name.clone(),
                    short_name: short,
                    is_method: false,
                    is_pub: f.is_pub,
                    is_entrypoint_attr: has_runtime_entrypoint_attr(&f.attrs),
                    is_std: std_f,
                    is_external_pkg: ext_f,
                    is_test: f.is_test,
                    is_ghost: f.is_ghost,
                    pin_ref,
                });
            }
            Item::Impl(imp) => {
                let tname = type_head_name_pins(&imp.target_ty);
                let tshort = tname.rsplit('.').next().unwrap_or(tname.as_str());
                for m in &imp.methods {
                    let fid = m.span.file_id;
                    let std_f = is_std_file(program, fid);
                    let ext_f = is_external_pkg_file(program, fid, root_pkg_root);
                    let key = format!("{}::{}", tname, m.name);
                    let pin_ref = m
                        .attrs
                        .iter()
                        .find(|a| a.name == "verify.pin")
                        .map(|a| {
                            let r = parse_verify_pin_attr(a)
                                .map(|s| s.proof_ref)
                                .unwrap_or_else(|_| "pinned".into());
                            (r, a.span)
                        });
                    known_fns.insert(key.clone());
                    known_fns.insert(format!("{}::{}", tshort, m.name));
                    known_methods.insert(m.name.clone());
                    bodies.insert(key.clone(), m);
                    nodes.push(NodeInfo {
                        key,
                        short_name: m.name.clone(),
                        is_method: true,
                        is_pub: m.is_pub,
                        is_entrypoint_attr: has_runtime_entrypoint_attr(&m.attrs),
                        is_std: std_f,
                        is_external_pkg: ext_f,
                        is_test: m.is_test,
                        is_ghost: m.is_ghost,
                        pin_ref,
                    });
                }
            }
            _ => {}
        }
    }

    let has_any_user_pin = nodes.iter().any(|n| {
        !n.is_std && !n.is_external_pkg && !n.is_test && !n.is_ghost && n.pin_ref.is_some()
    });
    if !has_any_user_pin {
        return Vec::new();
    }

    // Build alias map from short / qualified names to canonical node keys.
    let mut name_to_keys: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for n in &nodes {
        if n.is_test || n.is_ghost {
            continue;
        }
        name_to_keys.entry(n.key.clone()).or_default().push(n.key.clone());
        name_to_keys
            .entry(n.short_name.clone())
            .or_default()
            .push(n.key.clone());
        if n.is_method {
            if let Some((ty_part, m_part)) = n.key.split_once("::") {
                let tshort = ty_part.rsplit('.').next().unwrap_or(ty_part);
                name_to_keys
                    .entry(format!("{}::{}", tshort, m_part))
                    .or_default()
                    .push(n.key.clone());
            }
        }
    }

    // Build directed runtime call graph.
    let mut adj: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for n in &nodes {
        if n.is_test || n.is_ghost {
            continue;
        }
        if let Some(fdecl) = bodies.get(&n.key) {
            let mut raw_edges = BTreeSet::new();
            collect_runtime_calls_block(&fdecl.body, &known_fns, &known_methods, &mut raw_edges);
            let entry = adj.entry(n.key.clone()).or_default();
            for target_sym in raw_edges {
                if let Some(ks) = name_to_keys.get(&target_sym) {
                    for k in ks {
                        entry.insert(k.clone());
                    }
                }
            }
        }
    }

    // Also include top-level runtime `const` / `static var` initializers as edges from entrypoints.
    let mut global_init_edges = BTreeSet::new();
    for item in &program.items {
        if let Item::Const(c) = item
            && !is_std_file(program, c.span.file_id)
        {
            collect_runtime_calls_expr(&c.value, &known_fns, &known_methods, &mut global_init_edges);
        }
    }

    // Seed BFS from runtime entrypoints:
    // - Binary mode (`has_main`) or `--strict-wired`: `main`, `@ffi.export`, `@codegen.used`, `@gpu.kernel`
    // - Library mode (`!has_main && !strict_wired`): above PLUS `pub` functions/methods
    let binary_or_strict = has_main || strict_wired;
    let mut reachable: BTreeSet<String> = BTreeSet::new();
    let mut queue: VecDeque<String> = VecDeque::new();

    for n in &nodes {
        if n.is_std || n.is_external_pkg || n.is_test || n.is_ghost {
            continue;
        }
        let is_main_fn = !n.is_method && (n.key == "main" || n.short_name == "main");
        let is_root = is_main_fn
            || n.is_entrypoint_attr
            || (!binary_or_strict && n.is_pub);
        if is_root && reachable.insert(n.key.clone()) {
            queue.push_back(n.key.clone());
        }
    }
    for sym in global_init_edges {
        if let Some(ks) = name_to_keys.get(&sym) {
            for k in ks {
                if reachable.insert(k.clone()) {
                    queue.push_back(k.clone());
                }
            }
        }
    }

    while let Some(cur) = queue.pop_front() {
        if let Some(nexts) = adj.get(&cur) {
            for nxt in nexts {
                if reachable.insert(nxt.clone()) {
                    queue.push_back(nxt.clone());
                }
            }
        }
    }

    let mut findings = Vec::new();
    for n in &nodes {
        if n.is_std || n.is_external_pkg || n.is_test || n.is_ghost {
            continue;
        }
        if let Some((ref proof_ref, span)) = n.pin_ref {
            if !reachable.contains(&n.key) {
                findings.push(UnwiredPinFinding {
                    fn_name: n.key.clone(),
                    span,
                    proof_ref: proof_ref.clone(),
                });
            }
        }
    }
    findings
}

#[derive(Debug, Clone)]
pub struct PinsAuditOptions {
    pub pins_file: PathBuf,
    pub root_dir: PathBuf,
    pub scan_paths: Vec<PathBuf>,
    pub update_pins: bool,
    pub lean_files: Vec<PathBuf>,
    pub run_lean: bool,
    pub strict_wired: bool,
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
    #[serde(default)]
    pub unwired: usize,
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
    let mut unwired = 0usize;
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

    // D-67 / DEF-86b: Reachability audit for `@verify.pin` functions across scanned/manifest `.taut` files.
    let mut all_taut_files: Vec<PathBuf> = Vec::new();
    for sp in &opts.scan_paths {
        let abs = if sp.is_absolute() {
            sp.clone()
        } else {
            opts.root_dir.join(sp)
        };
        let _ = collect_taut_files(&abs, &mut all_taut_files);
    }
    for (fpath, _, _, _) in &manifest_entries {
        let p = Path::new(fpath);
        let abs = if p.is_absolute() {
            p.to_path_buf()
        } else {
            opts.root_dir.join(p)
        };
        if abs.is_file() {
            all_taut_files.push(abs);
        }
    }
    all_taut_files.sort();
    all_taut_files.dedup();
    if !all_taut_files.is_empty() {
        let mut merged_items: Vec<Item> = Vec::new();
        let mut source_files: Vec<String> = vec![String::new()];
        for (idx, tf) in all_taut_files.iter().enumerate() {
            let fid = (idx + 1) as u32;
            let rel = tf
                .strip_prefix(&opts.root_dir)
                .unwrap_or(tf)
                .to_string_lossy()
                .replace('\\', "/");
            source_files.push(rel);
            if let Ok(src) = std::fs::read_to_string(tf) {
                if let Ok(p) = taut_syntax::parse_with_file_id(&src, fid) {
                    merged_items.extend(p.items);
                }
            }
        }
        let mut merged = taut_syntax::parse("").unwrap_or_else(|_| unreachable!());
        merged.items = merged_items;
        merged.source_files = source_files;
        let unwired_findings = find_unwired_verify_pins(&merged, opts.strict_wired);
        let unwired_short: BTreeSet<String> = unwired_findings
            .iter()
            .map(|u| {
                u.fn_name
                    .rsplit("::")
                    .next()
                    .unwrap_or(u.fn_name.as_str())
                    .to_string()
            })
            .collect();
        for uf in &unwired_findings {
            unwired += 1;
            errors.push(format!(
                "PIN UNWIRED (FAIL-CLOSED): `@verify.pin` function `{}` [{}] has 0 runtime call sites reachable from entrypoints (D-67 / DEF-86b)",
                uf.fn_name, uf.proof_ref
            ));
        }
        if !unwired_short.is_empty() {
            for it in &mut items {
                if unwired_short.contains(&it.fn_name) && it.status == "verified" {
                    it.status = "unwired".into();
                    verified = verified.saturating_sub(1);
                }
            }
        }
    }

    Ok(PinsAuditReport {
        ok: errors.is_empty(),
        updated: opts.update_pins,
        verified,
        drifted,
        missing,
        unwired,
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
                "unwired": p.unwired,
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

    #[test]
    fn d67_wired_verify_pin_passes_and_dead_unwired_pin_fails_closed() {
        // 1. Positive: `@verify.pin` called transitively from `main` passes!
        let wired_src = r#"
@verify.pin("proofs/Spec.lean#add_ok")
pub pure fn core_add(x Int) Int { x + 1 }

fn helper(x Int) Int { core_add(x) }

pub fn main() Int { helper(41) }
"#;
        let wired_prog = taut_syntax::parse(wired_src).unwrap();
        let uw_ok = find_unwired_verify_pins(&wired_prog, false);
        assert!(uw_ok.is_empty(), "wired @verify.pin must pass, got {:?}", uw_ok);

        // 2. Negative: dead `@verify.pin` in binary (`main` never calls it, even if `@test` or `ghost` calls it!)
        let dead_src = r#"
@verify.pin("proofs/Spec.lean#dead_thm")
pub pure fn dead_spec(x Int) Int { x + 1 }

@test
fn test_dead() {
    discard dead_spec(1)
}

pub fn main() Int {
    ghost {
        let _g = dead_spec(2)
    }
    0
}
"#;
        let dead_prog = taut_syntax::parse(dead_src).unwrap();
        let uw_bad = find_unwired_verify_pins(&dead_prog, false);
        assert_eq!(uw_bad.len(), 1, "dead @verify.pin must be caught fail-closed: {:?}", uw_bad);
        assert_eq!(uw_bad[0].fn_name, "dead_spec");

        // 3. Library mode vs `--strict-wired`: `pub fn` passes in library mode, fails under `strict_wired`,
        //    while private dead `@verify.pin` ALWAYS fails closed!
        let lib_src = r#"
@verify.pin("proofs/Spec.lean#pub_api")
pub pure fn api_fn(x Int) Int { x + 1 }

@verify.pin("proofs/Spec.lean#priv_dead")
pure fn priv_dead(x Int) Int { x + 2 }
"#;
        let lib_prog = taut_syntax::parse(lib_src).unwrap();
        let uw_lib = find_unwired_verify_pins(&lib_prog, false);
        assert_eq!(uw_lib.len(), 1);
        assert_eq!(uw_lib[0].fn_name, "priv_dead");
        let uw_strict = find_unwired_verify_pins(&lib_prog, true);
        assert_eq!(uw_strict.len(), 2);
    }

    #[test]
    fn def111_external_dep_verify_pins_do_not_false_positive_while_root_dead_pins_fail_closed() {
        // Root binary (`file_id = 1`, `pkg_root = 1`) + root subpackage (`file_id = 2`, `pkg_root = 1`)
        // + imported external library package (`file_id = 3`, `pkg_root = 2`, e.g. `taut-kit`).
        let root_main_src = r#"
pub fn main() Int {
    root_used(1)
}
"#;
        let root_sub_src = r#"
@verify.pin("proofs/Root.lean#used_ok")
pub pure fn root_used(x Int) Int { x + 1 }

@verify.pin("proofs/Root.lean#dead_local")
pub pure fn root_dead_pin(x Int) Int { x + 2 }
"#;
        let ext_lib_src = r#"
@verify.pin("proofs/ExtLib.lean#ext_unused")
pub pure fn ext_unused_pin(x Int) Int { x + 3 }
"#;
        let p_main = taut_syntax::parse_with_file_id(root_main_src, 1).unwrap();
        let p_sub = taut_syntax::parse_with_file_id(root_sub_src, 2).unwrap();
        let p_ext = taut_syntax::parse_with_file_id(ext_lib_src, 3).unwrap();

        let mut merged = taut_syntax::parse("").unwrap();
        merged.source_files = vec![
            "<inline>".into(),
            "/workspace/app/cmd/main.taut".into(),
            "/workspace/app/core/lib.taut".into(),
            "/cache/taut-kit/verifykit/pins.taut".into(),
        ];
        merged.file_packages = vec![0, 1, 2, 3];
        merged.file_pkg_roots = vec![0, 1, 1, 2];
        merged.items.extend(p_main.items);
        merged.items.extend(p_sub.items);
        merged.items.extend(p_ext.items);

        // `ext_unused_pin` belongs to external `pkg_root = 2` -> MUST NOT false-positive E0762!
        // `root_dead_pin` belongs to root `pkg_root = 1` (subpackage) -> MUST STILL fail closed!
        let findings = find_unwired_verify_pins(&merged, false);
        assert_eq!(
            findings.len(),
            1,
            "DEF-111: expected only root_dead_pin (NOT ext_unused_pin), got {:?}",
            findings
        );
        assert_eq!(findings[0].fn_name, "root_dead_pin");

        // Even under `--strict-wired`, external dependency pins MUST remain excluded.
        let strict_findings = find_unwired_verify_pins(&merged, true);
        assert_eq!(strict_findings.len(), 1);
        assert_eq!(strict_findings[0].fn_name, "root_dead_pin");

        // When root has NO dead pins (only external lib has unused `@verify.pin`), 0 findings!
        let mut clean = taut_syntax::parse("").unwrap();
        clean.source_files = vec![
            "<inline>".into(),
            "/workspace/app/cmd/main.taut".into(),
            "/cache/taut-kit/verifykit/pins.taut".into(),
        ];
        clean.file_packages = vec![0, 1, 2];
        clean.file_pkg_roots = vec![0, 1, 2];
        clean
            .items
            .extend(taut_syntax::parse_with_file_id("pub fn main() Int { 0 }", 1).unwrap().items);
        clean
            .items
            .extend(taut_syntax::parse_with_file_id(ext_lib_src, 2).unwrap().items);
        assert!(
            find_unwired_verify_pins(&clean, false).is_empty(),
            "DEF-111: binary importing verified external lib must have 0 E0762 findings"
        );
    }
}
