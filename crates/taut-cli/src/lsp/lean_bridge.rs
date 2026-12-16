//! LSP Bidirectional Lean 4 Bridge: Go-to-Definition, Live Status Hover & Code Actions.
//!
//! - **Go-to-Definition**: jumping from `"proofs/lean4/Foo.lean#thm"` (or `proof = ...` / `theorem = ...`)
//!   inside `@verify.lean(...)` or `@verify.pin(...)` directly to `theorem thm` in `Foo.lean`.
//! - **Live Status Hover**: hovering `@verify.lean(...)`, `@verify.pin(...)`, or an annotated function
//!   inspects `.taut/lean4_receipt.json` AND `<cache_root>/lean_certs/` live (zero `lean` process
//!   spawned in hover!), displaying `Lean 4 Kernel Verified [0 sorry, axioms clean]` vs
//!   `Receipt missing/stale — run taut lean sync`.
//! - **Code Actions**: quick-fixes on `E0402`, `E0410`–`E0415`, `E0766`, `V1004`, `V1005` offering
//!   `"Discharge in Lean 4 (@verify.lean)"` and `"Add @verify.lean(...) and discharge via Lean 4 (taut lean sync)"`.

use super::AnalyzedDoc;
use super::protocol::{byte_col_to_utf16_col, line_col_to_offset, path_to_uri};
use super::resolve::strip_pkg_mangle;
use serde_json::{Value, json};
use std::collections::BTreeSet;
use std::path::Path;
use taut_syntax::{Attr, FnDecl, Item, Program};
use taut_verify::{
    CheckReport, Lean4ReceiptVerdict, ProofTier, VerifyLeanSpec, check_cached_verify_lean_cert,
    contains_unsound_bridge_token, has_lean_verify_pin_attr, has_verify_lean_attr,
    is_verify_lean_attr_name, is_verify_pin_attr_name, lean4::strip_lean_comments_and_strings,
    parse_verify_lean_attr, parse_verify_pin_lean_spec, resolve_lean_proof_path,
    verify_fn_against_lean4_receipt,
};

const VERIFY_LEAN_ACTION_CODES: &[&str] = &[
    "E0402", "E0410", "E0411", "E0412", "E0413", "E0414", "E0415", "E0766", "V1004", "V1005",
];

fn offset_to_line0(text: &str, byte_off: usize) -> usize {
    let clamped = byte_off.min(text.len());
    text[..clamped].bytes().filter(|&b| b == b'\n').count()
}

fn suggested_proof_stem(doc_path: Option<&Path>, uri: &str) -> String {
    let raw_stem = doc_path
        .and_then(|p| p.file_stem())
        .and_then(|s| s.to_str())
        .or_else(|| {
            uri.rsplit('/')
                .next()
                .map(|fname| fname.trim_end_matches(".taut.md").trim_end_matches(".taut"))
        })
        .unwrap_or("");
    let stem: String = raw_stem
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect();
    stem.trim_matches('_').to_string()
}

fn suggested_proof_rel_path(doc_path: Option<&Path>, uri: &str) -> String {
    let trimmed = suggested_proof_stem(doc_path, uri);
    if trimmed.is_empty() {
        "proofs/lemmas.lean".to_string()
    } else {
        format!("proofs/{}_lemmas.lean", trimmed)
    }
}

fn suggested_lean4_sync_rel_path(doc_path: Option<&Path>, uri: &str) -> String {
    let trimmed = suggested_proof_stem(doc_path, uri);
    if trimmed.is_empty() {
        "proofs/lean4/Proofs.lean".to_string()
    } else {
        let mut chars = trimmed.chars();
        let cap = match chars.next() {
            Some(c) => format!("{}{}", c.to_ascii_uppercase(), chars.as_str()),
            None => "Proofs".to_string(),
        };
        format!("proofs/lean4/{}Proofs.lean", cap)
    }
}

fn find_enclosing_fn<'a>(
    prog: &'a Program,
    active_fid: u32,
    text: &str,
    target_line0: usize,
) -> Option<(&'a FnDecl, usize)> {
    let mut best: Option<(&'a FnDecl, usize, usize)> = None;
    let mut consider = |f: &'a FnDecl| {
        if f.span.file_id != active_fid && !(active_fid == 0 && f.span.file_id == 0) {
            return;
        }
        let fn_line0 = f.span.line.saturating_sub(1);
        let attr_min = f
            .attrs
            .iter()
            .filter(|a| a.span.line > 0)
            .map(|a| a.span.line.saturating_sub(1))
            .min()
            .unwrap_or(fn_line0);
        let start_line = attr_min.min(fn_line0);
        let end_off = f.body.span.end.max(f.span.end);
        let end_line = offset_to_line0(text, end_off).max(fn_line0);
        if target_line0 >= start_line && target_line0 <= end_line {
            let span_lines = end_line.saturating_sub(start_line);
            if best.is_none_or(|(_, _, prev_len)| span_lines <= prev_len) {
                best = Some((f, start_line, span_lines));
            }
        }
    };

    for item in &prog.items {
        match item {
            Item::Fn(f) => consider(f),
            Item::Impl(imp) => {
                for m in &imp.methods {
                    consider(m);
                }
            }
            _ => {}
        }
    }
    best.map(|(f, start_line, _)| (f, start_line))
}

/// Finds a `@verify.lean(...)` or `@verify.pin(...)` attribute whose full span (including arguments)
/// covers `(line, ch)` on any `FnDecl` or `Impl` method in the active file.
fn find_lean_or_pin_attr_at<'a>(
    prog: &'a Program,
    text: &str,
    active_fid: u32,
    line: usize,
    ch: usize,
) -> Option<(&'a FnDecl, &'a Attr, bool)> {
    let cursor_off = line_col_to_offset(text, line, ch);
    let target_line1 = line + 1;

    let check_fn = |f: &'a FnDecl| -> Option<(&'a FnDecl, &'a Attr, bool)> {
        if f.span.file_id != active_fid && !(active_fid == 0 && f.span.file_id == 0) {
            return None;
        }
        for attr in &f.attrs {
            let is_lean = is_verify_lean_attr_name(&attr.name);
            let is_pin = is_verify_pin_attr_name(&attr.name);
            if !is_lean && !is_pin {
                continue;
            }
            let attr_start = attr.span.start;
            let mut attr_end = attr.span.end;
            for arg in &attr.args {
                attr_end = attr_end.max(arg.value.span.end.saturating_add(2));
            }
            let same_line_fallback = attr.span.line == target_line1;
            if (cursor_off >= attr_start && cursor_off <= attr_end) || same_line_fallback {
                let in_args = attr
                    .args
                    .iter()
                    .any(|a| cursor_off >= a.value.span.start && cursor_off <= a.value.span.end);
                return Some((f, attr, in_args));
            }
        }
        None
    };

    for item in &prog.items {
        match item {
            Item::Fn(f) => {
                if let Some(hit) = check_fn(f) {
                    return Some(hit);
                }
            }
            Item::Impl(imp) => {
                for m in &imp.methods {
                    if let Some(hit) = check_fn(m) {
                        return Some(hit);
                    }
                }
            }
            _ => {}
        }
    }
    None
}

fn extract_external_lean_ref(f: &FnDecl, attr: &Attr) -> Option<(String, Option<String>)> {
    let spec = if is_verify_lean_attr_name(&attr.name) {
        parse_verify_lean_attr(f).ok().flatten()
    } else if is_verify_pin_attr_name(&attr.name) {
        parse_verify_pin_lean_spec(f)
    } else {
        None
    }?;
    match spec {
        VerifyLeanSpec::External {
            proof_path,
            theorem,
            ..
        } => Some((proof_path, theorem)),
        VerifyLeanSpec::Inline { .. } => None,
    }
}

/// Scans a Lean 4 source file (ignoring comments & strings) for the exact `(line0, col_utf16, len_utf16)`
/// of `theorem <thm>` / `lemma <thm>` / `def <thm>` (supporting qualified names like `Ns.thm`).
fn locate_lean_theorem_in_source(lean_src: &str, thm: &str) -> Option<(u32, u32, u32)> {
    let target = thm.trim();
    if target.is_empty() {
        return None;
    }
    let short_target = target.rsplit('.').next().unwrap_or(target);
    let cleaned = strip_lean_comments_and_strings(lean_src);
    let raw_lines: Vec<&str> = lean_src.lines().collect();

    let mut fallback_short: Option<(u32, u32, u32)> = None;
    for (line_idx, clean_line) in cleaned.lines().enumerate() {
        let trimmed = clean_line.trim_start();
        let rest_after_vis = trimmed
            .strip_prefix("private ")
            .or_else(|| trimmed.strip_prefix("protected "))
            .unwrap_or(trimmed)
            .trim_start();
        let after_kw = rest_after_vis
            .strip_prefix("theorem ")
            .or_else(|| rest_after_vis.strip_prefix("lemma "))
            .or_else(|| rest_after_vis.strip_prefix("def "));
        let Some(after_kw) = after_kw else {
            continue;
        };
        let decl_name: String = after_kw
            .trim_start()
            .chars()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '.' || *c == '\'')
            .collect();
        if decl_name.is_empty() {
            continue;
        }
        let raw_line = raw_lines.get(line_idx).copied().unwrap_or(clean_line);
        if decl_name == target {
            let byte_col = raw_line.find(&decl_name).unwrap_or(0);
            let col_u16 = byte_col_to_utf16_col(raw_line, byte_col);
            let len_u16 = decl_name.encode_utf16().count() as u32;
            return Some((line_idx as u32, col_u16, len_u16.max(1)));
        }
        if fallback_short.is_none()
            && (decl_name == short_target || decl_name.ends_with(&format!(".{}", short_target)))
        {
            let byte_col = raw_line.find(&decl_name).unwrap_or(0);
            let col_u16 = byte_col_to_utf16_col(raw_line, byte_col);
            let len_u16 = decl_name.encode_utf16().count() as u32;
            fallback_short = Some((line_idx as u32, col_u16, len_u16.max(1)));
        }
    }
    fallback_short
}

/// LSP Go-to-Definition on `"proofs/lean4/Foo.lean#thm"` (or `proof = ...`/`theorem = ...`) inside
/// `@verify.lean(...)` / `@verify.pin(...)`: jumps directly to `theorem thm` in `Foo.lean`!
pub(super) fn resolve_lean_attr_definition(
    prog: &Program,
    text: &str,
    active_fid: u32,
    line: usize,
    ch: usize,
) -> Option<Value> {
    let (f, attr, in_args) = find_lean_or_pin_attr_at(prog, text, active_fid, line, ch)?;
    // Only intercept go-to-definition when cursor is on the argument expression (e.g. inside
    // `"proofs/lean4/Foo.lean#thm"` or `proof = ...`), keeping `@verify.lean` itself free to jump
    // to `pub attr lean` if desired unless the cursor is inside `(...)`.
    let line_str = text.lines().nth(line).unwrap_or("");
    let cursor_inside_parens = line_str
        .find('(')
        .is_some_and(|open| ch > open);
    if !in_args && !cursor_inside_parens {
        return None;
    }
    let (proof_path, theorem) = extract_external_lean_ref(f, attr)?;
    let resolved = resolve_lean_proof_path(prog, f.span.file_id, &proof_path);
    if !resolved.is_file() {
        return None;
    }
    let canonical = std::fs::canonicalize(&resolved).unwrap_or(resolved);
    let target_uri = path_to_uri(&canonical);
    let (l0, c0, len_u16) = std::fs::read_to_string(&canonical)
        .ok()
        .and_then(|src| {
            let thm = theorem
                .as_deref()
                .map(|s| s.to_string())
                .unwrap_or_else(|| format!("{}_ensures", strip_pkg_mangle(&f.name)));
            locate_lean_theorem_in_source(&src, &thm)
        })
        .unwrap_or((0, 0, 1));
    Some(json!({
        "uri": target_uri,
        "range": {
            "start": { "line": l0, "character": c0 },
            "end": { "line": l0, "character": c0 + len_u16 }
        }
    }))
}

/// LSP Live Status Hover when hovering directly over `@verify.lean(...)` or `@verify.pin(...)`
/// (including inside the `"proofs/lean4/Foo.lean#thm"` argument string).
pub(super) fn format_lean_attr_hover(
    prog: &Program,
    text: &str,
    active_fid: u32,
    line: usize,
    ch: usize,
    report: Option<&CheckReport>,
) -> Option<String> {
    let (f, attr, _) = find_lean_or_pin_attr_at(prog, text, active_fid, line, ch)?;
    let is_lean = is_verify_lean_attr_name(&attr.name);
    let spec_res = if is_lean {
        parse_verify_lean_attr(f)
    } else {
        Ok(parse_verify_pin_lean_spec(f))
    };
    let spec = match spec_res {
        Ok(Some(s)) => s,
        Ok(None) => return None,
        Err((msg, _)) => {
            return Some(format!(
                "```taut\n@{}\n```\n\n**Lean 4**: Invalid attribute — {}",
                attr.name, msg
            ));
        }
    };

    let header = if is_lean {
        format!("```taut\n@verify.lean(...) on fn {}\n```", strip_pkg_mangle(&f.name))
    } else {
        format!("```taut\n@verify.pin(...) on fn {}\n```", strip_pkg_mangle(&f.name))
    };

    match &spec {
        VerifyLeanSpec::Inline { tactic, .. } => {
            let cached_ok = check_cached_verify_lean_cert(prog, f, &spec).is_some_and(|(_, ok)| ok);
            if cached_ok {
                Some(format!(
                    "{}\n\n**Lean 4**: Lean 4 Kernel Verified [0 sorry, axioms clean] — inline `by \"{}\"`",
                    header,
                    tactic.trim()
                ))
            } else {
                Some(format!(
                    "{}\n\n**Lean 4**: Receipt missing/stale — run `taut lean sync` (inline `by \"{}\"`)",
                    header,
                    tactic.trim()
                ))
            }
        }
        VerifyLeanSpec::External {
            proof_path,
            theorem,
            ..
        } => {
            let target_ref = match theorem {
                Some(t) => format!("{}#{}", proof_path, t),
                None => proof_path.clone(),
            };
            match verify_fn_against_lean4_receipt(prog, f, proof_path, theorem.as_deref()) {
                Lean4ReceiptVerdict::Verified { entry, .. } => {
                    let ax_str = if entry.axioms_used.is_empty() {
                        "none".to_string()
                    } else {
                        entry.axioms_used.join(", ")
                    };
                    Some(format!(
                        "{}\n\n**Lean 4**: Lean 4 Kernel Verified [0 sorry, axioms clean] — target: `{}` (axioms: `{}`)",
                        header, target_ref, ax_str
                    ))
                }
                Lean4ReceiptVerdict::Drifted { reason, .. } => Some(format!(
                    "{}\n\n**Lean 4**: Receipt missing/stale — run `taut lean sync` ({}) — target: `{}`",
                    header, reason, target_ref
                )),
                Lean4ReceiptVerdict::MissingReceipt { .. }
                | Lean4ReceiptVerdict::UncoveredFn { .. } => {
                    let live_cached =
                        check_cached_verify_lean_cert(prog, f, &spec).is_some_and(|(_, ok)| ok);
                    let in_rep = report.is_some_and(|rep| {
                        let fn_start = f.span.start;
                        let fn_end = f.body.span.end.max(f.span.end);
                        rep.proofs.iter().any(|p| {
                            p.span.file_id == f.span.file_id
                                && p.span.start >= fn_start
                                && p.span.start <= fn_end
                                && (p.tier == ProofTier::Lean4Verified
                                    || p.obligation.starts_with("Lean4 certified"))
                        })
                    });
                    if live_cached || in_rep {
                        Some(format!(
                            "{}\n\n**Lean 4**: Lean 4 Kernel Verified [0 sorry, axioms clean] (cached) — target: `{}`",
                            header, target_ref
                        ))
                    } else {
                        Some(format!(
                            "{}\n\n**Lean 4**: Receipt missing/stale — run `taut lean sync` — target: `{}`",
                            header, target_ref
                        ))
                    }
                }
            }
        }
    }
}

fn diag_code_str(d: &Value) -> Option<&str> {
    d.get("code").and_then(|c| c.as_str())
}

/// Builds quick-fix code actions for verification failure diagnostics
/// (`E0402`, `E0410`–`E0415`, `E0766`, `V1004`, `V1005`) within the requested LSP range.
pub(super) fn build_discharge_lean4_code_actions(
    uri: &str,
    doc_path: Option<&Path>,
    text: &str,
    analyzed: &AnalyzedDoc,
    params: &Value,
    req_start_line: usize,
    req_end_line: usize,
) -> Vec<Value> {
    let mut candidate_lines: BTreeSet<usize> = BTreeSet::new();
    let mut has_e0766_lines: BTreeSet<usize> = BTreeSet::new();

    if let Some(rep) = analyzed.report.as_ref() {
        for d in &rep.diagnostics {
            if !VERIFY_LEAN_ACTION_CODES.contains(&d.code.as_str()) {
                continue;
            }
            if d.span.file_id != analyzed.active_file_id && d.span.file_id != 0 {
                continue;
            }
            let dl = d.span.line.saturating_sub(1);
            if dl >= req_start_line && dl <= req_end_line {
                candidate_lines.insert(dl);
                if d.code == "E0766" {
                    has_e0766_lines.insert(dl);
                }
            }
        }
    }

    if let Some(ctx_diags) = params.pointer("/context/diagnostics").and_then(|v| v.as_array()) {
        for cd in ctx_diags {
            let Some(code) = diag_code_str(cd) else {
                continue;
            };
            if !VERIFY_LEAN_ACTION_CODES.contains(&code) {
                continue;
            }
            let dl = cd
                .pointer("/range/start/line")
                .and_then(|v| v.as_u64())
                .unwrap_or(req_start_line as u64) as usize;
            if dl >= req_start_line && dl <= req_end_line {
                candidate_lines.insert(dl);
                if code == "E0766" {
                    has_e0766_lines.insert(dl);
                }
            }
        }
    }

    if candidate_lines.is_empty() {
        return Vec::new();
    }

    let lines: Vec<&str> = text.lines().collect();
    let proof_path = suggested_proof_rel_path(doc_path, uri);
    let sync_proof_path = suggested_lean4_sync_rel_path(doc_path, uri);
    let mut emitted_fns: BTreeSet<(usize, String)> = BTreeSet::new();
    let mut out: Vec<Value> = Vec::new();

    for dl in candidate_lines {
        let enclosing = analyzed
            .raw_program
            .as_ref()
            .and_then(|rp| find_enclosing_fn(rp, 0, text, dl))
            .or_else(|| {
                analyzed
                    .full_program
                    .as_ref()
                    .and_then(|fp| find_enclosing_fn(fp, analyzed.active_file_id, text, dl))
            });
        let Some((f, mut insert_line)) = enclosing else {
            continue;
        };
        if has_verify_lean_attr(f) {
            if has_e0766_lines.contains(&dl) {
                let clean_name = strip_pkg_mangle(&f.name).to_string();
                if emitted_fns.insert((insert_line, format!("sync::{}", clean_name))) {
                    out.push(json!({
                        "title": "Sync Lean 4 receipt (run `taut lean sync`)",
                        "kind": "quickfix",
                        "command": {
                            "title": "Run taut lean sync",
                            "command": "taut.lean.sync",
                            "arguments": [uri, clean_name]
                        }
                    }));
                }
            }
            continue;
        }
        // Walk upward over any immediately contiguous `@...` attribute lines so the new
        // `@verify.lean(...)` attribute sits cleanly above all existing attributes.
        while insert_line > 0 {
            let prev = lines.get(insert_line - 1).copied().unwrap_or("");
            if prev.trim_start().starts_with('@') {
                insert_line -= 1;
            } else {
                break;
            }
        }

        let clean_name = strip_pkg_mangle(&f.name).to_string();
        if !emitted_fns.insert((insert_line, clean_name.clone())) {
            continue;
        }
        let anchor_line = lines.get(insert_line).copied().unwrap_or("");
        let indent_len = anchor_line.len() - anchor_line.trim_start().len();
        let indent = &anchor_line[..indent_len];

        let named_text = format!(
            "{}@verify.lean(proof = \"{}\", theorem = \"{}_proved\")\n",
            indent, proof_path, clean_name
        );
        out.push(json!({
            "title": "Discharge in Lean 4 (@verify.lean)",
            "kind": "quickfix",
            "edit": {
                "changes": {
                    uri: [{
                        "range": {
                            "start": { "line": insert_line, "character": 0 },
                            "end": { "line": insert_line, "character": 0 }
                        },
                        "newText": named_text
                    }]
                }
            }
        }));

        let unified_text = format!(
            "{}@verify.lean(\"{}#{}_proved\")\n",
            indent, sync_proof_path, clean_name
        );
        out.push(json!({
            "title": "Add @verify.lean(...) and discharge via Lean 4 (taut lean sync)",
            "kind": "quickfix",
            "edit": {
                "changes": {
                    uri: [{
                        "range": {
                            "start": { "line": insert_line, "character": 0 },
                            "end": { "line": insert_line, "character": 0 }
                        },
                        "newText": unified_text
                    }]
                }
            }
        }));
    }

    out
}

/// Renders the Lean 4 bridge status badge appended to Hover markdown for functions carrying
/// `@verify.lean(...)` or `.lean`-targeting `@verify.pin(...)`.
pub(super) fn format_verify_lean_hover_badge(
    prog: Option<&Program>,
    f: &FnDecl,
    report: Option<&CheckReport>,
) -> Option<String> {
    let has_lean = has_verify_lean_attr(f);
    let has_pin = !has_lean && has_lean_verify_pin_attr(f);
    if !has_lean && !has_pin {
        return None;
    }

    let spec = if has_lean {
        match parse_verify_lean_attr(f) {
            Ok(Some(s)) => s,
            Ok(None) => return None,
            Err((msg, _)) => {
                return Some(format!(
                    "\n\n**Lean 4**: Invalid `@verify.lean` attribute — {}",
                    msg
                ));
            }
        }
    } else {
        parse_verify_pin_lean_spec(f)?
    };

    let default_thm = format!("{}_ensures", strip_pkg_mangle(&f.name));

    // Check `.taut/lean4_receipt.json` live first for external specs!
    if let VerifyLeanSpec::External {
        ref proof_path,
        ref theorem,
        positional,
        ..
    } = spec
        && let Some(p) = prog
    {
        let thm = theorem.as_deref().unwrap_or(&default_thm);
        let target_desc = format!("`{}#{}`", proof_path, thm);
        match verify_fn_against_lean4_receipt(p, f, proof_path, theorem.as_deref()) {
            Lean4ReceiptVerdict::Verified { entry, .. } => {
                let ax = if entry.axioms_used.is_empty() {
                    "none".to_string()
                } else {
                    entry.axioms_used.join(", ")
                };
                return Some(format!(
                    "\n\n**Lean 4**: Lean 4 Kernel Verified [0 sorry, axioms clean] (axioms: `{}`) — target: {}",
                    ax, target_desc
                ));
            }
            Lean4ReceiptVerdict::Drifted { reason, .. } => {
                return Some(format!(
                    "\n\n**Lean 4**: Receipt missing/stale — run `taut lean sync` ({}) — target: {}",
                    reason, target_desc
                ));
            }
            Lean4ReceiptVerdict::MissingReceipt { .. } | Lean4ReceiptVerdict::UncoveredFn { .. }
                if positional || has_pin =>
            {
                return Some(format!(
                    "\n\n**Lean 4**: Receipt missing/stale — run `taut lean sync` — target: {}",
                    target_desc
                ));
            }
            Lean4ReceiptVerdict::MissingReceipt { .. }
            | Lean4ReceiptVerdict::UncoveredFn { .. } => {}
        }
    }

    let (target_desc, external_disk_broken) = match &spec {
        VerifyLeanSpec::Inline { tactic, .. } => {
            let broken = contains_unsound_bridge_token(tactic).is_some();
            (
                format!("inline `by \"{}\"` (obligation `{}`)", tactic.trim(), default_thm),
                broken,
            )
        }
        VerifyLeanSpec::External {
            proof_path,
            theorem,
            ..
        } => {
            let thm = theorem.as_deref().unwrap_or(&default_thm);
            let broken = prog.is_some_and(|p| {
                let resolved = resolve_lean_proof_path(p, f.span.file_id, proof_path);
                match std::fs::read_to_string(&resolved) {
                    Ok(raw) => contains_unsound_bridge_token(&raw).is_some(),
                    Err(_) => true,
                }
            });
            (format!("`{}` (theorem `{}`)", proof_path, thm), broken)
        }
    };

    let cert_on_disk = if !external_disk_broken {
        prog.and_then(|p| check_cached_verify_lean_cert(p, f, &spec))
            .is_some_and(|(_, ok)| ok)
    } else {
        false
    };

    let certified_in_report = !external_disk_broken
        && report.is_some_and(|rep| {
            let fn_start = f.span.start;
            let fn_end = f.body.span.end.max(f.span.end);
            let fn_has_err = rep.diagnostics.iter().any(|d| {
                d.span.file_id == f.span.file_id
                    && d.span.start >= fn_start
                    && d.span.start <= fn_end
            });
            !fn_has_err
                && rep.proofs.iter().any(|p| {
                    p.span.file_id == f.span.file_id
                        && p.span.start >= fn_start
                        && p.span.start <= fn_end
                        && (p.tier == ProofTier::Lean4Verified
                            || p.obligation.starts_with("Lean4 certified"))
                })
        });

    if cert_on_disk || certified_in_report {
        Some(format!(
            "\n\n**Lean 4**: Verified via Lean 4 (0 sorry, cached) — target: {}",
            target_desc
        ))
    } else {
        Some(format!(
            "\n\n**Lean 4**: Lean 4 bridge attached (pending verification) — target: {}",
            target_desc
        ))
    }
}
