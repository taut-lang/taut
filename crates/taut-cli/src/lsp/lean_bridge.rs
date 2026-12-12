//! LSP Stage C: Seamless `@verify.lean(...)` Code Action & Hover Badge.
//!
//! - Code Action `"Discharge in Lean 4 (@verify.lean)"` on verification failure diagnostics
//!   (`E0402`, `E0410`, `E0415`, `V1004`, `V1005`), inserting `@verify.lean(proof = "...", theorem = "<fn>_proved")`
//!   cleanly above the enclosing `fn` (preserving indentation and existing attributes).
//! - Hover status badge on `@verify.lean`-annotated functions inspecting the content-addressed
//!   `<cache_root>/lean_certs/<vc_key>.json` certificate cache (zero `lean` process spawned in hover!)
//!   and current `CheckReport` proof entries.

use super::AnalyzedDoc;
use super::resolve::strip_pkg_mangle;
use serde_json::{Value, json};
use std::collections::BTreeSet;
use std::path::Path;
use taut_syntax::{FnDecl, Item, Program};
use taut_verify::{
    CheckReport, VerifyLeanSpec, check_cached_verify_lean_cert, contains_unsound_bridge_token,
    has_verify_lean_attr, parse_verify_lean_attr, resolve_lean_proof_path,
};

const VERIFY_LEAN_ACTION_CODES: &[&str] = &["E0402", "E0410", "E0415", "V1004", "V1005"];

fn offset_to_line0(text: &str, byte_off: usize) -> usize {
    let clamped = byte_off.min(text.len());
    text[..clamped].bytes().filter(|&b| b == b'\n').count()
}

fn suggested_proof_rel_path(doc_path: Option<&Path>, uri: &str) -> String {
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
    let trimmed = stem.trim_matches('_');
    if trimmed.is_empty() {
        "proofs/lemmas.lean".to_string()
    } else {
        format!("proofs/{}_lemmas.lean", trimmed)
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

fn diag_code_str(d: &Value) -> Option<&str> {
    d.get("code").and_then(|c| c.as_str())
}

/// Builds `"Discharge in Lean 4 (@verify.lean)"` quick-fix code actions for verification failure
/// diagnostics (`E0402`, `E0410`, `E0415`, `V1004`, `V1005`) within the requested LSP range.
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
            }
        }
    }

    if candidate_lines.is_empty() {
        return Vec::new();
    }

    let lines: Vec<&str> = text.lines().collect();
    let proof_path = suggested_proof_rel_path(doc_path, uri);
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
        let new_text = format!(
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
                        "newText": new_text
                    }]
                }
            }
        }));
    }

    out
}

/// Renders the Lean 4 bridge status badge appended to Hover markdown for functions carrying `@verify.lean(...)`.
pub(super) fn format_verify_lean_hover_badge(
    prog: Option<&Program>,
    f: &FnDecl,
    report: Option<&CheckReport>,
) -> Option<String> {
    if !has_verify_lean_attr(f) {
        return None;
    }
    let spec = match parse_verify_lean_attr(f) {
        Ok(Some(s)) => s,
        Ok(None) => return None,
        Err((msg, _)) => {
            return Some(format!(
                "\n\n**Lean 4**: Invalid `@verify.lean` attribute — {}",
                msg
            ));
        }
    };

    let default_thm = format!("{}_ensures", strip_pkg_mangle(&f.name));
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
                        && p.obligation.starts_with("Lean4 certified")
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
