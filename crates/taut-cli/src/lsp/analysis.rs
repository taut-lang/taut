use super::protocol::{
    collect_workspace_tn_files, path_to_uri, span_line_utf16_col, uri_to_path, write_lsp_message,
};
use super::{AnalyzedDoc, LspServer};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::path::PathBuf;
use taut_syntax::{Item, parse_with_recovery};
use taut_pkg::{LoadMode, load_package_with_overlays};

impl LspServer {
    pub(super) fn overlays(&self) -> BTreeMap<PathBuf, String> {
        let mut out = BTreeMap::new();
        for doc in self.docs.values() {
            if let Some(p) = &doc.path {
                out.insert(p.clone(), doc.text.clone());
            }
        }
        out
    }

    pub(super) fn analyze_and_publish<W: Write>(&mut self, uri: &str, writer: &mut W) {
        let Some(doc) = self.docs.get(uri).cloned() else {
            return;
        };

        let mut analyzed = AnalyzedDoc {
            raw_program: None,
            full_program: None,
            active_file_id: 0,
            report: None,
            trap_report: None,
            verify_ms: 0,
            parse_error: None,
        };

        // 1. Always parse raw active buffer with error recovery for immediate syntax diagnostics,
        // outline, and live SemanticIndex even during incomplete typing (e.g. `wrap(21).`).
        let (raw, parse_errs) = parse_with_recovery(&doc.text, 0);
        if !raw.items.is_empty() || parse_errs.is_empty() {
            analyzed.raw_program = Some(raw);
        }
        if let Some(first_err) = parse_errs.first() {
            analyzed.parse_error = Some((
                first_err.span.line,
                first_err.span.col,
                first_err.message.clone(),
            ));
        }

        // 2. If raw parse succeeded cleanly, run full package load (with unsaved overlays) + verification.
        //    If parse had recoverable errors (e.g. incomplete `expr.`), still run single-file
        //    verification on the recovered AST so `SemanticIndex` stays fresh at current offsets!
        if analyzed.parse_error.is_none() {
            let overlays = self.overlays();
            let loaded = if let Some(path) = &doc.path {
                if path.exists() || path.parent().is_some_and(|p| p.exists()) {
                    let has_inline_tests = analyzed.raw_program.as_ref().is_some_and(|rp| {
                        rp.items.iter().any(|it| matches!(it, Item::Fn(f) if f.is_test))
                    });
                    let mode = if taut_pkg::is_test_source_file(path) || has_inline_tests {
                        LoadMode::Test
                    } else {
                        LoadMode::Production
                    };
                    load_package_with_overlays(path, mode, &BTreeMap::new(), &overlays)
                } else {
                    Err("virtual".into())
                }
            } else {
                Err("untitled".into())
            };

            match loaded {
                Ok(full) => {
                    let active_fid = doc
                        .path
                        .as_ref()
                        .and_then(|p| {
                            let canon = std::fs::canonicalize(p).unwrap_or_else(|_| p.clone());
                            let canon_str = canon.to_string_lossy();
                            full.source_files
                                .iter()
                                .position(|sf| sf == canon_str.as_ref())
                                .map(|idx| idx as u32)
                        })
                        .unwrap_or(0);
                    let t0 = std::time::Instant::now();
                    let rep = self.db.check_program_incremental(uri, &full);
                    analyzed.verify_ms = t0.elapsed().as_millis() as u64;
                    analyzed.active_file_id = active_fid;
                    analyzed.full_program = Some(full);
                    analyzed.report = Some(rep);
                }
                Err(load_err) => {
                    // Fallback: run single-file expansion + check on raw_program
                    if let Some(mut single) = analyzed.raw_program.clone() {
                        let _ = taut_syntax::virtual_std::resolve_virtual_std_imports(&mut single);
                        taut_syntax::eval_cfg_attrs(&mut single);
                        if let Err(e) = taut_syntax::expand_comptime_and_macros(&mut single) {
                            analyzed.parse_error = Some((1, 1, e));
                        } else {
                            taut_syntax::expand_derives(&mut single);
                            let t0 = std::time::Instant::now();
                            let rep = self.db.check_program_incremental(uri, &single);
                            analyzed.verify_ms = t0.elapsed().as_millis() as u64;
                            analyzed.active_file_id = 0;
                            analyzed.full_program = Some(single);
                            analyzed.report = Some(rep);
                        }
                    } else if load_err != "virtual" && load_err != "untitled" {
                        analyzed.parse_error = Some((1, 1, load_err));
                    }
                }
            }
        } else if let Some(mut recovered) = analyzed.raw_program.clone() {
            let _ = taut_syntax::virtual_std::resolve_virtual_std_imports(&mut recovered);
            taut_syntax::eval_cfg_attrs(&mut recovered);
            if taut_syntax::expand_comptime_and_macros(&mut recovered).is_ok() {
                taut_syntax::expand_derives(&mut recovered);
                let rep = self.db.check_program_incremental(uri, &recovered);
                analyzed.active_file_id = 0;
                analyzed.full_program = Some(recovered);
                analyzed.report = Some(rep);
            }
        }

        // Cache residual runtime-trap report once per analysis pass so LSP inlay hints and
        // hover requests never re-walk or re-sort the full program on every interaction.
        if let (Some(fp), Some(rep)) = (analyzed.full_program.as_ref(), analyzed.report.as_ref()) {
            analyzed.trap_report = Some(std::sync::Arc::new(
                taut_verify::collect_residual_traps(fp, rep, false),
            ));
        }

        // 3. Build LSP Diagnostic[] payload for this document
        let mut lsp_diags: Vec<Value> = Vec::new();
        if !parse_errs.is_empty() {
            for pe in &parse_errs {
                let l0 = pe.span.line.saturating_sub(1);
                let c0 = span_line_utf16_col(&doc.text, l0, pe.span.col);
                lsp_diags.push(json!({
                    "range": {
                        "start": { "line": l0, "character": c0 },
                        "end": { "line": l0, "character": c0 + 1 }
                    },
                    "severity": 1,
                    "code": "E0001",
                    "source": "taut",
                    "message": pe.message
                }));
            }
        } else if let Some((line, col, msg)) = &analyzed.parse_error {
            let l0 = line.saturating_sub(1);
            let c0 = span_line_utf16_col(&doc.text, l0, *col);
            lsp_diags.push(json!({
                "range": {
                    "start": { "line": l0, "character": c0 },
                    "end": { "line": l0, "character": c0 + 1 }
                },
                "severity": 1,
                "code": "E0001",
                "source": "taut",
                "message": msg
            }));
        } else if let Some(rep) = &analyzed.report {
            let is_multi_file = analyzed
                .full_program
                .as_ref()
                .is_some_and(|fp| fp.source_files.len() > 1);
            for d in &rep.diagnostics {
                // Only attach diagnostics belonging to this file.
                // In multi-file packages (`active_file_id > 0`), `file_id == 0` is `<inline>` (synthetic/macro),
                // never a sibling file unless `source_files[0]` is a real file path.
                let fid_is_other_file = d.span.file_id != analyzed.active_file_id
                    && !(d.span.file_id == 0
                        && (!is_multi_file
                            || analyzed
                                .full_program
                                .as_ref()
                                .and_then(|fp| fp.source_files.first())
                                .is_some_and(|s| s.starts_with('<'))));
                if fid_is_other_file {
                    continue;
                }
                let l0 = d.span.line.saturating_sub(1);
                let c0 = span_line_utf16_col(&doc.text, l0, d.span.col);
                let end_c = if d.span.end > d.span.start {
                    let span_bytes = (d.span.end - d.span.start).min(80);
                    let end_byte_col = d.span.col.saturating_sub(1).saturating_add(span_bytes);
                    let c1 = span_line_utf16_col(&doc.text, l0, end_byte_col + 1);
                    c1.max(c0 + 1)
                } else {
                    c0 + 1
                };
                let mut full_msg = d.message.clone();
                if d.span.file_id == analyzed.active_file_id
                    && (d.code.starts_with("V10")
                        || matches!(
                            d.code.as_str(),
                            "E0410"
                                | "E0411"
                                | "E0412"
                                | "E0413"
                                | "E0414"
                                | "E0420"
                                | "E0421"
                                | "E0430"
                                | "E0431"
                                | "E0432"
                                | "E0434"
                                | "E0440"
                                | "E0441"
                                | "E0442"
                                | "E0443"
                        ))
                {
                    if let Some(cond) = crate::extract_span_snippet(&doc.text, d.span) {
                        full_msg.push_str(&format!("\ncondition: {}", cond));
                    }
                }
                for note in &d.notes {
                    if note.starts_with("verdict:") {
                        full_msg.push_str(&format!("\n{}", note));
                    } else {
                        full_msg.push_str(&format!("\nnote: {}", note));
                    }
                }
                if !d.counterexample.is_empty() {
                    let ce: Vec<String> = d
                        .counterexample
                        .iter()
                        .map(|(k, v)| format!("{} = {}", k, v))
                        .collect();
                    let ce_label = if d.counterexample_kind
                        == Some(taut_verify::CounterexampleKind::Abstract)
                    {
                        "Z3 abstract counterexample"
                    } else {
                        "Z3 counterexample"
                    };
                    full_msg.push_str(&format!("\n{}: {}", ce_label, ce.join(", ")));
                }
                let mut diag_obj = json!({
                    "range": {
                        "start": { "line": l0, "character": c0 },
                        "end": { "line": l0, "character": end_c }
                    },
                    "severity": 1,
                    "code": d.code,
                    "source": "taut-verify",
                    "message": full_msg
                });
                if !d.counterexample.is_empty() || d.counterexample_kind.is_some() {
                    let ce_map: serde_json::Map<String, Value> = d
                        .counterexample
                        .iter()
                        .map(|(k, v)| (k.clone(), json!(v)))
                        .collect();
                    let mut data = serde_json::Map::new();
                    data.insert("code".into(), json!(d.code));
                    if !ce_map.is_empty() {
                        data.insert("counterexample".into(), Value::Object(ce_map));
                    }
                    if let Some(kind) = d.counterexample_kind {
                        data.insert("counterexample_kind".into(), json!(kind.as_str()));
                    }
                    diag_obj["data"] = Value::Object(data);
                }
                lsp_diags.push(diag_obj);
            }
            for w in &rep.warnings {
                let fid_is_other_file = w.span.file_id != analyzed.active_file_id
                    && !(w.span.file_id == 0
                        && (!is_multi_file
                            || analyzed
                                .full_program
                                .as_ref()
                                .and_then(|fp| fp.source_files.first())
                                .is_some_and(|s| s.starts_with('<'))));
                if fid_is_other_file {
                    continue;
                }
                let l0 = w.span.line.saturating_sub(1);
                let c0 = span_line_utf16_col(&doc.text, l0, w.span.col);
                let end_c = if w.span.end > w.span.start {
                    let span_bytes = (w.span.end - w.span.start).min(80);
                    let end_byte_col = w.span.col.saturating_sub(1).saturating_add(span_bytes);
                    let c1 = span_line_utf16_col(&doc.text, l0, end_byte_col + 1);
                    c1.max(c0 + 1)
                } else {
                    c0 + 1
                };
                let mut full_msg = w.message.clone();
                for note in &w.notes {
                    full_msg.push_str(&format!("\nnote: {}", note));
                }
                lsp_diags.push(json!({
                    "range": {
                        "start": { "line": l0, "character": c0 },
                        "end": { "line": l0, "character": end_c }
                    },
                    "severity": 2,
                    "code": w.code,
                    "source": "taut-verify",
                    "message": full_msg
                }));
            }
        }

        // Preserve last-known-good AST & SemanticIndex across transient syntax errors
        // (e.g., right after typing `b.` to invoke member completion).
        if analyzed.parse_error.is_some() {
            if let Some(prev) = self.analysis.get(uri) {
                if analyzed.raw_program.is_none() {
                    analyzed.raw_program = prev.raw_program.clone();
                }
                if analyzed.full_program.is_none() {
                    analyzed.full_program = prev.full_program.clone();
                    analyzed.active_file_id = prev.active_file_id;
                }
                if analyzed.report.is_none() {
                    analyzed.report = prev.report.clone();
                }
                if analyzed.trap_report.is_none() {
                    analyzed.trap_report = prev.trap_report.clone();
                }
            }
        }

        self.analysis.insert(uri.to_string(), analyzed);

        let notif = json!({
            "jsonrpc": "2.0",
            "method": "textDocument/publishDiagnostics",
            "params": {
                "uri": uri,
                "diagnostics": lsp_diags
            }
        });
        let _ = write_lsp_message(writer, &notif);
    }


    /// Returns `(uri, text)` across all open editor documents plus unopened `.taut` files under
    /// `self.workspace_roots` (deduplicated by canonical path, bounded to 256 files for snappy UX).
    pub(super) fn workspace_documents(&self) -> Vec<(String, String)> {
        let mut out = Vec::new();
        let mut seen = BTreeSet::new();
        for (doc_uri, open) in &self.docs {
            if let Some(p) = uri_to_path(doc_uri) {
                seen.insert(std::fs::canonicalize(&p).unwrap_or(p));
            }
            out.push((doc_uri.clone(), open.text.clone()));
        }
        if !self.workspace_roots.is_empty() {
            let mut files = Vec::new();
            for root in &self.workspace_roots {
                collect_workspace_tn_files(root, &mut files, 256);
            }
            for fpath in files {
                let canon = std::fs::canonicalize(&fpath).unwrap_or_else(|_| fpath.clone());
                if !seen.insert(canon) {
                    continue;
                }
                if let Ok(src) = std::fs::read_to_string(&fpath) {
                    out.push((path_to_uri(&fpath), src));
                }
            }
        }
        out
    }

}
