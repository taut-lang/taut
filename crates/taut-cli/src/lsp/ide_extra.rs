//! Additional VS Code LSP capabilities:
//! - `textDocument/typeDefinition` (jump from a binding/expression to its defining Record/Enum/Interface/TypeAlias)
//! - `textDocument/declaration` (jump to import / extern / interface declaration)
//! - `textDocument/prepareRename` (validate renameable identifier and return exact UTF-16 range)
//! - `textDocument/selectionRange` (AST-aware smart expand/shrink selection)
//! - `textDocument/documentLink` (clickable Cmd+Click links on `import` statements and `@ffi.c_src(...)`)

use super::format::{infer_receiver_type_fallback, type_head_base};
use super::protocol::{
    byte_col_to_utf16_col, extract_text_doc_pos, line_col_to_offset, line_start_offset,
    offset_to_line_col, path_to_uri, span_file_uri, span_to_lsp_range, word_at_position,
};
use super::resolve::{
    item_name_and_span, primary_file_for_packages, resolve_import_line_definition,
    resolve_unqualified_item, strip_pkg_mangle, unwrap_type_alias,
};
use super::LspServer;
use serde_json::{Value, json};
use std::path::Path;
use taut_syntax::{ImportKind, Item, Program};

impl LspServer {
    pub(super) fn handle_type_definition(&self, params: &Value) -> Value {
        let Some((uri, line, ch)) = extract_text_doc_pos(params) else {
            return Value::Null;
        };
        let Some(doc) = self.docs.get(&uri) else {
            return Value::Null;
        };
        let Some(analyzed) = self.analysis.get(&uri) else {
            return Value::Null;
        };
        let Some(prog) = analyzed
            .full_program
            .as_ref()
            .or(analyzed.raw_program.as_ref())
        else {
            return Value::Null;
        };
        let Some(tok) = word_at_position(&doc.text, line, ch) else {
            return Value::Null;
        };
        if tok.is_string_lit || tok.is_attr {
            return Value::Null;
        }
        let active_fid = analyzed.active_file_id;
        let raw_prog = analyzed.raw_program.as_ref();
        let cursor_off = line_col_to_offset(&doc.text, line, ch);

        // 1. Resolve the expression/variable's static type via SemanticIndex -> HIR -> AST fallback
        let ty_opt = analyzed
            .report
            .as_ref()
            .and_then(|rep| {
                rep.semantic
                    .lookup_var_type(active_fid, cursor_off, &tok.word)
                    .or_else(|| {
                        if active_fid != 0 {
                            rep.semantic.lookup_var_type(0, cursor_off, &tok.word)
                        } else {
                            None
                        }
                    })
                    .or_else(|| rep.semantic.lookup_expr_type_ending_at(active_fid, cursor_off))
                    .or_else(|| {
                        if active_fid != 0 {
                            rep.semantic.lookup_expr_type_ending_at(0, cursor_off)
                        } else {
                            None
                        }
                    })
                    .map(|s| s.to_string())
            })
            .or_else(|| infer_receiver_type_fallback(Some(analyzed), &doc.text, &tok.word))
            .or_else(|| {
                // If cursor is already on a Type name, resolve that type directly
                if tok.word.chars().next().is_some_and(|c| c.is_uppercase()) {
                    Some(tok.word.clone())
                } else {
                    None
                }
            });

        let Some(ty_str) = ty_opt else {
            return Value::Null;
        };
        // Unwrap Option[T] / Result[T, E] / List[T] / Ptr[T] / MutPtr[T] only if the outer type is built-in
        let mut candidate_names: Vec<String> = Vec::new();
        let outer_base = type_head_base(ty_str.strip_prefix("dyn ").unwrap_or(&ty_str)).to_string();
        candidate_names.push(outer_base.clone());
        let unwrapped = unwrap_type_alias(prog, &ty_str);
        let unwrapped_base =
            type_head_base(unwrapped.strip_prefix("dyn ").unwrap_or(&unwrapped)).to_string();
        if !candidate_names.contains(&unwrapped_base) {
            candidate_names.push(unwrapped_base);
        }
        if matches!(
            outer_base.as_str(),
            "Option" | "Result" | "List" | "Ptr" | "MutPtr" | "Future" | "Mutex" | "Cell" | "Channel"
        ) {
            if let Some(inner) = ty_str
                .split_once('[')
                .and_then(|(_, rest)| rest.rsplit_once(']').map(|(a, _)| a))
            {
                let first_arg = inner.split(',').next().unwrap_or(inner).trim();
                let inner_base = type_head_base(first_arg).to_string();
                if !inner_base.is_empty() && !candidate_names.contains(&inner_base) {
                    candidate_names.push(inner_base);
                }
            }
        }

        for cname in &candidate_names {
            if let Some(it) = resolve_unqualified_item(prog, raw_prog, active_fid, cname) {
                if matches!(
                    it,
                    Item::Record(_)
                        | Item::Enum(_)
                        | Item::Union(_)
                        | Item::Bitfield(_)
                        | Item::Interface(_)
                        | Item::TypeAlias(_)
                ) {
                    if let Some((nm, sp)) = item_name_and_span(it) {
                        let target_uri = span_file_uri(prog, sp, &uri);
                        let short = strip_pkg_mangle(nm);
                        let range = span_to_lsp_range(
                            prog,
                            &uri,
                            &doc.text,
                            sp,
                            short.encode_utf16().count(),
                        );
                        return json!({ "uri": target_uri, "range": range });
                    }
                }
            }
        }
        Value::Null
    }

    pub(super) fn handle_declaration(&self, params: &Value) -> Value {
        let Some((uri, line, ch)) = extract_text_doc_pos(params) else {
            return Value::Null;
        };
        let Some(doc) = self.docs.get(&uri) else {
            return Value::Null;
        };
        let Some(analyzed) = self.analysis.get(&uri) else {
            return Value::Null;
        };
        if let (Some(tok), Some(raw_prog)) = (
            word_at_position(&doc.text, line, ch),
            analyzed.raw_program.as_ref(),
        ) {
            // If cursor is on an imported namespace alias or selectively imported symbol,
            // jump to the `import` declaration line in the active file!
            for it in &raw_prog.items {
                if let Item::Import {
                    alias,
                    kind,
                    span,
                    path,
                    ..
                } = it
                {
                    let matches_imp = alias.as_deref() == Some(tok.word.as_str())
                        || match kind {
                            Some(ImportKind::Package(segs)) => {
                                alias.is_none() && segs.last().map(|s| s.as_str()) == Some(tok.word.as_str())
                            }
                            Some(ImportKind::Selective { names, .. }) => names.iter().any(|n| {
                                n.name == tok.word || n.alias.as_deref() == Some(tok.word.as_str())
                            }),
                            _ => path.rsplit('.').next() == Some(tok.word.as_str()),
                        };
                    if matches_imp && span.line != line + 1 {
                        let l0 = span.line.saturating_sub(1);
                        let c0 = byte_col_to_utf16_col(
                            doc.text.lines().nth(l0).unwrap_or(""),
                            span.col.saturating_sub(1),
                        );
                        return json!({
                            "uri": uri,
                            "range": {
                                "start": { "line": l0, "character": c0 },
                                "end": { "line": l0, "character": c0 + tok.word.encode_utf16().count() as u32 }
                            }
                        });
                    }
                }
            }
        }
        // Fallback: same target as `textDocument/definition`
        self.handle_definition(params)
    }

    pub(super) fn handle_prepare_rename(&self, params: &Value) -> Value {
        let Some((uri, line, ch)) = extract_text_doc_pos(params) else {
            return Value::Null;
        };
        let Some(doc) = self.docs.get(&uri) else {
            return Value::Null;
        };
        let Some(tok) = word_at_position(&doc.text, line, ch) else {
            return Value::Null;
        };
        if tok.is_string_lit
            || tok.is_attr
            || tok.word.is_empty()
            || tok.word == "self"
            || taut_syntax::lang_inventory::is_any_keyword(&tok.word)
            || tok.word.chars().next().is_some_and(|c| c.is_ascii_digit())
        {
            return Value::Null;
        }
        let Some(ln) = doc.text.lines().nth(line) else {
            return Value::Null;
        };
        let cursor_byte_in_line = line_col_to_offset(&doc.text, line, ch)
            .saturating_sub(line_start_offset(&doc.text, line))
            .min(ln.len());
        let is_ident = |c: char| c.is_alphanumeric() || c == '_';
        let mut s = cursor_byte_in_line;
        while s > 0 {
            let Some(prev) = ln[..s].chars().next_back() else {
                break;
            };
            if is_ident(prev) {
                s -= prev.len_utf8();
            } else {
                break;
            }
        }
        let mut e = cursor_byte_in_line;
        while e < ln.len() {
            let Some(next) = ln[e..].chars().next() else {
                break;
            };
            if is_ident(next) {
                e += next.len_utf8();
            } else {
                break;
            }
        }
        if e <= s {
            return Value::Null;
        }
        let sc = byte_col_to_utf16_col(ln, s);
        let ec = byte_col_to_utf16_col(ln, e);
        json!({
            "range": {
                "start": { "line": line, "character": sc },
                "end": { "line": line, "character": ec }
            },
            "placeholder": &ln[s..e]
        })
    }

    pub(super) fn handle_selection_range(&self, params: &Value) -> Value {
        let Some(uri) = params
            .get("textDocument")
            .and_then(|t| t.get("uri"))
            .and_then(|u| u.as_str())
        else {
            return json!([]);
        };
        let Some(doc) = self.docs.get(uri) else {
            return json!([]);
        };
        let Some(positions) = params.get("positions").and_then(|p| p.as_array()) else {
            return json!([]);
        };
        let raw_prog = self.analysis.get(uri).and_then(|a| a.raw_program.as_ref());

        let mut results = Vec::with_capacity(positions.len());
        for pos in positions {
            let line = pos.get("line").and_then(|v| v.as_u64()).unwrap_or(0) as usize;
            let ch = pos.get("character").and_then(|v| v.as_u64()).unwrap_or(0) as usize;
            let off = line_col_to_offset(&doc.text, line, ch);

            let mut spans: Vec<(usize, usize)> = Vec::new();
            // Whole document span
            spans.push((0, doc.text.len()));
            // Line span
            let ls = line_start_offset(&doc.text, line);
            let line_len = doc.text[ls..].split('\n').next().map(|s| s.len()).unwrap_or(0);
            spans.push((ls, ls + line_len));

            if let Some(rp) = raw_prog {
                collect_enclosing_spans(rp, off, &mut spans);
            }
            // Innermost word span
            if let Some(ln) = doc.text.lines().nth(line) {
                let rel = off.saturating_sub(ls).min(ln.len());
                let is_ident = |c: char| c.is_alphanumeric() || c == '_';
                let mut ws = rel;
                while ws > 0 {
                    let Some(c) = ln[..ws].chars().next_back() else { break };
                    if is_ident(c) { ws -= c.len_utf8(); } else { break; }
                }
                let mut we = rel;
                while we < ln.len() {
                    let Some(c) = ln[we..].chars().next() else { break };
                    if is_ident(c) { we += c.len_utf8(); } else { break; }
                }
                if we > ws {
                    spans.push((ls + ws, ls + we));
                }
            }

            // Sort largest -> smallest, deduplicate, and enforce strict nesting
            spans.retain(|&(s, e)| s <= off && off <= e && e >= s);
            spans.sort_by(|a, b| {
                (b.1.saturating_sub(b.0))
                    .cmp(&(a.1.saturating_sub(a.0)))
                    .then_with(|| a.0.cmp(&b.0))
            });
            let mut nested: Vec<(usize, usize)> = Vec::new();
            for (s, e) in spans {
                if let Some(&(ps, pe)) = nested.last() {
                    if ps == s && pe == e {
                        continue;
                    }
                    if s < ps || e > pe {
                        continue;
                    }
                }
                nested.push((s, e));
            }
            // Build linked SelectionRange from outermost -> innermost
            let mut parent: Option<Value> = None;
            for (s, e) in nested {
                let (sl, sc) = offset_to_line_col(&doc.text, s);
                let (el, ec) = offset_to_line_col(&doc.text, e);
                let mut node = json!({
                    "range": {
                        "start": { "line": sl, "character": sc },
                        "end": { "line": el, "character": ec }
                    }
                });
                if let Some(p) = parent {
                    node["parent"] = p;
                }
                parent = Some(node);
            }
            if let Some(top) = parent {
                results.push(top);
            }
        }
        Value::Array(results)
    }

    pub(super) fn handle_document_link(&self, params: &Value) -> Value {
        let Some(uri) = params
            .get("textDocument")
            .and_then(|t| t.get("uri"))
            .and_then(|u| u.as_str())
        else {
            return json!([]);
        };
        let Some(doc) = self.docs.get(uri) else {
            return json!([]);
        };
        let Some(analyzed) = self.analysis.get(uri) else {
            return json!([]);
        };
        let Some(raw_prog) = analyzed.raw_program.as_ref() else {
            return json!([]);
        };
        let full_prog = analyzed.full_program.as_ref().unwrap_or(raw_prog);
        let active_fid = analyzed.active_file_id;
        let mut links: Vec<Value> = Vec::new();

        for item in &raw_prog.items {
            match item {
                Item::Import { path, span, .. } => {
                    let l0 = span.line.saturating_sub(1);
                    let Some(line_str) = doc.text.lines().nth(l0) else {
                        continue;
                    };
                    // Resolve target URI via our D-26 import resolver
                    let target_uri = resolve_import_line_definition(
                        doc.path.as_deref(),
                        uri,
                        &doc.text,
                        Some(raw_prog),
                        full_prog,
                        active_fid,
                        l0,
                        path.rsplit('.').next().unwrap_or(path),
                    )
                    .and_then(|loc| loc.get("uri").and_then(|u| u.as_str()).map(|s| s.to_string()))
                    .or_else(|| {
                        let vis = full_prog.file_visibility.get(active_fid as usize)?;
                        for (pids, ipath) in vis.imported_namespaces.values() {
                            if ipath == path {
                                return primary_file_for_packages(
                                    full_prog,
                                    pids,
                                    path.rsplit('.').next(),
                                );
                            }
                        }
                        None
                    });
                    if let Some(turi) = target_uri {
                        if let Some(pos) = line_str.find(path.as_str()) {
                            let sc = byte_col_to_utf16_col(line_str, pos);
                            let ec = byte_col_to_utf16_col(line_str, pos + path.len());
                            links.push(json!({
                                "range": {
                                    "start": { "line": l0, "character": sc },
                                    "end": { "line": l0, "character": ec }
                                },
                                "target": turi,
                                "tooltip": format!("Open package `{}`", path)
                            }));
                        }
                    }
                }
                Item::ExternFn(ef) => {
                    collect_c_src_links(&ef.attrs, doc.path.as_deref(), &doc.text, &mut links);
                }
                Item::Fn(f) => {
                    collect_c_src_links(&f.attrs, doc.path.as_deref(), &doc.text, &mut links);
                }
                _ => {}
            }
        }
        Value::Array(links)
    }
}

fn collect_c_src_links(
    attrs: &[taut_syntax::Attr],
    doc_path: Option<&Path>,
    doc_text: &str,
    links: &mut Vec<Value>,
) {
    let Some(base_dir) = doc_path.and_then(|p| p.parent()) else {
        return;
    };
    for (rel, sp) in taut_syntax::ide_ast::collect_attr_string_args(attrs, "ffi.c_src", ".c_src") {
        let cand = base_dir.join(rel);
        if cand.is_file() {
            let (sl, sc) = offset_to_line_col(doc_text, sp.start);
            let (el, ec) = offset_to_line_col(doc_text, sp.end);
            let canon = std::fs::canonicalize(&cand).unwrap_or(cand);
            links.push(json!({
                "range": {
                    "start": { "line": sl, "character": sc },
                    "end": { "line": el, "character": ec }
                },
                "target": path_to_uri(&canon),
                "tooltip": format!("Open C companion source `{}`", rel)
            }));
        }
    }
}

fn collect_enclosing_spans(prog: &Program, off: usize, out: &mut Vec<(usize, usize)>) {
    taut_syntax::ide_ast::collect_enclosing_spans(prog, off, out);
}
