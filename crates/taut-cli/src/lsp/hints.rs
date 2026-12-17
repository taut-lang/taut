use super::protocol::{
    byte_col_to_utf16_col, line_start_offset, line_utf16_len, offset_to_line_col, path_to_uri,
    push_sem_tok, uri_to_path,
};
use super::resolve::{resolve_call_target_fn, split_tuple_type_display};
use super::{LspConfig, LspServer};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::path::Path;
use taut_syntax::{
    Block, CallArg, Expr, ExprKind, FnDecl, Item, Program, ScalarKind, Span, TypeExpr,
    ide_ast::{InlayHintVisitor, should_show_param_hint_for_expr, walk_block_for_inlay_hints},
    parse_with_recovery,
};
use taut_verify::{CheckReport, ProofTier, SemanticIndex};

impl LspServer {
    pub(super) fn handle_inlay_hint(&self, params: &Value) -> Value {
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
        let Some(rep) = analyzed.report.as_ref() else {
            return json!([]);
        };
        let ((range_start_line, range_start_char), (range_end_line, range_end_char)) = params
            .get("range")
            .and_then(|r| {
                let sl = r.pointer("/start/line")?.as_u64()? as u32;
                let sc = r.pointer("/start/character")?.as_u64().unwrap_or(0) as u32;
                let el = r.pointer("/end/line")?.as_u64()? as u32;
                let ec = r
                    .pointer("/end/character")?
                    .as_u64()
                    .unwrap_or(u32::MAX as u64) as u32;
                Some(((sl, sc), (el, ec)))
            })
            .unwrap_or(((0, 0), (u32::MAX, u32::MAX)));
        let in_range = |ln: u32| ln >= range_start_line && ln <= range_end_line;
        let pos_in_range = |ln: u32, ch: u32| {
            (ln, ch) >= (range_start_line, range_start_char)
                && (ln, ch) < (range_end_line, range_end_char)
        };

        let mut hints: Vec<Value> = Vec::new();
        let lines: Vec<&str> = doc.text.lines().collect();
        let active_is_multi = analyzed
            .full_program
            .as_ref()
            .is_some_and(|fp| {
                fp.source_files.len() > 1
                    && fp.source_files.first().is_some_and(|s| !s.starts_with('<'))
            });
        let span_in_active_file = |fid: u32| -> bool {
            fid == analyzed.active_file_id || (fid == 0 && !active_is_multi)
        };

        // 1. Subtype-dependent `refine_cast[T](x)` resolved return type hints (`-> Range[2, 6]` vs `-> Result[Range[2, 4], Text]`)
        if self.config.inlay_types {
            for (nid, resolved_ty) in &rep.mir.refine_cast_types {
                let Some(sp) = rep.mir.node_spans.get(nid) else {
                    continue;
                };
                if !span_in_active_file(sp.file_id) {
                    continue;
                }
                let (l, _) = offset_to_line_col(&doc.text, sp.start);
                if !in_range(l) {
                    continue;
                }
                if let Some(line_str) = lines.get(l as usize) {
                    let end_col = line_utf16_len(line_str);
                    hints.push(json!({
                        "position": { "line": l, "character": end_col },
                        "label": format!(" -> {}", resolved_ty),
                        "kind": 1,
                        "paddingLeft": true,
                        "tooltip": format!("Subtype-dependent `refine_cast` statically resolved to `{}`", resolved_ty)
                    }));
                }
            }
        }

        // 2. Per-function static verification badges, tensor shapes, inferred types, and call parameter hints
        if let Some(prog) = analyzed.raw_program.as_ref() {
            let full_prog = analyzed.full_program.as_ref().unwrap_or(prog);
            let emit_fn_proof_hint = |f: &FnDecl, fn_key: &str, hints: &mut Vec<Value>| {
                if !self.config.inlay_proof_badges {
                    return;
                }
                let fn_line = f.span.line.saturating_sub(1) as u32;
                if !in_range(fn_line) {
                    return;
                }
                let fn_start = f.span.start;
                let fn_end = f.body.span.end.max(f.span.end);
                let fn_l0 = rep
                    .proofs
                    .iter()
                    .filter(|p| {
                        span_in_active_file(p.span.file_id)
                            && p.span.start >= fn_start
                            && p.span.start <= fn_end
                            && p.tier == ProofTier::L0Fast
                    })
                    .count();
                let fn_l1 = rep
                    .proofs
                    .iter()
                    .filter(|p| {
                        span_in_active_file(p.span.file_id)
                            && p.span.start >= fn_start
                            && p.span.start <= fn_end
                            && p.tier == ProofTier::L1Smt
                    })
                    .count();
                let fn_lean4 = rep
                    .proofs
                    .iter()
                    .filter(|p| {
                        span_in_active_file(p.span.file_id)
                            && p.span.start >= fn_start
                            && p.span.start <= fn_end
                            && p.tier == ProofTier::Lean4Verified
                    })
                    .count();
                let fn_bounds = rep.mir.proved_safe_indices.count_in_span_range(
                    &rep.mir.node_spans,
                    analyzed.active_file_id,
                    fn_start,
                    fn_end,
                );
                let fn_no_ov = rep.mir.proved_no_overflow.count_in_span_range(
                    &rep.mir.node_spans,
                    analyzed.active_file_id,
                    fn_start,
                    fn_end,
                );
                let is_fip = rep.mir.fip_verified_fns.contains(fn_key);
                let has_farkas =
                    (fn_bounds > 0 || fn_no_ov > 0) && rep.summary.farkas_kernel_audited > 0;
                if fn_l0 + fn_l1 + fn_lean4 + fn_bounds + fn_no_ov > 0 || is_fip {
                    let mut parts = Vec::new();
                    if fn_l0 + fn_l1 > 0 {
                        parts.push(format!("✓ {} L0 / {} Z3", fn_l0, fn_l1));
                    }
                    if fn_lean4 > 0 {
                        parts.push(format!("✓ {} Lean4", fn_lean4));
                    }
                    if fn_bounds > 0 {
                        parts.push(format!("⚡ {} bounds", fn_bounds));
                    }
                    if fn_no_ov > 0 {
                        parts.push(format!("⚡ {} nsw", fn_no_ov));
                    }
                    if has_farkas {
                        parts.push("🛡 Farkas".into());
                    }
                    if is_fip {
                        parts.push("⚡ @mem.fip".into());
                    }
                    if let Some(line_str) = lines.get(fn_line as usize) {
                        hints.push(json!({
                            "position": { "line": fn_line, "character": line_utf16_len(line_str) },
                            "label": format!("  [{}]", parts.join(" · ")),
                            "kind": 2,
                            "paddingLeft": true,
                            "tooltip": format!("Automatic static verification summary for `{}`: {}", f.name, parts.join(", "))
                        }));
                    }
                }
            };

            let match_verified_fn = |f: &FnDecl| -> Option<&FnDecl> {
                if analyzed.full_program.is_none() {
                    return None;
                }
                full_prog.items.iter().find_map(|it| match it {
                    Item::Fn(cand)
                        if span_in_active_file(cand.span.file_id)
                            && cand.name == f.name
                            && cand.span.start == f.span.start
                            && cand.span.end == f.span.end
                            && cand.body.span.start == f.body.span.start
                            && cand.body.span.end == f.body.span.end =>
                    {
                        Some(cand)
                    }
                    _ => None,
                })
            };
            let match_verified_method = |m: &FnDecl| -> Option<&FnDecl> {
                if analyzed.full_program.is_none() {
                    return None;
                }
                full_prog.items.iter().find_map(|it| match it {
                    Item::Impl(imp) => imp.methods.iter().find(|cand| {
                        span_in_active_file(cand.span.file_id)
                            && cand.name == m.name
                            && cand.span.start == m.span.start
                            && cand.span.end == m.span.end
                            && cand.body.span.start == m.body.span.start
                            && cand.body.span.end == m.body.span.end
                    }),
                    _ => None,
                })
            };

            let base_ctx = BodyHintCtx {
                text: &doc.text,
                lines: &lines,
                raw_prog: prog,
                full_prog,
                semantic: Some(&rep.semantic),
                active_file_id: analyzed.active_file_id,
                hir_ids_valid: false,
                config: &self.config,
                range_start_line,
                range_end_line,
            };

            for item in &prog.items {
                if let Item::Fn(f) = item {
                    emit_fn_proof_hint(f, &f.name, &mut hints);
                    let mut locals: BTreeMap<String, String> = BTreeMap::new();
                    for p in &f.params {
                        locals.insert(p.name.clone(), p.ty.display_name());
                    }
                    let (body_fn, hir_ids_valid) = match_verified_fn(f)
                        .map(|c| (c, true))
                        .unwrap_or((f, false));
                    let ctx = BodyHintCtx { hir_ids_valid, ..base_ctx };
                    collect_body_inlay_hints(&body_fn.body, &ctx, &mut locals, &mut hints);
                } else if let Item::Impl(im) = item {
                    let target_disp = im.target_ty.display_name();
                    let target_base = target_disp.split('[').next().unwrap_or(&target_disp);
                    for m in &im.methods {
                        let mkey = format!("__m__{}__{}", target_base, m.name);
                        emit_fn_proof_hint(m, &mkey, &mut hints);
                        let mut locals: BTreeMap<String, String> = BTreeMap::new();
                        for p in &m.params {
                            let pty = if p.name == "self" && p.ty.display_name() == "Self" {
                                im.target_ty.display_name()
                            } else {
                                p.ty.display_name()
                            };
                            locals.insert(p.name.clone(), pty);
                        }
                        let (body_m, hir_ids_valid) = match_verified_method(m)
                            .map(|c| (c, true))
                            .unwrap_or((m, false));
                        let ctx = BodyHintCtx { hir_ids_valid, ..base_ctx };
                        collect_body_inlay_hints(&body_m.body, &ctx, &mut locals, &mut hints);
                    }
                }
            }

            // 3. Opt-in residual runtime-trap inlay hints (`taut.inlayHints.residualTraps = true`)
            if self.config.inlay_residual_traps {
                if let Some(trap_rep) = analyzed.trap_report.as_deref() {
                    for tr in &trap_rep.residual_traps {
                        if !span_in_active_file(tr.file_id) {
                            continue;
                        }
                        let (l, end_col) = offset_to_line_col(&doc.text, tr.span_end);
                        if !pos_in_range(l, end_col) {
                            continue;
                        }
                        hints.push(json!({
                            "position": { "line": l, "character": end_col },
                            "label": format!(" ⚠ {}", tr.kind.label()),
                            "kind": 2,
                            "paddingLeft": true,
                            "tooltip": format!(
                                "Residual runtime {} check on `{}` in `{}`: {}",
                                tr.kind.label(),
                                tr.op,
                                tr.function,
                                tr.reason
                            )
                        }));
                    }
                }
            }
        }
        json!(hints)
    }

    pub(super) fn handle_code_lens(&self, params: &Value) -> Value {
        if !self.config.code_lens_enabled {
            return Value::Array(Vec::new());
        }
        let Some(uri) = params.get("textDocument").and_then(|t| t.get("uri")).and_then(|u| u.as_str()) else {
            return Value::Array(Vec::new());
        };
        let Some(an) = self.analysis.get(uri) else {
            return Value::Array(Vec::new());
        };
        let Some(prog) = an.raw_program.as_ref() else {
            return Value::Array(Vec::new());
        };
        let file_path = self
            .docs
            .get(uri)
            .and_then(|d| d.path.as_ref())
            .map(|p| p.display().to_string())
            .unwrap_or_else(|| uri.to_string());
        let total_tests = prog
            .items
            .iter()
            .filter(|it| matches!(it, Item::Fn(f) if f.is_test))
            .count();
        let mut emitted_run_all = false;
        let mut lenses = Vec::new();

        let emit_fn_lenses = |f: &FnDecl,
                              rep: Option<&CheckReport>,
                              active_fid: u32,
                              verify_ms: u64,
                              show_proofs: bool,
                              file_path: &str,
                              lenses: &mut Vec<Value>| {
            let ln = f.span.line.saturating_sub(1);
            let range = json!({
                "start": { "line": ln, "character": 0 },
                "end": { "line": ln, "character": 0 }
            });
            if let Some(rep) = rep {
                let fn_start = f.span.start;
                let fn_end = f.body.span.end.max(f.span.end);
                let has_cex = rep.diagnostics.iter().any(|d| {
                    d.span.file_id == active_fid
                        && d.span.start >= fn_start
                        && d.span.start <= fn_end
                        && !d.counterexample.is_empty()
                });
                if has_cex {
                    lenses.push(json!({
                        "range": range,
                        "command": {
                            "title": "🧪 Emit @test Repro",
                            "command": "taut.emitRepro",
                            "arguments": [file_path, f.name]
                        }
                    }));
                }
                if !show_proofs {
                    return;
                }
                let mut l0_count = 0usize;
                let mut l1_count = 0usize;
                let mut lean4_count = 0usize;
                for p in &rep.proofs {
                    if p.span.file_id == active_fid
                        && p.span.start >= fn_start
                        && p.span.start <= fn_end
                    {
                        match p.tier {
                            ProofTier::L0Fast => l0_count += 1,
                            ProofTier::L1Smt => l1_count += 1,
                            ProofTier::Lean4Verified => lean4_count += 1,
                        }
                    }
                }
                let proof_count = l0_count + l1_count + lean4_count;
                let bounds_elided = rep.mir.proved_safe_indices.count_in_span_range(
                    &rep.mir.node_spans,
                    active_fid,
                    fn_start,
                    fn_end,
                );
                let no_ov_proved = rep.mir.proved_no_overflow.count_in_span_range(
                    &rep.mir.node_spans,
                    active_fid,
                    fn_start,
                    fn_end,
                );
                let mut badges = Vec::new();
                if proof_count > 0 {
                    let lean_part = if lean4_count > 0 {
                        format!(", Lean4:{}", lean4_count)
                    } else {
                        String::new()
                    };
                    badges.push(format!(
                        "✓ {} proof{} (L0:{}, L1:{}{})",
                        proof_count,
                        if proof_count == 1 { "" } else { "s" },
                        l0_count,
                        l1_count,
                        lean_part
                    ));
                }
                if bounds_elided > 0 {
                    badges.push(format!(
                        "⚡ {} bounds check{} elided",
                        bounds_elided,
                        if bounds_elided == 1 { "" } else { "s" }
                    ));
                }
                if no_ov_proved > 0 {
                    badges.push(format!("⚡ {} nsw", no_ov_proved));
                }
                if (bounds_elided > 0 || no_ov_proved > 0) && rep.summary.farkas_kernel_audited > 0
                {
                    badges.push("🛡 Farkas-audited".into());
                }
                if f.attrs.iter().any(|a| a.name == "gpu.kernel") {
                    let has_barrier_err = rep.diagnostics.iter().any(|d| {
                        d.code == "E0842" && d.span.start >= fn_start && d.span.start <= fn_end
                    });
                    let has_barrier_proof = rep.proofs.iter().any(|p| {
                        p.span.start >= fn_start
                            && p.span.start <= fn_end
                            && p.obligation.contains("barrier-uniformity")
                    });
                    let write_error = rep.diagnostics.iter().find(|d| {
                        d.code == "E0843"
                            && d.span.file_id == active_fid
                            && (fn_start..=fn_end).contains(&d.span.start)
                    });
                    let write_proof = rep.proofs.iter().find(|p| {
                        p.span.file_id == active_fid
                            && p.span.start == f.span.start
                            && p.obligation.starts_with("E0843 disjoint-write")
                    });
                    let barrier_lbl = if has_barrier_err {
                        "E0842 barrier-divergent"
                    } else if has_barrier_proof {
                        "E0842 barrier-uniform"
                    } else {
                        "E0842 barrier-unproved"
                    };
                    let write_lbl = if let Some(p) = write_proof {
                        &p.obligation
                    } else if write_error.is_some_and(|d| !d.message.contains("unproved")) {
                        "E0843 write-conflict"
                    } else {
                        "E0843 write-disjoint unproved"
                    };
                    badges.push(format!(
                        "⚡ @gpu.kernel: {} · {} (MSL + WGSL)",
                        barrier_lbl, write_lbl
                    ));
                }
                if let Some(plan) = rep.mir.gpu_graphs.iter().find(|g| g.fn_name == f.name) {
                    let fused_summary = if plan.fusions.is_empty() {
                        "0 fused".to_string()
                    } else {
                        let names: Vec<&str> = plan
                            .fusions
                            .iter()
                            .map(|fu| fu.fused_name.as_str())
                            .collect();
                        format!("{} fused ({})", plan.fusions.len(), names.join(", "))
                    };
                    badges.push(format!(
                        "⚡ @gpu.graph: {} pass(es) · {} · {} barrier(s) · {} VRAM slot(s)",
                        plan.nodes.len(),
                        fused_summary,
                        plan.barriers,
                        plan.vram_slots_used
                    ));
                }
                if rep.mir.checkfree_verified_fns.contains(&f.name) {
                    badges.push("⚡ @verify.checkfree".into());
                }
                if rep.mir.fip_verified_fns.contains(&f.name) {
                    badges.push("♻ @mem.fip".into());
                }
                if rep.mir.arena_verified_fns.contains(&f.name) {
                    badges.push("⛁ @mem.arena".into());
                }
                if !badges.is_empty() {
                    badges.push(format!("⏱ {}ms", verify_ms));
                    lenses.push(json!({
                        "range": range,
                        "command": {
                            "title": badges.join(" · "),
                            "command": ""
                        }
                    }));
                }
            }
        };

        for item in &prog.items {
            if let Item::Fn(f) = item {
                let ln = f.span.line.saturating_sub(1);
                let range = json!({
                    "start": { "line": ln, "character": 0 },
                    "end": { "line": ln, "character": 0 }
                });
                if f.is_test {
                    if total_tests >= 2 && !emitted_run_all {
                        emitted_run_all = true;
                        lenses.push(json!({
                            "range": range,
                            "command": {
                                "title": format!("▶▶ Run All Tests ({})", total_tests),
                                "command": "taut.runAllTests",
                                "arguments": [file_path]
                            }
                        }));
                    }
                    lenses.push(json!({
                        "range": range,
                        "command": {
                            "title": "▶ Run Test",
                            "command": "taut.runTest",
                            "arguments": [file_path, f.name]
                        }
                    }));
                }
                if f.name == "main" {
                    lenses.push(json!({
                        "range": range,
                        "command": {
                            "title": "▶ Run",
                            "command": "taut.runFile",
                            "arguments": [file_path]
                        }
                    }));
                    lenses.push(json!({
                        "range": range,
                        "command": {
                            "title": "🐞 Debug",
                            "command": "taut.debugFile",
                            "arguments": [file_path]
                        }
                    }));
                }
                emit_fn_lenses(
                    f,
                    an.report.as_ref(),
                    an.active_file_id,
                    an.verify_ms,
                    self.config.code_lens_proof_summary,
                    &file_path,
                    &mut lenses,
                );
            } else if let Item::Impl(im) = item {
                for m in &im.methods {
                    emit_fn_lenses(
                        m,
                        an.report.as_ref(),
                        an.active_file_id,
                        an.verify_ms,
                        self.config.code_lens_proof_summary,
                        &file_path,
                        &mut lenses,
                    );
                }
            } else if let Item::Record(r) = item {
                if let Some(dattr) = r.attrs.iter().find(|a| a.name == "derive") {
                    let ln = r.span.line.saturating_sub(1);
                    let col = r.span.col.saturating_sub(1);
                    let traits: Vec<String> = dattr
                        .args
                        .iter()
                        .filter_map(|a| match &a.value.kind {
                            ExprKind::Ident(s) => Some(s.clone()),
                            _ => None,
                        })
                        .collect();
                    let impl_cnt = an
                        .full_program
                        .as_ref()
                        .map(|fp| {
                            fp.items
                                .iter()
                                .filter(|it| match it {
                                    Item::Impl(im) => {
                                        let td = im.target_ty.display_name();
                                        td.split('[').next().unwrap_or(&td) == r.name
                                    }
                                    _ => false,
                                })
                                .count()
                        })
                        .unwrap_or(0);
                    lenses.push(json!({
                        "range": {
                            "start": { "line": ln, "character": 0 },
                            "end": { "line": ln, "character": 0 }
                        },
                        "command": {
                            "title": format!("⚙ Expand @derive({}) ({} impl{})", traits.join(", "), impl_cnt, if impl_cnt == 1 { "" } else { "s" }),
                            "command": "taut.expandMacro",
                            "arguments": [uri, ln, col]
                        }
                    }));
                }
            } else if let Item::Enum(e) = item {
                if let Some(dattr) = e.attrs.iter().find(|a| a.name == "derive") {
                    let ln = e.span.line.saturating_sub(1);
                    let col = e.span.col.saturating_sub(1);
                    let traits: Vec<String> = dattr
                        .args
                        .iter()
                        .filter_map(|a| match &a.value.kind {
                            ExprKind::Ident(s) => Some(s.clone()),
                            _ => None,
                        })
                        .collect();
                    let impl_cnt = an
                        .full_program
                        .as_ref()
                        .map(|fp| {
                            fp.items
                                .iter()
                                .filter(|it| match it {
                                    Item::Impl(im) => {
                                        let td = im.target_ty.display_name();
                                        td.split('[').next().unwrap_or(&td) == e.name
                                    }
                                    _ => false,
                                })
                                .count()
                        })
                        .unwrap_or(0);
                    lenses.push(json!({
                        "range": {
                            "start": { "line": ln, "character": 0 },
                            "end": { "line": ln, "character": 0 }
                        },
                        "command": {
                            "title": format!("⚙ Expand @derive({}) ({} impl{})", traits.join(", "), impl_cnt, if impl_cnt == 1 { "" } else { "s" }),
                            "command": "taut.expandMacro",
                            "arguments": [uri, ln, col]
                        }
                    }));
                }
            } else if let Item::MacroCall { name, span, .. } = item {
                let ln = span.line.saturating_sub(1);
                let col = span.col.saturating_sub(1);
                lenses.push(json!({
                    "range": {
                        "start": { "line": ln, "character": 0 },
                        "end": { "line": ln, "character": 0 }
                    },
                    "command": {
                        "title": format!("⚙ Expand {}!()", name),
                        "command": "taut.expandMacro",
                        "arguments": [uri, ln, col]
                    }
                }));
            }
        }
        Value::Array(lenses)
    }

    pub(super) fn handle_list_tests(&self, params: &Value) -> Value {
        let uri_opt = params
            .get("textDocument")
            .and_then(|t| t.get("uri"))
            .and_then(|u| u.as_str())
            .map(|s| s.to_string());
        let path_opt = params
            .get("path")
            .and_then(|p| p.as_str())
            .map(|s| s.to_string());

        let (resolved_uri, text_owned, cached_prog) = if let Some(uri) = uri_opt {
            if let Some(doc) = self.docs.get(&uri) {
                let raw = self.analysis.get(&uri).and_then(|a| a.raw_program.clone());
                (uri, doc.text.clone(), raw)
            } else if let Some(p) = uri_to_path(&uri) {
                let txt = std::fs::read_to_string(&p).unwrap_or_default();
                (uri, txt, None)
            } else {
                return json!({ "tests": [] });
            }
        } else if let Some(pstr) = path_opt {
            let p = Path::new(&pstr);
            let uri = path_to_uri(p);
            if let Some(doc) = self.docs.get(&uri) {
                let raw = self.analysis.get(&uri).and_then(|a| a.raw_program.clone());
                (uri, doc.text.clone(), raw)
            } else {
                let txt = std::fs::read_to_string(p).unwrap_or_default();
                (uri, txt, None)
            }
        } else {
            return json!({ "tests": [] });
        };

        let prog = cached_prog.unwrap_or_else(|| parse_with_recovery(&text_owned, 0).0);
        let mut tests = Vec::new();
        for item in &prog.items {
            if let Item::Fn(f) = item {
                if !f.is_test {
                    continue;
                }
                let (start_line, start_col) = offset_to_line_col(&text_owned, f.span.start);
                let end_byte = f.body.span.end.max(f.span.end);
                let (end_line, end_col) = offset_to_line_col(&text_owned, end_byte);
                let fn_line_idx = f.span.line.saturating_sub(1);
                let (sel_start_col, sel_end_col) = text_owned
                    .lines()
                    .nth(fn_line_idx)
                    .and_then(|ln| {
                        find_ident_after_keyword(ln, 0, "fn", &f.name).map(|(sb, eb)| {
                            (
                                byte_col_to_utf16_col(ln, sb),
                                byte_col_to_utf16_col(ln, eb),
                            )
                        })
                    })
                    .unwrap_or((start_col, start_col + f.name.encode_utf16().count() as u32));
                tests.push(json!({
                    "name": f.name,
                    "range": {
                        "start": { "line": start_line, "character": start_col },
                        "end": { "line": end_line, "character": end_col }
                    },
                    "selectionRange": {
                        "start": { "line": fn_line_idx as u32, "character": sel_start_col },
                        "end": { "line": fn_line_idx as u32, "character": sel_end_col }
                    }
                }));
            }
        }
        json!({ "uri": resolved_uri, "tests": tests })
    }

    pub(super) fn handle_semantic_tokens(&self, params: &Value) -> Value {
        let Some(uri) = params
            .get("textDocument")
            .and_then(|t| t.get("uri"))
            .and_then(|u| u.as_str())
        else {
            return json!({ "data": [] });
        };
        let Some(doc) = self.docs.get(uri) else {
            return json!({ "data": [] });
        };
        // Token types: 0=keyword, 1=type, 2=function, 3=variable, 4=number, 5=string, 6=operator, 7=macro
        // Modifiers: bit 0=declaration, bit 1=readonly, bit 2=ghost
        let mut data: Vec<u32> = Vec::new();
        let mut prev_line: u32 = 0;
        let mut prev_col: u32 = 0;
        for (l_idx, line) in doc.text.lines().enumerate() {
            let bytes = line.as_bytes();
            let mut i = 0usize;
            while i < bytes.len() {
                if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
                    break;
                }
                if bytes[i] == b'"' {
                    let start = i;
                    i += 1;
                    while i < bytes.len() && bytes[i] != b'"' {
                        if bytes[i] == b'\\' {
                            i += 1;
                        }
                        i += 1;
                    }
                    if i < bytes.len() {
                        i += 1;
                    }
                    let start_u16 = byte_col_to_utf16_col(line, start);
                    let len_u16 = line[start..i].encode_utf16().count() as u32;
                    push_sem_tok(&mut data, &mut prev_line, &mut prev_col, l_idx as u32, start_u16, len_u16, 5, 0);
                    continue;
                }
                if bytes[i].is_ascii_digit() {
                    let start = i;
                    while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'.') {
                        i += 1;
                    }
                    let start_u16 = byte_col_to_utf16_col(line, start);
                    push_sem_tok(&mut data, &mut prev_line, &mut prev_col, l_idx as u32, start_u16, (i - start) as u32, 4, 0);
                    continue;
                }
                if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
                    let start = i;
                    while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                        i += 1;
                    }
                    let word = &line[start..i];
                    let start_u16 = byte_col_to_utf16_col(line, start);
                    let is_macro = i < bytes.len() && bytes[i] == b'!';
                    if is_macro {
                        i += 1;
                        push_sem_tok(&mut data, &mut prev_line, &mut prev_col, l_idx as u32, start_u16, (i - start) as u32, 7, 0);
                    } else if taut_syntax::lang_inventory::GHOST_KEYWORDS.contains(&word) {
                        push_sem_tok(&mut data, &mut prev_line, &mut prev_col, l_idx as u32, start_u16, word.len() as u32, 0, 4);
                    } else if word == "alias" {
                        let rest = line[i..].trim_start();
                        let rb = rest.as_bytes();
                        let is_alias_decl = !rb.is_empty()
                            && (rb[0].is_ascii_alphabetic() || rb[0] == b'_')
                            && {
                                let mut k = 1usize;
                                while k < rb.len()
                                    && (rb[k].is_ascii_alphanumeric() || rb[k] == b'_')
                                {
                                    k += 1;
                                }
                                let after = rest[k..].trim_start();
                                after.starts_with('=') || after.starts_with('[')
                            };
                        if is_alias_decl {
                            push_sem_tok(&mut data, &mut prev_line, &mut prev_col, l_idx as u32, start_u16, word.len() as u32, 0, 0);
                        } else if i < bytes.len() && (bytes[i] == b'(' || bytes[i] == b'[') {
                            push_sem_tok(&mut data, &mut prev_line, &mut prev_col, l_idx as u32, start_u16, word.len() as u32, 2, 0);
                        }
                    } else if taut_syntax::lang_inventory::CORE_KEYWORDS.contains(&word)
                        || taut_syntax::lang_inventory::CONTEXTUAL_KEYWORDS.contains(&word)
                    {
                        push_sem_tok(&mut data, &mut prev_line, &mut prev_col, l_idx as u32, start_u16, word.len() as u32, 0, 0);
                    } else if word.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
                        push_sem_tok(&mut data, &mut prev_line, &mut prev_col, l_idx as u32, start_u16, word.len() as u32, 1, 0);
                    } else if i < bytes.len() && (bytes[i] == b'(' || bytes[i] == b'[') {
                        push_sem_tok(&mut data, &mut prev_line, &mut prev_col, l_idx as u32, start_u16, word.len() as u32, 2, 0);
                    }
                    continue;
                }
                i += 1;
            }
        }
        json!({ "data": data })
    }
}

#[derive(Clone, Copy)]
struct BodyHintCtx<'a> {
    text: &'a str,
    lines: &'a [&'a str],
    raw_prog: &'a Program,
    full_prog: &'a Program,
    semantic: Option<&'a SemanticIndex>,
    active_file_id: u32,
    hir_ids_valid: bool,
    config: &'a LspConfig,
    range_start_line: u32,
    range_end_line: u32,
}

impl BodyHintCtx<'_> {
    #[inline]
    fn in_range(&self, line: u32) -> bool {
        line >= self.range_start_line && line <= self.range_end_line
    }

    fn resolve_hir_call_target(&self, call_expr: &Expr) -> Option<(&FnDecl, bool)> {
        let hir = &self.semantic?.hir;
        if !self.hir_ids_valid {
            return None;
        }
        if let Some(mc) = hir.method_calls.get(&call_expr.id) {
            if let Some(ds) = mc.method_def_span {
                for it in &self.full_prog.items {
                    if let Item::Impl(im) = it
                        && let Some(m) = im
                            .methods
                            .iter()
                            .find(|m| m.span == ds && m.name == mc.method_name)
                    {
                        return Some((m, mc.has_self));
                    }
                }
            }
            let recv_disp = mc.receiver_ty.display_name();
            let recv_base = super::format::type_head_base(&recv_disp);
            for it in &self.full_prog.items {
                if let Item::Impl(im) = it
                    && (super::format::impl_matches_receiver_type(im, &recv_disp)
                        || super::resolve::strip_pkg_mangle(super::format::type_head_base(
                            &im.target_ty.display_name(),
                        )) == recv_base)
                    && let Some(m) = im.methods.iter().find(|m| m.name == mc.method_name)
                {
                    return Some((m, mc.has_self));
                }
            }
        }
        if let Some(gc) = hir.generic_calls.get(&call_expr.id) {
            if let Some(ds) = gc.callee_def_span {
                for it in &self.full_prog.items {
                    if let Item::Fn(f) = it
                        && f.span == ds
                    {
                        return Some((f, false));
                    }
                }
            }
            for it in &self.full_prog.items {
                if let Item::Fn(f) = it
                    && f.name == gc.callee_name
                {
                    return Some((f, false));
                }
            }
        }
        None
    }

    fn lookup_let_type(&self, value: &Expr, span: Span) -> Option<String> {
        let s = self.semantic?;
        if self.hir_ids_valid
            && let Some(ty) = s.hir.expr_type(value.id)
        {
            return Some(ty.display_name());
        }
        s.local_type(self.active_file_id, span.start)
            .or_else(|| {
                if self.active_file_id != 0 {
                    s.local_type(span.file_id, span.start)
                } else {
                    None
                }
            })
            .or_else(|| s.lookup_expr_type_ending_at(self.active_file_id, value.span.end))
            .map(ToString::to_string)
    }
}

/// Locate exact identifier byte range `(start, end)` following `kw` (`let`/`var`/`fn`) on `line`,
/// starting search at `from_byte` (skipping partial prefix matches like `let xy` when searching `x`).
fn find_ident_after_keyword(
    line: &str,
    from_byte: usize,
    kw: &str,
    ident: &str,
) -> Option<(usize, usize)> {
    let bytes = line.as_bytes();
    let mut i = from_byte.min(line.len());
    while !line.is_char_boundary(i) && i > 0 {
        i -= 1;
    }
    while i + kw.len() <= bytes.len() {
        if line.is_char_boundary(i)
            && line.is_char_boundary(i + kw.len())
            && &line[i..i + kw.len()] == kw
        {
            let left_ok = i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
            let after_kw = i + kw.len();
            let right_ok = after_kw < bytes.len() && bytes[after_kw].is_ascii_whitespace();
            if left_ok && right_ok {
                let mut j = after_kw;
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j + ident.len() <= bytes.len()
                    && line.is_char_boundary(j)
                    && line.is_char_boundary(j + ident.len())
                    && &line[j..j + ident.len()] == ident
                {
                    let end = j + ident.len();
                    let end_ok = end == bytes.len()
                        || !(bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_');
                    if end_ok {
                        return Some((j, end));
                    }
                }
            }
        }
        i += 1;
    }
    None
}

/// Find the byte end of `name` inside a `let (a, b) = ...` destructuring pattern starting at `from_byte`.
fn find_tuple_binding_end_byte(line: &str, from_byte: usize, name: &str) -> Option<usize> {
    let bytes = line.as_bytes();
    let mut i = from_byte.min(line.len());
    while i < bytes.len() && bytes[i] != b'(' {
        i += 1;
    }
    if i >= bytes.len() {
        return None;
    }
    let paren_start = i + 1;
    let mut j = paren_start;
    while j < bytes.len() && bytes[j] != b')' {
        if j + name.len() <= bytes.len()
            && line.is_char_boundary(j)
            && line.is_char_boundary(j + name.len())
            && &line[j..j + name.len()] == name
        {
            let left_ok = j == paren_start
                || !(bytes[j - 1].is_ascii_alphanumeric() || bytes[j - 1] == b'_');
            let end = j + name.len();
            let right_ok = end == bytes.len()
                || !(bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_');
            if left_ok && right_ok {
                return Some(end);
            }
        }
        j += 1;
    }
    None
}

struct LspHintEmitter<'a> {
    ctx: &'a BodyHintCtx<'a>,
    hints: &'a mut Vec<Value>,
}

impl InlayHintVisitor for LspHintEmitter<'_> {
    fn on_call(
        &mut self,
        call_expr: &Expr,
        callee: &Expr,
        args: &[CallArg],
        locals: &BTreeMap<String, String>,
    ) {
        if !self.ctx.config.inlay_parameters || args.is_empty() {
            return;
        }
        let Some((fdecl, skip_self)) = self.ctx.resolve_hir_call_target(call_expr).or_else(|| {
            resolve_call_target_fn(
                callee,
                self.ctx.full_prog,
                Some(self.ctx.raw_prog),
                self.ctx.active_file_id,
                locals,
            )
        }) else {
            return;
        };
        let params: Vec<&taut_syntax::ParamDecl> = fdecl
            .params
            .iter()
            .skip(if skip_self { 1 } else { 0 })
            .collect();
        let total_params = params.len();
        for (idx, arg) in args.iter().enumerate() {
            if arg.name.is_some() {
                continue;
            }
            let Some(p) = params.get(idx) else {
                break;
            };
            if !should_show_param_hint_for_expr(&p.name, &arg.value, total_params) {
                continue;
            }
            let (ln, col) = offset_to_line_col(self.ctx.text, arg.value.span.start);
            if self.ctx.in_range(ln) {
                self.hints.push(json!({
                    "position": { "line": ln, "character": col },
                    "label": format!("{}:", p.name),
                    "kind": 2,
                    "paddingLeft": false,
                    "paddingRight": true,
                    "tooltip": format!("Parameter `{}: {}` of `{}`", p.name, p.ty.display_name(), fdecl.name)
                }));
            }
        }
    }

    fn on_let(
        &mut self,
        name: &str,
        ty: Option<&TypeExpr>,
        value: &Expr,
        is_mut: bool,
        span: Span,
        locals: &mut BTreeMap<String, String>,
    ) {
        if let Some(t) = ty {
            locals.insert(name.to_string(), t.display_name());
            if self.ctx.config.inlay_types {
                if let Some(summary) = format_tensor_shape_hint(t) {
                    let ln = span.line.saturating_sub(1) as u32;
                    if self.ctx.in_range(ln) {
                        if let Some(line_str) = self.ctx.lines.get(ln as usize) {
                            self.hints.push(json!({
                                "position": { "line": ln, "character": line_utf16_len(line_str) },
                                "label": format!("  // {}", summary),
                                "kind": 1,
                                "paddingLeft": true,
                                "tooltip": format!("Static dependent-shape tensor layout: {}", summary)
                            }));
                        }
                    }
                }
            }
        } else if name != "_" {
            if let Some(inferred) = self.ctx.lookup_let_type(value, span) {
                locals.insert(name.to_string(), inferred.clone());
                let ln = span.line.saturating_sub(1) as u32;
                if self.ctx.config.inlay_types && self.ctx.in_range(ln) {
                    if let Some(line_str) = self.ctx.lines.get(ln as usize) {
                        let lstart = line_start_offset(self.ctx.text, ln as usize);
                        let from_byte = span.start.saturating_sub(lstart);
                        let kw = if is_mut { "var" } else { "let" };
                        let end_byte = find_ident_after_keyword(line_str, from_byte, kw, name)
                            .or_else(|| {
                                find_ident_after_keyword(
                                    line_str,
                                    0,
                                    if is_mut { "let" } else { "var" },
                                    name,
                                )
                            })
                            .map(|(_, eb)| eb);
                        if let Some(eb) = end_byte {
                            let col_u16 = byte_col_to_utf16_col(line_str, eb);
                            self.hints.push(json!({
                                "position": { "line": ln, "character": col_u16 },
                                "label": format!(": {}", inferred),
                                "kind": 1,
                                "paddingLeft": false,
                                "paddingRight": false,
                                "tooltip": format!("Inferred type `{}` for `{}`", inferred, name)
                            }));
                        }
                    }
                }
            }
        }
    }

    fn on_let_tuple(
        &mut self,
        names: &[String],
        ty: Option<&TypeExpr>,
        value: &Expr,
        span: Span,
        locals: &mut BTreeMap<String, String>,
    ) {
        if let Some(t) = ty {
            if let Some(parts) = split_tuple_type_display(&t.display_name()) {
                for (n, pty) in names.iter().zip(parts.into_iter()) {
                    if n != "_" {
                        locals.insert(n.clone(), pty);
                    }
                }
            }
        } else {
            if let Some(tup_ty) = self.ctx.lookup_let_type(value, span) {
                if let Some(parts) = split_tuple_type_display(&tup_ty) {
                    let ln = span.line.saturating_sub(1) as u32;
                    let lstart = line_start_offset(self.ctx.text, ln as usize);
                    let from_byte = span.start.saturating_sub(lstart);
                    for (n, pty) in names.iter().zip(parts.into_iter()) {
                        if n == "_" {
                            continue;
                        }
                        locals.insert(n.clone(), pty.clone());
                        if self.ctx.config.inlay_types && self.ctx.in_range(ln) {
                            if let Some(line_str) = self.ctx.lines.get(ln as usize) {
                                if let Some(eb) = find_tuple_binding_end_byte(line_str, from_byte, n) {
                                    self.hints.push(json!({
                                        "position": { "line": ln, "character": byte_col_to_utf16_col(line_str, eb) },
                                        "label": format!(": {}", pty),
                                        "kind": 1,
                                        "paddingLeft": false,
                                        "paddingRight": false,
                                        "tooltip": format!("Inferred type `{}` for `{}`", pty, n)
                                    }));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

fn collect_body_inlay_hints(
    blk: &Block,
    ctx: &BodyHintCtx<'_>,
    locals: &mut BTreeMap<String, String>,
    hints: &mut Vec<Value>,
) {
    let mut emitter = LspHintEmitter { ctx, hints };
    walk_block_for_inlay_hints(blk, locals, &mut emitter);
}

fn format_tensor_shape_hint(ty: &TypeExpr) -> Option<String> {
    let TypeExpr::Named { name, args, .. } = ty else {
        return None;
    };
    if !matches!(name.as_str(), "Tensor" | "Matrix" | "Tensor3D" | "Tensor4D") || args.is_empty() {
        return None;
    }
    let mut dims: Vec<i64> = Vec::new();
    let mut dtype = "Float32".to_string();
    for a in args {
        if let Some((k, v)) = a.as_named_arg() {
            if k == "DType" {
                dtype = v.display_name();
            }
            continue;
        }
        let d = a.display_name();
        if let Ok(n) = d.parse::<i64>() {
            dims.push(n);
        } else if ScalarKind::from_name(&d).is_some() {
            dtype = d;
        }
    }
    if dims.is_empty() {
        return None;
    }
    let numel: i64 = dims.iter().try_fold(1i64, |acc, &x| acc.checked_mul(x))?;
    let elem_bytes = ScalarKind::from_name(&dtype).map(|k| k.byte_size() as i64).unwrap_or(4);
    let total_bytes = numel.checked_mul(elem_bytes)?;
    let byte_str = if total_bytes >= 1024 * 1024 {
        format!("{}MB", total_bytes / (1024 * 1024))
    } else if total_bytes >= 1024 {
        format!("{}KB", total_bytes / 1024)
    } else {
        format!("{}B", total_bytes)
    };
    Some(format!(
        "rank={}, numel={}, {} {}",
        dims.len(),
        numel,
        byte_str,
        dtype
    ))
}

pub(super) fn collect_call_sites_block(blk: &Block, out: &mut Vec<(String, Span)>) {
    taut_syntax::collect_call_sites_block(blk, out);
}

