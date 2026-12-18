use super::format::{
    attribute_hover, builtin_hover, find_any_impl_method_span, find_attr_at_position,
    find_attr_decl, find_member_span, find_top_level_item_span, format_attr_decl_hover,
    format_attr_decl_sig, format_fn_hover, format_fn_sig, format_iface_method_sig,
    format_item_hover, format_member_hover, impl_matches_receiver_type,
    infer_receiver_type_fallback, is_item_pub, item_completion_info, type_head_base,
};
use super::hints::collect_call_sites_block;
use super::protocol::{
    collect_workspace_tn_files, extract_text_doc_pos, find_word_occurrences, line_col_to_offset,
    line_prefix_before_cursor, line_start_offset, make_doc_symbol, path_to_uri, span_file_uri,
    span_to_lsp_range, uri_to_path, word_at_position,
};
use super::resolve::{
    format_enum_variant_hover, format_member_hover_enhanced, format_namespace_hover,
    format_qualified_item_hover, item_name_and_span, item_pkg_id, resolve_bare_enum_variant,
    resolve_import_line_definition, resolve_local_ast_fallback, resolve_member_span_enhanced,
    resolve_namespace_location, resolve_qualified_item, resolve_record_lit_field,
    resolve_unqualified_item, strip_pkg_mangle,
};
use super::{AnalyzedDoc, LspServer};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::{AttrDecl, Block, Item, LayoutEngine, Program, Span, parse_with_file_id};

impl LspServer {
    fn semantic_var_type(
        analyzed: Option<&AnalyzedDoc>,
        text: &str,
        line: usize,
        ch: usize,
        name: &str,
    ) -> Option<String> {
        let an = analyzed?;
        let rep = an.report.as_ref()?;
        let cursor_off = line_col_to_offset(text, line, ch);
        let lookup_at = |off: usize| {
            rep.semantic
                .lookup_var_type(an.active_file_id, off, name)
                .or_else(|| {
                    if an.active_file_id != 0 {
                        rep.semantic.lookup_var_type(0, off, name)
                    } else {
                        None
                    }
                })
        };
        if let Some(ty) = lookup_at(cursor_off) {
            return Some(ty.to_string());
        }
        if an.parse_error.is_some() {
            let lstart = line_start_offset(text, line);
            if let Some(ty) = lookup_at(lstart) {
                return Some(ty.to_string());
            }
        }
        None
    }

    fn semantic_receiver_type_before_dot(
        analyzed: Option<&AnalyzedDoc>,
        text: &str,
        dot_byte_off: usize,
    ) -> Option<String> {
        let an = analyzed?;
        let rep = an.report.as_ref()?;
        let clamped = dot_byte_off.min(text.len());
        let trimmed_end = text[..clamped].trim_end().len();
        if trimmed_end == 0 {
            return None;
        }
        rep.semantic
            .lookup_expr_type_ending_at(an.active_file_id, trimmed_end)
            .or_else(|| {
                if an.active_file_id != 0 {
                    rep.semantic.lookup_expr_type_ending_at(0, trimmed_end)
                } else {
                    None
                }
            })
            .map(|s| s.to_string())
    }

    fn semantic_binding_def<'a>(
        analyzed: Option<&'a AnalyzedDoc>,
        text: &str,
        line: usize,
        ch: usize,
        name: &str,
    ) -> Option<&'a taut_verify::ScopedBindingDef> {
        let an = analyzed?;
        let rep = an.report.as_ref()?;
        let cursor_off = line_col_to_offset(text, line, ch);
        rep.semantic
            .lookup_binding_def(an.active_file_id, cursor_off, name)
            .or_else(|| {
                if an.active_file_id != 0 {
                    rep.semantic.lookup_binding_def(0, cursor_off, name)
                } else {
                    None
                }
            })
    }

    fn scoped_local_occurrences(
        analyzed: Option<&AnalyzedDoc>,
        text: &str,
        line: usize,
        ch: usize,
        word: &str,
    ) -> Option<Vec<(u32, u32, u32)>> {
        let an = analyzed?;
        let rep = an.report.as_ref()?;
        let def = Self::semantic_binding_def(Some(an), text, line, ch, word)?;
        let mut out = Vec::new();
        for (l, sc, ec) in find_word_occurrences(text, word) {
            let off = line_col_to_offset(text, l as usize, sc as usize);
            if off < def.scope_start || off > def.scope_end {
                continue;
            }
            if off > 0 && text.as_bytes()[off - 1] == b'.' {
                continue;
            }
            let occ_def = rep
                .semantic
                .lookup_binding_def(an.active_file_id, off, word)
                .or_else(|| {
                    if an.active_file_id != 0 {
                        rep.semantic.lookup_binding_def(0, off, word)
                    } else {
                        None
                    }
                });
            if let Some(od) = occ_def {
                if od.scope_start == def.scope_start
                    && od.scope_end == def.scope_end
                    && od.def_span.start == def.def_span.start
                {
                    out.push((l, sc, ec));
                }
            }
        }
        if out.is_empty() { None } else { Some(out) }
    }

    fn residual_trap_hover_at(
        an: &AnalyzedDoc,
        cursor_off: usize,
    ) -> Option<String> {
        let prog = an.full_program.as_ref().or(an.raw_program.as_ref())?;
        let active_is_multi = prog.source_files.len() > 1
            && prog.source_files.first().is_some_and(|s| !s.starts_with('<'));
        let trap_rep = an.trap_report.as_deref()?;
        let best = trap_rep
            .residual_traps
            .iter()
            .filter(|tr| {
                let fid_ok =
                    tr.file_id == an.active_file_id || (tr.file_id == 0 && !active_is_multi);
                let off_ok = if tr.span_start < tr.span_end {
                    cursor_off >= tr.span_start && cursor_off < tr.span_end
                } else {
                    cursor_off == tr.span_start
                };
                fid_ok && off_ok
            })
            .min_by_key(|tr| tr.span_end.saturating_sub(tr.span_start))?;
        Some(format!(
            "**⚠ Residual Runtime Trap (`{}`)**\n\n`{}` in `{}`: {}",
            best.kind.label(),
            best.op,
            best.function,
            best.reason
        ))
    }

    pub(super) fn handle_hover(&self, params: &Value) -> Value {
        let Some((uri, line, ch)) = extract_text_doc_pos(params) else {
            return Value::Null;
        };
        let Some(doc) = self.docs.get(&uri) else {
            return Value::Null;
        };
        // Live Proof Goal Panel in Hover whenever cursor is inside a Layer-3 `proof { ... }` block!
        if let Some(pg) = self.proof_goals_at(&uri, line, ch) {
            let thm = pg["theorem"].as_str().unwrap_or("theorem");
            let status = pg["status"].as_str().unwrap_or("open");
            let mut md = format!("### Live Proof Goals — `{}` ({})\n\n", thm, status);
            if let Some(goals) = pg["goals"].as_array() {
                if goals.is_empty() && status == "proved" {
                    md.push_str("**✓ No goals remaining (Q.E.D. — verified by zero-dep De Bruijn kernel)**");
                } else {
                    for g in goals {
                        md.push_str("```text\n");
                        if let Some(hyps) = g["hyps"].as_array() {
                            for h in hyps {
                                md.push_str(&format!(
                                    "{} : {}\n",
                                    h["name"].as_str().unwrap_or("_"),
                                    h["ty"].as_str().unwrap_or("_")
                                ));
                            }
                        }
                        md.push_str(&format!("⊢ {}\n```\n", g["target"].as_str().unwrap_or("_")));
                    }
                }
            }
            if let Some(err) = pg["error"].as_str() {
                md.push_str(&format!("\n> Error: {}\n", err));
            }
            return json!({
                "contents": {
                    "kind": "markdown",
                    "value": md
                }
            });
        }
        let analyzed = self.analysis.get(&uri);
        let prog = analyzed.and_then(|a| a.full_program.as_ref().or(a.raw_program.as_ref()));
        let report = analyzed.and_then(|a| a.report.as_ref());
        // Live Lean 4 status hover on `@verify.lean(...)` attributes and
        // their `"proofs/lean4/Foo.lean#thm"` argument strings!
        if let (Some(an), Some(p)) = (analyzed, prog)
            && let Some(md) = super::lean_bridge::format_lean_attr_hover(
                p,
                &doc.text,
                an.active_file_id,
                line,
                ch,
                report,
            )
        {
            return json!({
                "contents": {
                    "kind": "markdown",
                    "value": md
                }
            });
        }
        let on_bracket = doc
            .text
            .lines()
            .nth(line)
            .and_then(|ln| ln.chars().nth(ch))
            .is_some_and(|c| c == '[' || c == ']');
        let tok_opt = if on_bracket {
            None
        } else {
            word_at_position(&doc.text, line, ch)
        };
        let Some(tok) = tok_opt else {
            // HIR-driven hover on indexing brackets (`grid[k]` / `grid[k] = v`)!
            if let (Some(an), Some(rep)) = (analyzed, report) {
                let cursor_off = line_col_to_offset(&doc.text, line as usize, ch as usize);
                let fid = an.active_file_id;
                if let Some(assign_op) = rep.semantic.hir.lookup_index_assign_at(fid, cursor_off)
                    .or_else(|| rep.semantic.hir.lookup_index_assign_at(0, cursor_off))
                {
                    let mut detail = match &assign_op.kind {
                        taut_syntax::IndexAssignKind::UserImpl {
                            receiver_ty,
                            set_method_name,
                            key_ty,
                            value_ty,
                            ..
                        } => format!(
                            "```taut\n{}.{}({}, {})\n```\n\nResolved `IndexMut` assignment (`{:?}`) via Typed HIR.",
                            receiver_ty.display_name(),
                            set_method_name,
                            key_ty.display_name(),
                            value_ty.display_name(),
                            assign_op.writeback
                        ),
                        _ => format!(
                            "```taut\n{}[{}] = {}\n```\n\nResolved indexed assignment via Typed HIR.",
                            assign_op.receiver_ty.display_name(),
                            assign_op.key_ty.display_name(),
                            assign_op.value_ty.display_name(),
                        ),
                    };
                    if let Some(trap_note) = Self::residual_trap_hover_at(an, cursor_off) {
                        detail.push_str("\n\n");
                        detail.push_str(&trap_note);
                    }
                    return json!({ "contents": { "kind": "markdown", "value": detail } });
                }
                if let Some(idx_op) = rep.semantic.hir.lookup_index_op_at(fid, cursor_off)
                    .or_else(|| rep.semantic.hir.lookup_index_op_at(0, cursor_off))
                {
                    let mut detail = match &idx_op.kind {
                        taut_syntax::IndexTargetKind::UserImpl {
                            receiver_ty,
                            method_name,
                            key_ty,
                            output_ty,
                            ..
                        } => format!(
                            "```taut\n{}.{}({}) -> {}\n```\n\nResolved `Index` read via Typed HIR.",
                            receiver_ty.display_name(),
                            method_name,
                            key_ty.display_name(),
                            output_ty.display_name(),
                        ),
                        _ => format!(
                            "```taut\n{}[{}] -> {}\n```\n\nResolved indexing operation via Typed HIR.",
                            idx_op.receiver_ty.display_name(),
                            idx_op.key_ty.display_name(),
                            idx_op.output_ty.display_name(),
                        ),
                    };
                    if let Some(trap_note) = Self::residual_trap_hover_at(an, cursor_off) {
                        detail.push_str("\n\n");
                        detail.push_str(&trap_note);
                    }
                    return json!({ "contents": { "kind": "markdown", "value": detail } });
                }
                if let Some(trap_note) = Self::residual_trap_hover_at(an, cursor_off) {
                    return json!({ "contents": { "kind": "markdown", "value": trap_note } });
                }
            }
            return Value::Null;
        };
        if tok.is_string_lit {
            return Value::Null;
        }

        if tok.is_attr {
            let active_fid = analyzed.map(|a| a.active_file_id).unwrap_or(0);
            if let Some(prog) = prog {
                let exact_name = find_attr_at_position(prog, active_fid, line, ch)
                    .map(|a| a.name.as_str())
                    .unwrap_or(&tok.word);
                if let Some(ad) = find_attr_decl(prog, exact_name) {
                    let md = format_attr_decl_hover(ad);
                    return json!({ "contents": { "kind": "markdown", "value": md } });
                }
                if let Some(md) = attribute_hover(exact_name) {
                    return json!({ "contents": { "kind": "markdown", "value": md } });
                }
            }
            if let Some(md) = attribute_hover(&tok.word) {
                return json!({
                    "contents": {
                        "kind": "markdown",
                        "value": md
                    }
                });
            }
            return json!({
                "contents": {
                    "kind": "markdown",
                    "value": format!("```taut\n@{}\n```\n\nCompile-time metadata attribute.", tok.word)
                }
            });
        }

        if let Some(prog) = prog {
            let layout = LayoutEngine::from_program(prog);
            let active_fid = analyzed.map(|a| a.active_file_id).unwrap_or(0);
            let raw_prog = analyzed.and_then(|a| a.raw_program.as_ref());
            let cursor_off = line_col_to_offset(&doc.text, line, ch);

            // 0. Record literal / update / pattern field hover (`Point { x = 1 }`)
            if tok.dot_offset.is_none() && tok.qual_prefix.is_none() {
                if let Some((rdecl, fdecl)) =
                    resolve_record_lit_field(raw_prog, prog, active_fid, cursor_off, &tok.word)
                {
                    let rname = strip_pkg_mangle(&rdecl.name);
                    return json!({
                        "contents": {
                            "kind": "markdown",
                            "value": format!(
                                "```taut\n{}.{} {}\n```\n\nField of record `{}`.",
                                rname,
                                fdecl.name,
                                fdecl.ty.display_name(),
                                rname
                            )
                        }
                    });
                }
            }

            if tok.dot_offset.is_some() || tok.qual_prefix.is_some() {
                // 1. D-26 package-qualified symbol (`a64.enc_add`, `collections.sort`, `math.add`)
                if let Some(pref) = &tok.qual_prefix {
                    if let Some(md) = format_qualified_item_hover(
                        prog,
                        &layout,
                        report,
                        active_fid,
                        cursor_off,
                        pref,
                        &tok.word,
                    ) {
                        return json!({ "contents": { "kind": "markdown", "value": md } });
                    }
                }
                // 1b. HIR-driven target-typed enum variant shorthand hover (`.Variant`)
                if tok.qual_prefix.is_none()
                    && let (Some(an), Some(rep)) = (analyzed, report)
                {
                    let fid = an.active_file_id;
                    if let Some(dv) = rep
                        .semantic
                        .hir
                        .lookup_dot_variant_at(fid, cursor_off)
                        .or_else(|| rep.semantic.hir.lookup_dot_variant_at(0, cursor_off))
                        && dv.variant_name == tok.word
                    {
                        for it in &prog.items {
                            if let Item::Enum(e) = it
                                && (e.name == dv.enum_name
                                    || strip_pkg_mangle(&e.name) == strip_pkg_mangle(&dv.enum_name))
                                && let Some(v) = e.variants.iter().find(|v| v.name == dv.variant_name)
                            {
                                return json!({
                                    "contents": {
                                        "kind": "markdown",
                                        "value": format_enum_variant_hover(e, v)
                                    }
                                });
                            }
                        }
                    }
                }
                // 2. HIR-driven authoritative method call hover (`x.foo(...)`, `Box[Int].new(...)`)
                if let (Some(an), Some(rep)) = (analyzed, report) {
                    let fid = an.active_file_id;
                    if let Some(mc) = rep
                        .semantic
                        .hir
                        .lookup_method_call_at(fid, cursor_off)
                        .or_else(|| rep.semantic.hir.lookup_method_call_at(0, cursor_off))
                    {
                        if mc.method_name == tok.word {
                            let rty_str = mc.receiver_ty.display_name();
                            if let Some(mut md) = format_member_hover(prog, &rty_str, &mc.method_name, report)
                                .or_else(|| {
                                    format_member_hover_enhanced(
                                        prog,
                                        active_fid,
                                        tok.grand_prefix.as_deref(),
                                        &rty_str,
                                        &mc.method_name,
                                        report,
                                    )
                                })
                            {
                                if !mc.type_args.is_empty() || mc.ret_ty.display_name() != "Any" {
                                    let ta_str = if mc.type_args.is_empty() {
                                        String::new()
                                    } else {
                                        let parts: Vec<String> =
                                            mc.type_args.iter().map(|t| t.display_name()).collect();
                                        format!("[{}]", parts.join(", "))
                                    };
                                    md.push_str(&format!(
                                        "\n\nResolved call via Typed HIR: `{}.{}{} -> {}`",
                                        rty_str,
                                        mc.method_name,
                                        ta_str,
                                        mc.ret_ty.display_name()
                                    ));
                                }
                                return json!({ "contents": { "kind": "markdown", "value": md } });
                            }
                            let ta_str = if mc.type_args.is_empty() {
                                String::new()
                            } else {
                                let parts: Vec<String> =
                                    mc.type_args.iter().map(|t| t.display_name()).collect();
                                format!("[{}]", parts.join(", "))
                            };
                            return json!({
                                "contents": {
                                    "kind": "markdown",
                                    "value": format!(
                                        "```taut\n{}.{}{} -> {}\n```\n\nResolved method call via Typed HIR.",
                                        rty_str,
                                        mc.method_name,
                                        ta_str,
                                        mc.ret_ty.display_name()
                                    )
                                }
                            });
                        }
                    }
                }
                // 3. Receiver type member (`ctx.json_raw`, `b.doubled`, `wrap(21).describe`, `Op.Add`, `ir.Op.Add`)
                let recv_ty = tok
                    .dot_offset
                    .and_then(|doff| Self::semantic_receiver_type_before_dot(analyzed, &doc.text, doff))
                    .or_else(|| {
                        tok.qual_prefix.as_deref().and_then(|pref| {
                            Self::semantic_var_type(analyzed, &doc.text, line, ch, pref)
                                .or_else(|| infer_receiver_type_fallback(analyzed, &doc.text, pref))
                        })
                    });
                if let Some(rty) = &recv_ty {
                    if let Some(md) = format_member_hover(prog, rty, &tok.word, report)
                        .or_else(|| {
                            format_member_hover_enhanced(
                                prog,
                                active_fid,
                                tok.grand_prefix.as_deref(),
                                rty,
                                &tok.word,
                                report,
                            )
                        })
                    {
                        return json!({ "contents": { "kind": "markdown", "value": md } });
                    }
                }
                // 4. Fallback: in-scope package symbol or any impl method matching name
                if let Some(it) = resolve_unqualified_item(prog, raw_prog, active_fid, &tok.word) {
                    if let Some((actual, _)) = item_name_and_span(it) {
                        if let Some(md) = format_item_hover(prog, &layout, report, actual) {
                            return json!({ "contents": { "kind": "markdown", "value": md } });
                        }
                    }
                }
                for item in &prog.items {
                    if let Item::Impl(im) = item {
                        let target_name = im.target_ty.display_name();
                        for m in &im.methods {
                            if m.name == tok.word {
                                let md = format_fn_hover(Some(prog), m, Some(&target_name), report);
                                return json!({ "contents": { "kind": "markdown", "value": md } });
                            }
                        }
                    }
                }
            } else {
                // HIR-driven authoritative generic/direct call hover (`id[Int](x)`, overloaded `foo(...)`)
                if let (Some(an), Some(rep)) = (analyzed, report) {
                    let fid = an.active_file_id;
                    if let Some(gc) = rep
                        .semantic
                        .hir
                        .lookup_generic_call_at(fid, cursor_off)
                        .or_else(|| rep.semantic.hir.lookup_generic_call_at(0, cursor_off))
                    {
                        let matches_name = gc.callee_name == tok.word
                            || strip_pkg_mangle(&gc.callee_name) == tok.word
                            || gc.callee_name.ends_with(&format!("__{}", tok.word));
                        if matches_name && !gc.type_args.is_empty() {
                            if let Some(mut md) = format_item_hover(prog, &layout, report, &gc.callee_name) {
                                let parts: Vec<String> =
                                    gc.type_args.iter().map(|t| t.display_name()).collect();
                                md.push_str(&format!(
                                    "\n\nInstantiated via Typed HIR: `{}[{}] -> {}`",
                                    strip_pkg_mangle(&gc.callee_name),
                                    parts.join(", "),
                                    gc.ret_ty.display_name()
                                ));
                                return json!({ "contents": { "kind": "markdown", "value": md } });
                            }
                        }
                    }
                }
                // Imported namespace hover (`a64` in `a64.enc_add`)
                if let Some(md) = format_namespace_hover(prog, active_fid, &tok.word) {
                    return json!({ "contents": { "kind": "markdown", "value": md } });
                }
                // Unqualified symbol respecting D-26 package visibility
                if let Some(it) = resolve_unqualified_item(prog, raw_prog, active_fid, &tok.word) {
                    if let Some((actual, _)) = item_name_and_span(it) {
                        if let Some(md) = format_item_hover(prog, &layout, report, actual) {
                            return json!({ "contents": { "kind": "markdown", "value": md } });
                        }
                    }
                }
                // Bare enum variant hover (`Add` in `match op { Add => ... }`)
                if let Some((e, v)) = resolve_bare_enum_variant(prog, active_fid, &tok.word) {
                    return json!({
                        "contents": {
                            "kind": "markdown",
                            "value": format_enum_variant_hover(e, v)
                        }
                    });
                }
                // Canonical `std.prelude` declaration hover (`Eq`, `Ord`, `Hash`, `Display`, `Span`, `StateMachine`, ...)
                if !taut_syntax::prelude::program_has_no_prelude(prog)
                    && taut_syntax::prelude::prelude_item_by_name(&tok.word).is_some()
                {
                    let prelude_prog = taut_syntax::prelude::std_prelude_program();
                    if let Some(md) = format_item_hover(prelude_prog, &layout, None, &tok.word) {
                        return json!({ "contents": { "kind": "markdown", "value": md } });
                    }
                }
            }
        }

        // Subtype-dependent `refine_cast[T](x)` hover with statically resolved return type
        if tok.qual_prefix.is_none() && tok.word == "refine_cast" {
            if let Some(rep) = report {
                let line_start: usize = doc
                    .text
                    .split_inclusive('\n')
                    .take(line as usize)
                    .map(|s| s.len())
                    .sum();
                let line_end = line_start
                    + doc.text[line_start..]
                        .split('\n')
                        .next()
                        .map(|s| s.len())
                        .unwrap_or(0);
                let cursor_off = line_start + ch as usize;
                let active_fid = analyzed.map(|a| a.active_file_id).unwrap_or(0);
                if let Some((_, resolved_ty)) = rep
                    .refine_cast_types
                    .iter()
                    .filter_map(|(nid, ty)| {
                        let sp = rep.mir.node_spans.get(nid)?;
                        if (sp.file_id == active_fid || sp.file_id == 0)
                            && sp.start >= line_start
                            && sp.start <= line_end
                        {
                            Some((sp.start, ty))
                        } else {
                            None
                        }
                    })
                    .min_by_key(|(off, _)| (*off as isize - cursor_off as isize).abs())
                {
                    let md = format!(
                        "```taut\nrefine_cast -> {}\n```\n\nSubtype-dependent refinement cast statically resolved by `taut-verify` (L0 + Z3 SMT).",
                        resolved_ty
                    );
                    return json!({ "contents": { "kind": "markdown", "value": md } });
                }
            }
        }

        // Compiler-resolved local binding / parameter hover via SemanticIndex
        if tok.qual_prefix.is_none() && tok.dot_offset.is_none() {
            if let Some(vty) = Self::semantic_var_type(analyzed, &doc.text, line, ch, &tok.word) {
                return json!({
                    "contents": {
                        "kind": "markdown",
                        "value": format!("```taut\n{}: {}\n```\n\nLocal binding / parameter.", tok.word, vty)
                    }
                });
            }
        }

        // Builtin / primitive hover fallback
        if tok.qual_prefix.is_none() {
            if let Some(md) = builtin_hover(&tok.word) {
                return json!({
                    "contents": {
                        "kind": "markdown",
                        "value": md
                    }
                });
            }
        }

        Value::Null
    }

    pub(super) fn handle_definition(&self, params: &Value) -> Value {
        let Some((uri, line, ch)) = extract_text_doc_pos(params) else {
            return Value::Null;
        };
        let Some(doc) = self.docs.get(&uri) else {
            return Value::Null;
        };
        let Some(analyzed) = self.analysis.get(&uri) else {
            return Value::Null;
        };
        let Some(prog) = analyzed.full_program.as_ref().or(analyzed.raw_program.as_ref()) else {
            return Value::Null;
        };
        // Go-to-definition from `"proofs/lean4/Foo.lean#thm"` inside `@verify.lean(...)`
        // straight to `theorem thm` in `proofs/lean4/Foo.lean`!
        if let Some(loc) = super::lean_bridge::resolve_lean_attr_definition(
            prog,
            &doc.text,
            analyzed.active_file_id,
            line,
            ch,
        ) {
            return loc;
        }
        let on_bracket = doc
            .text
            .lines()
            .nth(line)
            .and_then(|ln| ln.chars().nth(ch))
            .is_some_and(|c| c == '[' || c == ']');
        let tok_opt = if on_bracket {
            None
        } else {
            word_at_position(&doc.text, line, ch)
        };
        let Some(tok) = tok_opt else {
            // HIR-driven go-to-definition on indexing brackets (`grid[k]` -> `Index::index`, `grid[k] = v` -> `IndexMut::index_set`)!
            if let Some(rep) = analyzed.report.as_ref() {
                let cursor_off = line_col_to_offset(&doc.text, line as usize, ch as usize);
                let fid = analyzed.active_file_id;
                let def_span_and_len = rep
                    .semantic
                    .hir
                    .lookup_index_assign_at(fid, cursor_off)
                    .or_else(|| rep.semantic.hir.lookup_index_assign_at(0, cursor_off))
                    .and_then(|a| match &a.kind {
                        taut_syntax::IndexAssignKind::UserImpl {
                            set_method_name,
                            set_method_def_span: Some(sp),
                            ..
                        } => Some((*sp, set_method_name.len())),
                        _ => None,
                    })
                    .or_else(|| {
                        rep.semantic
                            .hir
                            .lookup_index_op_at(fid, cursor_off)
                            .or_else(|| rep.semantic.hir.lookup_index_op_at(0, cursor_off))
                            .and_then(|o| match &o.kind {
                                taut_syntax::IndexTargetKind::UserImpl {
                                    method_name,
                                    method_def_span: Some(sp),
                                    ..
                                } => Some((*sp, method_name.len())),
                                _ => None,
                            })
                    });
                if let Some((span, name_len)) = def_span_and_len {
                    let target_uri = span_file_uri(prog, span, &uri);
                    let l0 = span.line.saturating_sub(1);
                    let c0 = span.col.saturating_sub(1);
                    return json!({
                        "uri": target_uri,
                        "range": {
                            "start": { "line": l0, "character": c0 },
                            "end": { "line": l0, "character": c0 + name_len }
                        }
                    });
                }
            }
            return Value::Null;
        };
        if tok.is_string_lit {
            return Value::Null;
        }

        // Declared attributes (`pub attr get(path Text)`, `@g.kernel`, `@http.route`) jump straight
        // to their exact defining `pub attr` declaration across files (even when aliased or shadowed)!
        if tok.is_attr {
            let exact_name = find_attr_at_position(prog, analyzed.active_file_id, line, ch)
                .map(|a| a.name.as_str())
                .unwrap_or(&tok.word);
            if let Some(ad) = find_attr_decl(prog, exact_name) {
                let target_uri = span_file_uri(prog, ad.span, &uri);
                let l0 = ad.span.line.saturating_sub(1);
                let c0 = ad.span.col.saturating_sub(1);
                let short_len = ad
                    .canonical()
                    .rsplit('.')
                    .next()
                    .unwrap_or(&ad.name)
                    .len()
                    .max(1);
                return json!({
                    "uri": target_uri,
                    "range": {
                        "start": { "line": l0, "character": c0 },
                        "end": { "line": l0, "character": c0 + short_len }
                    }
                });
            }
            return Value::Null;
        }

        let cursor_off = line_col_to_offset(&doc.text, line, ch);
        let active_fid = analyzed.active_file_id;
        let raw_prog = analyzed.raw_program.as_ref();

        // 0. `import pkg.sub [as alias]` / `import pkg.{Sym}` click-to-jump!
        if let Some(loc) = resolve_import_line_definition(
            doc.path.as_deref(),
            &uri,
            &doc.text,
            raw_prog,
            prog,
            active_fid,
            line,
            &tok.word,
        ) {
            return loc;
        }

        // 0b. Record literal / update / pattern field jump (`Point { x = 1 }` -> `FieldDecl`)
        if tok.dot_offset.is_none() && tok.qual_prefix.is_none() {
            if let Some((_, fdecl)) =
                resolve_record_lit_field(raw_prog, prog, active_fid, cursor_off, &tok.word)
            {
                let target_uri = span_file_uri(prog, fdecl.span, &uri);
                let range = span_to_lsp_range(
                    prog,
                    &uri,
                    &doc.text,
                    fdecl.span,
                    tok.word.encode_utf16().count(),
                );
                return json!({ "uri": target_uri, "range": range });
            }
        }

        let hir_def_span = analyzed.report.as_ref().and_then(|rep| {
            if tok.dot_offset.is_some() || tok.qual_prefix.is_some() {
                rep.semantic
                    .hir
                    .lookup_method_call_at(active_fid, cursor_off)
                    .or_else(|| rep.semantic.hir.lookup_method_call_at(0, cursor_off))
                    .filter(|mc| mc.method_name == tok.word)
                    .and_then(|mc| mc.method_def_span)
                    .or_else(|| {
                        if tok.qual_prefix.is_some() {
                            return None;
                        }
                        let dv = rep
                            .semantic
                            .hir
                            .lookup_dot_variant_at(active_fid, cursor_off)
                            .or_else(|| rep.semantic.hir.lookup_dot_variant_at(0, cursor_off))
                            .filter(|dv| dv.variant_name == tok.word)?;
                        prog.items.iter().find_map(|it| match it {
                            Item::Enum(e)
                                if e.name == dv.enum_name
                                    || strip_pkg_mangle(&e.name) == strip_pkg_mangle(&dv.enum_name) =>
                            {
                                e.variants
                                    .iter()
                                    .find(|v| v.name == dv.variant_name)
                                    .map(|v| v.span)
                            }
                            _ => None,
                        })
                    })
            } else {
                rep.semantic
                    .hir
                    .lookup_generic_call_at(active_fid, cursor_off)
                    .or_else(|| rep.semantic.hir.lookup_generic_call_at(0, cursor_off))
                    .filter(|gc| {
                        gc.callee_name == tok.word
                            || strip_pkg_mangle(&gc.callee_name) == tok.word
                            || gc.callee_name.ends_with(&format!("__{}", tok.word))
                    })
                    .and_then(|gc| gc.callee_def_span)
            }
        });

        let found_span = if tok.dot_offset.is_some() || tok.qual_prefix.is_some() {
            // 1. D-26 package-qualified lookup (`a64.enc_add`, `ir.KirModule`, `collections.sort`)
            let pkg_span = tok.qual_prefix.as_deref().and_then(|pref| {
                resolve_qualified_item(prog, active_fid, cursor_off, pref, &tok.word)
                    .and_then(|it| item_name_and_span(it).map(|(_, sp)| sp))
            });
            pkg_span
                .or(hir_def_span)
                .or_else(|| {
                    let recv_ty = tok
                        .dot_offset
                        .and_then(|doff| Self::semantic_receiver_type_before_dot(Some(analyzed), &doc.text, doff))
                        .or_else(|| {
                            tok.qual_prefix.as_deref().and_then(|pref| {
                                Self::semantic_var_type(Some(analyzed), &doc.text, line, ch, pref)
                                    .or_else(|| {
                                        infer_receiver_type_fallback(Some(analyzed), &doc.text, pref)
                                    })
                            })
                        });
                    recv_ty.as_deref().and_then(|rty| {
                        resolve_member_span_enhanced(
                            prog,
                            active_fid,
                            tok.grand_prefix.as_deref(),
                            rty,
                            &tok.word,
                        )
                        .or_else(|| find_member_span(prog, rty, &tok.word))
                    })
                })
                .or_else(|| find_any_impl_method_span(prog, &tok.word))
                .or_else(|| {
                    resolve_unqualified_item(prog, raw_prog, active_fid, &tok.word)
                        .and_then(|it| item_name_and_span(it).map(|(_, sp)| sp))
                })
                .or_else(|| find_top_level_item_span(prog, &tok.word))
        } else {
            // Unqualified symbol:
            // 1. Enclosing local/parameter binding definition (SemanticIndex, then AST fallback)
            // 2. HIR-resolved direct/generic call
            // 3. In-scope top-level item (own package -> selective -> wildcard -> fallback)
            // 4. Bare enum variant (`Add`, `Some`, `Ok`, ...)
            // 5. Imported namespace alias itself (`a64` in `a64.enc_add`) -> package primary file!
            let local_or_item = Self::semantic_binding_def(Some(analyzed), &doc.text, line, ch, &tok.word)
                .map(|d| d.def_span)
                .or(hir_def_span)
                .or_else(|| {
                    resolve_unqualified_item(prog, raw_prog, active_fid, &tok.word)
                        .and_then(|it| item_name_and_span(it).map(|(_, sp)| sp))
                })
                .or_else(|| resolve_local_ast_fallback(raw_prog, cursor_off, &tok.word))
                .or_else(|| {
                    resolve_bare_enum_variant(prog, active_fid, &tok.word).map(|(_, v)| v.span)
                })
                .or_else(|| find_top_level_item_span(prog, &tok.word));
            if local_or_item.is_none() {
                if let Some(ns_loc) = resolve_namespace_location(prog, active_fid, &tok.word) {
                    return ns_loc;
                }
                if !taut_syntax::prelude::program_has_no_prelude(prog)
                    && let Some(pspan) = taut_syntax::prelude::prelude_item_span(&tok.word)
                {
                    let start_dir = uri_to_path(&uri)
                        .and_then(|p| p.parent().map(|d| d.to_path_buf()))
                        .or_else(|| self.workspace_roots.first().cloned())
                        .or_else(|| std::env::current_dir().ok());
                    let prelude_path = start_dir
                        .as_deref()
                        .and_then(taut_pkg::discover_std_root)
                        .or_else(|| {
                            std::env::current_dir()
                                .ok()
                                .and_then(|d| taut_pkg::discover_std_root(&d))
                        })
                        .map(|sr| sr.join("prelude").join("prelude.taut"))
                        .filter(|p| p.is_file())
                        .unwrap_or_else(|| std::path::PathBuf::from("std/prelude/prelude.taut"));
                    let l0 = pspan.line.saturating_sub(1);
                    let c0 = pspan.col.saturating_sub(1) as u32;
                    let len_u16 = tok.word.encode_utf16().count().max(1) as u32;
                    return json!({
                        "uri": path_to_uri(&prelude_path),
                        "range": {
                            "start": { "line": l0, "character": c0 },
                            "end": { "line": l0, "character": c0 + len_u16 }
                        }
                    });
                }
            }
            local_or_item
        };

        if let Some(span) = found_span {
            let target_uri = span_file_uri(prog, span, &uri);
            let range = span_to_lsp_range(
                prog,
                &uri,
                &doc.text,
                span,
                tok.word.encode_utf16().count(),
            );
            return json!({
                "uri": target_uri,
                "range": range
            });
        }

        Value::Null
    }

    pub(super) fn handle_completion(&self, params: &Value) -> Value {
        let Some((uri, line, ch)) = extract_text_doc_pos(params) else {
            return json!([]);
        };
        let Some(doc) = self.docs.get(&uri) else {
            return json!([]);
        };

        let analyzed = self.analysis.get(&uri);
        let prog = analyzed.and_then(|a| a.full_program.as_ref().or(a.raw_program.as_ref()));
        let raw_prog = analyzed.and_then(|a| a.raw_program.as_ref());

        let line_prefix = line_prefix_before_cursor(&doc.text, line, ch);
        let mut items: Vec<Value> = Vec::new();
        let mut seen: BTreeSet<String> = BTreeSet::new();

        // 1. Attribute completion after `@` or `@mod.` (supports aliased & imported domain modules!)
        if let Some((_, raw_tail)) = line_prefix.rsplit_once('@') {
            if raw_tail
                .chars()
                .all(|c| c.is_alphanumeric() || c == '_' || c == '.')
            {
                let active_fid = analyzed.map(|a| a.active_file_id).unwrap_or(0);
                // Map imported namespace alias -> dotted module path (e.g. `g -> taut_nn.gpu`, `http -> demo.acme.http`)
                let mut ns_to_mod: BTreeMap<String, String> = BTreeMap::new();
                let mut direct_mod_paths: Vec<String> = Vec::new();
                if let Some(rp) = raw_prog {
                    for it in &rp.items {
                        if let Item::Import { path, alias, kind, .. } = it {
                            match kind {
                                Some(taut_syntax::ImportKind::Package(segs)) => {
                                    let dotted = segs.join(".");
                                    let ns = alias
                                        .clone()
                                        .unwrap_or_else(|| segs.last().cloned().unwrap_or_default());
                                    if !ns.is_empty() {
                                        ns_to_mod.insert(ns, dotted.clone());
                                    }
                                    if alias.is_none() && segs.len() > 1 {
                                        ns_to_mod.insert(dotted, segs.join("."));
                                    }
                                }
                                Some(taut_syntax::ImportKind::Glob(segs))
                                | Some(taut_syntax::ImportKind::Selective { segments: segs, .. }) => {
                                    direct_mod_paths.push(segs.join("."));
                                }
                                _ => {
                                    let ns = alias.clone().unwrap_or_else(|| {
                                        path.rsplit('.').next().unwrap_or("").to_string()
                                    });
                                    if !ns.is_empty() {
                                        ns_to_mod.insert(ns, path.clone());
                                    }
                                }
                            }
                        }
                    }
                }

                // Helper: determine whether `a` belongs to module path `mod_path`
                let attr_belongs_to_mod = |a: &AttrDecl, mod_path: &str| -> bool {
                    let canon = a.canonical();
                    let mod_prefix = format!("{}.", mod_path);
                    if canon.starts_with(&mod_prefix) {
                        return true;
                    }
                    // Builtin-aliased stdlib domains (`taut_nn.gpu` / `taut_gpu.attr` -> `gpu.*`, etc.)
                    let domain_tag = match mod_path {
                        "taut_nn.gpu" | "std.gpu" | "taut_gpu.attr" | "taut_gpu.metal.gpu" | "taut_gpu.vulkan.gpu" => Some("gpu."),
                        "std.mem" | "std.mem.mem" => Some("mem."),
                        "std.ffi" | "std.ffi.ffi" => Some("ffi."),
                        "std.verify" | "std.verify.verify" => Some("verify."),
                        "std.evolve" | "taut_evolve.evolve" => Some("evolve."),
                        "std.lock" | "std.lock.lock" => Some("lock."),
                        "std.sync" | "std.sync.topology" => Some("sync."),
                        "std.web" | "taut_web" => Some("web."),
                        "std.db" | "taut_db.ddl" => Some("db."),
                        _ => None,
                    };
                    if let Some(pref) = domain_tag {
                        if canon.starts_with(pref) {
                            return true;
                        }
                    }
                    // Fallback: match source file path suffix (`acme/http.taut` for `demo.acme.http`)
                    if let Some(sf) = prog.and_then(|p| p.source_files.get(a.span.file_id as usize)) {
                        let norm = sf.replace('\\', "/");
                        let rel_taut = format!("/{}.taut", mod_path.replace('.', "/"));
                        let rel_dir = format!("/{}/", mod_path.replace('.', "/"));
                        if norm.ends_with(&rel_taut) || norm.contains(&rel_dir) {
                            return true;
                        }
                        // Also allow package-root relative path (strip first pkg segment, e.g. `demo.acme.http` -> `/acme/http/`)
                        if let Some((_, rest)) = mod_path.split_once('.') {
                            let sub_taut = format!("/{}.taut", rest.replace('.', "/"));
                            let sub_dir = format!("/{}/", rest.replace('.', "/"));
                            if norm.ends_with(&sub_taut) || norm.contains(&sub_dir) {
                                return true;
                            }
                        }
                    }
                    false
                };

                // Case 1a: Module-qualified completion after `@ns.` (e.g. `@g.`, `@http.`, `@lock.`)
                if let Some((ns_part, _member_partial)) = raw_tail.rsplit_once('.') {
                    if let (Some(prog), Some(mod_path)) = (prog, ns_to_mod.get(ns_part)) {
                        for it in &prog.items {
                            if let Item::AttrDecl(a) = it {
                                if a.is_pub && attr_belongs_to_mod(a, mod_path) {
                                    let short = a
                                        .canonical()
                                        .rsplit('.')
                                        .next()
                                        .unwrap_or(&a.name)
                                        .to_string();
                                    if seen.insert(short.clone()) {
                                        items.push(json!({
                                            "label": short,
                                            "kind": 14,
                                            "detail": format_attr_decl_sig(a),
                                            "documentation": {
                                                "kind": "markdown",
                                                "value": format_attr_decl_hover(a)
                                            }
                                        }));
                                    }
                                }
                            }
                        }
                    }
                    if ns_part == "comptime" && seen.insert("check".to_string()) {
                        items.push(json!({
                            "label": "check",
                            "kind": 14,
                            "detail": "@comptime.check — Compile-time static verifier hook"
                        }));
                    }
                    return json!(items);
                }

                // Case 1b: Bare `@` or `@prefix` completion: local attrs, imported `@ns.member` attrs, and core attrs
                if let Some(prog) = prog {
                    for it in &prog.items {
                        if let Item::AttrDecl(a) = it {
                            let short = a
                                .canonical()
                                .rsplit('.')
                                .next()
                                .unwrap_or(&a.name)
                                .to_string();
                            // Locally defined in this file -> bare `@short`
                            if a.span.file_id == active_fid {
                                if seen.insert(short.clone()) {
                                    items.push(json!({
                                        "label": short,
                                        "kind": 14,
                                        "detail": format_attr_decl_sig(a)
                                    }));
                                }
                            }
                            // Imported via `import mod as ns` -> `@ns.short`
                            if a.is_pub {
                                for (ns, mod_path) in &ns_to_mod {
                                    if !ns.contains('.') && attr_belongs_to_mod(a, mod_path) {
                                        let label = format!("{}.{}", ns, short);
                                        if seen.insert(label.clone()) {
                                            items.push(json!({
                                                "label": label,
                                                "kind": 14,
                                                "detail": format_attr_decl_sig(a)
                                            }));
                                        }
                                    }
                                }
                                for mp in &direct_mod_paths {
                                    if attr_belongs_to_mod(a, mp) && seen.insert(short.clone()) {
                                        items.push(json!({
                                            "label": short.clone(),
                                            "kind": 14,
                                            "detail": format_attr_decl_sig(a)
                                        }));
                                    }
                                }
                            }
                        }
                    }
                }
                // Always suggest core unprefixed language attributes (no import required)
                for (attr, detail) in [
                    ("test", "Unit test function discovered by `taut test`"),
                    ("bench", "Benchmark function discovered by `taut bench`"),
                    ("allow(redundant_check)", "Suppress opt-in compiler lint warnings (`W0451`, `W0455`, `W0463`, `W0465`)"),
                    ("deny(wildcard_match)", "Forbid catch-all `_` wildcard arms in `match` expressions (`E0302`)"),
                    ("must_use", "Require callers to consume or explicitly `discard` return value"),
                    ("linear", "Must-consume linear resource handle (compile-time leak/use-after-free check)"),
                    ("derive(Eq, Hash, Serialize, Deserialize)", "Compile-time trait derivation"),
                    ("derive_impl(Trait)", "Register a pure-Taut compile-time trait derive generator"),
                    ("comptime.check", "Register a pure-Taut compile-time static verification hook"),
                    ("cfg(os = \"macos\")", "Conditional compilation attribute"),
                    ("inline(always)", "Inline optimization hint"),
                    ("cold", "Cold-path optimization hint"),
                    ("codegen.musttail", "Guaranteed tail-call dispatch (`musttail call` / `tailcall`)"),
                    ("doc(\"...\")", "Documentation / JSON Schema description metadata"),
                ] {
                    let key = attr.split('(').next().unwrap_or(attr);
                    if seen.insert(key.to_string()) {
                        items.push(json!({
                            "label": attr,
                            "kind": 14,
                            "detail": detail
                        }));
                    }
                }
                return json!(items);
            }
        }

        // 2. Member / package completion after `.` (supports both `ident.` and chained `expr.`)
        if let Some(dot_idx) = line_prefix.rfind('.') {
            let after_dot = &line_prefix[dot_idx + 1..];
            if after_dot.chars().all(|c| c.is_alphanumeric() || c == '_') {
                let before_dot = &line_prefix[..dot_idx];
                let is_opt_chain = before_dot.ends_with("??");
                let before_op = before_dot.strip_suffix("??").unwrap_or(before_dot);
                let receiver_ident: String = before_op
                    .chars()
                    .rev()
                    .take_while(|c| c.is_alphanumeric() || *c == '_')
                    .collect::<String>()
                    .chars()
                    .rev()
                    .collect();
                let dot_byte_off = line_start_offset(&doc.text, line)
                    + dot_idx.saturating_sub(if is_opt_chain { 2 } else { 0 });
                let expr_recv_ty =
                    Self::semantic_receiver_type_before_dot(analyzed, &doc.text, dot_byte_off);

                if expr_recv_ty.is_some() || !receiver_ident.is_empty() {
                    if let Some(prog) = prog {
                        if !receiver_ident.is_empty() {
                            // 2a. Check if `receiver_ident` is a package namespace alias from raw imports
                            let mut pkg_aliases = BTreeSet::new();
                            if let Some(rp) = raw_prog {
                                for it in &rp.items {
                                    if let Item::Import { path, alias, kind, .. } = it {
                                        let ns = alias.clone().unwrap_or_else(|| {
                                            if let Some(taut_syntax::ImportKind::Package(segs)) = kind {
                                                segs.last().cloned().unwrap_or_default()
                                            } else {
                                                path.rsplit('.').next().unwrap_or("").to_string()
                                            }
                                        });
                                        if !ns.is_empty() {
                                            pkg_aliases.insert(ns);
                                        }
                                    }
                                }
                            }

                            if pkg_aliases.contains(&receiver_ident) {
                                let active_fid = analyzed.map(|a| a.active_file_id).unwrap_or(0);
                                let allowed_pids: Option<&[u32]> = prog
                                    .file_visibility
                                    .get(active_fid as usize)
                                    .and_then(|vis| vis.imported_namespaces.get(&receiver_ident))
                                    .map(|(pids, _)| pids.as_slice());
                                let prefix_mangled = format!("{}__", receiver_ident);
                                for it in &prog.items {
                                    if let Some((name, kind_num, detail)) = item_completion_info(it) {
                                        if let Some(pids) = allowed_pids {
                                            let in_pkg = item_name_and_span(it)
                                                .and_then(|(_, sp)| item_pkg_id(prog, sp))
                                                .is_some_and(|p| pids.contains(&p));
                                            if in_pkg && is_item_pub(it) {
                                                let short = strip_pkg_mangle(&name).to_string();
                                                if seen.insert(short.clone()) {
                                                    items.push(json!({
                                                        "label": short,
                                                        "kind": kind_num,
                                                        "detail": detail
                                                    }));
                                                }
                                            }
                                        } else if let Some(short) = name.strip_prefix(&prefix_mangled) {
                                            if seen.insert(short.to_string()) {
                                                items.push(json!({
                                                    "label": short,
                                                    "kind": kind_num,
                                                    "detail": detail
                                                }));
                                            }
                                        } else if is_item_pub(it) && seen.insert(name.clone()) {
                                            items.push(json!({
                                                "label": name,
                                                "kind": kind_num,
                                                "detail": detail
                                            }));
                                        }
                                    }
                                }
                            }

                            // 2b. Check if `receiver_ident` is a type name (enum variants / assoc methods)
                            for it in &prog.items {
                                match it {
                                    Item::Enum(e) if e.name == receiver_ident => {
                                        for v in &e.variants {
                                            if seen.insert(v.name.clone()) {
                                                items.push(json!({
                                                    "label": v.name,
                                                    "kind": 20,
                                                    "detail": format!("enum variant of {}", e.name)
                                                }));
                                            }
                                        }
                                    }
                                    Item::Impl(im) if im.target_ty.display_name() == receiver_ident => {
                                        for m in &im.methods {
                                            if seen.insert(m.name.clone()) {
                                                items.push(json!({
                                                    "label": m.name,
                                                    "kind": 2,
                                                    "detail": format_fn_sig(m)
                                                }));
                                            }
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }

                        // 2c. Resolve chained expression or local variable/parameter receiver type
                        // authoritatively via SemanticIndex, falling back to text heuristics only if unavailable.
                        let resolved_recv_ty = expr_recv_ty.or_else(|| {
                            if receiver_ident.is_empty() {
                                None
                            } else {
                                Self::semantic_var_type(analyzed, &doc.text, line, ch, &receiver_ident)
                                    .or_else(|| {
                                        infer_receiver_type_fallback(
                                            analyzed,
                                            &doc.text,
                                            &receiver_ident,
                                        )
                                    })
                            }
                        });
                        let resolved_recv_ty = resolved_recv_ty.map(|ty| {
                            if is_opt_chain {
                                ty.trim()
                                    .strip_prefix("Option[")
                                    .and_then(|s| s.strip_suffix(']'))
                                    .map(|inner| inner.trim().to_string())
                                    .unwrap_or(ty)
                            } else {
                                ty
                            }
                        });
                        if let Some(var_ty) = resolved_recv_ty {
                            let var_base = type_head_base(&var_ty);
                            for it in &prog.items {
                                match it {
                                    Item::Record(r) if r.name == var_base => {
                                        for f in &r.fields {
                                            if seen.insert(f.name.clone()) {
                                                items.push(json!({
                                                    "label": f.name,
                                                    "kind": 5,
                                                    "detail": f.ty.display_name()
                                                }));
                                            }
                                        }
                                    }
                                    Item::Bitfield(b) if b.name == var_base => {
                                        for f in &b.fields {
                                            if seen.insert(f.name.clone()) {
                                                items.push(json!({
                                                    "label": f.name,
                                                    "kind": 5,
                                                    "detail": format!("{} bit(s)", f.bits)
                                                }));
                                            }
                                        }
                                        if seen.insert("raw".into()) {
                                            items.push(json!({
                                                "label": "raw",
                                                "kind": 2,
                                                "detail": format!("fn raw(self) {}", b.backing_ty.display_name())
                                            }));
                                        }
                                    }
                                    Item::Union(u) if u.name == var_base => {
                                        for f in &u.fields {
                                            if seen.insert(f.name.clone()) {
                                                items.push(json!({
                                                    "label": f.name,
                                                    "kind": 5,
                                                    "detail": f.ty.display_name()
                                                }));
                                            }
                                        }
                                    }
                                    Item::Impl(im) if impl_matches_receiver_type(im, &var_ty) => {
                                        for m in &im.methods {
                                            if seen.insert(m.name.clone()) {
                                                items.push(json!({
                                                    "label": m.name,
                                                    "kind": 2,
                                                    "detail": format_fn_sig(m)
                                                }));
                                            }
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                        if receiver_ident == "type"
                            && before_dot.trim_end().ends_with(".type")
                        {
                            for (lbl, kind_num, det) in [
                                ("size", 5, "comptime Int — byte size of type"),
                                ("align", 5, "comptime Int — alignment in bytes"),
                                ("name", 5, "comptime Text — canonical type name"),
                                ("offset_of", 2, "comptime fn offset_of(field) Int"),
                            ] {
                                if seen.insert(lbl.into()) {
                                    items.push(json!({
                                        "label": lbl,
                                        "kind": kind_num,
                                        "detail": det,
                                    }));
                                }
                            }
                        }
                    }
                    return json!(items);
                }
            }
        }

        // 3. General identifier completion: in-scope items + keywords + primitive/SIMD types
        if let Some(prog) = prog {
            for it in &prog.items {
                if let Some((name, kind_num, detail)) = item_completion_info(it) {
                    if !name.starts_with("__") && seen.insert(name.clone()) {
                        items.push(json!({
                            "label": name,
                            "kind": kind_num,
                            "detail": detail
                        }));
                    }
                }
            }
        }

        for kw in taut_syntax::lang_inventory::CORE_KEYWORDS
            .iter()
            .chain(taut_syntax::lang_inventory::CONTEXTUAL_KEYWORDS.iter())
            .chain(taut_syntax::lang_inventory::GHOST_KEYWORDS.iter())
            .copied()
        {
            if seen.insert(kw.into()) {
                items.push(json!({ "label": kw, "kind": 14, "detail": "keyword" }));
            }
        }

        for ty in taut_syntax::lang_inventory::BUILTIN_TYPES {
            if seen.insert((*ty).into()) {
                items.push(json!({ "label": ty, "kind": 22, "detail": "built-in type" }));
            }
        }

        json!(items)
    }

    pub(super) fn handle_document_symbol(&self, params: &Value) -> Value {
        let Some(uri) = params
            .get("textDocument")
            .and_then(|t| t.get("uri"))
            .and_then(|u| u.as_str())
        else {
            return json!([]);
        };
        let Some(analyzed) = self.analysis.get(uri) else {
            return json!([]);
        };
        let Some(prog) = analyzed.raw_program.as_ref().or(analyzed.full_program.as_ref()) else {
            return json!([]);
        };

        let mut syms = Vec::new();
        for item in &prog.items {
            match item {
                Item::Fn(f) => {
                    syms.push(make_doc_symbol(&f.name, 12, f.span, format_fn_sig(f), vec![]));
                }
                Item::ExternFn(ef) => {
                    syms.push(make_doc_symbol(
                        &ef.name,
                        12,
                        ef.span,
                        format!("extern \"C\" fn {}", ef.name),
                        vec![],
                    ));
                }
                Item::Record(r) => {
                    let children: Vec<Value> = r
                        .fields
                        .iter()
                        .map(|f| make_doc_symbol(&f.name, 8, f.span, f.ty.display_name(), vec![]))
                        .collect();
                    syms.push(make_doc_symbol(&r.name, 23, r.span, "record".into(), children));
                }
                Item::Union(u) => {
                    let children: Vec<Value> = u
                        .fields
                        .iter()
                        .map(|f| make_doc_symbol(&f.name, 8, f.span, f.ty.display_name(), vec![]))
                        .collect();
                    syms.push(make_doc_symbol(&u.name, 23, u.span, "union".into(), children));
                }
                Item::Bitfield(b) => {
                    let children: Vec<Value> = b
                        .fields
                        .iter()
                        .map(|f| {
                            make_doc_symbol(&f.name, 8, f.span, format!("{} bits", f.bits), vec![])
                        })
                        .collect();
                    syms.push(make_doc_symbol(
                        &b.name,
                        23,
                        b.span,
                        format!("bitfield({})", b.backing_ty.display_name()),
                        children,
                    ));
                }
                Item::Enum(e) => {
                    let children: Vec<Value> = e
                        .variants
                        .iter()
                        .map(|v| make_doc_symbol(&v.name, 22, v.span, "variant".into(), vec![]))
                        .collect();
                    syms.push(make_doc_symbol(&e.name, 10, e.span, "enum".into(), children));
                }
                Item::Interface(i) => {
                    let children: Vec<Value> = i
                        .methods
                        .iter()
                        .map(|m| make_doc_symbol(&m.name, 6, m.span, format_iface_method_sig(m), vec![]))
                        .collect();
                    syms.push(make_doc_symbol(&i.name, 11, i.span, "trait".into(), children));
                }
                Item::Impl(im) => {
                    let label = if let Some(iface) = &im.interface {
                        format!("impl {} for {}", iface.display_name(), im.target_ty.display_name())
                    } else {
                        format!("impl {}", im.target_ty.display_name())
                    };
                    let children: Vec<Value> = im
                        .methods
                        .iter()
                        .map(|m| make_doc_symbol(&m.name, 6, m.span, format_fn_sig(m), vec![]))
                        .collect();
                    syms.push(make_doc_symbol(&label, 5, im.span, "impl".into(), children));
                }
                Item::TypeAlias(ta) => {
                    let kw = if ta.is_distinct { "type" } else { "alias" };
                    syms.push(make_doc_symbol(
                        &ta.name,
                        26,
                        ta.span,
                        format!("{} = {}", kw, ta.base.display_name()),
                        vec![],
                    ));
                }
                Item::Const(c) => {
                    syms.push(make_doc_symbol(
                        &c.name,
                        14,
                        c.span,
                        c.ty.display_name(),
                        vec![],
                    ));
                }
                Item::Macro(m) => {
                    syms.push(make_doc_symbol(&m.name, 12, m.span, "macro".into(), vec![]));
                }
                Item::AttrDecl(a) => {
                    syms.push(make_doc_symbol(
                        &format!("@{}", a.name),
                        14,
                        a.span,
                        format_attr_decl_sig(a),
                        vec![],
                    ));
                }
                _ => {}
            }
        }
        json!(syms)
    }


    pub(super) fn handle_document_highlight(&self, params: &Value) -> Value {
        let Some(uri) = params.pointer("/textDocument/uri").and_then(|v| v.as_str()) else {
            return json!([]);
        };
        let Some(doc) = self.docs.get(uri) else {
            return json!([]);
        };
        let line = params.pointer("/position/line").and_then(|v| v.as_u64()).unwrap_or(0) as usize;
        let col = params.pointer("/position/character").and_then(|v| v.as_u64()).unwrap_or(0) as usize;
        let Some(tok) = word_at_position(&doc.text, line, col) else {
            return json!([]);
        };
        let word = tok.word;
        let is_ident_byte = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
        let mut out = Vec::new();
        for (ln_idx, ln_str) in doc.text.lines().enumerate() {
            let bytes = ln_str.as_bytes();
            let wbytes = word.as_bytes();
            if wbytes.is_empty() || bytes.len() < wbytes.len() {
                continue;
            }
            let mut i = 0;
            while i + wbytes.len() <= bytes.len() {
                if &bytes[i..i + wbytes.len()] == wbytes {
                    let prev_ok = i == 0 || !is_ident_byte(bytes[i - 1]);
                    let next_ok = i + wbytes.len() == bytes.len()
                        || !is_ident_byte(bytes[i + wbytes.len()]);
                    if prev_ok && next_ok {
                        out.push(json!({
                            "range": {
                                "start": { "line": ln_idx, "character": i },
                                "end": { "line": ln_idx, "character": i + wbytes.len() }
                            },
                            "kind": 1
                        }));
                        i += wbytes.len();
                        continue;
                    }
                }
                i += 1;
            }
        }
        json!(out)
    }

    pub(super) fn handle_folding_range(&self, params: &Value) -> Value {
        let Some(uri) = params.pointer("/textDocument/uri").and_then(|v| v.as_str()) else {
            return json!([]);
        };
        let Some(doc) = self.docs.get(uri) else {
            return json!([]);
        };
        let mut ranges = Vec::new();
        let mut brace_stack: Vec<usize> = Vec::new();
        let mut in_str = false;
        let mut escaped = false;
        for (ln_idx, line) in doc.text.lines().enumerate() {
            let bytes = line.as_bytes();
            let mut i = 0;
            while i < bytes.len() {
                let b = bytes[i];
                if in_str {
                    if escaped {
                        escaped = false;
                    } else if b == b'\\' {
                        escaped = true;
                    } else if b == b'"' {
                        in_str = false;
                    }
                    i += 1;
                    continue;
                }
                if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
                    break;
                }
                if b == b'"' {
                    in_str = true;
                } else if b == b'{' {
                    brace_stack.push(ln_idx);
                } else if b == b'}' {
                    if let Some(start_ln) = brace_stack.pop() {
                        if ln_idx > start_ln {
                            ranges.push(json!({
                                "startLine": start_ln,
                                "endLine": ln_idx,
                                "kind": "region"
                            }));
                        }
                    }
                }
                i += 1;
            }
        }
        ranges.sort_by_key(|r| r["startLine"].as_u64().unwrap_or(0));
        json!(ranges)
    }


    pub(super) fn handle_references(&self, params: &Value) -> Value {
        let Some((uri, line, ch)) = extract_text_doc_pos(params) else {
            return json!([]);
        };
        let Some(doc) = self.docs.get(&uri) else {
            return json!([]);
        };
        let Some(tok) = word_at_position(&doc.text, line, ch) else {
            return json!([]);
        };
        if tok.dot_offset.is_none() && tok.qual_prefix.is_none() {
            if let Some(scoped) = Self::scoped_local_occurrences(
                self.analysis.get(&uri),
                &doc.text,
                line,
                ch,
                &tok.word,
            ) {
                let locs: Vec<Value> = scoped
                    .into_iter()
                    .map(|(l, start_col, end_col)| {
                        json!({
                            "uri": uri,
                            "range": {
                                "start": { "line": l, "character": start_col },
                                "end": { "line": l, "character": end_col }
                            }
                        })
                    })
                    .collect();
                return json!(locs);
            }
        }
        let mut locs: Vec<Value> = Vec::new();
        for (doc_uri, text) in self.workspace_documents() {
            for (l, start_col, end_col) in find_word_occurrences(&text, &tok.word) {
                locs.push(json!({
                    "uri": doc_uri,
                    "range": {
                        "start": { "line": l, "character": start_col },
                        "end": { "line": l, "character": end_col }
                    }
                }));
            }
        }
        json!(locs)
    }

    pub(super) fn handle_rename(&self, params: &Value) -> Value {
        let Some((uri, line, ch)) = extract_text_doc_pos(params) else {
            return Value::Null;
        };
        let Some(new_name) = params.get("newName").and_then(|v| v.as_str()) else {
            return Value::Null;
        };
        let Some(doc) = self.docs.get(&uri) else {
            return Value::Null;
        };
        let Some(tok) = word_at_position(&doc.text, line, ch) else {
            return Value::Null;
        };
        if tok.dot_offset.is_none() && tok.qual_prefix.is_none() {
            if let Some(scoped) = Self::scoped_local_occurrences(
                self.analysis.get(&uri),
                &doc.text,
                line,
                ch,
                &tok.word,
            ) {
                let edits: Vec<Value> = scoped
                    .into_iter()
                    .map(|(l, start_col, end_col)| {
                        json!({
                            "range": {
                                "start": { "line": l, "character": start_col },
                                "end": { "line": l, "character": end_col }
                            },
                            "newText": new_name
                        })
                    })
                    .collect();
                let mut changes = serde_json::Map::new();
                changes.insert(uri, Value::Array(edits));
                return json!({ "changes": Value::Object(changes) });
            }
        }
        let mut changes = serde_json::Map::new();
        for (doc_uri, text) in self.workspace_documents() {
            let edits: Vec<Value> = find_word_occurrences(&text, &tok.word)
                .into_iter()
                .map(|(l, start_col, end_col)| {
                    json!({
                        "range": {
                            "start": { "line": l, "character": start_col },
                            "end": { "line": l, "character": end_col }
                        },
                        "newText": new_name
                    })
                })
                .collect();
            if !edits.is_empty() {
                changes.insert(doc_uri, Value::Array(edits));
            }
        }
        json!({ "changes": Value::Object(changes) })
    }

    pub(super) fn handle_implementation(&self, params: &Value) -> Value {
        let Some((uri, line, ch)) = extract_text_doc_pos(params) else {
            return json!([]);
        };
        let Some(doc) = self.docs.get(&uri) else {
            return json!([]);
        };
        let Some(tok) = word_at_position(&doc.text, line, ch) else {
            return json!([]);
        };
        let target = &tok.word;
        let mut locs: Vec<Value> = Vec::new();
        for (doc_uri, text) in self.workspace_documents() {
            let Ok(prog) = parse_with_file_id(&text, 0) else {
                continue;
            };
            for item in &prog.items {
                if let Item::Impl(imp) = item {
                    let iface_matches = imp.interface.as_ref().is_some_and(|i| {
                        let dn = i.display_name();
                        let base = dn.split('[').next().unwrap_or(&dn);
                        let short = base.rsplit('.').next().unwrap_or(base);
                        short == target || base == target
                    });
                    let target_matches = {
                        let dn = imp.target_ty.display_name();
                        let base = dn.split('[').next().unwrap_or(&dn);
                        let short = base.rsplit('.').next().unwrap_or(base);
                        short == target || base == target
                    };
                    if iface_matches || target_matches {
                        let l0 = imp.span.line.saturating_sub(1);
                        let c0 = imp.span.col.saturating_sub(1);
                        locs.push(json!({
                            "uri": doc_uri,
                            "range": {
                                "start": { "line": l0, "character": c0 },
                                "end": { "line": l0, "character": c0 + 4 }
                            }
                        }));
                    }
                }
            }
        }
        json!(locs)
    }

    pub(super) fn make_call_hierarchy_item(uri: &str, name: &str, span: Span, detail: &str) -> Value {
        let l0 = span.line.saturating_sub(1);
        let c0 = span.col.saturating_sub(1);
        let range = json!({
            "start": { "line": l0, "character": c0 },
            "end": { "line": l0, "character": c0 + name.len() }
        });
        json!({
            "name": name,
            "kind": 12,
            "detail": detail,
            "uri": uri,
            "range": range,
            "selectionRange": range,
            "data": { "name": name, "uri": uri }
        })
    }

    pub(super) fn handle_prepare_call_hierarchy(&self, params: &Value) -> Value {
        let Some((uri, line, ch)) = extract_text_doc_pos(params) else {
            return json!([]);
        };
        let Some(doc) = self.docs.get(&uri) else {
            return json!([]);
        };
        let Some(tok) = word_at_position(&doc.text, line, ch) else {
            return json!([]);
        };
        let target = &tok.word;
        for (doc_uri, text) in self.workspace_documents() {
            let Ok(prog) = parse_with_file_id(&text, 0) else {
                continue;
            };
            for item in &prog.items {
                match item {
                    Item::Fn(f) if f.name == *target => {
                        return json!([Self::make_call_hierarchy_item(&doc_uri, &f.name, f.span, "fn")]);
                    }
                    Item::Impl(imp) => {
                        for m in &imp.methods {
                            if m.name == *target {
                                let detail = format!("impl {}", imp.target_ty.display_name());
                                return json!([Self::make_call_hierarchy_item(&doc_uri, &m.name, m.span, &detail)]);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        json!([])
    }

    pub(super) fn handle_call_hierarchy_incoming(&self, params: &Value) -> Value {
        let Some(target_name) = params
            .get("item")
            .and_then(|it| it.get("name"))
            .and_then(|n| n.as_str())
        else {
            return json!([]);
        };
        let mut incoming = Vec::new();
        for (doc_uri, text) in self.workspace_documents() {
            let Ok(prog) = parse_with_file_id(&text, 0) else {
                continue;
            };
            let check_caller = |caller_name: &str, caller_span: Span, body: &Block, detail: &str, out: &mut Vec<Value>| {
                let mut calls = Vec::new();
                collect_call_sites_block(body, &mut calls);
                let ranges: Vec<Value> = calls
                    .into_iter()
                    .filter(|(cname, _)| cname == target_name)
                    .map(|(_, sp)| {
                        let l0 = sp.line.saturating_sub(1);
                        let c0 = sp.col.saturating_sub(1);
                        json!({
                            "start": { "line": l0, "character": c0 },
                            "end": { "line": l0, "character": c0 + target_name.len() }
                        })
                    })
                    .collect();
                if !ranges.is_empty() {
                    out.push(json!({
                        "from": Self::make_call_hierarchy_item(&doc_uri, caller_name, caller_span, detail),
                        "fromRanges": ranges
                    }));
                }
            };
            for item in &prog.items {
                match item {
                    Item::Fn(f) => check_caller(&f.name, f.span, &f.body, "fn", &mut incoming),
                    Item::Impl(imp) => {
                        let detail = format!("impl {}", imp.target_ty.display_name());
                        for m in &imp.methods {
                            check_caller(&m.name, m.span, &m.body, &detail, &mut incoming);
                        }
                    }
                    _ => {}
                }
            }
        }
        json!(incoming)
    }

    pub(super) fn handle_call_hierarchy_outgoing(&self, params: &Value) -> Value {
        let Some(item) = params.get("item") else {
            return json!([]);
        };
        let Some(src_name) = item.get("name").and_then(|n| n.as_str()) else {
            return json!([]);
        };
        let src_uri = item.get("uri").and_then(|u| u.as_str()).unwrap_or("");
        let docs = self.workspace_documents();
        // Index all known functions/methods across workspace for `to` resolution
        let mut fn_defs: BTreeMap<String, (String, Span, String)> = BTreeMap::new();
        let mut target_body: Option<Block> = None;
        for (doc_uri, text) in &docs {
            let Ok(prog) = parse_with_file_id(text, 0) else {
                continue;
            };
            for it in &prog.items {
                match it {
                    Item::Fn(f) => {
                        fn_defs
                            .entry(f.name.clone())
                            .or_insert_with(|| (doc_uri.clone(), f.span, "fn".into()));
                        if f.name == src_name && (src_uri.is_empty() || doc_uri == src_uri) {
                            target_body = Some(f.body.clone());
                        }
                    }
                    Item::Impl(imp) => {
                        let detail = format!("impl {}", imp.target_ty.display_name());
                        for m in &imp.methods {
                            fn_defs
                                .entry(m.name.clone())
                                .or_insert_with(|| (doc_uri.clone(), m.span, detail.clone()));
                            if m.name == src_name && (src_uri.is_empty() || doc_uri == src_uri) {
                                target_body = Some(m.body.clone());
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        let Some(body) = target_body else {
            return json!([]);
        };
        let mut calls = Vec::new();
        collect_call_sites_block(&body, &mut calls);
        let mut grouped: BTreeMap<String, Vec<Span>> = BTreeMap::new();
        for (cname, sp) in calls {
            grouped.entry(cname).or_default().push(sp);
        }
        let mut outgoing = Vec::new();
        for (cname, spans) in grouped {
            if let Some((def_uri, def_span, detail)) = fn_defs.get(&cname) {
                let ranges: Vec<Value> = spans
                    .into_iter()
                    .map(|sp| {
                        let l0 = sp.line.saturating_sub(1);
                        let c0 = sp.col.saturating_sub(1);
                        json!({
                            "start": { "line": l0, "character": c0 },
                            "end": { "line": l0, "character": c0 + cname.len() }
                        })
                    })
                    .collect();
                outgoing.push(json!({
                    "to": Self::make_call_hierarchy_item(def_uri, &cname, *def_span, detail),
                    "fromRanges": ranges
                }));
            }
        }
        json!(outgoing)
    }

    pub(super) fn handle_signature_help(&self, params: &Value) -> Value {
        let Some(uri) = params.get("textDocument").and_then(|t| t.get("uri")).and_then(|u| u.as_str()) else {
            return Value::Null;
        };
        let Some(doc) = self.docs.get(uri) else {
            return Value::Null;
        };
        let line = params.get("position").and_then(|p| p.get("line")).and_then(|v| v.as_u64()).unwrap_or(0) as usize;
        let ch = params.get("position").and_then(|p| p.get("character")).and_then(|v| v.as_u64()).unwrap_or(0) as usize;
        let line_str = doc.text.lines().nth(line).unwrap_or("");
        let prefix: String = line_str.chars().take(ch).collect();

        // Walk backward from cursor to find the enclosing unclosed '(' and count commas at depth 0
        let bytes = prefix.as_bytes();
        let mut depth = 0i32;
        let mut active_param = 0usize;
        let mut open_paren = None;
        for idx in (0..bytes.len()).rev() {
            match bytes[idx] {
                b')' => depth += 1,
                b'(' => {
                    if depth == 0 {
                        open_paren = Some(idx);
                        break;
                    }
                    depth -= 1;
                }
                b',' if depth == 0 => active_param += 1,
                _ => {}
            }
        }
        let Some(lp) = open_paren else {
            return Value::Null;
        };
        let before = prefix[..lp].trim_end();
        let callee: String = before
            .chars()
            .rev()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
            .collect::<String>()
            .chars()
            .rev()
            .collect();
        if callee.is_empty() {
            return Value::Null;
        }
        let Some(an) = self.analysis.get(uri) else {
            return Value::Null;
        };
        let Some(prog) = an.full_program.as_ref().or(an.raw_program.as_ref()) else {
            return Value::Null;
        };

        let mut sigs = Vec::new();
        for item in &prog.items {
            if let Item::Fn(f) = item {
                if f.name == callee {
                    let param_labels: Vec<String> = f
                        .params
                        .iter()
                        .map(|p| {
                            let io = if p.is_inout { "inout " } else { "" };
                            format!("{}{} {}", io, p.name, p.ty.display_name())
                        })
                        .collect();
                    let ret = f
                        .ret_ty
                        .as_ref()
                        .map(|r| format!(" {}", r.display_name()))
                        .unwrap_or_default();
                    let label = format!("fn {}({}){}", f.name, param_labels.join(", "), ret);
                    let mut doc_lines = Vec::new();
                    for req in &f.requires {
                        doc_lines.push(format!("`requires` contract verified statically (line {})", req.span.line));
                    }
                    for ens in &f.ensures {
                        doc_lines.push(format!("`ensures` postcondition verified (line {})", ens.span.line));
                    }
                    let param_objs: Vec<Value> = param_labels
                        .iter()
                        .map(|pl| json!({ "label": pl }))
                        .collect();
                    sigs.push(json!({
                        "label": label,
                        "documentation": { "kind": "markdown", "value": doc_lines.join("\n\n") },
                        "parameters": param_objs
                    }));
                }
            }
        }
        if sigs.is_empty() {
            return Value::Null;
        }
        json!({
            "signatures": sigs,
            "activeSignature": 0,
            "activeParameter": active_param
        })
    }

    pub(super) fn handle_workspace_symbol(&self, params: &Value) -> Value {
        let query = params
            .get("query")
            .and_then(|q| q.as_str())
            .unwrap_or("")
            .to_ascii_lowercase();
        let mut results = Vec::new();
        let mut seen_paths = BTreeSet::new();
        const MAX_SYMBOLS: usize = 250;

        let collect_from_program = |uri: &str, prog: &Program, results: &mut Vec<Value>| {
            for item in &prog.items {
                if results.len() >= MAX_SYMBOLS {
                    break;
                }
                let (name, kind, span) = match item {
                    Item::Fn(f) => (f.name.as_str(), 12u32, f.span),
                    Item::Record(r) => (r.name.as_str(), 23u32, r.span),
                    Item::Enum(e) => (e.name.as_str(), 10u32, e.span),
                    Item::Interface(i) => (i.name.as_str(), 11u32, i.span),
                    Item::TypeAlias(t) => (t.name.as_str(), 5u32, t.span),
                    Item::Const(c) => (c.name.as_str(), 14u32, c.span),
                    Item::Macro(m) => (m.name.as_str(), 12u32, m.span),
                    _ => continue,
                };
                if query.is_empty() || name.to_ascii_lowercase().contains(&query) {
                    let ln = span.line.saturating_sub(1);
                    let col = span.col.saturating_sub(1);
                    results.push(json!({
                        "name": name,
                        "kind": kind,
                        "location": {
                            "uri": uri,
                            "range": {
                                "start": { "line": ln, "character": col },
                                "end": { "line": ln, "character": col + name.len() }
                            }
                        }
                    }));
                }
            }
        };

        for (uri, an) in &self.analysis {
            if let Some(doc) = self.docs.get(uri) {
                if let Some(p) = &doc.path {
                    seen_paths.insert(std::fs::canonicalize(p).unwrap_or_else(|_| p.clone()));
                }
            }
            let Some(prog) = an.raw_program.as_ref().or(an.full_program.as_ref()) else {
                continue;
            };
            collect_from_program(uri, prog, &mut results);
        }

        // Also scan unopened `.taut` files across workspace roots (bounded for fast Cmd+T lookup).
        if results.len() < MAX_SYMBOLS && !self.workspace_roots.is_empty() {
            let mut files = Vec::new();
            for root in &self.workspace_roots {
                collect_workspace_tn_files(root, &mut files, 256);
            }
            for fpath in files {
                if results.len() >= MAX_SYMBOLS {
                    break;
                }
                let canon = std::fs::canonicalize(&fpath).unwrap_or_else(|_| fpath.clone());
                if !seen_paths.insert(canon) {
                    continue;
                }
                let Ok(src) = std::fs::read_to_string(&fpath) else {
                    continue;
                };
                if let Ok(prog) = parse_with_file_id(&src, 0) {
                    let uri = path_to_uri(&fpath);
                    collect_from_program(&uri, &prog, &mut results);
                }
            }
        }
        Value::Array(results)
    }

}
