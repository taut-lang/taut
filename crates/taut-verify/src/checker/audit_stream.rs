//! Low-memory streaming MIR CFG safety audit & filtered `NodeId -> Span` collection (`Wave 4`).
//!
//! Avoids cloning the full multi-megabyte AST `Program` or lowering all 1,000+ functions into
//! one giant `MirProgram` simultaneously during `taut check`, while preserving 100% identical
//! `E0821` (linear consumption), `E0412` (unsealed escape), and `E0433` (totality) diagnostics.

use super::ctx_init::strip_fn_body;
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

const MIR_AUDIT_BATCH_SIZE: usize = 32;

/// Runs `taut_mir::audit_program_cfg` with bounded peak memory by:
/// 1. Identifying the exact sound over-approximation of functions/methods that can participate
///    in linear (`E0821`), unsealed-mutate (`E0412`), or totality (`E0433`) CFG audits.
/// 2. Lowering ONLY those target functions in bounded batches (`<= 32` per batch) against a
///    lightweight signature-only skeleton `Program` (keeping all type/const/extern/fn/impl
///    signatures intact so MIR lowering metadata is bit-for-bit identical), then immediately
///    dropping each batch `MirProgram` and returning freed pages to the OS allocator.
pub(super) fn run_streaming_mir_cfg_audit(
    program: &Program,
    skipped_pkg_ids: &BTreeSet<u32>,
) -> Vec<taut_mir::CfgAuditDiagnostic> {
    let cfg_spec = taut_mir::CfgAuditSpec::from_program(program);
    let has_linear = !cfg_spec.linear_records.is_empty() || !cfg_spec.linear_enums.is_empty();
    let has_mutate = !cfg_spec.invariant_records.is_empty() && !cfg_spec.mutate_windows.is_empty();
    let has_total = !cfg_spec.total_fns.is_empty();
    if !has_linear && !has_mutate && !has_total {
        return Vec::new();
    }

    // 1. Sound over-approximation of identifiers/types that can construct or carry a linear value.
    let mut linear_trigger_names: BTreeSet<String> = BTreeSet::new();
    if has_linear {
        linear_trigger_names.extend(cfg_spec.linear_records.iter().cloned());
        linear_trigger_names.extend(cfg_spec.linear_enums.iter().cloned());
        for fnm in &cfg_spec.linear_ret_fns {
            linear_trigger_names.insert(fnm.clone());
            if let Some((_, m)) = fnm.rsplit_once('.') {
                linear_trigger_names.insert(m.to_string());
            }
        }
        for item in &program.items {
            if let Item::Enum(e) = item
                && cfg_spec.linear_enums.contains(&e.name)
            {
                for v in &e.variants {
                    linear_trigger_names.insert(v.name.clone());
                }
            }
        }
        // Transitive type aliases referencing any linear record/enum.
        loop {
            let mut changed = false;
            for item in &program.items {
                if let Item::TypeAlias(ta) = item
                    && !linear_trigger_names.contains(&ta.name)
                    && type_expr_mentions_any(&ta.base, &linear_trigger_names)
                {
                    linear_trigger_names.insert(ta.name.clone());
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }

    // 2. For totality (`E0433`), collect all identifiers called inside any non-skipped `total_fn`
    //    so we also lower any loop-bearing callee to populate `diverging_fns` identically to whole-program audit.
    let mut total_callees: BTreeSet<String> = BTreeSet::new();
    if has_total {
        for item in &program.items {
            let fid = crate::db::item_file_id(item) as usize;
            let pid = program.file_packages.get(fid).copied().unwrap_or(0);
            if skipped_pkg_ids.contains(&pid) {
                continue;
            }
            match item {
                Item::Fn(f) if cfg_spec.total_fns.contains(&f.name) => {
                    collect_block_idents(&f.body, &mut total_callees);
                }
                Item::Impl(imp) => {
                    let tname = imp.target_ty.display_name();
                    for m in &imp.methods {
                        let qname = format!("{}.{}", tname, m.name);
                        if cfg_spec.total_fns.contains(&qname) {
                            collect_block_idents(&m.body, &mut total_callees);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    // 3. Recompute exact MIR function names (matching `taut_mir::lower_program_core`) and classify targets.
    let mut full_type_aliases: BTreeMap<String, TypeAliasDecl> = BTreeMap::new();
    let mut fn_name_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut method_name_counts: BTreeMap<String, usize> = BTreeMap::new();
    for item in &program.items {
        match item {
            Item::TypeAlias(ta) => {
                full_type_aliases.insert(ta.name.clone(), ta.clone());
            }
            Item::Fn(f) if !f.is_ghost && f.type_params.is_empty() => {
                *fn_name_counts.entry(f.name.clone()).or_insert(0) += 1;
            }
            Item::Impl(imp) if imp.type_params.is_empty() => {
                let tname = imp.target_ty.display_name();
                if !tname.contains('[') {
                    for m in &imp.methods {
                        if !m.is_ghost && m.type_params.is_empty() {
                            *method_name_counts
                                .entry(format!("{}.{}", tname, m.name))
                                .or_insert(0) += 1;
                        }
                    }
                }
            }
            _ => {}
        }
    }

    #[derive(Clone)]
    struct AuditTarget {
        item_idx: usize,
        method_idx: Option<usize>,
        mir_name: String,
        is_total_or_callee: bool,
    }

    let mut targets: Vec<AuditTarget> = Vec::new();
    for (item_idx, item) in program.items.iter().enumerate() {
        let item_fid = crate::db::item_file_id(item) as usize;
        let item_pid = program.file_packages.get(item_fid).copied().unwrap_or(0);
        let pkg_skipped = skipped_pkg_ids.contains(&item_pid);
        match item {
            Item::Fn(f) if f.type_params.is_empty() => {
                let mir_name = if !f.is_ghost
                    && fn_name_counts.get(&f.name).copied().unwrap_or(0) > 1
                {
                    let sig = overload_sig_key(&f.params, &f.type_params, &full_type_aliases);
                    mangled_overload_name(&f.name, &sig)
                } else {
                    f.name.clone()
                };
                let is_total_callee = has_total
                    && total_callees.contains(&f.name)
                    && block_has_any_loop(&f.body);
                if pkg_skipped && !is_total_callee {
                    continue;
                }
                let is_total = !pkg_skipped && has_total && cfg_spec.total_fns.contains(&f.name);
                let is_mutate = !pkg_skipped && has_mutate && cfg_spec.mutate_windows.contains_key(&f.name);
                let is_linear = !pkg_skipped && has_linear && fn_may_touch_linear(f, None, &linear_trigger_names);
                if is_total || is_total_callee || is_mutate || is_linear {
                    targets.push(AuditTarget {
                        item_idx,
                        method_idx: None,
                        mir_name,
                        is_total_or_callee: is_total || is_total_callee,
                    });
                }
            }
            Item::Impl(imp) if imp.type_params.is_empty() => {
                let tname = imp.target_ty.display_name();
                if tname.contains('[') {
                    continue;
                }
                let target_is_lin =
                    !pkg_skipped && has_linear && type_expr_mentions_any(&imp.target_ty, &linear_trigger_names);
                for (m_idx, m) in imp.methods.iter().enumerate() {
                    if !m.type_params.is_empty() {
                        continue;
                    }
                    let base_qname = format!("{}.{}", tname, m.name);
                    let mir_name = if !m.is_ghost
                        && method_name_counts.get(&base_qname).copied().unwrap_or(0) > 1
                    {
                        let sig = overload_sig_key(&m.params, &m.type_params, &full_type_aliases);
                        mangled_overload_name(&base_qname, &sig)
                    } else {
                        base_qname.clone()
                    };
                    let is_total_callee = has_total
                        && (total_callees.contains(&m.name) || total_callees.contains(&base_qname))
                        && block_has_any_loop(&m.body);
                    if pkg_skipped && !is_total_callee {
                        continue;
                    }
                    let is_total = !pkg_skipped && has_total && cfg_spec.total_fns.contains(&base_qname);
                    let is_mutate =
                        !pkg_skipped && has_mutate && cfg_spec.mutate_windows.contains_key(&base_qname);
                    let is_linear = !pkg_skipped
                        && has_linear
                        && fn_may_touch_linear(
                            m,
                            target_is_lin.then_some(&imp.target_ty),
                            &linear_trigger_names,
                        );
                    if is_total || is_total_callee || is_mutate || is_linear {
                        targets.push(AuditTarget {
                            item_idx,
                            method_idx: Some(m_idx),
                            mir_name,
                            is_total_or_callee: is_total || is_total_callee,
                        });
                    }
                }
            }
            _ => {}
        }
    }

    if targets.is_empty() {
        return Vec::new();
    }

    // 4. Build lightweight signature-only skeleton `Program` (zero function bodies retained!).
    let mut skeleton_items: Vec<Item> = Vec::with_capacity(program.items.len());
    for item in &program.items {
        match item {
            Item::Fn(f) => skeleton_items.push(Item::Fn(strip_fn_body(f))),
            Item::Impl(imp) => {
                let mut imp_stub = imp.clone();
                imp_stub.methods = imp.methods.iter().map(strip_fn_body).collect();
                skeleton_items.push(Item::Impl(imp_stub));
            }
            Item::Import { .. }
            | Item::Macro(_)
            | Item::AttrDecl(_)
            | Item::ComptimeBlock(_)
            | Item::MacroCall { .. }
            | Item::Interface(_) => {
                // Ignored by `taut_mir::lower_program_core`; skip cloning.
                skeleton_items.push(Item::Import {
                    is_pub: false,
                    path: String::new(),
                    alias: None,
                    kind: None,
                    span: Span::default(),
                });
            }
            other => skeleton_items.push(other.clone()),
        }
    }
    let mut skeleton = Program {
        items: skeleton_items,
        source_files: Vec::new(),
        file_packages: Vec::new(),
        file_pkg_roots: Vec::new(),
        test_file_ids: Vec::new(),
        file_visibility: Vec::new(),
        build_config: BTreeMap::new(),
        comptime_items: Vec::new(),
        comptime_diagnostics: Vec::new(),
        comptime_artifacts: BTreeMap::new(),
        node_provenance: BTreeMap::new(),
        target_cfg: program.target_cfg.clone(),
        target_filtered_files: program.target_filtered_files.clone(),
        embedded_assets: program.embedded_assets.clone(),
        embedded_dir_consts: program.embedded_dir_consts.clone(),
    };

    // 5. Partition targets into bounded batches (keeping all totality+callee targets together so
    //    `diverging_fns` sees every loop-bearing callee in the same `audit_program_cfg` pass).
    let mut batches: Vec<Vec<AuditTarget>> = Vec::new();
    let (total_group, regular_group): (Vec<AuditTarget>, Vec<AuditTarget>) =
        targets.into_iter().partition(|t| t.is_total_or_callee);
    if !total_group.is_empty() {
        batches.push(total_group);
    }
    for chunk in regular_group.chunks(MIR_AUDIT_BATCH_SIZE) {
        batches.push(chunk.to_vec());
    }

    let mut all_diags: Vec<taut_mir::CfgAuditDiagnostic> = Vec::new();
    for batch in batches {
        let mut allowed_names: BTreeSet<String> = BTreeSet::new();
        for t in &batch {
            allowed_names.insert(t.mir_name.clone());
            match (&program.items[t.item_idx], &mut skeleton.items[t.item_idx]) {
                (Item::Fn(orig_f), Item::Fn(stub_f)) if t.method_idx.is_none() => {
                    stub_f.body = orig_f.body.clone();
                }
                (Item::Impl(orig_imp), Item::Impl(stub_imp)) => {
                    if let Some(mi) = t.method_idx {
                        stub_imp.methods[mi].body = orig_imp.methods[mi].body.clone();
                    }
                }
                _ => {}
            }
        }

        let mir_batch = taut_mir::lower_program_to_mir_for_audit(&skeleton);
        // Immediately restore empty bodies so only one batch of bodies ever lives in `skeleton`.
        for t in &batch {
            match &mut skeleton.items[t.item_idx] {
                Item::Fn(stub_f) if t.method_idx.is_none() => {
                    stub_f.body.stmts = Vec::new();
                    stub_f.body.tail = None;
                }
                Item::Impl(stub_imp) => {
                    if let Some(mi) = t.method_idx {
                        stub_imp.methods[mi].body.stmts = Vec::new();
                        stub_imp.methods[mi].body.tail = None;
                    }
                }
                _ => {}
            }
        }

        for d in taut_mir::audit_program_cfg(&mir_batch, &cfg_spec) {
            if allowed_names.contains(&d.fn_name) {
                all_diags.push(d);
            }
        }
        drop(mir_batch);
        crate::rss_profile::release_allocator_memory();
    }

    drop(skeleton);
    crate::rss_profile::release_allocator_memory();
    all_diags
}

fn type_expr_mentions_any(ty: &TypeExpr, names: &BTreeSet<String>) -> bool {
    match ty {
        TypeExpr::Named { name, args, .. } => {
            names.contains(name) || args.iter().any(|a| type_expr_mentions_any(a, names))
        }
        TypeExpr::Array { elem, .. } => type_expr_mentions_any(elem, names),
        TypeExpr::Tuple(elems, _) => elems.iter().any(|e| type_expr_mentions_any(e, names)),
        TypeExpr::Fn { params, ret, .. } => {
            params.iter().any(|p| type_expr_mentions_any(p, names))
                || ret
                    .as_deref()
                    .is_some_and(|r| type_expr_mentions_any(r, names))
        }
        TypeExpr::Dyn { args, .. } => args.iter().any(|a| type_expr_mentions_any(a, names)),
    }
}

fn type_expr_mentions_name(ty: &TypeExpr, needle: &str) -> bool {
    match ty {
        TypeExpr::Named { name, args, .. } => {
            name == needle || args.iter().any(|a| type_expr_mentions_name(a, needle))
        }
        TypeExpr::Array { elem, .. } => type_expr_mentions_name(elem, needle),
        TypeExpr::Tuple(elems, _) => elems.iter().any(|e| type_expr_mentions_name(e, needle)),
        TypeExpr::Fn { params, ret, .. } => {
            params.iter().any(|p| type_expr_mentions_name(p, needle))
                || ret
                    .as_deref()
                    .is_some_and(|r| type_expr_mentions_name(r, needle))
        }
        TypeExpr::Dyn { args, .. } => args.iter().any(|a| type_expr_mentions_name(a, needle)),
    }
}

fn fn_may_touch_linear(
    f: &FnDecl,
    linear_self_ty: Option<&TypeExpr>,
    linear_names: &BTreeSet<String>,
) -> bool {
    if linear_self_ty.is_some()
        && f.params
            .first()
            .is_some_and(|p| p.name == "self" && !p.is_inout)
    {
        return true;
    }
    if f.params.iter().any(|p| {
        type_expr_mentions_any(&p.ty, linear_names)
            || (linear_self_ty.is_some() && type_expr_mentions_name(&p.ty, "Self"))
    }) {
        return true;
    }
    block_mentions_linear(&f.body, linear_self_ty.is_some(), linear_names)
}

fn block_mentions_linear(
    blk: &Block,
    self_is_linear: bool,
    linear_names: &BTreeSet<String>,
) -> bool {
    for s in &blk.stmts {
        let hit = match s {
            Stmt::Let { ty, value, .. } => {
                ty.as_ref().is_some_and(|t| {
                    type_expr_mentions_any(t, linear_names)
                        || (self_is_linear && type_expr_mentions_name(t, "Self"))
                }) || expr_mentions_linear(value, self_is_linear, linear_names)
            }
            Stmt::LetTuple { value, .. } | Stmt::Expr { expr: value, .. } => {
                expr_mentions_linear(value, self_is_linear, linear_names)
            }
            Stmt::LetRecord { ty, value, .. } => {
                type_expr_mentions_any(ty, linear_names)
                    || (self_is_linear && type_expr_mentions_name(ty, "Self"))
                    || expr_mentions_linear(value, self_is_linear, linear_names)
            }
            Stmt::Assign { target, value, .. } => {
                expr_mentions_linear(target, self_is_linear, linear_names)
                    || expr_mentions_linear(value, self_is_linear, linear_names)
            }
            Stmt::Return { value, .. } => value
                .as_ref()
                .is_some_and(|v| expr_mentions_linear(v, self_is_linear, linear_names)),
            Stmt::Break { value, .. } => value
                .as_deref()
                .is_some_and(|v| expr_mentions_linear(v, self_is_linear, linear_names)),
            Stmt::Assert { cond, proof, .. } => {
                expr_mentions_linear(cond, self_is_linear, linear_names)
                    || proof
                        .as_ref()
                        .is_some_and(|p| block_mentions_linear(p, self_is_linear, linear_names))
            }
            Stmt::Phase { body, .. }
            | Stmt::Defer { body, .. }
            | Stmt::Ghost { body, .. } => block_mentions_linear(body, self_is_linear, linear_names),
            Stmt::While { cond, body, .. } => {
                expr_mentions_linear(cond, self_is_linear, linear_names)
                    || block_mentions_linear(body, self_is_linear, linear_names)
            }
            Stmt::For { iter, step, body, .. } => {
                expr_mentions_linear(iter, self_is_linear, linear_names)
                    || step
                        .as_ref()
                        .is_some_and(|st| expr_mentions_linear(st, self_is_linear, linear_names))
                    || block_mentions_linear(body, self_is_linear, linear_names)
            }
            Stmt::Continue { .. } => false,
        };
        if hit {
            return true;
        }
    }
    blk.tail
        .as_deref()
        .is_some_and(|e| expr_mentions_linear(e, self_is_linear, linear_names))
}

fn expr_mentions_linear(
    expr: &Expr,
    self_is_linear: bool,
    linear_names: &BTreeSet<String>,
) -> bool {
    match &expr.kind {
        ExprKind::Ident(n) => linear_names.contains(n) || (self_is_linear && n == "Self"),
        ExprKind::RecordLit { name, fields, .. } => {
            linear_names.contains(name)
                || (self_is_linear && name == "Self")
                || fields
                    .iter()
                    .any(|(_, v)| expr_mentions_linear(v, self_is_linear, linear_names))
        }
        // Any `RecordUpdate` could emit `AllocRecord` for a linear record returned by an opaque call.
        ExprKind::RecordUpdate { .. } => true,
        ExprKind::Field { target, field } => {
            linear_names.contains(field) || expr_mentions_linear(target, self_is_linear, linear_names)
        }
        ExprKind::Call { callee, args } => {
            expr_mentions_linear(callee, self_is_linear, linear_names)
                || args
                    .iter()
                    .any(|a| expr_mentions_linear(&a.value, self_is_linear, linear_names))
        }
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index {
            target: left,
            index: right,
        }
        | ExprKind::Range {
            start: left,
            end: right,
        } => {
            expr_mentions_linear(left, self_is_linear, linear_names)
                || expr_mentions_linear(right, self_is_linear, linear_names)
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::GenericInst { expr: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::Try(inner)
        | ExprKind::ArrayRepeat { value: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::Await(inner)
        | ExprKind::Old(inner) => expr_mentions_linear(inner, self_is_linear, linear_names),
        ExprKind::Lambda { body, .. } => expr_mentions_linear(body, self_is_linear, linear_names),
        ExprKind::Tuple(es) | ExprKind::List(es) => es
            .iter()
            .any(|e| expr_mentions_linear(e, self_is_linear, linear_names)),
        ExprKind::Unsafe(b)
        | ExprKind::Wrapping(b)
        | ExprKind::Comptime(b)
        | ExprKind::QuoteExpr(b)
        | ExprKind::Block(b) => block_mentions_linear(b, self_is_linear, linear_names),
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        }
        | ExprKind::ComptimeIf {
            cond,
            then_block,
            else_branch,
        } => {
            expr_mentions_linear(cond, self_is_linear, linear_names)
                || block_mentions_linear(then_block, self_is_linear, linear_names)
                || else_branch
                    .as_deref()
                    .is_some_and(|e| expr_mentions_linear(e, self_is_linear, linear_names))
        }
        ExprKind::Match { scrutinee, arms } => {
            expr_mentions_linear(scrutinee, self_is_linear, linear_names)
                || arms.iter().any(|a| {
                    a.guard
                        .as_ref()
                        .is_some_and(|g| expr_mentions_linear(g, self_is_linear, linear_names))
                        || expr_mentions_linear(&a.body, self_is_linear, linear_names)
                })
        }
        ExprKind::ComptimeFor { iter, body, .. } => {
            expr_mentions_linear(iter, self_is_linear, linear_names)
                || block_mentions_linear(body, self_is_linear, linear_names)
        }
        ExprKind::MacroCall { args, .. } => args
            .iter()
            .any(|a| expr_mentions_linear(a, self_is_linear, linear_names)),
        ExprKind::Quantifier { lo, hi, body, .. } => {
            expr_mentions_linear(lo, self_is_linear, linear_names)
                || expr_mentions_linear(hi, self_is_linear, linear_names)
                || expr_mentions_linear(body, self_is_linear, linear_names)
        }
        _ => false,
    }
}

fn block_has_any_loop(blk: &Block) -> bool {
    for s in &blk.stmts {
        let hit = match s {
            Stmt::While { .. } | Stmt::For { .. } => true,
            Stmt::Phase { body, .. }
            | Stmt::Defer { body, .. }
            | Stmt::Ghost { body, .. } => block_has_any_loop(body),
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::LetRecord { value, .. }
            | Stmt::Expr { expr: value, .. } => expr_has_any_loop(value),
            Stmt::Assign { target, value, .. } => {
                expr_has_any_loop(target) || expr_has_any_loop(value)
            }
            Stmt::Return { value, .. } => value.as_ref().is_some_and(expr_has_any_loop),
            Stmt::Break { value, .. } => value.as_deref().is_some_and(expr_has_any_loop),
            Stmt::Assert { cond, proof, .. } => {
                expr_has_any_loop(cond) || proof.as_ref().is_some_and(block_has_any_loop)
            }
            Stmt::Continue { .. } => false,
        };
        if hit {
            return true;
        }
    }
    blk.tail.as_deref().is_some_and(expr_has_any_loop)
}

fn expr_has_any_loop(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => block_has_any_loop(b),
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            expr_has_any_loop(cond)
                || block_has_any_loop(then_block)
                || else_branch.as_deref().is_some_and(expr_has_any_loop)
        }
        ExprKind::Match { scrutinee, arms } => {
            expr_has_any_loop(scrutinee) || arms.iter().any(|a| expr_has_any_loop(&a.body))
        }
        ExprKind::Lambda { body, .. } => expr_has_any_loop(body),
        _ => false,
    }
}

fn collect_block_idents(blk: &Block, out: &mut BTreeSet<String>) {
    for s in &blk.stmts {
        match s {
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::LetRecord { value, .. }
            | Stmt::Expr { expr: value, .. } => collect_expr_idents(value, out),
            Stmt::Assign { target, value, .. } => {
                collect_expr_idents(target, out);
                collect_expr_idents(value, out);
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    collect_expr_idents(v, out);
                }
            }
            Stmt::Break { value, .. } => {
                if let Some(v) = value {
                    collect_expr_idents(v, out);
                }
            }
            Stmt::Assert { cond, proof, .. } => {
                collect_expr_idents(cond, out);
                if let Some(p) = proof {
                    collect_block_idents(p, out);
                }
            }
            Stmt::Phase { body, .. }
            | Stmt::Defer { body, .. }
            | Stmt::Ghost { body, .. } => collect_block_idents(body, out),
            Stmt::While { cond, body, .. } => {
                collect_expr_idents(cond, out);
                collect_block_idents(body, out);
            }
            Stmt::For { iter, step, body, .. } => {
                collect_expr_idents(iter, out);
                if let Some(st) = step {
                    collect_expr_idents(st, out);
                }
                collect_block_idents(body, out);
            }
            Stmt::Continue { .. } => {}
        }
    }
    if let Some(t) = &blk.tail {
        collect_expr_idents(t, out);
    }
}

fn collect_expr_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match &expr.kind {
        ExprKind::Ident(n) => {
            out.insert(n.clone());
        }
        ExprKind::Field { target, field } => {
            out.insert(field.clone());
            collect_expr_idents(target, out);
        }
        ExprKind::Call { callee, args } => {
            collect_expr_idents(callee, out);
            for a in args {
                collect_expr_idents(&a.value, out);
            }
        }
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index {
            target: left,
            index: right,
        }
        | ExprKind::Range {
            start: left,
            end: right,
        } => {
            collect_expr_idents(left, out);
            collect_expr_idents(right, out);
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::GenericInst { expr: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::Try(inner)
        | ExprKind::ArrayRepeat { value: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::Await(inner)
        | ExprKind::Old(inner) => collect_expr_idents(inner, out),
        ExprKind::Lambda { body, .. } => collect_expr_idents(body, out),
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                collect_expr_idents(v, out);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            collect_expr_idents(base, out);
            for (_, v) in fields {
                collect_expr_idents(v, out);
            }
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => {
            for e in es {
                collect_expr_idents(e, out);
            }
        }
        ExprKind::Unsafe(b)
        | ExprKind::Wrapping(b)
        | ExprKind::Comptime(b)
        | ExprKind::QuoteExpr(b)
        | ExprKind::Block(b) => collect_block_idents(b, out),
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        }
        | ExprKind::ComptimeIf {
            cond,
            then_block,
            else_branch,
        } => {
            collect_expr_idents(cond, out);
            collect_block_idents(then_block, out);
            if let Some(eb) = else_branch {
                collect_expr_idents(eb, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_expr_idents(scrutinee, out);
            for a in arms {
                if let Some(g) = &a.guard {
                    collect_expr_idents(g, out);
                }
                collect_expr_idents(&a.body, out);
            }
        }
        ExprKind::ComptimeFor { iter, body, .. } => {
            collect_expr_idents(iter, out);
            collect_block_idents(body, out);
        }
        ExprKind::MacroCall { args, .. } => {
            for a in args {
                collect_expr_idents(a, out);
            }
        }
        ExprKind::Quantifier { lo, hi, body, .. } => {
            collect_expr_idents(lo, out);
            collect_expr_idents(hi, out);
            collect_expr_idents(body, out);
        }
        _ => {}
    }
}

/// Directly collects `NodeId -> Span` ONLY for `NodeId`s present in `needed`,
/// avoiding the ~24 MB transient `Vec`/`BTreeMap` allocation of collecting all 196K+ AST nodes.
pub(super) fn collect_needed_node_spans(
    program: &Program,
    needed: &BTreeSet<NodeId>,
) -> BTreeMap<NodeId, Span> {
    if needed.is_empty() {
        return BTreeMap::new();
    }
    struct FilteredCollector<'a> {
        needed: &'a BTreeSet<NodeId>,
        out: BTreeMap<NodeId, Span>,
    }
    impl<'a> FilteredCollector<'a> {
        #[inline]
        fn record(&mut self, id: NodeId, span: Span) {
            if id.is_valid() && self.needed.contains(&id) {
                self.out.insert(id, span);
            }
        }
        fn visit_attrs(&mut self, attrs: &[Attr]) {
            for a in attrs {
                for arg in &a.args {
                    self.visit_expr(&arg.value);
                }
            }
        }
        fn visit_params(&mut self, params: &[ParamDecl]) {
            for p in params {
                if let Some(pred) = &p.predicate {
                    self.visit_expr(pred);
                }
                if let Some(def) = &p.default {
                    self.visit_expr(def);
                }
            }
        }
        fn visit_fields(&mut self, fields: &[FieldDecl]) {
            for f in fields {
                self.visit_attrs(&f.attrs);
                if let Some(pred) = &f.predicate {
                    self.visit_expr(pred);
                }
                if let Some(def) = &f.default {
                    self.visit_expr(def);
                }
            }
        }
        fn visit_fn(&mut self, f: &FnDecl) {
            self.visit_attrs(&f.attrs);
            for (_, w) in &f.type_param_where {
                self.visit_expr(w);
            }
            self.visit_params(&f.params);
            for r in &f.requires {
                self.visit_expr(r);
            }
            for e in &f.ensures {
                self.visit_expr(e);
            }
            for d in &f.decreases {
                self.visit_expr(d);
            }
            self.visit_block(&f.body);
        }
        fn visit_item(&mut self, item: &Item) {
            match item {
                Item::Import { .. } => {}
                Item::Macro(m) => {
                    self.visit_attrs(&m.attrs);
                    self.visit_expr(&m.body);
                }
                Item::AttrDecl(a) => {
                    self.visit_attrs(&a.attrs);
                    self.visit_params(&a.params);
                }
                Item::ComptimeBlock(b) => self.visit_block(b),
                Item::MacroCall { args, .. } => {
                    for a in args {
                        self.visit_expr(a);
                    }
                }
                Item::TypeAlias(t) => {
                    self.visit_attrs(&t.attrs);
                    for (_, w) in &t.type_param_where {
                        self.visit_expr(w);
                    }
                    if let Some(pred) = &t.predicate {
                        self.visit_expr(pred);
                    }
                }
                Item::Record(r) => {
                    self.visit_attrs(&r.attrs);
                    for (_, w) in &r.type_param_where {
                        self.visit_expr(w);
                    }
                    self.visit_fields(&r.fields);
                    for w in &r.where_clauses {
                        self.visit_expr(w);
                    }
                }
                Item::Enum(e) => {
                    self.visit_attrs(&e.attrs);
                    for (_, w) in &e.type_param_where {
                        self.visit_expr(w);
                    }
                    for v in &e.variants {
                        self.visit_fields(&v.fields);
                        if let Some(pred) = &v.predicate {
                            self.visit_expr(pred);
                        }
                    }
                }
                Item::Interface(i) => {
                    self.visit_attrs(&i.attrs);
                    for (_, w) in &i.type_param_where {
                        self.visit_expr(w);
                    }
                    for m in &i.methods {
                        self.visit_attrs(&m.attrs);
                        for (_, w) in &m.type_param_where {
                            self.visit_expr(w);
                        }
                        self.visit_params(&m.params);
                        for r in &m.requires {
                            self.visit_expr(r);
                        }
                        for e in &m.ensures {
                            self.visit_expr(e);
                        }
                        if let Some(b) = &m.default_body {
                            self.visit_block(b);
                        }
                    }
                }
                Item::Impl(imp) => {
                    self.visit_attrs(&imp.attrs);
                    for (_, w) in &imp.type_param_where {
                        self.visit_expr(w);
                    }
                    for m in &imp.methods {
                        self.visit_fn(m);
                    }
                }
                Item::Fn(f) => self.visit_fn(f),
                Item::ExternFn(ef) => {
                    self.visit_attrs(&ef.attrs);
                    self.visit_params(&ef.params);
                }
                Item::Bitfield(bf) => {
                    self.visit_attrs(&bf.attrs);
                    for f in &bf.fields {
                        if let Some(pred) = &f.predicate {
                            self.visit_expr(pred);
                        }
                        if let Some(def) = &f.default {
                            self.visit_expr(def);
                        }
                    }
                }
                Item::Union(u) => {
                    self.visit_attrs(&u.attrs);
                    self.visit_fields(&u.fields);
                }
                Item::Const(c) => {
                    self.visit_attrs(&c.attrs);
                    self.visit_expr(&c.value);
                }
            }
        }
        fn visit_block(&mut self, blk: &Block) {
            for s in &blk.stmts {
                self.visit_stmt(s);
            }
            if let Some(tail) = &blk.tail {
                self.visit_expr(tail);
            }
        }
        fn visit_stmt(&mut self, stmt: &Stmt) {
            match stmt {
                Stmt::Let { value, .. }
                | Stmt::LetTuple { value, .. }
                | Stmt::LetRecord { value, .. } => self.visit_expr(value),
                Stmt::Assign {
                    id,
                    target,
                    value,
                    span,
                    ..
                } => {
                    self.record(*id, *span);
                    self.visit_expr(target);
                    self.visit_expr(value);
                }
                Stmt::Return { value, .. } => {
                    if let Some(v) = value {
                        self.visit_expr(v);
                    }
                }
                Stmt::Break { value, .. } => {
                    if let Some(v) = value {
                        self.visit_expr(v);
                    }
                }
                Stmt::Assert { cond, proof, .. } => {
                    self.visit_expr(cond);
                    if let Some(p) = proof {
                        self.visit_block(p);
                    }
                }
                Stmt::Phase { body, .. }
                | Stmt::Defer { body, .. }
                | Stmt::Ghost { body, .. } => self.visit_block(body),
                Stmt::While {
                    cond,
                    invariants,
                    decreases,
                    body,
                    ..
                } => {
                    self.visit_expr(cond);
                    for inv in invariants {
                        self.visit_expr(inv);
                    }
                    if let Some(dec) = decreases {
                        self.visit_expr(dec);
                    }
                    self.visit_block(body);
                }
                Stmt::For {
                    iter,
                    step,
                    invariants,
                    decreases,
                    body,
                    ..
                } => {
                    self.visit_expr(iter);
                    if let Some(st) = step {
                        self.visit_expr(st);
                    }
                    for inv in invariants {
                        self.visit_expr(inv);
                    }
                    if let Some(dec) = decreases {
                        self.visit_expr(dec);
                    }
                    self.visit_block(body);
                }
                Stmt::Continue { .. } => {}
                Stmt::Expr { expr, .. } => self.visit_expr(expr),
            }
        }
        fn visit_expr(&mut self, expr: &Expr) {
            self.record(expr.id, expr.span);
            match &expr.kind {
                ExprKind::Int(_)
                | ExprKind::Float(_)
                | ExprKind::Bool(_)
                | ExprKind::Str(_)
                | ExprKind::CStr(_)
                | ExprKind::ByteStr(_)
                | ExprKind::Ident(_)
                | ExprKind::UnitValue { .. } => {}
                ExprKind::Binary { left, right, .. } => {
                    self.visit_expr(left);
                    self.visit_expr(right);
                }
                ExprKind::Unary { expr: inner, .. }
                | ExprKind::GenericInst { expr: inner, .. }
                | ExprKind::Field { target: inner, .. }
                | ExprKind::TupleIndex { target: inner, .. }
                | ExprKind::Try(inner)
                | ExprKind::ArrayRepeat { value: inner, .. }
                | ExprKind::Cast { expr: inner, .. }
                | ExprKind::TryCast { expr: inner, .. }
                | ExprKind::MatchPred { scrutinee: inner, .. }
                | ExprKind::Await(inner)
                | ExprKind::Old(inner) => self.visit_expr(inner),
                ExprKind::Call { callee, args } => {
                    self.visit_expr(callee);
                    for a in args {
                        self.visit_expr(&a.value);
                    }
                }
                ExprKind::Index { target, index } => {
                    self.visit_expr(target);
                    self.visit_expr(index);
                }
                ExprKind::Range { start, end } => {
                    self.visit_expr(start);
                    self.visit_expr(end);
                }
                ExprKind::Lambda { body, .. } => self.visit_expr(body),
                ExprKind::RecordLit { fields, .. } => {
                    for (_, v) in fields {
                        self.visit_expr(v);
                    }
                }
                ExprKind::RecordUpdate { base, fields, .. } => {
                    self.visit_expr(base);
                    for (_, v) in fields {
                        self.visit_expr(v);
                    }
                }
                ExprKind::Tuple(es) | ExprKind::List(es) => {
                    for e in es {
                        self.visit_expr(e);
                    }
                }
                ExprKind::Unsafe(b)
        | ExprKind::Wrapping(b)
                | ExprKind::Comptime(b)
                | ExprKind::QuoteExpr(b)
                | ExprKind::Block(b) => self.visit_block(b),
                ExprKind::ComptimeIf {
                    cond,
                    then_block,
                    else_branch,
                }
                | ExprKind::If {
                    cond,
                    then_block,
                    else_branch,
                } => {
                    self.visit_expr(cond);
                    self.visit_block(then_block);
                    if let Some(eb) = else_branch {
                        self.visit_expr(eb);
                    }
                }
                ExprKind::ComptimeFor { iter, body, .. } => {
                    self.visit_expr(iter);
                    self.visit_block(body);
                }
                ExprKind::MacroCall { args, .. } => {
                    for a in args {
                        self.visit_expr(a);
                    }
                }
                ExprKind::QuoteItems(items) => {
                    for it in items {
                        self.visit_item(it);
                    }
                }
                ExprKind::QuoteMatchArms(arms) => {
                    for arm in arms {
                        if let Some(g) = &arm.guard {
                            self.visit_expr(g);
                        }
                        self.visit_expr(&arm.body);
                    }
                }
                ExprKind::Match { scrutinee, arms } => {
                    self.visit_expr(scrutinee);
                    for arm in arms {
                        if let Some(g) = &arm.guard {
                            self.visit_expr(g);
                        }
                        self.visit_expr(&arm.body);
                    }
                }
                ExprKind::Quantifier {
                    triggers,
                    lo,
                    hi,
                    body,
                    ..
                } => {
                    for t in triggers {
                        self.visit_expr(t);
                    }
                    self.visit_expr(lo);
                    self.visit_expr(hi);
                    self.visit_expr(body);
                }
            }
        }
    }

    let mut c = FilteredCollector {
        needed,
        out: BTreeMap::new(),
    };
    for item in &program.items {
        c.visit_item(item);
    }
    c.out
}
