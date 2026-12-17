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
                    && type_expr_contains_any_name(&ta.base, &linear_trigger_names)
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
                    taut_syntax::collect_all_idents_block(&f.body, &mut total_callees);
                }
                Item::Impl(imp) => {
                    let tname = imp.target_ty.display_name();
                    for m in &imp.methods {
                        let qname = format!("{}.{}", tname, m.name);
                        if cfg_spec.total_fns.contains(&qname) {
                            taut_syntax::collect_all_idents_block(&m.body, &mut total_callees);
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
                let target_is_lin = !pkg_skipped
                    && has_linear
                    && type_expr_contains_any_name(&imp.target_ty, &linear_trigger_names);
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

fn type_expr_mentions_linear(
    ty: &TypeExpr,
    self_is_linear: bool,
    linear_names: &BTreeSet<String>,
) -> bool {
    if type_expr_contains_any_name(ty, linear_names) {
        return true;
    }
    if !self_is_linear {
        return false;
    }
    let self_set = BTreeSet::from(["Self".to_string()]);
    type_expr_contains_any_name(ty, &self_set)
}

fn fn_may_touch_linear(
    f: &FnDecl,
    linear_self_ty: Option<&TypeExpr>,
    linear_names: &BTreeSet<String>,
) -> bool {
    let self_is_linear = linear_self_ty.is_some();
    if self_is_linear
        && f.params
            .first()
            .is_some_and(|p| p.name == "self" && !p.is_inout)
    {
        return true;
    }
    if f.params
        .iter()
        .any(|p| type_expr_mentions_linear(&p.ty, self_is_linear, linear_names))
    {
        return true;
    }
    struct LinearMentionVisitor<'a> {
        self_is_linear: bool,
        linear_names: &'a BTreeSet<String>,
        found: bool,
    }
    impl<'ast> AstVisitor<'ast> for LinearMentionVisitor<'_> {
        fn visit_pattern(&mut self, _pat: &'ast Pattern) {}
        fn visit_type_expr(&mut self, ty: &'ast TypeExpr) {
            if !self.found && type_expr_mentions_linear(ty, self.self_is_linear, self.linear_names)
            {
                self.found = true;
            }
        }
        fn visit_stmt(&mut self, stmt: &'ast Stmt) {
            if !self.found {
                walk_stmt(self, stmt);
            }
        }
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if self.found {
                return;
            }
            match &expr.kind {
                ExprKind::Ident(n) => {
                    if self.linear_names.contains(n) || (self.self_is_linear && n == "Self") {
                        self.found = true;
                    }
                }
                ExprKind::RecordLit { name, .. } => {
                    if self.linear_names.contains(name) || (self.self_is_linear && name == "Self") {
                        self.found = true;
                        return;
                    }
                    walk_expr(self, expr);
                }
                // Any `RecordUpdate` could emit `AllocRecord` for a linear record returned by an opaque call.
                ExprKind::RecordUpdate { .. } => self.found = true,
                ExprKind::Field { field, .. } => {
                    if self.linear_names.contains(field) {
                        self.found = true;
                        return;
                    }
                    walk_expr(self, expr);
                }
                _ => walk_expr(self, expr),
            }
        }
    }
    let mut v = LinearMentionVisitor { self_is_linear, linear_names, found: false };
    v.visit_block(&f.body);
    v.found
}

fn block_has_any_loop(blk: &Block) -> bool {
    struct LoopFinder(bool);
    impl<'ast> AstVisitor<'ast> for LoopFinder {
        fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
        fn visit_pattern(&mut self, _pat: &'ast Pattern) {}
        fn visit_stmt(&mut self, stmt: &'ast Stmt) {
            if self.0 {
                return;
            }
            if matches!(stmt, Stmt::While { .. } | Stmt::For { .. }) {
                self.0 = true;
                return;
            }
            walk_stmt(self, stmt);
        }
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if !self.0 {
                walk_expr(self, expr);
            }
        }
    }
    let mut v = LoopFinder(false);
    v.visit_block(blk);
    v.0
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
    impl<'ast> AstVisitor<'ast> for FilteredCollector<'_> {
        fn visit_stmt(&mut self, stmt: &'ast Stmt) {
            if let Stmt::Assign { id, span, .. } = stmt
                && id.is_valid()
                && self.needed.contains(id)
            {
                self.out.insert(*id, *span);
            }
            walk_stmt(self, stmt);
        }
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if expr.id.is_valid() && self.needed.contains(&expr.id) {
                self.out.insert(expr.id, expr.span);
            }
            walk_expr(self, expr);
        }
    }
    let mut c = FilteredCollector { needed, out: BTreeMap::new() };
    c.visit_program(program);
    c.out
}
