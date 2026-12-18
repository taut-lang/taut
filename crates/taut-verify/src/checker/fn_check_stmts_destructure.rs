//! Tuple/Record Destructuring Statement Verification & Expression Mutation Helpers.
//! Split from `fn_check_stmts.rs` (`H15`).

use super::*;

impl CheckerCtx {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_stmt_let_tuple(
        &mut self,
        names: &[String],
        ty: &Option<TypeExpr>,
        value: &Expr,
        is_mut: &bool,
        span: &Span,
        blk_span: Span,
        cur_fn: &FnDecl,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &mut BTreeMap<String, TypeExpr>,
        mutable_vars: &mut BTreeSet<String>,
        active_mutate: &mut Option<String>,
        saw_return: &mut bool,
        block_scope_vars: &mut BTreeMap<String, String>,
    ) {
        self.check_expr(
            value,
            cur_fn,
            env,
            smt_int_vars,
            smt_premises,
            var_types,
            mutable_vars,
            active_mutate,
            saw_return,
        );
        let inferred = self.infer_expr_type_expected(value, ty.as_ref(), var_types);
        self.record_hir_expr_type(value, &inferred);
        let effective_ty = if let Some(t) = ty {
            self.check_dyn_type_valid(t, *span);
            self.check_type_bounds(t, *span);
            if let TypeExpr::Named { name: tn, args: ta, .. } = self.resolve_base_type(t)
                && tn == "Channel"
                && let Some(elem_ty) = ta.first()
                && matches!(&value.kind, ExprKind::Call { callee, .. } if matches!(&callee.kind, ExprKind::Field { target, field } if matches!(&target.kind, ExprKind::Ident(s) if s == "Channel") && matches!(field.as_str(), "new" | "bounded")))
            {
                self.check_channel_send_type(elem_ty, "Channel creation", *span);
            }
            if !self.types_compatible(t, &inferred) {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0205".into(),
                    message: format!(
                        "type mismatch in tuple binding: expected `{}`, found `{}`",
                        t.display_name(),
                        inferred.display_name()
                    ),
                    span: *span,
                    notes: vec![],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
            self.upgrade_hir_expr_type_from_expected(value, &inferred, t);
            t.clone()
        } else {
            inferred
        };
        let base = self.resolve_base_type(&effective_ty);
        let pre_tup_lit_snap: Option<Vec<(AbsInt, Option<(f64, f64)>, bool, Option<String>, Expr)>> =
            if let ExprKind::Tuple(telems) = &value.kind {
                Some(
                    telems
                        .iter()
                        .map(|e| {
                            (
                                self.eval_checked_expr_abs_int(e, env),
                                env.eval_abs_float(e, None),
                                env.eval_is_finite(e, None),
                                expr_simple_path(e),
                                e.clone(),
                            )
                        })
                        .collect(),
                )
            } else {
                None
            };
        let pre_tup_ident_snap: Option<(String, Vec<(AbsInt, Option<(f64, f64)>, bool)>)> =
            if let ExprKind::Ident(src) = &value.kind {
                if let TypeExpr::Tuple(ref te, _) = base {
                    Some((
                        src.clone(),
                        (0..te.len())
                            .map(|i| {
                                let k = format!("{}.{}", src, i);
                                (
                                    env.get_int(&k),
                                    env.floats.get(&k).copied(),
                                    env.finite_floats.contains(&k),
                                )
                            })
                            .collect(),
                    ))
                } else {
                    None
                }
            } else {
                None
            };
        match base {
            TypeExpr::Tuple(elems, _) => {
                if elems.len() != names.len() {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0205".into(),
                        message: format!(
                            "tuple destructuring arity mismatch: expected {} element(s), found {}",
                            elems.len(),
                            names.len()
                        ),
                        span: *span,
                        notes: vec![],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
                for (i, n) in names.iter().enumerate() {
                    if n == "_" {
                        continue;
                    }
                    let ety = elems.get(i).cloned().unwrap_or_else(|| named_ty("Any"));
                    if let Some(clean_name) = unshadow_semantic_name(n) {
                        self.push_semantic_binding_def(blk_span, clean_name.clone(), *span);
                        if let Some(disp) = semantic_display_type(&ety) {
                            block_scope_vars.insert(clean_name, disp);
                        }
                    }
                    var_types.insert(n.clone(), ety.clone());
                    if *is_mut {
                        mutable_vars.insert(n.clone());
                    } else {
                        mutable_vars.remove(n);
                    }
                    self.assume_type_facts(n, &ety, env, smt_int_vars, smt_premises);
                    if let Some(ref snaps) = pre_tup_lit_snap
                        && let Some((eabs, efiv, effin, ep, eexpr)) = snaps.get(i)
                    {
                        let cur = env.get_int(n);
                        env.set_int(
                            n.clone(),
                            cur.refine_interval(eabs.interval),
                        );
                        if let Some((lo, hi)) = *efiv {
                            env.set_float(n.clone(), lo, hi);
                        }
                        if *effin {
                            env.finite_floats.insert(n.clone());
                        }
                        if let Some(p) = ep
                            && p != n
                        {
                            env.diffs.insert((n.clone(), p.clone()), 0);
                            env.diffs.insert((p.clone(), n.clone()), 0);
                        }
                        let self_mentions = premise_mentions_target(eexpr, &BTreeMap::new(), n);
                        if !self_mentions
                            && (self.is_int_ty(&ety)
                                || self.is_float_ty(&ety)
                                || self.is_bool_ty(&ety))
                            && self.expr_smt_encodable(eexpr)
                        {
                            env.assume_expr(
                                &Self::make_bind_eq(n.clone(), eexpr.clone(), eexpr.span),
                                None,
                            );
                            smt_premises.push((
                                Self::make_bind_eq(n.clone(), eexpr.clone(), eexpr.span),
                                BTreeMap::new(),
                            ));
                        }
                    } else if let Some((ref src, ref snaps)) = pre_tup_ident_snap
                        && let Some((eabs, efiv, effin)) = snaps.get(i)
                    {
                        let cur = env.get_int(n);
                        env.set_int(n.clone(), cur.refine_interval(eabs.interval));
                        if let Some((lo, hi)) = *efiv {
                            env.set_float(n.clone(), lo, hi);
                        }
                        if *effin {
                            env.finite_floats.insert(n.clone());
                        }
                        let src_k = format!("{}.{}", src, i);
                        if src != n {
                            env.diffs.insert((n.clone(), src_k.clone()), 0);
                            env.diffs.insert((src_k.clone(), n.clone()), 0);
                            if self.is_int_ty(&ety)
                                || self.is_float_ty(&ety)
                                || self.is_bool_ty(&ety)
                            {
                                let src_e = Expr {
                                    kind: ExprKind::TupleIndex {
                                        target: Box::new(Expr {
                                            kind: ExprKind::Ident(src.clone()),
                                            span: *span,
                                            id: Default::default(),
                                        }),
                                        index: i,
                                    },
                                    span: *span,
                                    id: Default::default(),
                                };
                                smt_premises.push((
                                    Self::make_bind_eq(n.clone(), src_e, *span),
                                    BTreeMap::new(),
                                ));
                            }
                        }
                    }
                }
            }
            TypeExpr::Named { ref name, .. } if name == "Any" => {
                for n in names {
                    if n != "_" {
                        var_types.insert(n.clone(), named_ty("Any"));
                        if *is_mut {
                            mutable_vars.insert(n.clone());
                        } else {
                            mutable_vars.remove(n);
                        }
                    }
                }
            }
            other => {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0205".into(),
                    message: format!(
                        "cannot destructure non-tuple type `{}`",
                        other.display_name()
                    ),
                    span: *span,
                    notes: vec![],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_stmt_let_record(
        &mut self,
        ty: &TypeExpr,
        fields: &[(String, String, Span)],
        value: &Expr,
        is_mut: &bool,
        span: &Span,
        blk_span: Span,
        cur_fn: &FnDecl,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &mut BTreeMap<String, TypeExpr>,
        mutable_vars: &mut BTreeSet<String>,
        active_mutate: &mut Option<String>,
        saw_return: &mut bool,
        block_scope_vars: &mut BTreeMap<String, String>,
    ) {
        self.check_expr(
            value,
            cur_fn,
            env,
            smt_int_vars,
            smt_premises,
            var_types,
            mutable_vars,
            active_mutate,
            saw_return,
        );
        self.check_unsealed_record_escape(
            value,
            active_mutate,
            var_types,
            env,
            smt_int_vars,
            smt_premises,
            "record destructuring",
            value.span,
        );
        self.check_dyn_type_valid(ty, *span);
        self.check_type_bounds(ty, *span);
        let inferred = self.infer_expr_type_expected(value, Some(ty), var_types);
        let resolved_pat = self.resolve_base_type(ty);
        let resolved_inf = self.resolve_base_type(&inferred);
        if value.id.is_valid() {
            self.fn_state
                .cur_let_record_rhs_tys
                .insert(value.id, resolved_inf.clone());
        }
        // Allow omitting generic type args on the LHS pattern (`let Pair { a, b } = p`)
        // when `value`'s inferred type is an instantiation of the same record.
        let (rec_name, rec_args) = match (&resolved_pat, &resolved_inf) {
            (
                TypeExpr::Named { name: pn, args: pa, .. },
                TypeExpr::Named { name: inf_n, args: inf_a, .. },
            ) if pa.is_empty()
                && !inf_a.is_empty()
                && (pn == inf_n
                    || pn.rsplit('.').next() == inf_n.rsplit('.').next()) =>
            {
                (pn.clone(), inf_a.clone())
            }
            (TypeExpr::Named { name: pn, args: pa, .. }, _) => (pn.clone(), pa.clone()),
            _ => (resolved_pat.display_name(), Vec::new()),
        };
        let effective_pat_ty = TypeExpr::Named {
            name: rec_name.clone(),
            args: rec_args.clone(),
            version: None,
            span: *span,
        };
        self.record_hir_expr_type(value, &inferred);
        self.upgrade_hir_expr_type_from_expected(value, &inferred, &effective_pat_ty);
        if !self.types_compatible(&effective_pat_ty, &inferred) {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0205".into(),
                message: format!(
                    "type mismatch in record destructuring: expected `{}`, found `{}`",
                    effective_pat_ty.display_name(),
                    inferred.display_name()
                ),
                span: *span,
                notes: vec![],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }
        let rec_opt = self.defs.records.get(&rec_name).cloned().or_else(|| {
            let short = rec_name.rsplit('.').next().unwrap_or(&rec_name);
            self.defs.records.get(short).cloned()
        });
        if let Some(rec) = rec_opt {
            let mut tp_subst: BTreeMap<String, TypeExpr> = BTreeMap::new();
            for (tp, arg) in rec.type_params.iter().zip(rec_args.iter()) {
                tp_subst.insert(tp.clone(), arg.clone());
            }
            // D-63 encapsulation guard on `@linear` records: outside the defining package,
            // destructuring a `@linear` record that contains ANY package-private field is
            // forbidden (even if omitted via `..`), preventing capability token drops.
            let is_lin_rec =
                rec.is_linear || self.defs.linear_records.contains(&rec.name);
            if is_lin_rec
                && !self.same_package(self.fn_state.cur_file_id, rec.span.file_id)
            {
                for fdecl in &rec.fields {
                    if !fdecl.is_pub
                        && !fields.iter().any(|(fnm, _, _)| fnm == &fdecl.name)
                    {
                        self.check_record_field_visible(&rec, fdecl, *span);
                    }
                }
            }
            let mut seen_fields: BTreeSet<&str> = BTreeSet::new();
            let src_ident = match &value.kind {
                ExprKind::Ident(s) => Some(s.clone()),
                _ => None,
            };
            let all_bound_names: BTreeSet<String> = fields
                .iter()
                .filter(|(_, b, _)| b != "_")
                .map(|(_, b, _)| b.clone())
                .collect();
            // Soundness guard: only propagate record-literal field equalities/intervals
            // when neither the field expression itself nor any subsequent field in the
            // literal can mutate locals (`inout`/calls/blocks) or be shadowed by bindings.
            let rec_lit_fields: Option<BTreeMap<String, Expr>> =
                if let ExprKind::RecordLit { fields: lfs, .. } = &value.kind {
                    let mut safe_map = BTreeMap::new();
                    for (idx, (fnm, fe)) in lfs.iter().enumerate() {
                        let fe_pure = !self.expr_may_have_mutation(fe, var_types);
                        let later_mutates = lfs[idx + 1..]
                            .iter()
                            .any(|(_, later)| self.expr_may_have_mutation(later, var_types));
                        let mentions_mut =
                            expr_mentions_any_ident(fe, mutable_vars);
                        let mentions_bound =
                            expr_mentions_any_ident(fe, &all_bound_names);
                        if fe_pure
                            && !mentions_bound
                            && !(later_mutates && mentions_mut)
                        {
                            safe_map.insert(fnm.clone(), fe.clone());
                        }
                    }
                    Some(safe_map)
                } else {
                    None
                };
            for (fname, bname, fspan) in fields {
                if !seen_fields.insert(fname.as_str()) {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0204".into(),
                        message: format!(
                            "duplicate field `{}` in record destructuring of `{}`",
                            fname, rec.name
                        ),
                        span: *fspan,
                        notes: vec![],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                    continue;
                }
                let Some(fdecl) = rec.fields.iter().find(|f| f.name == *fname) else {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0204".into(),
                        message: format!(
                            "record `{}` has no field `{}`",
                            rec.name, fname
                        ),
                        span: *fspan,
                        notes: vec![],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                    continue;
                };
                // D-63: Enforce package-private visibility on every destructured field.
                self.check_record_field_visible(&rec, fdecl, *fspan);
                if bname == "_" {
                    continue;
                }
                if self.fn_state.in_ghost {
                    self.fn_state.cur_ghost_local_vars.insert(bname.clone());
                }
                let fty = if tp_subst.is_empty() {
                    fdecl.ty.clone()
                } else {
                    subst_type_expr(&fdecl.ty, &tp_subst)
                };
                if let Some(clean_name) = unshadow_semantic_name(bname) {
                    self.push_semantic_binding_def(blk_span, clean_name.clone(), *fspan);
                    if let Some(disp) = semantic_display_type(&fty) {
                        block_scope_vars.insert(clean_name, disp);
                    }
                }
                var_types.insert(bname.clone(), fty.clone());
                if *is_mut {
                    mutable_vars.insert(bname.clone());
                } else {
                    mutable_vars.remove(bname);
                }
                self.assume_type_facts(bname, &fty, env, smt_int_vars, smt_premises);
                if let Some(ref fpred) = fdecl.predicate {
                    let mut sub_map = BTreeMap::new();
                    sub_map.insert(
                        "self".to_string(),
                        Expr {
                            kind: ExprKind::Ident(bname.clone()),
                            span: *fspan,
                            id: Default::default(),
                        },
                    );
                    let p_sub = substitute_expr_idents_with_non_callable(
                        fpred,
                        &sub_map,
                        &BTreeSet::new(),
                    );
                    env.assume_expr(&p_sub, None);
                    if self.expr_smt_encodable(&p_sub) {
                        smt_premises.push((p_sub, BTreeMap::new()));
                    }
                }
                if let Some(ref lit_map) = rec_lit_fields
                    && let Some(fe) = lit_map.get(fname)
                {
                    let fabs = self.eval_checked_expr_abs_int(fe, env);
                    let cur = env.get_int(bname);
                    env.set_int(bname.clone(), cur.refine_interval(fabs.interval));
                    if !premise_mentions_target(fe, &BTreeMap::new(), bname)
                        && (self.is_int_ty(&fty)
                            || self.is_float_ty(&fty)
                            || self.is_bool_ty(&fty))
                        && self.expr_smt_encodable(fe)
                    {
                        let eq_e = Self::make_bind_eq(bname.clone(), fe.clone(), *fspan);
                        env.assume_expr(&eq_e, None);
                        smt_premises.push((eq_e, BTreeMap::new()));
                    }
                } else if let Some(ref src) = src_ident
                    && src != bname
                {
                    let field_key = format!("{}.{}", src, fname);
                    let fabs = env.get_int(&field_key);
                    let cur = env.get_int(bname);
                    env.set_int(bname.clone(), cur.refine_interval(fabs.interval));
                    if let Some((lo, hi)) = env.floats.get(&field_key).copied() {
                        env.set_float(bname.clone(), lo, hi);
                    }
                    if env.finite_floats.contains(&field_key) {
                        env.finite_floats.insert(bname.clone());
                    }
                    env.diffs.insert((bname.clone(), field_key.clone()), 0);
                    env.diffs.insert((field_key.clone(), bname.clone()), 0);
                    if self.is_int_ty(&fty)
                        || self.is_float_ty(&fty)
                        || self.is_bool_ty(&fty)
                    {
                        let fe = Expr {
                            kind: ExprKind::Field {
                                target: Box::new(Expr {
                                    kind: ExprKind::Ident(src.clone()),
                                    span: *fspan,
                                    id: Default::default(),
                                }),
                                field: fname.clone(),
                            },
                            span: *fspan,
                            id: Default::default(),
                        };
                        let eq_e = Self::make_bind_eq(bname.clone(), fe, *fspan);
                        env.assume_expr(&eq_e, None);
                        smt_premises.push((eq_e, BTreeMap::new()));
                    }
                }
            }
        } else {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0205".into(),
                message: format!(
                    "cannot destructure unknown record type `{}`",
                    effective_pat_ty.display_name()
                ),
                span: *span,
                notes: vec![],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }
    }

    /// Conservatively returns `true` if `expr` may mutate any local variable or perform impure
    /// side effects (failing closed for unknown / `inout` / impure calls, blocks, or control flow),
    /// while recognizing statically pure calls (pure fns with no `inout` params, ghost collection
    /// constructors/methods, enum/bitfield/distinct constructors, and synthesized `.raw()`/`.tag()`).
    pub(super) fn expr_may_have_mutation(&self, expr: &Expr, var_types: &BTreeMap<String, TypeExpr>) -> bool {
        struct MutFinder<'a> {
            ctx: &'a CheckerCtx,
            var_types: &'a BTreeMap<String, TypeExpr>,
            found: bool,
        }
        impl<'ast> AstVisitor<'ast> for MutFinder<'_> {
            fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
            fn visit_block(&mut self, block: &'ast Block) {
                if !block.stmts.is_empty() {
                    self.found = true;
                } else if !self.found
                    && let Some(t) = &block.tail
                {
                    self.visit_expr(t);
                }
            }
            fn visit_expr(&mut self, expr: &'ast Expr) {
                if self.found {
                    return;
                }
                match &expr.kind {
                    ExprKind::Call { callee, args } => {
                        for a in args {
                            self.visit_expr(&a.value);
                            if self.found {
                                return;
                            }
                        }
                        if let ExprKind::Field { target, .. } = &callee.kind {
                            self.visit_expr(target);
                            if self.found {
                                return;
                            }
                        }
                        if self.ctx.call_callee_may_have_mutation(callee, args, self.var_types) {
                            self.found = true;
                        }
                    }
                    ExprKind::Block(_)
                    | ExprKind::Unsafe(_)
                    | ExprKind::Wrapping(_)
                    | ExprKind::Await(_)
                    | ExprKind::Try(_)
                    | ExprKind::Match { .. } => self.found = true,
                    ExprKind::Lambda { .. }
                    | ExprKind::Quantifier { .. }
                    | ExprKind::Comptime(_)
                    | ExprKind::ComptimeIf { .. }
                    | ExprKind::ComptimeFor { .. }
                    | ExprKind::MacroCall { .. }
                    | ExprKind::QuoteExpr(_)
                    | ExprKind::QuoteItems(_)
                    | ExprKind::QuoteMatchArms(_)
                    | ExprKind::Old(_) => {}
                    _ => walk_expr(self, expr),
                }
            }
        }
        let mut f = MutFinder { ctx: self, var_types, found: false };
        f.visit_expr(expr);
        f.found
    }

    fn call_callee_may_have_mutation(
        &self,
        callee: &Expr,
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> bool {
        match &callee.kind {
            ExprKind::Ident(fname) => {
                if var_types.contains_key(fname) {
                    return true;
                }
                if self.smt.adt_registry.lookup_variant(fname).is_some()
                    || matches!(
                        fname.as_str(),
                        "len"
                            | "abs"
                            | "min"
                            | "max"
                            | "bytes_len"
                            | "bytes_get"
                            | "bytes_read_u16_le"
                            | "bytes_read_u16_be"
                            | "bytes_read_u32_le"
                            | "bytes_read_u32_be"
                            | "bytes_read_u64_le"
                            | "bytes_read_u64_be"
                    )
                {
                    return false;
                }
                if let Some(ovs) = self.defs.fn_overloads.get(fname) {
                    return !(!ovs.is_empty()
                        && ovs.iter().all(|f| {
                            (f.is_pure || self.defs.inferred_pure_fns.contains(&f.name))
                                && f.params.iter().all(|p| !p.is_inout)
                        }));
                }
                if let Some(f) = self.defs.all_fns.get(fname) {
                    return !((f.is_pure || self.defs.inferred_pure_fns.contains(&f.name))
                        && f.params.iter().all(|p| !p.is_inout));
                }
                if let Some(f) = self.defs.pure_fns.get(fname) {
                    return !f.params.iter().all(|p| !p.is_inout);
                }
                true
            }
            ExprKind::Field { target, field } => {
                let is_gv_ctor = field == "empty"
                    && args.is_empty()
                    && match &target.kind {
                        ExprKind::Ident(n) => matches!(
                            n.as_str(),
                            "GhostSeq" | "GhostMap" | "GhostSet" | "GhostMultiset"
                        ),
                        ExprKind::GenericInst { expr, .. } => matches!(
                            &expr.kind,
                            ExprKind::Ident(n)
                                if matches!(
                                    n.as_str(),
                                    "GhostSeq" | "GhostMap" | "GhostSet" | "GhostMultiset"
                                )
                        ),
                        _ => false,
                    };
                if is_gv_ctor {
                    return false;
                }
                if let ExprKind::Ident(ename) = &target.kind
                    && !var_types.contains_key(ename)
                    && self.smt.adt_registry.lookup_qualified(ename, field).is_some()
                {
                    return false;
                }
                if field == "from_raw"
                    && args.len() == 1
                    && matches!(&target.kind, ExprKind::Ident(tn) if !var_types.contains_key(tn) && self.defs.bitfields.contains_key(tn))
                {
                    return false;
                }
                if matches!(field.as_str(), "from" | "new")
                    && args.len() == 1
                    && self
                        .resolve_distinct_ctor_target(target, field, var_types)
                        .is_some()
                {
                    return false;
                }
                let target_ty = self.infer_expr_type(target, var_types);
                if self.ghost_view_sort_of_ty(&target_ty).is_some()
                    && matches!(
                        (field.as_str(), args.len()),
                        ("len" | "is_empty", 0)
                            | (
                                "push"
                                    | "get"
                                    | "concat"
                                    | "remove"
                                    | "contains"
                                    | "union"
                                    | "intersect"
                                    | "subset"
                                    | "count",
                                1
                            )
                            | ("set" | "slice", 2)
                            | ("insert", 1 | 2)
                    )
                {
                    return false;
                }
                if args.is_empty() && field == "raw" {
                    if let TypeExpr::Named { name, .. } = &target_ty
                        && self
                            .defs
                            .type_aliases
                            .get(name)
                            .is_some_and(|ta| ta.is_distinct)
                        && !self
                            .defs
                            .inherent_methods
                            .contains_key(&(name.clone(), "raw".to_string()))
                        && !self
                            .defs
                            .impl_methods
                            .contains_key(&(name.clone(), "raw".to_string()))
                    {
                        return false;
                    }
                }
                if args.is_empty() && field == "tag" {
                    if let TypeExpr::Named { name, .. } = self.resolve_base_type(&target_ty)
                        && self.defs.enums.get(&name).is_some_and(|ed| {
                            ed.variants.iter().all(|v| v.fields.is_empty())
                        })
                        && !self
                            .defs
                            .inherent_methods
                            .contains_key(&(name.clone(), "tag".to_string()))
                        && !self
                            .defs
                            .impl_methods
                            .contains_key(&(name.clone(), "tag".to_string()))
                    {
                        return false;
                    }
                }
                if matches!(field.as_str(), "len" | "byte_len" | "is_empty")
                    && args.is_empty()
                    && matches!(
                        self.resolve_base_type(&target_ty),
                        TypeExpr::Named { name, .. }
                            if matches!(
                                name.as_str(),
                                "List" | "Bytes" | "Text" | "Map" | "Set" | "Slice" | "Array"
                            )
                    )
                {
                    return false;
                }
                let recv_type_name = match self.resolve_base_type(&target_ty) {
                    TypeExpr::Named { name, .. } => Some(name),
                    _ => match &target.kind {
                        ExprKind::Ident(n) if !var_types.contains_key(n) => Some(n.clone()),
                        _ => None,
                    },
                };
                if let Some(tname) = recv_type_name
                    && !self
                        .defs
                        .impl_methods
                        .contains_key(&(tname.clone(), field.clone()))
                    && let Some(ms) = self
                        .defs
                        .inherent_methods
                        .get(&(tname.clone(), field.clone()))
                    && !ms.is_empty()
                    && ms.iter().all(|m| {
                        let key = format!("{}::{}", tname, m.name);
                        (m.is_pure || self.defs.inferred_pure_fns.contains(&key))
                            && m.params.iter().all(|p| !p.is_inout)
                    })
                {
                    return false;
                }
                true
            }
            _ => true,
        }
    }
}

/// Returns `true` if `expr` references any identifier in `names`.
pub(super) fn expr_mentions_any_ident(expr: &Expr, names: &BTreeSet<String>) -> bool {
    if names.is_empty() {
        return false;
    }
    struct AnyIdentFinder<'a> {
        names: &'a BTreeSet<String>,
        found: bool,
    }
    impl<'ast> AstVisitor<'ast> for AnyIdentFinder<'_> {
        fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if self.found {
                return;
            }
            match &expr.kind {
                ExprKind::Ident(s) => self.found = self.names.contains(s),
                ExprKind::QuoteExpr(_) | ExprKind::QuoteItems(_) | ExprKind::QuoteMatchArms(_) => {}
                _ => walk_expr(self, expr),
            }
        }
    }
    let mut f = AnyIdentFinder { names, found: false };
    f.visit_expr(expr);
    f.found
}
