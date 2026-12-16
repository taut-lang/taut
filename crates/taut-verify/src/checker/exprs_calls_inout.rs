use super::*;

impl CheckerCtx {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_lambda(
        &mut self,
        params: &[LambdaParam],
        ret_ty: Option<&TypeExpr>,
        body: &Expr,
        expected: Option<&TypeExpr>,
        outer_var_types: &BTreeMap<String, TypeExpr>,
        outer_env: &L0Env,
        outer_smt_int_vars: &BTreeSet<String>,
        outer_smt_premises: &[(Expr, BTreeMap<String, String>)],
        span: Span,
    ) {
        // Single Soundness Chokepoint (`D-65` / `E0502`): verify any captured unsealed
        // invariant-bearing record has its `where` invariants restored BEFORE capture.
        self.check_lambda_unsealed_captures(
            params,
            body,
            &None,
            outer_var_types,
            outer_env,
            outer_smt_int_vars,
            outer_smt_premises,
            span,
        );
        let (exp_params, exp_ret, exp_contract): (Vec<TypeExpr>, Option<TypeExpr>, Option<Box<FnTypeContract>>) =
            match expected.map(|t| self.resolve_base_type(t)) {
                Some(TypeExpr::Fn { params: ep, ret: er, contract, .. }) => (ep, er.map(|r| *r), contract),
                _ => (Vec::new(), None, None),
            };
        let mut lam_vars = outer_var_types.clone();
        // Preserve verified facts for immutable captured outer bindings while dropping any
        // shadowed lambda parameter or mutable outer variable (sound even if the closure escapes).
        let mut lam_env = outer_env.clone();
        let mut lam_smt_vars = outer_smt_int_vars.clone();
        let mut lam_premises = outer_smt_premises.to_vec();
        let mut drop_outer_facts: BTreeSet<String> = params
            .iter()
            .filter(|p| p.name != "_")
            .map(|p| p.name.clone())
            .collect();
        for mv in &self.fn_state.cur_outer_mutable_vars {
            drop_outer_facts.insert(mv.clone());
        }
        for dn in &drop_outer_facts {
            lam_env.remove_var_and_fields(dn);
        }
        if !drop_outer_facts.is_empty() {
            lam_premises.retain(|(p, sub)| {
                let mut ids = BTreeSet::new();
                collect_all_idents_expr(p, &mut ids);
                for v in sub.values() {
                    ids.insert(v.clone());
                }
                ids.is_disjoint(&drop_outer_facts)
            });
        }
        let prev_shadowed_consts = self.fn_state.cur_shadowed_consts.clone();
        let prev_used_idents = self.fn_state.cur_used_idents.clone();
        let prev_call_ret_syms = std::mem::take(&mut self.fn_state.cur_call_ret_syms);
        let prev_bool_vars = self.fn_state.cur_bool_vars.clone();
        let prev_float_sorts = self.fn_state.cur_float_sorts.clone();
        let prev_adt_vars = self.fn_state.cur_adt_vars.clone();
        let prev_var_type_names = self.fn_state.cur_var_type_names.clone();
        let prev_uint64_vars = self.fn_state.cur_uint64_vars.clone();
        let prev_int_var_kinds = self.fn_state.cur_int_var_kinds.clone();
        let prev_elem_int_kinds = self.fn_state.cur_elem_int_kinds.clone();
        let prev_unsealed = std::mem::take(&mut self.fn_state.cur_unsealed_records);
        // DEF-88: Assume type facts (including `@distinct` & refinement `where` invariants) for
        // captured outer bindings not shadowed by lambda parameters.
        let lam_param_names: BTreeSet<&str> = params.iter().map(|p| p.name.as_str()).collect();
        for (oname, oty) in outer_var_types {
            if oname != "_" && !lam_param_names.contains(oname.as_str()) {
                self.assume_type_facts(oname, oty, &mut lam_env, &mut lam_smt_vars, &mut lam_premises);
            }
        }
        let mut lam_scope: BTreeSet<String> = outer_var_types.keys().cloned().collect();
        for cname in self.defs.consts.keys() {
            lam_scope.insert(cname.clone());
            self.fn_state.cur_used_idents.insert(cname.clone());
        }
        for k in outer_var_types.keys() {
            self.fn_state.cur_used_idents.insert(k.clone());
        }
        for p in params {
            self.fn_state.cur_used_idents.insert(p.name.clone());
        }
        collect_all_idents_expr(body, &mut self.fn_state.cur_used_idents);
        for reserved in ["result", "__val", "self", "__elem__"] {
            lam_scope.insert(reserved.to_string());
            self.fn_state.cur_used_idents.insert(reserved.to_string());
        }
        let mut lam_canon_map = BTreeMap::new();
        let mut lam_scope_vars = BTreeMap::new();
        let mut lam_eff_param_names: Vec<String> = Vec::with_capacity(params.len());
        for (i, p) in params.iter().enumerate() {
            let pty = p
                .ty
                .clone()
                .or_else(|| exp_params.get(i).cloned())
                .unwrap_or_else(|| named_ty("Any"));
            if p.name != "_" {
                if let Some(clean) = unshadow_semantic_name(&p.name) {
                    self.push_semantic_binding_def(span, clean.clone(), p.span);
                    if let Some(disp) = semantic_display_type(&pty) {
                        lam_scope_vars.insert(clean, disp);
                    }
                }
                if self.defs.consts.contains_key(&p.name) {
                    self.fn_state.cur_shadowed_consts.insert(p.name.clone());
                }
                let eff_name = if p.name == "result" || p.name.contains("__") {
                    let fresh = self.fresh_internal_name("__up");
                    lam_canon_map.insert(p.name.clone(), fresh.clone());
                    fresh
                } else {
                    p.name.clone()
                };
                lam_scope.insert(p.name.clone());
                lam_scope.insert(eff_name.clone());
                self.fn_state.cur_used_idents.insert(eff_name.clone());
                lam_vars.insert(eff_name.clone(), pty.clone());
                self.assume_type_facts(&eff_name, &pty, &mut lam_env, &mut lam_smt_vars, &mut lam_premises);
                lam_eff_param_names.push(eff_name);
            } else {
                lam_eff_param_names.push("_".into());
            }
        }
        // Assume contract-bearing function type preconditions (`requires`) before checking lambda body!
        let (renamed_lam_reqs, renamed_lam_enss) = if let Some(ref ec) = exp_contract {
            let reqs = Self::alpha_rename_fn_type_clauses(&ec.requires, &ec.param_names, &lam_eff_param_names);
            let enss = Self::alpha_rename_fn_type_clauses(&ec.ensures, &ec.param_names, &lam_eff_param_names);
            for req in &reqs {
                lam_env.assume_expr(req, None);
                lam_env.assume_float_expr(req, None);
                if self.expr_smt_encodable(req) {
                    lam_premises.push((req.clone(), BTreeMap::new()));
                }
            }
            (reqs, enss)
        } else {
            (Vec::new(), Vec::new())
        };
        let _ = &renamed_lam_reqs;
        self.push_semantic_scope(span, lam_scope_vars);
        let empty_old = BTreeMap::new();
        let alpha_lam_body =
            self.alpha_rename_expr_with_init(body, &lam_scope, &lam_canon_map, &empty_old);
        let body = &alpha_lam_body;
        let effective_ret = ret_ty.cloned().or(exp_ret);
        let exp_is_pure = exp_contract.as_deref().is_some_and(|c| c.is_pure);
        let synth_fn = FnDecl {
            attrs: vec![],
            is_pub: false,
            is_pub_pkg: false,
            is_pure: exp_is_pure,
            is_async: false,
            is_test: false,
            is_unsafe: false,
            is_comptime: false,
            is_ghost: false,
            name: "<lambda>".into(),
            type_params: vec![],
            type_param_bounds: BTreeMap::new(),
            type_param_where: BTreeMap::new(),
            params: vec![],
            ret_ty: effective_ret.clone(),
            effects: vec![],
            requires: vec![],
            ensures: renamed_lam_enss.clone(),
            decreases: vec![],
            body: Block { stmts: vec![], tail: None, span },
            span,
        };
        let mut lam_mut = self.fn_state.cur_outer_mutable_vars.clone();
        for (i, p) in params.iter().enumerate() {
            let is_io = p.is_inout
                || exp_contract
                    .as_deref()
                    .and_then(|c| c.param_inout.get(i).copied())
                    .unwrap_or(false);
            if is_io {
                if let Some(en) = lam_eff_param_names.get(i) {
                    lam_mut.insert(en.clone());
                    // Snapshot entry state `old__{en}` (and record fields) before body mutates `en`.
                    if let Some(pty) = lam_vars.get(en).cloned() {
                        let old_k = format!("old__{}", en);
                        self.fn_state.cur_used_idents.insert(old_k.clone());
                        if self.is_repr_int_ty(&pty) {
                            let cur_abs = lam_env.get_int(en);
                            lam_env.set_int(old_k.clone(), cur_abs);
                            lam_env.diffs.insert((en.clone(), old_k.clone()), 0);
                            lam_env.diffs.insert((old_k.clone(), en.clone()), 0);
                            lam_env.add_linear_var_eq(&old_k, en);
                            lam_smt_vars.insert(old_k.clone());
                            lam_premises.push((
                                Expr::new(
                                    ExprKind::Binary {
                                        op: BinOp::Eq,
                                        left: Box::new(Expr::new(
                                            ExprKind::Ident(old_k.clone()),
                                            p.span,
                                        )),
                                        right: Box::new(Expr::new(
                                            ExprKind::Ident(en.clone()),
                                            p.span,
                                        )),
                                    },
                                    p.span,
                                ),
                                BTreeMap::new(),
                            ));
                            self.propagate_int_var_kind(&old_k, en, Some(&pty));
                        } else if let Some(fsort) = self.float_sort_of_ty(&pty) {
                            if let Some((lo, hi)) = lam_env.floats.get(en).copied() {
                                lam_env.set_float(old_k.clone(), lo, hi);
                            }
                            self.fn_state.cur_float_sorts.insert(old_k.clone(), fsort);
                            lam_premises.push((
                                Self::make_bind_eq(
                                    old_k,
                                    Expr::new(ExprKind::Ident(en.clone()), p.span),
                                    p.span,
                                ),
                                BTreeMap::new(),
                            ));
                        } else if self.is_bool_ty(&pty) {
                            self.fn_state.cur_bool_vars.insert(old_k.clone());
                            lam_premises.push((
                                Self::make_bind_eq(
                                    old_k,
                                    Expr::new(ExprKind::Ident(en.clone()), p.span),
                                    p.span,
                                ),
                                BTreeMap::new(),
                            ));
                        } else if let TypeExpr::Named { name: rname, .. } = self.resolve_base_type(&pty)
                            && let Some(rec) = self.defs.records.get(&rname).cloned()
                        {
                            for fld in &rec.fields {
                                if self.is_int_type_name(&fld.ty.display_name()) {
                                    let fk = format!("{}.{}", en, fld.name);
                                    let ok = format!("old__{}__{}", en, fld.name);
                                    self.fn_state.cur_used_idents.insert(ok.clone());
                                    let cur_abs = lam_env.get_int(&fk);
                                    lam_env.set_int(ok.clone(), cur_abs);
                                    lam_env.diffs.insert((fk.clone(), ok.clone()), 0);
                                    lam_env.diffs.insert((ok.clone(), fk.clone()), 0);
                                    lam_env.add_linear_var_eq(&ok, &fk);
                                    lam_smt_vars.insert(ok.clone());
                                    lam_premises.push((
                                        Expr::new(
                                            ExprKind::Binary {
                                                op: BinOp::Eq,
                                                left: Box::new(Expr::new(
                                                    ExprKind::Ident(ok),
                                                    p.span,
                                                )),
                                                right: Box::new(Expr::new(
                                                    ExprKind::Ident(fk),
                                                    p.span,
                                                )),
                                            },
                                            p.span,
                                        ),
                                        BTreeMap::new(),
                                    ));
                                }
                            }
                        }
                    }
                }
            } else {
                lam_mut.remove(&p.name);
            }
        }
        let diag_before_lam = self.acc.diagnostics.len();
        let mut lam_saw_return = false;
        self.check_expr(
            body,
            &synth_fn,
            &mut lam_env,
            &mut lam_smt_vars,
            &mut lam_premises,
            &lam_vars,
            &lam_mut,
            &None,
            &mut lam_saw_return,
        );
        // If `pure fn(...)` was required and body triggered purity error (`E0601`/`E0610`), also report Liskov `E0504`.
        if exp_is_pure
            && self.acc.diagnostics[diag_before_lam..]
                .iter()
                .any(|d| d.code == "E0601" || d.code == "E0610")
        {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0504".into(),
                message: "Liskov purity violation: impure lambda passed where `pure fn` is required".into(),
                span,
                notes: vec!["remove impure calls/effects from the closure body".into()],
                counterexample: BTreeMap::new(),
            });
        }
        // Verify contract-bearing function type postconditions (`ensures`) on lambda fallthrough/tail (`E0504`).
        let tail_res_expr = match &body.kind {
            ExprKind::Block(blk) => blk.tail.as_deref(),
            _ => Some(body),
        };
        let body_diverges = matches!(&body.kind, ExprKind::Block(blk) if block_always_diverges(blk));
        if !renamed_lam_enss.is_empty()
            && !body_diverges
            && (!lam_saw_return || tail_res_expr.is_some())
        {
            let mut post_env = lam_env.clone();
            let mut post_smt_vars = lam_smt_vars.clone();
            let mut post_premises = lam_premises.clone();
            if let Some(ref rt) = effective_ret {
                self.assume_type_facts("result", rt, &mut post_env, &mut post_smt_vars, &mut post_premises);
            }
            if let Some(texpr) = tail_res_expr {
                let resolved_body = self.replace_call_ret_syms(texpr);
                let abs = post_env.eval_abs_int(&resolved_body, None);
                if abs.interval != Interval::TOP {
                    post_env.set_int("result", abs);
                }
                if let Some((flo, fhi)) = post_env.eval_abs_float(&resolved_body, None) {
                    post_env.set_float("result", flo, fhi);
                }
                let eq_res = Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Eq,
                        left: Box::new(Expr {
                            kind: ExprKind::Ident("result".into()),
                            span: texpr.span,
                            id: Default::default(),
                        }),
                        right: Box::new(resolved_body),
                    },
                    span: texpr.span,
                    id: Default::default(),
                };
                post_env.assume_expr(&eq_res, None);
                post_env.assume_float_expr(&eq_res, None);
                if self.expr_smt_encodable(&eq_res) {
                    post_premises.push((eq_res, BTreeMap::new()));
                }
            }
            for ens in &renamed_lam_enss {
                self.check_predicate_obligation(
                    ens,
                    None,
                    &mut post_env,
                    &mut post_smt_vars,
                    &mut post_premises,
                    "Liskov postcondition `ensures` of closure",
                    "E0504",
                    "E0504",
                    body.span,
                );
            }
        }
        if let Some(rt) = ret_ty {
            let actual = self.infer_expr_type_expected(body, Some(rt), &lam_vars);
            if !self.types_compatible(rt, &actual) {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0205".into(),
                    message: format!(
                        "lambda return type mismatch: expected `{}`, found `{}`",
                        rt.display_name(),
                        actual.display_name()
                    ),
                    span: body.span,
                    notes: vec![],
                    counterexample: BTreeMap::new(),
                });
            }
        }
        if let Some(eff_rt) = &effective_ret {
            self.check_expr_satisfies_type(
                body,
                eff_rt,
                &lam_env,
                &lam_smt_vars,
                &lam_premises,
                &lam_vars,
                "higher-order lambda return",
                body.span,
            );
        }
        if !lam_saw_return {
            self.seal_unsealed_records(
                None,
                None,
                true,
                &mut lam_env,
                &lam_smt_vars,
                &mut lam_premises,
                span,
            );
        }
        let _ = &mut lam_mut;
        self.fn_state.cur_shadowed_consts = prev_shadowed_consts;
        self.fn_state.cur_used_idents = prev_used_idents;
        self.fn_state.cur_call_ret_syms = prev_call_ret_syms;
        self.fn_state.cur_bool_vars = prev_bool_vars;
        self.fn_state.cur_float_sorts = prev_float_sorts;
        self.fn_state.cur_adt_vars = prev_adt_vars;
        self.fn_state.cur_var_type_names = prev_var_type_names;
        self.fn_state.cur_uint64_vars = prev_uint64_vars;
        self.fn_state.cur_int_var_kinds = prev_int_var_kinds;
        self.fn_state.cur_elem_int_kinds = prev_elem_int_kinds;
        self.fn_state.cur_unsealed_records = prev_unsealed;
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_await_unsealed_records(
        &mut self,
        fn_name: &str,
        env: &mut L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        span: Span,
    ) {
        if self.fn_state.cur_unsealed_records.is_empty() {
            return;
        }
        // Try to seal any records whose invariants are already restored before suspending.
        self.try_speculative_seal_unsealed(None, env, smt_int_vars, smt_premises, span);
        for v in self.fn_state.cur_unsealed_records.keys().cloned().collect::<Vec<_>>() {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0603".into(),
                message: format!(
                    "cannot suspend with `await` while invariant record `{}` is unsealed in `{}`",
                    v, fn_name
                ),
                span,
                notes: vec![
                    "restore record `where` / field invariants before awaiting to prevent exposing broken invariants across suspension points".into(),
                ],
                counterexample: BTreeMap::new(),
            });
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_lambda_unsealed_captures(
        &mut self,
        params: &[LambdaParam],
        body: &Expr,
        active_mutate: &Option<String>,
        var_types: &BTreeMap<String, TypeExpr>,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        span: Span,
    ) {
        if self.fn_state.cur_unsealed_records.is_empty() {
            return;
        }
        let mut body_idents = BTreeSet::new();
        collect_all_idents_expr(body, &mut body_idents);
        let param_names: BTreeSet<&str> = params.iter().map(|p| p.name.as_str()).collect();
        let captured: Vec<String> = self
            .fn_state.cur_unsealed_records
            .keys()
            .filter(|v| body_idents.contains(v.as_str()) && !param_names.contains(v.as_str()))
            .cloned()
            .collect();
        for v in captured {
            let vexpr = Expr {
                kind: ExprKind::Ident(v),
                span,
                id: Default::default(),
            };
            self.check_unsealed_record_escape(
                &vexpr,
                active_mutate,
                var_types,
                env,
                smt_int_vars,
                smt_premises,
                "closure capture",
                span,
            );
        }
    }

    #[allow(clippy::too_many_arguments)]
    /// Single Soundness Chokepoint (`E0502`):
    /// Whenever a record variable `v` is currently unsealed after field mutation (`D-65`),
    /// field reads/writes `v.f` are allowed,
    /// but ANY escape of `v` as a whole value (by-value call arg, method receiver `v.foo()`,
    /// `Channel.send(v)`, `List`/`Record`/`Enum` payload, `let copy = v`, assignment) MUST prove
    /// `v`'s `where` invariants and field predicates hold at that escape point!
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_unsealed_record_escape(
        &mut self,
        expr: &Expr,
        active_mutate: &Option<String>,
        var_types: &BTreeMap<String, TypeExpr>,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        context: &str,
        span: Span,
    ) {
        let ExprKind::Ident(v) = &expr.kind else {
            return;
        };
        let is_unsealed =
            self.fn_state.cur_unsealed_records.contains_key(v) || active_mutate.as_deref() == Some(v.as_str());
        if !is_unsealed {
            return;
        }
        let Some(vty) = var_types.get(v) else {
            return;
        };
        let TypeExpr::Named { name: rname, .. } = self.resolve_base_type(vty) else {
            return;
        };
        let Some(rec) = self.defs.records.get(&rname).cloned() else {
            return;
        };
        if !self.record_has_field_or_where_invariant(&rec) {
            self.fn_state.cur_unsealed_records.remove(v);
            return;
        }
        let diag_before = self.acc.diagnostics.len();
        for field in &rec.fields {
            if let TypeExpr::Named { name: fnm, .. } = &field.ty
                && let Some(alias) = self.defs.type_aliases.get(fnm).cloned()
                && !alias.is_distinct
                && let Some(ap) = &alias.predicate
            {
                let fvar = format!("{}.{}", v, field.name);
                let rewritten = substitute_field_idents(ap, &rec.fields, v);
                let fexpr = Expr {
                    kind: ExprKind::Ident(fvar),
                    span,
                    id: Default::default(),
                };
                self.check_predicate_obligation(
                    &rewritten,
                    Some(&fexpr),
                    env,
                    smt_int_vars,
                    smt_premises,
                    &format!(
                        "unsealed record `{}` field `{}` invariant at {}",
                        v, field.name, context
                    ),
                    "E0502",
                    "E0502",
                    span,
                );
            }
            if let Some(fpred) = &field.predicate {
                let fvar = format!("{}.{}", v, field.name);
                let rewritten = substitute_field_idents(fpred, &rec.fields, v);
                let fexpr = Expr {
                    kind: ExprKind::Ident(fvar),
                    span,
                    id: Default::default(),
                };
                self.check_predicate_obligation(
                    &rewritten,
                    Some(&fexpr),
                    env,
                    smt_int_vars,
                    smt_premises,
                    &format!(
                        "unsealed record `{}` field `{}` invariant at {}",
                        v, field.name, context
                    ),
                    "E0502",
                    "E0502",
                    span,
                );
            }
        }
        for wc in &rec.where_clauses {
            let rewritten = substitute_field_idents(wc, &rec.fields, v);
            self.check_predicate_obligation(
                &rewritten,
                None,
                env,
                smt_int_vars,
                smt_premises,
                &format!("unsealed record `{}` `where` invariant at {}", v, context),
                "E0502",
                "E0502",
                span,
            );
        }
        // D-65: If all invariants are proved restored at this escape/call boundary, seal `v`!
        if self.acc.diagnostics.len() == diag_before {
            self.fn_state.cur_unsealed_records.remove(v);
        }
    }

    /// Returns `true` iff `expr` is a valid mutable place projection (`x`, `a.b`, `xs[i]`, `inst.memories[0].data`).
    fn is_valid_mutable_place(expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Ident(_) => true,
            ExprKind::Field { target, .. } | ExprKind::Index { target, .. } => {
                Self::is_valid_mutable_place(target)
            }
            _ => false,
        }
    }

    /// For an `inout` place containing an index step (e.g. `inst.memories[0].data` or `xs[i]`),
    /// returns the longest field/ident prefix before the first index (`"inst.memories"` or `"xs"`)
    /// so post-call L0/SMT state is soundly invalidated.
    pub(super) fn inout_indexed_prefix_path(expr: &Expr) -> Option<String> {
        let mut cur = expr;
        let mut first_index_target: Option<&Expr> = None;
        loop {
            match &cur.kind {
                ExprKind::Index { target, .. } => {
                    first_index_target = Some(target);
                    cur = target;
                }
                ExprKind::Field { target, .. } => {
                    cur = target;
                }
                ExprKind::Ident(_) => break,
                _ => return None,
            }
        }
        first_index_target.and_then(expr_simple_path)
    }

    /// Validates that an argument passed to an `inout` parameter is a mutable place rooted at a
    /// mutable binding (`E0203`) and not rooted at an unsealed `mutate` target (`E0502`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn validate_inout_arg_place(
        &mut self,
        arg_expr: &Expr,
        param_name: &str,
        callee_label: &str,
        var_types: &BTreeMap<String, TypeExpr>,
        mutable_vars: &BTreeSet<String>,
        active_mutate: &Option<String>,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
    ) {
        if !Self::is_valid_mutable_place(arg_expr) {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0203".into(),
                message: format!(
                    "cannot pass non-place expression to `inout` parameter `{}` of `{}`",
                    param_name, callee_label
                ),
                span: arg_expr.span,
                notes: vec![
                    "pass a mutable variable (`var`), field path (`a.b`), or index projection (`xs[i]`)".into(),
                ],
                counterexample: BTreeMap::new(),
            });
            return;
        }
        if let Some(root) = super::expr_root_ident(arg_expr) {
            if matches!(&arg_expr.kind, ExprKind::Ident(_))
                && (self.fn_state.cur_unsealed_records.contains_key(root)
                    || active_mutate.as_deref() == Some(root))
            {
                // D-65: Passing an unsealed record as a whole `inout` argument must verify & seal
                // its invariants at the call boundary (`E0502` if broken, seals cleanly if restored).
                self.check_unsealed_record_escape(
                    arg_expr,
                    active_mutate,
                    var_types,
                    env,
                    smt_int_vars,
                    smt_premises,
                    &format!("`inout` parameter `{}` of `{}`", param_name, callee_label),
                    arg_expr.span,
                );
            }
            if !mutable_vars.contains(root) && var_types.contains_key(root) {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0203".into(),
                    message: format!(
                        "cannot pass immutable binding `{}` to `inout` parameter `{}` of `{}`",
                        root, param_name, callee_label
                    ),
                    span: arg_expr.span,
                    notes: vec![format!("declare `{}` with `var` or `inout`", root)],
                    counterexample: BTreeMap::new(),
                });
            }
        }
    }

    /// Soundly clears cached L0/SMT facts for the container prefix of an indexed `inout` projection.
    pub(super) fn invalidate_indexed_inout_prefix(
        &mut self,
        prefix: &str,
        env: &mut L0Env,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        env.widen_var_and_fields(prefix);
        let prev = self.fresh_internal_name(&format!("__ssa_{}", prefix.replace('.', "_")));
        rename_ident_in_premises(smt_premises, prefix, &prev);
    }

    /// Tracks/verifies `where` invariants and field predicates on any enclosing invariant-bearing
    /// record along a mutated field path `rec.field` (or `a.b.field`) after an `inout` call (`D-65`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_inout_field_parent_invariants(
        &mut self,
        field_expr: &Expr,
        callee_label: &str,
        active_mutate: &Option<String>,
        var_types: &BTreeMap<String, TypeExpr>,
        env: &mut L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        if let Some(root) = super::expr_root_ident(field_expr) {
            if active_mutate.as_deref() == Some(root) {
                return;
            }
        }
        let mut cur = field_expr;
        while let ExprKind::Field { target: parent, .. } = &cur.kind {
            if let Some(ppath) = expr_simple_path(parent) {
                let pty = self.infer_expr_type(parent, var_types);
                let TypeExpr::Named { name: rname, .. } = self.resolve_base_type(&pty) else {
                    cur = parent;
                    continue;
                };
                if let Some(rec) = self.defs.records.get(&rname).cloned() {
                    if self.record_has_field_or_where_invariant(&rec) {
                        // D-65: For root record variables (e.g. `self.keys.push(k); self.vals.push(v)`),
                        // mark unsealed and try speculative sealing so multi-field `inout` mutations
                        // defer invariant verification until restoration/scope exit/escape.
                        if matches!(&parent.kind, ExprKind::Ident(_)) {
                            self.mark_record_unsealed(&ppath, &rec, field_expr.span, smt_premises);
                            self.try_speculative_seal_unsealed(
                                Some(&[ppath]),
                                env,
                                smt_int_vars,
                                smt_premises,
                                field_expr.span,
                            );
                        } else {
                            for field in &rec.fields {
                                if let Some(fpred) = &field.predicate {
                                    let fvar = format!("{}.{}", ppath, field.name);
                                    let rewritten = substitute_field_idents(fpred, &rec.fields, &ppath);
                                    let fexpr = Expr {
                                        kind: ExprKind::Ident(fvar),
                                        span: field_expr.span,
                                        id: Default::default(),
                                    };
                                    self.check_predicate_obligation(
                                        &rewritten,
                                        Some(&fexpr),
                                        env,
                                        smt_int_vars,
                                        smt_premises,
                                        &format!(
                                            "record `{}` field `{}` invariant after `inout` call `{}`",
                                            ppath, field.name, callee_label
                                        ),
                                        "E0421",
                                        "E0421",
                                        field_expr.span,
                                    );
                                }
                            }
                            for wc in &rec.where_clauses {
                                let rewritten = substitute_field_idents(wc, &rec.fields, &ppath);
                                self.check_predicate_obligation(
                                    &rewritten,
                                    None,
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                    &format!(
                                        "record `{}` `where` invariant after `inout` call `{}`",
                                        ppath, callee_label
                                    ),
                                    "E0421",
                                    "E0421",
                                    field_expr.span,
                                );
                            }
                        }
                    }
                }
            }
            cur = parent;
        }
    }

    /// Enforces refinement and `record ... where` invariants when publishing a value into
    /// a concurrent `Mutex[T]` (`Mutex.new`, `m.set(val)`, `mutex_new`, `mutex_set`), ensuring
    /// no unsealed/broken record invariant can ever escape to another thread.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn verify_mutex_value_invariants(
        &mut self,
        inner_ty: &TypeExpr,
        val_expr: &Expr,
        check_alias_refinement: bool,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        var_types: &BTreeMap<String, TypeExpr>,
        label: &str,
        span: Span,
    ) {
        if check_alias_refinement {
            let ctx_label = format!("Mutex[{}] publish via `{}`", inner_ty.display_name(), label);
            self.check_expr_satisfies_type(
                val_expr,
                inner_ty,
                env,
                smt_int_vars,
                smt_premises,
                var_types,
                &ctx_label,
                span,
            );
        }
        let base_ty = self.resolve_base_type(inner_ty);
        let TypeExpr::Named { name: rname, .. } = base_ty else {
            return;
        };
        let Some(rec) = self.defs.records.get(&rname).cloned() else {
            return;
        };
        let has_inv = !rec.where_clauses.is_empty() || rec.fields.iter().any(|f| f.predicate.is_some());
        if !has_inv {
            return;
        }
        if let Some(vpath) = expr_simple_path(val_expr) {
            let diag_before = self.acc.diagnostics.len();
            for field in &rec.fields {
                if let Some(fpred) = &field.predicate {
                    let fvar = format!("{}.{}", vpath, field.name);
                    let rewritten = substitute_field_idents(fpred, &rec.fields, &vpath);
                    let fexpr = Expr {
                        kind: ExprKind::Ident(fvar),
                        span,
                        id: Default::default(),
                    };
                    self.check_predicate_obligation(
                        &rewritten,
                        Some(&fexpr),
                        env,
                        smt_int_vars,
                        smt_premises,
                        &format!(
                            "Mutex[{}] field `{}` invariant on `{}`",
                            rec.name, field.name, label
                        ),
                        "E0501",
                        "E0501",
                        span,
                    );
                }
            }
            for wc in &rec.where_clauses {
                let rewritten = substitute_field_idents(wc, &rec.fields, &vpath);
                self.check_predicate_obligation(
                    &rewritten,
                    None,
                    env,
                    smt_int_vars,
                    smt_premises,
                    &format!("Mutex[{}] `where` invariant on `{}`", rec.name, label),
                    "E0501",
                    "E0501",
                    span,
                );
            }
            if self.acc.diagnostics.len() == diag_before {
                self.acc.proofs.push(ProofRecord {
                    obligation: format!(
                        "Mutex[{}] record invariant preserved on `{}`",
                        rec.name, label
                    ),
                    tier: ProofTier::L0Fast,
                    span,
                });
            }
        }
    }

    /// Recursively collects every `(access_path, span, description)` mutated via an `inout` call,
    /// `inout self` method call, mutating builtin (`push`/`pop`), `mutate` block, or assignment
    /// during evaluation of `expr` (`DEF-177` Law of Exclusivity `E0820`).
    /// Skips uninvoked `Lambda` bodies and `Ghost` blocks.
    pub(super) fn collect_nested_inout_mutations_expr(
        &self,
        expr: &Expr,
        shadowed: &BTreeSet<String>,
        out: &mut Vec<(Vec<String>, Span, String)>,
    ) {
        match &expr.kind {
            ExprKind::Call { callee, args } => {
                let inner_callee = match &callee.kind {
                    ExprKind::GenericInst { expr: inner, .. } => inner.as_ref(),
                    _ => callee.as_ref(),
                };
                match &inner_callee.kind {
                    ExprKind::Field { target, field } => {
                        if let Some(fd) = self
                            .fn_state
                            .cur_resolved_calls
                            .get(&(expr.span.start, expr.span.end))
                            .filter(|fd| fd.name == *field || fd.name == "call")
                        {
                            let has_self = fd.params.first().is_some_and(|p| p.name == "self");
                            if has_self && fd.params[0].is_inout {
                                let recv_expr = if fd.name == "call" && field != "call" {
                                    inner_callee
                                } else {
                                    target.as_ref()
                                };
                                if let Some(rp) = extract_access_path(recv_expr)
                                    && !shadowed.contains(&rp[0])
                                {
                                    out.push((
                                        rp,
                                        expr.span,
                                        format!("`inout self` method `{}`", field),
                                    ));
                                }
                            }
                            let explicit_params = if has_self {
                                &fd.params[1..]
                            } else {
                                &fd.params[..]
                            };
                            Self::collect_inout_call_args(
                                explicit_params,
                                &fd.name,
                                args,
                                shadowed,
                                out,
                            );
                        }
                    }
                    ExprKind::Ident(fname) => {
                        if let Some(fd) = self
                            .fn_state
                            .cur_resolved_calls
                            .get(&(expr.span.start, expr.span.end))
                            .filter(|fd| {
                                fd.name == *fname || fd.name == "call" || fd.name == "new"
                            })
                        {
                            let has_self = fd.params.first().is_some_and(|p| p.name == "self");
                            if has_self && fd.params[0].is_inout && !shadowed.contains(fname) {
                                out.push((
                                    vec![fname.clone()],
                                    expr.span,
                                    format!("`inout self` call on `{}`", fname),
                                ));
                            }
                            let explicit_params = if has_self {
                                &fd.params[1..]
                            } else {
                                &fd.params[..]
                            };
                            Self::collect_inout_call_args(
                                explicit_params,
                                fname,
                                args,
                                shadowed,
                                out,
                            );
                        } else if matches!(fname.as_str(), "push" | "pop")
                            && let Some(a0) = args.first()
                            && let Some(ap) = extract_access_path(&a0.value)
                            && !shadowed.contains(&ap[0])
                        {
                            out.push((
                                ap,
                                a0.value.span,
                                format!("mutating builtin `{}`", fname),
                            ));
                        }
                    }
                    _ => {}
                }
                self.collect_nested_inout_mutations_expr(callee, shadowed, out);
                for a in args {
                    self.collect_nested_inout_mutations_expr(&a.value, shadowed, out);
                }
            }
            ExprKind::Binary { left, right, .. } => {
                self.collect_nested_inout_mutations_expr(left, shadowed, out);
                self.collect_nested_inout_mutations_expr(right, shadowed, out);
            }
            ExprKind::Unary { expr: inner, .. }
            | ExprKind::Cast { expr: inner, .. }
            | ExprKind::TryCast { expr: inner, .. }
            | ExprKind::Try(inner)
            | ExprKind::Await(inner)
            | ExprKind::GenericInst { expr: inner, .. }
            | ExprKind::ArrayRepeat { value: inner, .. }
            | ExprKind::MatchPred { scrutinee: inner, .. } => {
                self.collect_nested_inout_mutations_expr(inner, shadowed, out);
            }
            ExprKind::UnitValue { .. } => {}
            ExprKind::Field { target, .. } | ExprKind::TupleIndex { target, .. } => {
                self.collect_nested_inout_mutations_expr(target, shadowed, out);
            }
            ExprKind::Index { target, index } => {
                self.collect_nested_inout_mutations_expr(target, shadowed, out);
                self.collect_nested_inout_mutations_expr(index, shadowed, out);
            }
            ExprKind::Range { start, end } => {
                self.collect_nested_inout_mutations_expr(start, shadowed, out);
                self.collect_nested_inout_mutations_expr(end, shadowed, out);
            }
            ExprKind::Tuple(elems) | ExprKind::List(elems) => {
                for e in elems {
                    self.collect_nested_inout_mutations_expr(e, shadowed, out);
                }
            }
            ExprKind::RecordLit { fields, .. } => {
                for (_, fe) in fields {
                    self.collect_nested_inout_mutations_expr(fe, shadowed, out);
                }
            }
            ExprKind::RecordUpdate { base, fields, .. } => {
                self.collect_nested_inout_mutations_expr(base, shadowed, out);
                for (_, fe) in fields {
                    self.collect_nested_inout_mutations_expr(fe, shadowed, out);
                }
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                self.collect_nested_inout_mutations_expr(cond, shadowed, out);
                self.collect_nested_inout_mutations_block(then_block, shadowed, out);
                if let Some(eb) = else_branch {
                    self.collect_nested_inout_mutations_expr(eb, shadowed, out);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.collect_nested_inout_mutations_expr(scrutinee, shadowed, out);
                for arm in arms {
                    let mut arm_shadowed = shadowed.clone();
                    for pat in &arm.patterns {
                        collect_pattern_bindings(pat, &mut arm_shadowed);
                    }
                    if let Some(g) = &arm.guard {
                        self.collect_nested_inout_mutations_expr(g, &arm_shadowed, out);
                    }
                    self.collect_nested_inout_mutations_expr(&arm.body, &arm_shadowed, out);
                }
            }
            ExprKind::Block(blk) | ExprKind::Unsafe(blk) | ExprKind::Wrapping(blk) => {
                self.collect_nested_inout_mutations_block(blk, shadowed, out);
            }
            ExprKind::Lambda { .. }
            | ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::CStr(_)
            | ExprKind::ByteStr(_)
            | ExprKind::Ident(_)
            | ExprKind::Old(_)
            | ExprKind::Quantifier { .. }
            | ExprKind::Comptime(_)
            | ExprKind::ComptimeIf { .. }
            | ExprKind::ComptimeFor { .. }
            | ExprKind::MacroCall { .. }
            | ExprKind::QuoteExpr(_)
            | ExprKind::QuoteItems(_)
            | ExprKind::QuoteMatchArms(_) => {}
        }
    }

    fn collect_inout_call_args(
        explicit_params: &[ParamDecl],
        callee_label: &str,
        args: &[CallArg],
        shadowed: &BTreeSet<String>,
        out: &mut Vec<(Vec<String>, Span, String)>,
    ) {
        let mut pos_idx = 0usize;
        for a in args {
            let param = if let Some(ref aname) = a.name {
                explicit_params.iter().find(|p| p.name == *aname)
            } else {
                let p = explicit_params.get(pos_idx);
                pos_idx += 1;
                p
            };
            if let Some(p) = param
                && p.is_inout
                && let Some(ap) = extract_access_path(&a.value)
                && !shadowed.contains(&ap[0])
            {
                out.push((
                    ap,
                    a.value.span,
                    format!("`inout` parameter `{}` of `{}`", p.name, callee_label),
                ));
            }
        }
    }

    fn collect_nested_inout_mutations_block(
        &self,
        blk: &Block,
        shadowed: &BTreeSet<String>,
        out: &mut Vec<(Vec<String>, Span, String)>,
    ) {
        let mut local_shadowed = shadowed.clone();
        for stmt in &blk.stmts {
            match stmt {
                Stmt::Let { name, value, .. } => {
                    self.collect_nested_inout_mutations_expr(value, &local_shadowed, out);
                    local_shadowed.insert(name.clone());
                }
                Stmt::LetTuple { names, value, .. } => {
                    self.collect_nested_inout_mutations_expr(value, &local_shadowed, out);
                    for n in names {
                        local_shadowed.insert(n.clone());
                    }
                }
                Stmt::LetRecord { fields, value, .. } => {
                    self.collect_nested_inout_mutations_expr(value, &local_shadowed, out);
                    for (_, bname, _) in fields {
                        if bname != "_" {
                            local_shadowed.insert(bname.clone());
                        }
                    }
                }
                Stmt::Assign {
                    target,
                    value,
                    span,
                    ..
                } => {
                    self.collect_nested_inout_mutations_expr(target, &local_shadowed, out);
                    self.collect_nested_inout_mutations_expr(value, &local_shadowed, out);
                    if let Some(tp) = extract_access_path(target)
                        && !local_shadowed.contains(&tp[0])
                    {
                        out.push((tp, *span, "assignment".into()));
                    }
                }
                Stmt::Return { value: Some(v), .. } => {
                    self.collect_nested_inout_mutations_expr(v, &local_shadowed, out);
                }
                Stmt::Break { value: Some(v), .. } => {
                    self.collect_nested_inout_mutations_expr(v, &local_shadowed, out);
                }
                Stmt::Assert { cond, .. } => {
                    self.collect_nested_inout_mutations_expr(cond, &local_shadowed, out);
                }
                Stmt::Phase { target, body, span } => {
                    let root = target.split('.').next().unwrap_or(target.as_str());
                    if !local_shadowed.contains(root) {
                        let path: Vec<String> =
                            target.split('.').map(|s| s.to_string()).collect();
                        out.push((path, *span, format!("`mutate {}`", target)));
                    }
                    self.collect_nested_inout_mutations_block(body, &local_shadowed, out);
                }
                Stmt::While { cond, body, .. } => {
                    self.collect_nested_inout_mutations_expr(cond, &local_shadowed, out);
                    self.collect_nested_inout_mutations_block(body, &local_shadowed, out);
                }
                Stmt::For {
                    binding,
                    iter,
                    step,
                    body,
                    ..
                } => {
                    self.collect_nested_inout_mutations_expr(iter, &local_shadowed, out);
                    if let Some(st) = step {
                        self.collect_nested_inout_mutations_expr(st, &local_shadowed, out);
                    }
                    let mut body_shadowed = local_shadowed.clone();
                    match binding {
                        ForBinding::Ident(n) => {
                            body_shadowed.insert(n.clone());
                        }
                        ForBinding::Tuple(ns) => {
                            for n in ns {
                                body_shadowed.insert(n.clone());
                            }
                        }
                    }
                    self.collect_nested_inout_mutations_block(body, &body_shadowed, out);
                }
                Stmt::Defer { body, .. } => {
                    self.collect_nested_inout_mutations_block(body, &local_shadowed, out);
                }
                Stmt::Expr { expr, .. } => {
                    self.collect_nested_inout_mutations_expr(expr, &local_shadowed, out);
                }
                Stmt::Return { value: None, .. }
                | Stmt::Break { value: None, .. }
                | Stmt::Continue { .. }
                | Stmt::Ghost { .. } => {}
            }
        }
        if let Some(tail) = &blk.tail {
            self.collect_nested_inout_mutations_expr(tail, &local_shadowed, out);
        }
    }

    /// `DEF-177` Law of Exclusivity (`E0820`): rejects any call `recv.method(args...)` or
    /// `f(args...)` where an argument expression mutates (`inout` / assignment / `mutate`) a path
    /// overlapping the live receiver `recv` or an earlier live argument path `args[i]` (`i < j`).
    pub(super) fn check_nested_inout_exclusivity(
        &mut self,
        label: &str,
        recv: Option<&Expr>,
        args: &[CallArg],
    ) {
        if args.is_empty() {
            return;
        }
        let recv_path = recv.and_then(extract_access_path);
        let arg_paths: Vec<Option<Vec<String>>> = args
            .iter()
            .map(|a| extract_access_path(&a.value))
            .collect();
        let empty_shadowed = BTreeSet::new();
        for (j, arg) in args.iter().enumerate() {
            let mut nested_muts = Vec::new();
            self.collect_nested_inout_mutations_expr(&arg.value, &empty_shadowed, &mut nested_muts);
            if nested_muts.is_empty() {
                continue;
            }
            if let Some(ref rp) = recv_path {
                for (mp, mspan, mdesc) in &nested_muts {
                    if access_paths_overlap(rp, mp) {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0820".into(),
                            message: format!(
                                "Law of Exclusivity violation in `{}`: argument mutates `{}` via {} while receiver `{}` is borrowed",
                                label,
                                mp.join("."),
                                mdesc,
                                rp.join(".")
                            ),
                            span: *mspan,
                            notes: vec![
                                "evaluate the mutating call into a separate `let` binding before calling the method on the same receiver".into(),
                            ],
                            counterexample: BTreeMap::new(),
                        });
                    }
                }
            }
            for ap_i in arg_paths.iter().take(j).flatten() {
                for (mp, mspan, mdesc) in &nested_muts {
                    if access_paths_overlap(ap_i, mp) {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0820".into(),
                            message: format!(
                                "Law of Exclusivity violation in `{}`: argument mutates `{}` via {} while earlier argument `{}` is live",
                                label,
                                mp.join("."),
                                mdesc,
                                ap_i.join(".")
                            ),
                            span: *mspan,
                            notes: vec![
                                "evaluate the mutating call into a separate `let` binding before passing overlapping arguments".into(),
                            ],
                            counterexample: BTreeMap::new(),
                        });
                    }
                }
            }
        }
    }

}
