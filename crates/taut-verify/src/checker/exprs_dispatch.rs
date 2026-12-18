use super::*;

impl CheckerCtx {
    #[inline(never)]
    pub(super) fn check_reveal_call(&mut self, args: &[CallArg], env: &mut L0Env, span: Span) {
        if !self.fn_state.in_ghost {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0703".into(),
                message: "`reveal(...)` is only allowed inside a scoped proof/ghost block (`assert ... by { ... }`, `assert { ... }`, or `ghost { ... }`)".into(),
                span,
                notes: vec![
                    "wrap `reveal(...)` inside `assert P by { reveal(f) }` or `ghost { reveal(f); ... }` so opaque definitions cannot leak into enclosing scope".into(),
                ],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
            return;
        }
        if args.len() != 1 {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0202".into(),
                message: format!("`reveal` expects 1 function identifier, found {}", args.len()),
                span,
                notes: vec!["usage: `reveal(my_opaque_fn)` inside a proof block".into()],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
            return;
        }
        match &args[0].value.kind {
            ExprKind::Ident(target_fn) => {
                if self.defs.all_fns.contains_key(target_fn) || self.defs.pure_fns.contains_key(target_fn) {
                    self.fn_state.cur_revealed_fns.insert(target_fn.clone());
                    env.revealed_fns.insert(target_fn.clone());
                    self.push_proof(
                        ObligationKind::FunctionalContract,
                        ObligationCategory::Assert,
                        ProofTier::L0Fast,
                        span,
                        format!("reveal `{}` definition in proof scope", target_fn),
                    );
                } else {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0201".into(),
                        message: format!("`reveal` target `{}` is not a known function", target_fn),
                        span: args[0].value.span,
                        notes: vec![],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
            }
            _ => {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0205".into(),
                    message: "`reveal` expects a function identifier (e.g. `reveal(fee)`)".into(),
                    span: args[0].value.span,
                    notes: vec![],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_expr_if(
        &mut self,
        expr_id: NodeId,
        cond: &Expr,
        then_block: &Block,
        else_branch: &Option<Box<Expr>>,
        cur_fn: &FnDecl,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
        mutable_vars: &BTreeSet<String>,
        active_mutate: &Option<String>,
        saw_return: &mut bool,
    ) {
        self.check_expr(
            cond,
            cur_fn,
            env,
            smt_int_vars,
            smt_premises,
            var_types,
            mutable_vars,
            active_mutate,
            saw_return,
        );
        self.check_redundant_type_invariant_if(expr_id, cond, cur_fn, var_types);
        let (audit_then_unreach, audit_else_unreach) =
            if self.fn_state.cur_branch_audit_active && !self.fn_state.in_ghost && !self.fn_state.in_spacer_retry {
                self.audit_check_if_branches(
                    expr_id,
                    cond,
                    else_branch.as_deref(),
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
                )
            } else {
                (false, false)
            };
        let pre_prem_len = smt_premises.len();
        let pre_call_rets: BTreeSet<String> = self.fn_state.cur_call_ret_syms.values().cloned().collect();
        let cond_anf = self.replace_call_ret_syms(cond);
        let pre_env = Box::new(env.clone());
        let mut then_env = Box::new(env.clone());
        then_env.assume_expr(cond, None);
        then_env.assume_float_expr(cond, None);
        let mut then_smt_vars = smt_int_vars.clone();
        let mut then_premises = smt_premises.clone();
        then_premises.push((cond_anf.clone(), BTreeMap::new()));
        let mut then_vars = var_types.clone();
        let mut then_mut = mutable_vars.clone();
        let entry_unsealed = self.fn_state.cur_unsealed_records.clone();
        let pre_if_kinds = self.snapshot_lexical_kind_maps();
        let mut m = active_mutate.clone();
        let prev_branch_audit_then = self.fn_state.cur_branch_audit_active;
        if audit_then_unreach {
            self.fn_state.cur_branch_audit_active = false;
        }
        self.check_block(
            then_block,
            cur_fn,
            &mut then_env,
            &mut then_smt_vars,
            &mut then_premises,
            &mut then_vars,
            &mut then_mut,
            &mut m,
            saw_return,
        );
        self.fn_state.cur_branch_audit_active = prev_branch_audit_then;
        let then_diverges = block_always_diverges(then_block);
        if !then_diverges {
            self.try_speculative_seal_unsealed(
                None,
                &mut then_env,
                &then_smt_vars,
                &mut then_premises,
                then_block.span,
            );
        }
        let then_unsealed = std::mem::replace(&mut self.fn_state.cur_unsealed_records, entry_unsealed.clone());
        self.restore_lexical_kind_maps(pre_if_kinds.clone(), false);
        let then_new_call_rets: BTreeSet<String> = self
            .fn_state.cur_call_ret_syms
            .values()
            .filter(|v| !pre_call_rets.contains(*v))
            .cloned()
            .collect();
        let pre_else_call_rets: BTreeSet<String> =
            self.fn_state.cur_call_ret_syms.values().cloned().collect();
        let mut else_state: Option<(
            Box<L0Env>,
            BTreeSet<String>,
            Vec<(Expr, BTreeMap<String, String>)>,
            BTreeSet<String>,
        )> = None;
        let else_diverges = else_branch.as_deref().is_some_and(expr_always_diverges);
        let implicit_else_entry_recs: Vec<(String, RecordDecl)> =
            if else_branch.is_none() && !entry_unsealed.is_empty() {
                entry_unsealed
                    .iter()
                    .map(|(k, (r, _, _))| (k.clone(), r.clone()))
                    .collect()
            } else {
                Vec::new()
            };
        let mut else_unsealed = entry_unsealed;
        let mut implicit_else_env: Option<Box<L0Env>> = None;
        if let Some(eb) = else_branch {
            let neg_cond = Expr {
                kind: ExprKind::Unary {
                    op: UnOp::Not,
                    expr: Box::new(cond_anf.clone()),
                },
                span: cond.span,
                id: Default::default(),
            };
            let mut else_env = Box::new(env.clone());
            else_env.assume_expr(&neg_cond, None);
            else_env.assume_float_expr(&neg_cond, None);
            let mut else_smt_vars = smt_int_vars.clone();
            let mut else_premises = smt_premises.clone();
            else_premises.push((neg_cond, BTreeMap::new()));
            let prev_branch_audit_else = self.fn_state.cur_branch_audit_active;
            if audit_else_unreach {
                self.fn_state.cur_branch_audit_active = false;
            }
            self.check_expr(
                eb,
                cur_fn,
                &mut else_env,
                &mut else_smt_vars,
                &mut else_premises,
                var_types,
                mutable_vars,
                active_mutate,
                saw_return,
            );
            self.fn_state.cur_branch_audit_active = prev_branch_audit_else;
            if !else_diverges {
                self.try_speculative_seal_unsealed(
                    None,
                    &mut else_env,
                    &else_smt_vars,
                    &mut else_premises,
                    eb.span,
                );
            }
            else_unsealed = std::mem::take(&mut self.fn_state.cur_unsealed_records);
            let else_new_call_rets: BTreeSet<String> = self
                .fn_state.cur_call_ret_syms
                .values()
                .filter(|v| !pre_else_call_rets.contains(*v))
                .cloned()
                .collect();
            else_state = Some((else_env, else_smt_vars, else_premises, else_new_call_rets));
            self.restore_lexical_kind_maps(pre_if_kinds, false);
        } else if !else_unsealed.is_empty() {
            // DEF-204: Speculatively seal records on the implicit `else` path (`!cond`),
            // matching explicit `else {}`, BEFORE `merge_mutated_targets_after_branches`
            // widens non-scalar fields mutated only in the `then` branch.
            let neg_cond = Expr {
                kind: ExprKind::Unary {
                    op: UnOp::Not,
                    expr: Box::new(cond_anf.clone()),
                },
                span: cond.span,
                id: Default::default(),
            };
            let mut ie_env = Box::new(env.clone());
            ie_env.assume_expr(&neg_cond, None);
            ie_env.assume_float_expr(&neg_cond, None);
            let mut ie_premises = smt_premises.clone();
            ie_premises.push((neg_cond, BTreeMap::new()));
            self.try_speculative_seal_unsealed(
                None,
                &mut ie_env,
                smt_int_vars,
                &mut ie_premises,
                cond.span,
            );
            else_unsealed = std::mem::take(&mut self.fn_state.cur_unsealed_records);
            implicit_else_env = Some(ie_env);
        }
        self.fn_state.cur_unsealed_records = match (then_diverges, else_diverges) {
            (false, true) => then_unsealed,
            (true, false) => else_unsealed,
            (true, true) => BTreeMap::new(),
            (false, false) => {
                let mut merged = then_unsealed;
                for (k, v) in else_unsealed {
                    merged.entry(k).or_insert(v);
                }
                merged
            }
        };
        // DEF-121: Capture sound joined L0 integer interval across surviving `if`/`else`
        // tails BEFORE dropping `then_env` / `else_env` (recovers bounds for impure `if` blocks).
        let joined_if_abs: Option<AbsInt> = if let Some(eb) = else_branch {
            let then_val = if then_diverges {
                None
            } else {
                then_block
                    .tail
                    .as_deref()
                    .map(|t| self.eval_checked_expr_abs_int(t, &then_env))
            };
            let else_val = if else_diverges {
                None
            } else {
                else_state
                    .as_ref()
                    .map(|(e_env, _, _, _)| self.eval_checked_expr_abs_int(eb, e_env))
            };
            match (then_diverges, else_diverges) {
                (false, true) => then_val,
                (true, false) => else_val,
                (false, false) => match (then_val, else_val) {
                    (Some(a), Some(b)) => Some(a.join(b)),
                    _ => None,
                },
                (true, true) => None,
            }
        } else {
            None
        };
        // Sibling-branch expected-type propagation for `if cond { E.A } else { .B }`!
        if !self.fn_state.cur_pending_dot_variants.is_empty()
            && let (Some(ttail), Some(eb)) = (&then_block.tail, else_branch)
        {
            let then_ty = self.infer_block_type_expected(then_block, None, var_types);
            let else_ty = self.infer_expr_type(eb, var_types);
            let is_enum_ty = |t: &TypeExpr| {
                matches!(
                    self.resolve_base_type(t),
                    TypeExpr::Named { ref name, .. }
                        if name != "Any"
                            && (self.defs.enums.contains_key(name)
                                || matches!(name.as_str(), "Option" | "Result"))
                )
            };
            if is_enum_ty(&then_ty) && !is_enum_ty(&else_ty) {
                self.apply_expected_type_to_dot_variants(
                    eb,
                    Some(&then_ty),
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
                );
            } else if is_enum_ty(&else_ty) && !is_enum_ty(&then_ty) {
                self.apply_expected_type_to_dot_variants(
                    ttail,
                    Some(&else_ty),
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
                );
            }
        }
        self.record_expr_abs_int(expr_id, joined_if_abs);

        let mut mutated = BTreeSet::new();
        self.collect_mutated_targets_in_block(then_block, var_types, &mut mutated);
        if let Some(eb) = else_branch {
            self.collect_mutated_targets_in_expr(eb, var_types, &mut mutated);
        }
        match (then_diverges, else_diverges) {
            (false, true) => {
                *env = *then_env;
                *smt_int_vars = then_smt_vars;
                *smt_premises = then_premises;
            }
            (true, false) => {
                if let Some((e_env, e_vars, e_prems, _)) = else_state {
                    *env = *e_env;
                    *smt_int_vars = e_vars;
                    *smt_premises = e_prems;
                } else {
                    let neg_cond = Expr {
                        kind: ExprKind::Unary {
                            op: UnOp::Not,
                            expr: Box::new(cond.clone()),
                        },
                        span: cond.span,
                        id: Default::default(),
                    };
                    env.assume_expr(&neg_cond, None);
                    env.assume_float_expr(&neg_cond, None);
                    if self.expr_smt_encodable(&neg_cond) {
                        smt_premises.push((neg_cond, BTreeMap::new()));
                    }
                    for (v, rec) in &implicit_else_entry_recs {
                        if !self.fn_state.cur_unsealed_records.contains_key(v) {
                            self.reassume_sealed_record_invariants(v, rec, env, smt_premises);
                        }
                    }
                }
            }
            (true, true) => {
                if !mutated.is_empty() {
                    self.widen_mutated_targets(
                        &mutated,
                        env,
                        smt_int_vars,
                        smt_premises,
                        var_types,
                    );
                }
            }
            (false, false) => {
                // Propagate sound path-survival guards for conditional early exits inside
                // `then`/`else` branches (e.g. `if c1 { ... } else if c2 { if bad { return }; ... }`),
                // BEFORE `merge_mutated_targets_after_branches` renames mutated pre-state vars!
                let mut cond_mut = BTreeSet::new();
                self.collect_mutated_targets_in_expr(cond, var_types, &mut cond_mut);
                if cond_mut.is_empty() && self.expr_smt_encodable(cond) {
                    let mut survival_guards: Vec<Expr> = Vec::new();
                    self.collect_surviving_early_exit_guards_block(
                        then_block,
                        cond,
                        var_types,
                        &mut survival_guards,
                    );
                    if let Some(eb) = else_branch {
                        let neg_cond = Expr {
                            kind: ExprKind::Unary {
                                op: UnOp::Not,
                                expr: Box::new(cond.clone()),
                            },
                            span: cond.span,
                            id: Default::default(),
                        };
                        self.collect_surviving_early_exit_guards_expr(
                            eb,
                            &neg_cond,
                            var_types,
                            &mut survival_guards,
                        );
                    }
                    for g in survival_guards {
                        smt_premises.push((g, BTreeMap::new()));
                    }
                }
                if !mutated.is_empty() {
                    let mut branch_envs = Vec::with_capacity(2);
                    branch_envs.push(*then_env);
                    if let Some((e_env, _, _, _)) = else_state {
                        branch_envs.push(*e_env);
                    } else if let Some(ie_env) = implicit_else_env {
                        branch_envs.push(*ie_env);
                    } else {
                        branch_envs.push(*pre_env);
                    }
                    let phi_ctx = if cond_mut.is_empty() && self.expr_smt_encodable(cond) {
                        Some((cond, then_block, else_branch.as_deref()))
                    } else {
                        None
                    };
                    self.merge_mutated_targets_after_branches(
                        &mutated,
                        &branch_envs,
                        phi_ctx,
                        env,
                        smt_int_vars,
                        smt_premises,
                        var_types,
                    );
                    self.reassume_sealed_mutated_records(
                        &mutated,
                        var_types,
                        active_mutate,
                        env,
                        smt_premises,
                    );
                } else if cond_mut.is_empty() && self.expr_smt_encodable(&cond_anf) {
                    self.propagate_guarded_branch_call_rets(
                        &cond_anf,
                        pre_prem_len,
                        &then_smt_vars,
                        &then_premises,
                        &then_new_call_rets,
                        smt_int_vars,
                        smt_premises,
                    );
                    if let Some((_, e_vars, e_prems, e_new_rets)) = &else_state {
                        let neg_cond = Expr {
                            kind: ExprKind::Unary {
                                op: UnOp::Not,
                                expr: Box::new(cond_anf.clone()),
                            },
                            span: cond.span,
                            id: Default::default(),
                        };
                        self.propagate_guarded_branch_call_rets(
                            &neg_cond,
                            pre_prem_len,
                            e_vars,
                            e_prems,
                            e_new_rets,
                            smt_int_vars,
                            smt_premises,
                        );
                    }
                }
            }
        }
    }

    /// Propagates path-conditioned postconditions and ANF equalities of branch-local
    /// call return symbols (`__call_ret_*`) and any branch-local intermediates transitively
    /// referenced by them. Never hoists branch-guarded calls out of their exact `guard => ...`
    /// path condition (preserving evaluation order and precondition safety).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn propagate_guarded_branch_call_rets(
        &self,
        guard_expr: &Expr,
        pre_prem_len: usize,
        b_smt_vars: &BTreeSet<String>,
        b_premises: &[(Expr, BTreeMap<String, String>)],
        b_new_call_rets: &BTreeSet<String>,
        outer_smt_vars: &mut BTreeSet<String>,
        outer_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        let mut tracked: BTreeSet<String> = b_new_call_rets.clone();
        for v in b_smt_vars {
            if v.starts_with("__call_ret_") && !outer_smt_vars.contains(v) {
                outer_smt_vars.insert(v.clone());
                tracked.insert(v.clone());
            }
        }
        if tracked.is_empty() {
            return;
        }
        let branch_local_ints: Vec<String> = b_smt_vars
            .iter()
            .filter(|v| {
                !outer_smt_vars.contains(*v)
                    && !self.fn_state.cur_bool_vars.contains(*v)
                    && !self.fn_state.cur_float_sorts.contains_key(*v)
                    && !self.fn_state.cur_adt_vars.contains_key(*v)
                    && !self.fn_state.cur_ghost_view_sorts.contains_key(*v)
            })
            .cloned()
            .collect();
        let branch_slice = b_premises.get(pre_prem_len + 1..).unwrap_or(&[]);
        loop {
            let mut added = false;
            for (p, s) in branch_slice {
                if !s.is_empty() {
                    continue;
                }
                if tracked.iter().any(|r| expr_mentions_ident(p, r)) {
                    for lv in &branch_local_ints {
                        if !tracked.contains(lv) && expr_mentions_ident(p, lv) {
                            outer_smt_vars.insert(lv.clone());
                            tracked.insert(lv.clone());
                            added = true;
                        }
                    }
                }
            }
            if !added {
                break;
            }
        }
        for (p, s) in branch_slice {
            if s.is_empty() && tracked.iter().any(|r| expr_mentions_ident(p, r)) {
                outer_premises.push((
                    Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Implies,
                            left: Box::new(guard_expr.clone()),
                            right: Box::new(p.clone()),
                        },
                        span: p.span,
                        id: Default::default(),
                    },
                    BTreeMap::new(),
                ));
            }
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_expr_match(
        &mut self,
        expr: &Expr,
        scrutinee: &Expr,
        arms: &[MatchArm],
        cur_fn: &FnDecl,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
        mutable_vars: &BTreeSet<String>,
        active_mutate: &Option<String>,
        saw_return: &mut bool,
    ) {
        self.check_expr(
            scrutinee,
            cur_fn,
            env,
            smt_int_vars,
            smt_premises,
            var_types,
            mutable_vars,
            active_mutate,
            saw_return,
        );
        let st = self.infer_expr_type(scrutinee, var_types);
        if Self::opt_chain_wrap_call_arg(arms).is_some()
            && !self.check_opt_chain_receiver(&st, expr.span)
        {
            return;
        }
        self.validate_match_patterns(&st, arms);
        self.check_match_exhaustiveness(&st, arms, cur_fn, expr.span);
        // Running fallthrough state across match arms so side effects from a failed
        // earlier arm guard (`pat1 if { x = 2; false } => ...`) are soundly merged
        // before checking subsequent arms!
        let mut fall_env = Box::new(env.clone());
        let mut fall_smt_vars = smt_int_vars.clone();
        let mut fall_premises = smt_premises.clone();
        let mut mutated = BTreeSet::new();
        let mut branch_envs: Vec<L0Env> = Vec::new();
        let mut joined_match_abs: Option<AbsInt> = None;
        let mut surviving_outer_states: Vec<(
            Box<L0Env>,
            BTreeSet<String>,
            Vec<(Expr, BTreeMap<String, String>)>,
            BTreeSet<String>,
        )> = Vec::new();
        let audit_scr_ok = self.fn_state.cur_branch_audit_active
            && !self.fn_state.in_ghost
            && !self.fn_state.in_spacer_retry
            && self.audit_match_scrutinee_ok(expr.id, scrutinee, var_types);
        let mut audit_prior_failed: Vec<Expr> = Vec::new();
        let mut fall_unsealed = self.fn_state.cur_unsealed_records.clone();
        let mut merged_match_unsealed = BTreeMap::new();
        for (arm_idx, arm) in arms.iter().enumerate() {
            let (audit_arm_unreach, audit_arm_cond) = if audit_scr_ok {
                self.audit_check_match_arm(
                    arm_idx,
                    scrutinee,
                    arm,
                    &audit_prior_failed,
                    &fall_env,
                    &fall_smt_vars,
                    &fall_premises,
                    var_types,
                )
            } else {
                (false, None)
            };
            let prev_branch_audit_arm = self.fn_state.cur_branch_audit_active;
            if audit_arm_unreach {
                self.fn_state.cur_branch_audit_active = false;
            }
            let mut arm_vars = var_types.clone();
            self.bind_match_arm_types(&st, arm, &mut arm_vars);
            if let Some(g) = &arm.guard {
                self.collect_mutated_targets_in_expr(g, &arm_vars, &mut mutated);
            }
            self.collect_mutated_targets_in_expr(&arm.body, &arm_vars, &mut mutated);
            let mut arm_env = Box::new((*fall_env).clone());
            let mut arm_smt_vars = fall_smt_vars.clone();
            let mut arm_premises = fall_premises.clone();
            if audit_scr_ok {
                for pf in &audit_prior_failed {
                    arm_env.assume_expr(pf, None);
                    arm_premises.push((pf.clone(), BTreeMap::new()));
                }
                if let Some(ref ac) = audit_arm_cond
                    && !audit_arm_unreach
                {
                    arm_env.assume_expr(ac, None);
                    arm_premises.push((ac.clone(), BTreeMap::new()));
                }
            }
            let base_premise_count = arm_premises.len();
            // Assume type facts for all bound pattern variables (including nested & tuple patterns)
            let mut bound_names = BTreeSet::new();
            for p in &arm.patterns {
                collect_pattern_bindings(p, &mut bound_names);
            }
            let arm_scope_span = arm
                .guard
                .as_ref()
                .map(|g| g.span.merge(arm.body.span))
                .unwrap_or(arm.body.span);
            let mut arm_scope_vars = BTreeMap::new();
            let pre_arm_kinds = self.snapshot_lexical_kind_maps();
            for bname in &bound_names {
                if let Some(bty) = arm_vars.get(bname).cloned() {
                    arm_env.remove_var_and_fields(bname);
                    if var_types.contains_key(bname) || fall_smt_vars.contains(bname) {
                        let outer_alias = self.fresh_internal_name(&format!("__match_outer_{}", bname));
                        if let Some(&sk) = self.fn_state.cur_int_var_kinds.get(bname) {
                            self.fn_state.cur_int_var_kinds.insert(outer_alias.clone(), sk);
                        }
                        if let Some(&esk) = self.fn_state.cur_elem_int_kinds.get(bname) {
                            self.fn_state.cur_elem_int_kinds.insert(outer_alias.clone(), esk);
                        }
                        rename_ident_in_premises(&mut arm_premises, bname, &outer_alias);
                        if arm_smt_vars.remove(bname) {
                            arm_smt_vars.insert(outer_alias);
                        }
                    }
                    self.clear_var_and_field_kinds(bname);
                    if let Some(clean) = unshadow_semantic_name(bname) {
                        self.push_semantic_binding_def(arm_scope_span, clean.clone(), arm.span);
                        if let Some(disp) = semantic_display_type(&bty) {
                            arm_scope_vars.insert(clean, disp);
                        }
                    }
                    self.assume_type_facts(
                        bname,
                        &bty,
                        &mut arm_env,
                        &mut arm_smt_vars,
                        &mut arm_premises,
                    );
                }
            }
            self.push_semantic_scope(arm_scope_span, arm_scope_vars);
            // Narrow L0 intervals & Z3 facts for integer/range/`@` binding patterns!
            if !arm.patterns.is_empty() {
                let pat_interval = |p: &Pattern| -> Option<(i128, i128)> {
                    fn inner(p: &Pattern) -> Option<(i128, i128)> {
                        match p {
                            Pattern::Int(n, _) => Some((*n as i128, *n as i128)),
                            Pattern::Range { start, end, inclusive, .. } => {
                                let hi = if *inclusive { *end as i128 } else { (*end as i128) - 1 };
                                let lo = *start as i128;
                                if lo <= hi { Some((lo, hi)) } else { None }
                            }
                            Pattern::Bind { pat, .. } => inner(pat),
                            _ => None,
                        }
                    }
                    inner(p)
                };
                let mut hull: Option<(i128, i128)> = None;
                let mut all_int_ranges = true;
                for p in &arm.patterns {
                    if let Some((lo, hi)) = pat_interval(p) {
                        hull = Some(match hull {
                            None => (lo, hi),
                            Some((a, b)) => (a.min(lo), b.max(hi)),
                        });
                    } else {
                        all_int_ranges = false;
                    }
                    // Direct `name @ pat` binding narrowing
                    if let Pattern::Bind { name, pat, span } = p {
                        if name != "_" {
                            if let Some((lo, hi)) = pat_interval(pat) {
                                let iv = taut_prove::l0::AbsInt::top().refine_interval(taut_prove::l0::Interval { min: lo, max: hi });
                                arm_env.ints.insert(name.clone(), iv);
                                arm_smt_vars.insert(name.clone());
                                if lo >= i64::MIN as i128 && hi <= i64::MAX as i128 {
                                    let ge = Expr {
                                        kind: ExprKind::Binary {
                                            op: BinOp::Ge,
                                            left: Box::new(Expr { kind: ExprKind::Ident(name.clone()), span: *span , id: Default::default() }),
                                            right: Box::new(Expr { kind: ExprKind::Int(lo as i64), span: *span , id: Default::default() }),
                                        },
                                        span: *span,
                                     id: Default::default() };
                                    let le = Expr {
                                        kind: ExprKind::Binary {
                                            op: BinOp::Le,
                                            left: Box::new(Expr { kind: ExprKind::Ident(name.clone()), span: *span , id: Default::default() }),
                                            right: Box::new(Expr { kind: ExprKind::Int(hi as i64), span: *span , id: Default::default() }),
                                        },
                                        span: *span,
                                     id: Default::default() };
                                    arm_premises.push((ge, BTreeMap::new()));
                                    arm_premises.push((le, BTreeMap::new()));
                                }
                            }
                        }
                    }
                }
                if all_int_ranges {
                    if let (Some((lo, hi)), ExprKind::Ident(sname)) = (hull, &scrutinee.kind) {
                        let iv = taut_prove::l0::AbsInt::top().refine_interval(taut_prove::l0::Interval { min: lo, max: hi });
                        arm_env.ints.insert(sname.clone(), iv);
                        arm_smt_vars.insert(sname.clone());
                        if lo >= i64::MIN as i128 && hi <= i64::MAX as i128 {
                            let sp = arm.span;
                            let ge = Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Ge,
                                    left: Box::new(Expr { kind: ExprKind::Ident(sname.clone()), span: sp , id: Default::default() }),
                                    right: Box::new(Expr { kind: ExprKind::Int(lo as i64), span: sp , id: Default::default() }),
                                },
                                span: sp,
                             id: Default::default() };
                            let le = Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Le,
                                    left: Box::new(Expr { kind: ExprKind::Ident(sname.clone()), span: sp , id: Default::default() }),
                                    right: Box::new(Expr { kind: ExprKind::Int(hi as i64), span: sp , id: Default::default() }),
                                },
                                span: sp,
                             id: Default::default() };
                            arm_premises.push((ge, BTreeMap::new()));
                            arm_premises.push((le, BTreeMap::new()));
                        }
                    }
                }
                // Record pattern field narrowing (`Pair { tag = 7, val }` -> `p.tag == 7` & `val == p.val`).
                // Skip if a pattern binder shadows the scrutinee root so we never emit `p == p.p`.
                let scrutinee_shadowed = bound_names
                    .iter()
                    .any(|bn| premise_mentions_target(scrutinee, &BTreeMap::new(), bn));
                if !scrutinee_shadowed
                    && arm.patterns.len() == 1
                    && matches!(&arm.patterns[0], Pattern::Record { .. })
                {
                    self.assume_record_pattern_field_facts(
                        scrutinee,
                        &arm.patterns[0],
                        arm.span,
                        &arm_vars,
                        &mut arm_env,
                        &mut arm_smt_vars,
                        &mut arm_premises,
                    );
                }
            }
            let prev_adt_vars = self.fn_state.cur_adt_vars.clone();
            let prev_var_type_names = self.fn_state.cur_var_type_names.clone();
            let prev_adt_subterms = self.fn_state.cur_adt_subterms.clone();
            let adt_scrutinee_shadowed = bound_names
                .iter()
                .any(|bn| premise_mentions_target(scrutinee, &BTreeMap::new(), bn));
            if !adt_scrutinee_shadowed {
                self.assume_adt_match_arm_facts(
                    scrutinee,
                    &st,
                    arm,
                    &mut arm_smt_vars,
                    &mut arm_premises,
                );
            }
            self.assume_variant_where_in_match_arm(
                &st,
                arm,
                &mut arm_env,
                &mut arm_smt_vars,
                &mut arm_premises,
            );
            // DEF-233: Propagate callee variant-conditional `ensures match result { Ok(v) => P, ... }`
            // into matching `match` arms (`Ok(tx_in) => ...`, `Some(v) => ...`)!
            if arm.patterns.len() == 1 {
                let scrut_var_key = self
                    .fn_state
                    .cur_call_ret_syms
                    .get(&(scrutinee.span.start, scrutinee.span.end))
                    .cloned()
                    .or_else(|| match &scrutinee.kind {
                        ExprKind::Ident(nm) => Some(nm.clone()),
                        _ => None,
                    });
                if let Some(sk) = scrut_var_key
                    && let Some(var_arms) = self.fn_state.cur_variant_ensures.get(&sk).cloned()
                {
                    let pat_info: Option<(&str, Option<&str>)> = match &arm.patterns[0] {
                        Pattern::Variant { name, binding, .. } => {
                            let short = name.rsplit('.').next().unwrap_or(name.as_str());
                            let b = binding.as_deref().filter(|s| *s != "_");
                            Some((short, b))
                        }
                        Pattern::Ident(nm, _) if nm.rsplit('.').next() == Some("None") => {
                            Some(("None", None))
                        }
                        _ => None,
                    };
                    if let Some((ptag, pbinder_opt)) = pat_info {
                        for (etag, ebinder_opt, epred) in &var_arms {
                            if etag == ptag {
                                if let (Some(eb), Some(pb)) = (ebinder_opt, pbinder_opt) {
                                    let inst = Self::subst_variant_binder(epred, eb, pb);
                                    self.assume_instantiated_variant_pred(
                                        &inst,
                                        &mut arm_env,
                                        &mut arm_smt_vars,
                                        &mut arm_premises,
                                        &arm_vars,
                                    );
                                } else if ebinder_opt.is_none() {
                                    self.assume_instantiated_variant_pred(
                                        epred,
                                        &mut arm_env,
                                        &mut arm_smt_vars,
                                        &mut arm_premises,
                                        &arm_vars,
                                    );
                                }
                            }
                        }
                    }
                }
            }
            self.fn_state.cur_unsealed_records = fall_unsealed.clone();
            if let Some(g) = &arm.guard {
                let mut guard_muts = BTreeSet::new();
                self.collect_mutated_targets_in_expr(g, &arm_vars, &mut guard_muts);
                // Keep only targets rooted outside this arm's local pattern bindings
                guard_muts.retain(|tgt| {
                    !bound_names
                        .iter()
                        .any(|b| crate::l0::key_matches_var(tgt, b))
                });
                self.check_expr(
                    g,
                    cur_fn,
                    &mut arm_env,
                    &mut arm_smt_vars,
                    &mut arm_premises,
                    &arm_vars,
                    mutable_vars,
                    active_mutate,
                    saw_return,
                );
                fall_unsealed = self.fn_state.cur_unsealed_records.clone();
                if !guard_muts.is_empty() {
                    let pre_arm_fall = (*fall_env).clone();
                    let post_guard_env = (*arm_env).clone();
                    self.merge_mutated_targets_after_branches(
                        &guard_muts,
                        &[pre_arm_fall, post_guard_env],
                        None,
                        &mut fall_env,
                        &mut fall_smt_vars,
                        &mut fall_premises,
                        var_types,
                    );
                }
                arm_env.assume_expr(g, None);
                arm_env.assume_float_expr(g, None);
                if self.expr_smt_encodable(g) {
                    arm_premises.push((g.clone(), BTreeMap::new()));
                }
            }
            // Snapshot pattern+guard narrowing on the heap ONLY when needed (when at most 1 arm
            // has survived so far and `arms.len() >= 2`), keeping debug stack frames flat!
            let arm_diverges = expr_always_diverges(&arm.body);
            let pre_body_snap = if !arm_diverges && arms.len() >= 2 && surviving_outer_states.is_empty() {
                Some((
                    arm_env.clone(),
                    arm_smt_vars.clone(),
                    arm_premises.get(base_premise_count..).unwrap_or(&[]).to_vec(),
                ))
            } else {
                None
            };
            self.check_expr(
                &arm.body,
                cur_fn,
                &mut arm_env,
                &mut arm_smt_vars,
                &mut arm_premises,
                &arm_vars,
                mutable_vars,
                active_mutate,
                saw_return,
            );
            if !arm_diverges {
                self.try_speculative_seal_unsealed(
                    None,
                    &mut arm_env,
                    &arm_smt_vars,
                    &mut arm_premises,
                    arm.body.span,
                );
            }
            let arm_unsealed = std::mem::take(&mut self.fn_state.cur_unsealed_records);
            if !arm_diverges {
                for (k, v) in arm_unsealed {
                    merged_match_unsealed.entry(k).or_insert(v);
                }
            }
            self.fn_state.cur_adt_vars = prev_adt_vars;
            self.fn_state.cur_var_type_names = prev_var_type_names;
            self.fn_state.cur_adt_subterms = prev_adt_subterms;
            self.restore_lexical_kind_maps(pre_arm_kinds, false);
            self.fn_state.cur_branch_audit_active = prev_branch_audit_arm;
            if audit_scr_ok
                && let Some(ac) = audit_arm_cond
            {
                let guard_pure = arm.guard.as_ref().is_none_or(|g| {
                    let mut gm = BTreeSet::new();
                    self.collect_mutated_targets_in_expr(g, var_types, &mut gm);
                    gm.is_empty()
                });
                if guard_pure {
                    audit_prior_failed.push(redundant_check::audit_negate(&ac));
                }
            }
            if !arm_diverges {
                if let Some((pre_env, pre_vars, pre_prems)) = pre_body_snap {
                    surviving_outer_states.push((pre_env, pre_vars, pre_prems, bound_names));
                } else if arms.len() >= 2 {
                    // 2+ surviving arms: mark count > 1 without cloning another L0Env!
                    surviving_outer_states.push((
                        Box::default(),
                        BTreeSet::new(),
                        Vec::new(),
                        BTreeSet::new(),
                    ));
                }
                let arm_abs = self.eval_checked_expr_abs_int(&arm.body, &arm_env);
                joined_match_abs = Some(match joined_match_abs {
                    Some(prev) => prev.join(arm_abs),
                    None => arm_abs,
                });
                branch_envs.push(*arm_env);
            }
        }
        let has_unguarded_catchall_unsealed = arms.iter().any(|a| {
            a.guard.is_none() && a.patterns.iter().any(pattern_is_irrefutable)
        });
        if arms.is_empty()
            || (!has_unguarded_catchall_unsealed && arms.iter().any(|a| a.guard.is_some()))
        {
            for (k, v) in fall_unsealed {
                merged_match_unsealed.entry(k).or_insert(v);
            }
        }
        self.fn_state.cur_unsealed_records = merged_match_unsealed;
        // Sibling-branch expected-type propagation for `match` (including `opt ?? .Idle`):
        // if at least one arm has a concrete Enum/Option/Result type, propagate it to any
        // target-typed `.Variant` in sibling arms!
        if !self.fn_state.cur_pending_dot_variants.is_empty() {
            let mut sibling_enum_ty: Option<TypeExpr> = None;
            for arm in arms {
                let mut av = var_types.clone();
                self.bind_match_arm_types(&st, arm, &mut av);
                let aty = self.infer_expr_type(&arm.body, &av);
                let abase = self.resolve_base_type(&aty);
                if matches!(
                    &abase,
                    TypeExpr::Named { name, .. }
                        if name != "Any"
                            && (self.defs.enums.contains_key(name)
                                || matches!(name.as_str(), "Option" | "Result"))
                ) {
                    sibling_enum_ty = Some(aty);
                    break;
                }
            }
            if let Some(ref sib_ty) = sibling_enum_ty {
                for arm in arms {
                    let mut av = var_types.clone();
                    self.bind_match_arm_types(&st, arm, &mut av);
                    self.apply_expected_type_to_dot_variants(
                        &arm.body,
                        Some(sib_ty),
                        env,
                        smt_int_vars,
                        smt_premises,
                        &av,
                    );
                }
            }
        }
        self.record_expr_abs_int(expr.id, joined_match_abs);
        // If `match` has a UNIQUE surviving arm (all other arms diverge, e.g. `let ... else`),
        // any normal exit MUST have passed through that arm: soundly propagate outer-variable
        // pattern narrowing (`p.tag == 7`, `x in lo..=hi`, etc.) into the post-match environment!
        if surviving_outer_states.len() == 1 && arms.len() >= 2 {
            let (sole_env, sole_smt_vars, sole_new_premises, sole_bound) =
                surviving_outer_states.pop().unwrap();
            Self::propagate_unique_surviving_match_arm(
                &sole_env,
                sole_smt_vars,
                sole_new_premises,
                &sole_bound,
                var_types,
                &mutated,
                env,
                smt_int_vars,
                smt_premises,
            );
        }
        if !mutated.is_empty() {
            if branch_envs.is_empty() {
                self.widen_mutated_targets(
                    &mutated,
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
                );
            } else {
                // Conservatively include running fallthrough state if match has guards without an unguarded fallback
                let has_unguarded_catchall = arms.iter().any(|a| {
                    a.guard.is_none()
                        && a.patterns.iter().any(pattern_is_irrefutable)
                });
                if !has_unguarded_catchall && arms.iter().any(|a| a.guard.is_some()) {
                    branch_envs.push(*fall_env);
                }
                self.merge_mutated_targets_after_branches(
                    &mutated,
                    &branch_envs,
                    None,
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
                );
                self.reassume_sealed_mutated_records(
                    &mutated,
                    var_types,
                    active_mutate,
                    env,
                    smt_premises,
                );
            }
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn assume_record_pattern_field_facts(
        &mut self,
        scrutinee: &Expr,
        pat: &Pattern,
        arm_span: Span,
        arm_vars: &BTreeMap<String, TypeExpr>,
        arm_env: &mut L0Env,
        arm_smt_vars: &mut BTreeSet<String>,
        arm_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        let Pattern::Record { fields, .. } = pat else {
            return;
        };
        let Some(sname) = expr_simple_path(scrutinee) else {
            return;
        };
        for (fname, fpat) in fields {
            let fk = format!("{}.{}", sname, fname);
            let fk_expr = Expr {
                kind: ExprKind::Ident(fk.clone()),
                span: arm_span,
                id: Default::default(),
            };
            match fpat {
                Pattern::Int(n, sp) => {
                    let cur = arm_env.get_int(&fk);
                    arm_env.set_int(
                        fk.clone(),
                        cur.refine_interval(taut_prove::l0::Interval::exact(*n as i128)),
                    );
                    arm_smt_vars.insert(fk.clone());
                    arm_premises.push((
                        Self::make_bind_eq(
                            fk,
                            Expr { kind: ExprKind::Int(*n), span: *sp, id: Default::default() },
                            *sp,
                        ),
                        BTreeMap::new(),
                    ));
                }
                Pattern::Range { start, end, inclusive, span } => {
                    let lo = *start as i128;
                    let hi = if *inclusive { *end as i128 } else { (*end as i128) - 1 };
                    if lo <= hi {
                        let cur = arm_env.get_int(&fk);
                        arm_env.set_int(
                            fk.clone(),
                            cur.refine_interval(taut_prove::l0::Interval { min: lo, max: hi }),
                        );
                        arm_smt_vars.insert(fk.clone());
                        if lo >= i64::MIN as i128 && hi <= i64::MAX as i128 {
                            arm_premises.push((
                                Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::Ge,
                                        left: Box::new(fk_expr.clone()),
                                        right: Box::new(Expr { kind: ExprKind::Int(lo as i64), span: *span, id: Default::default() }),
                                    },
                                    span: *span,
                                    id: Default::default(),
                                },
                                BTreeMap::new(),
                            ));
                            arm_premises.push((
                                Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::Le,
                                        left: Box::new(fk_expr),
                                        right: Box::new(Expr { kind: ExprKind::Int(hi as i64), span: *span, id: Default::default() }),
                                    },
                                    span: *span,
                                    id: Default::default(),
                                },
                                BTreeMap::new(),
                            ));
                        }
                    }
                }
                Pattern::Bool(b, sp) => {
                    arm_env.bools.insert(fk.clone(), *b);
                    self.fn_state.cur_bool_vars.insert(fk.clone());
                    arm_premises.push((
                        Self::make_bind_eq(
                            fk,
                            Expr { kind: ExprKind::Bool(*b), span: *sp, id: Default::default() },
                            *sp,
                        ),
                        BTreeMap::new(),
                    ));
                }
                Pattern::Ident(bname, sp) if bname != "_" => {
                    let f_abs = arm_env.get_int(&fk);
                    let b_cur = arm_env.get_int(bname);
                    arm_env.set_int(bname.clone(), b_cur.meet_preserving_wide(f_abs));
                    arm_env.diffs.insert((bname.clone(), fk.clone()), 0);
                    arm_env.diffs.insert((fk.clone(), bname.clone()), 0);
                    arm_env.add_linear_var_eq(bname, &fk);
                    if arm_vars.get(bname).is_some_and(|t| self.is_int_ty(t)) {
                        arm_smt_vars.insert(bname.clone());
                        arm_smt_vars.insert(fk.clone());
                        arm_premises.push((
                            Self::make_bind_eq(bname.clone(), fk_expr, *sp),
                            BTreeMap::new(),
                        ));
                    } else if arm_vars.get(bname).is_some_and(|t| self.is_bool_ty(t)) {
                        self.fn_state.cur_bool_vars.insert(bname.clone());
                        self.fn_state.cur_bool_vars.insert(fk.clone());
                        arm_premises.push((
                            Self::make_bind_eq(bname.clone(), fk_expr, *sp),
                            BTreeMap::new(),
                        ));
                    }
                }
                _ => {}
            }
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn propagate_unique_surviving_match_arm(
        sole_env: &L0Env,
        sole_smt_vars: BTreeSet<String>,
        sole_new_premises: Vec<(Expr, BTreeMap<String, String>)>,
        sole_bound: &BTreeSet<String>,
        var_types: &BTreeMap<String, TypeExpr>,
        mutated: &BTreeSet<String>,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        let is_safe_outer = |k: &str| {
            let root = k.split('.').next().unwrap_or(k);
            var_types.contains_key(root)
                && !sole_bound.contains(root)
                && !mutated.contains(k)
                && !mutated.contains(root)
        };
        for (k, abs) in &sole_env.ints {
            if is_safe_outer(k) {
                let cur = env.get_int(k);
                env.set_int(k.clone(), cur.meet_preserving_wide(*abs));
            }
        }
        for (k, &bval) in &sole_env.bools {
            if is_safe_outer(k) {
                env.bools.insert(k.clone(), bval);
            }
        }
        for v in sole_smt_vars {
            if is_safe_outer(&v) {
                smt_int_vars.insert(v);
            }
        }
        for (p, s) in sole_new_premises {
            let mentions_local = sole_bound
                .iter()
                .any(|b| premise_mentions_target(&p, &s, b))
                || mutated
                    .iter()
                    .any(|m| premise_mentions_target(&p, &s, m));
            if !mentions_local {
                smt_premises.push((p, s));
            }
        }
    }

}
