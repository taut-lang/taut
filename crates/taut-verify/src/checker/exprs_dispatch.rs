use super::*;

impl CheckerCtx {
    #[inline(never)]
    pub(super) fn check_reveal_call(&mut self, args: &[CallArg], env: &mut L0Env, span: Span) {
        if args.len() != 1 {
            self.diagnostics.push(Diagnostic {
                code: "E0202".into(),
                message: format!("`reveal` expects 1 function identifier, found {}", args.len()),
                span,
                notes: vec!["usage: `reveal(my_opaque_fn)` inside a proof block".into()],
                counterexample: BTreeMap::new(),
            });
            return;
        }
        match &args[0].value.kind {
            ExprKind::Ident(target_fn) => {
                if self.all_fns.contains_key(target_fn) || self.pure_fns.contains_key(target_fn) {
                    self.cur_revealed_fns.insert(target_fn.clone());
                    env.revealed_fns.insert(target_fn.clone());
                    self.proofs.push(ProofRecord {
                        obligation: format!("reveal `{}` definition in proof scope", target_fn),
                        tier: ProofTier::L0Fast,
                        span,
                    });
                } else {
                    self.diagnostics.push(Diagnostic {
                        code: "E0201".into(),
                        message: format!("`reveal` target `{}` is not a known function", target_fn),
                        span: args[0].value.span,
                        notes: vec![],
                        counterexample: BTreeMap::new(),
                    });
                }
            }
            _ => {
                self.diagnostics.push(Diagnostic {
                    code: "E0205".into(),
                    message: "`reveal` expects a function identifier (e.g. `reveal(fee)`)".into(),
                    span: args[0].value.span,
                    notes: vec![],
                    counterexample: BTreeMap::new(),
                });
            }
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_expr_if(
        &mut self,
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
        let pre_prem_len = smt_premises.len();
        let pre_env = Box::new(env.clone());
        let mut then_env = Box::new(env.clone());
        then_env.assume_expr(cond, None);
        then_env.assume_float_expr(cond, None);
        let mut then_smt_vars = smt_int_vars.clone();
        let mut then_premises = smt_premises.clone();
        then_premises.push((cond.clone(), BTreeMap::new()));
        let mut then_vars = var_types.clone();
        let mut then_mut = mutable_vars.clone();
        let mut m = active_mutate.clone();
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
        let mut else_state: Option<(
            Box<L0Env>,
            BTreeSet<String>,
            Vec<(Expr, BTreeMap<String, String>)>,
        )> = None;
        if let Some(eb) = else_branch {
            let neg_cond = Expr {
                kind: ExprKind::Unary {
                    op: UnOp::Not,
                    expr: Box::new(cond.clone()),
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
            else_state = Some((else_env, else_smt_vars, else_premises));
        }
        let then_diverges = block_always_diverges(then_block);
        let else_diverges = else_branch.as_deref().is_some_and(expr_always_diverges);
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
                if let Some((e_env, e_vars, e_prems)) = else_state {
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
                    if let Some((e_env, _, _)) = else_state {
                        branch_envs.push(*e_env);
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
                } else if cond_mut.is_empty() && self.expr_smt_encodable(cond) {
                    // Propagate guarded postconditions of newly created branch call-return symbols
                    // (`__call_ret_*`) when the branch condition is pure & SMT-encodable and no
                    // variables are mutated across branches (e.g. `if ok { p.commit() } else { p.cancel() }`).
                    let mut new_then_rets: Vec<String> = Vec::new();
                    for v in &then_smt_vars {
                        if v.starts_with("__call_ret_") && !smt_int_vars.contains(v) {
                            smt_int_vars.insert(v.clone());
                            new_then_rets.push(v.clone());
                        }
                    }
                    if !new_then_rets.is_empty() {
                        for (p, s) in then_premises.iter().skip(pre_prem_len + 1) {
                            if s.is_empty()
                                && new_then_rets
                                    .iter()
                                    .any(|r| expr_mentions_ident(p, r))
                            {
                                smt_premises.push((
                                    Expr {
                                        kind: ExprKind::Binary {
                                            op: BinOp::Implies,
                                            left: Box::new(cond.clone()),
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
                    if let Some((_, e_vars, e_prems)) = &else_state {
                        let neg_cond = Expr {
                            kind: ExprKind::Unary {
                                op: UnOp::Not,
                                expr: Box::new(cond.clone()),
                            },
                            span: cond.span,
                            id: Default::default(),
                        };
                        let mut new_else_rets: Vec<String> = Vec::new();
                        for v in e_vars {
                            if v.starts_with("__call_ret_") && !smt_int_vars.contains(v) {
                                smt_int_vars.insert(v.clone());
                                new_else_rets.push(v.clone());
                            }
                        }
                        if !new_else_rets.is_empty() {
                            for (p, s) in e_prems.iter().skip(pre_prem_len + 1) {
                                if s.is_empty()
                                    && new_else_rets
                                        .iter()
                                        .any(|r| expr_mentions_ident(p, r))
                                {
                                    smt_premises.push((
                                        Expr {
                                            kind: ExprKind::Binary {
                                                op: BinOp::Implies,
                                                left: Box::new(neg_cond.clone()),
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
                    }
                }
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
        let mut surviving_outer_states: Vec<(
            Box<L0Env>,
            BTreeSet<String>,
            Vec<(Expr, BTreeMap<String, String>)>,
            BTreeSet<String>,
        )> = Vec::new();
        for arm in arms {
            let mut arm_vars = var_types.clone();
            self.bind_match_arm_types(&st, arm, &mut arm_vars);
            if let Some(g) = &arm.guard {
                self.collect_mutated_targets_in_expr(g, &arm_vars, &mut mutated);
            }
            self.collect_mutated_targets_in_expr(&arm.body, &arm_vars, &mut mutated);
            let mut arm_env = Box::new((*fall_env).clone());
            let mut arm_smt_vars = fall_smt_vars.clone();
            let mut arm_premises = fall_premises.clone();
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
            for bname in &bound_names {
                if let Some(bty) = arm_vars.get(bname).cloned() {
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
                // Record pattern field narrowing (`Pair { tag = 7, val }` -> `p.tag == 7` & `val == p.val`)
                if arm.patterns.len() == 1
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
            let prev_adt_vars = self.cur_adt_vars.clone();
            let prev_adt_subterms = self.cur_adt_subterms.clone();
            self.assume_adt_match_arm_facts(
                scrutinee,
                &st,
                arm,
                &mut arm_smt_vars,
                &mut arm_premises,
            );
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
            self.cur_adt_vars = prev_adt_vars;
            self.cur_adt_subterms = prev_adt_subterms;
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
                branch_envs.push(*arm_env);
            }
        }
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
                    self.cur_bool_vars.insert(fk.clone());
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
                    arm_env.set_int(
                        bname.clone(),
                        taut_prove::l0::AbsInt {
                            interval: b_cur.interval.intersect(f_abs.interval),
                            cong: b_cur.cong.meet(f_abs.cong),
                            non_zero: b_cur.non_zero || f_abs.non_zero,
                        },
                    );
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
                        self.cur_bool_vars.insert(bname.clone());
                        self.cur_bool_vars.insert(fk.clone());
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
                env.set_int(
                    k.clone(),
                    taut_prove::l0::AbsInt {
                        interval: cur.interval.intersect(abs.interval),
                        cong: cur.cong.meet(abs.cong),
                        non_zero: cur.non_zero || abs.non_zero,
                    },
                );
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

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_expr_call(
        &mut self,
        expr: &Expr,
        callee: &Expr,
        args: &[CallArg],
        cur_fn: &FnDecl,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
        mutable_vars: &BTreeSet<String>,
        active_mutate: &Option<String>,
        saw_return: &mut bool,
    ) {
        // Handle verification-only `reveal(fn_name)` before generic argument checking so the
        // target function identifier is validated against known functions and revealed in SMT scope.
        if let ExprKind::Ident(fname) = &callee.kind {
            if fname == "reveal" {
                self.check_reveal_call(args, env, expr.span);
                return;
            }
        }
        // Check non-lambda arguments upfront; lambda arguments are checked with bidirectional expected fn types!
        // Skip arg 0 for type/function-name reflection builtins (`size_of`, `align_of`, `offset_of`, `c_fn_ptr`)
        // whose first argument is a TypeName or function identifier rather than a value expression.
        let skip_special_arg0 = matches!(
            &callee.kind,
            ExprKind::Ident(fname)
                if matches!(fname.as_str(), "size_of" | "align_of" | "offset_of" | "c_fn_ptr")
        );
        for (arg_idx, a) in args.iter().enumerate() {
            if arg_idx == 0 && skip_special_arg0 {
                continue;
            }
            if !matches!(a.value.kind, ExprKind::Lambda { .. }) {
                self.check_expr(
                    &a.value,
                    cur_fn,
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
                    mutable_vars,
                    active_mutate,
                    saw_return,
                );
            }
        }
        let mut lambdas_checked = false;
        match &callee.kind {
            ExprKind::Field { target, field }
                if field == "parse"
                    && matches!(&target.kind, ExprKind::Ident(rname) if self.records.contains_key(rname) && self.resolve_assoc_method_sig(rname, "parse").is_none()) =>
            {
                if let ExprKind::Ident(rname) = &target.kind {
                    if let Some(rec) = self.records.get(rname) {
                        if args.len() != rec.fields.len() {
                            self.diagnostics.push(Diagnostic {
                                code: "E0202".into(),
                                message: format!(
                                    "`{}.parse` expects {} argument(s), found {}",
                                    rname,
                                    rec.fields.len(),
                                    args.len()
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                }
            }
            ExprKind::Field { target, field } => {
                let is_enum_ctor = matches!(&target.kind, ExprKind::Ident(ename)
                    if self.enum_variants.contains_key(&format!("{}.{}", ename, field)));
                if is_enum_ctor {
                    if let ExprKind::Ident(ename) = &target.kind {
                        if let Some(vi) =
                            self.enum_variants.get(&format!("{}.{}", ename, field)).cloned()
                        {
                            self.check_variant_ctor_args(&format!("{}.{}", ename, field), &vi, args, var_types, expr.span);
                        }
                    }
                } else if let ExprKind::GenericInst { expr: inner, type_args } = &target.kind {
                    if let ExprKind::Ident(tname) = &inner.kind {
                        if !var_types.contains_key(tname) && self.is_known_type_name(tname) {
                            let inst_ty = TypeExpr::Named {
                                name: tname.clone(),
                                version: None,
                                args: type_args.clone(),
                                span: inner.span,
                            };
                            self.check_type_bounds(&inst_ty, inner.span);
                            let raw_cands = self.resolve_assoc_method_candidates(tname, field);
                            if !raw_cands.is_empty() {
                                let inst_cands: Vec<FnDecl> = raw_cands
                                    .iter()
                                    .map(|m| self.instantiate_container_method(m, tname, type_args))
                                    .collect();
                                match self.select_overload(
                                    &format!("{}.{}", inst_ty.display_name(), field),
                                    &inst_cands,
                                    false,
                                    &[],
                                    args,
                                    var_types,
                                    expr.span,
                                ) {
                                    Ok(inst0) => {
                                        if let Some(mdecl) = raw_cands.first() {
                                            for (tp, ta) in mdecl.type_params.iter().zip(type_args.iter()) {
                                                if ta.display_name() != "Any" && !self.cur_type_params.contains(&ta.display_name()) {
                                                    if let Some(bounds) = mdecl.type_param_bounds.get(tp) {
                                                        for b in bounds {
                                                            if !self.type_implements(ta, b) {
                                                                self.diagnostics.push(Diagnostic {
                                                                    code: "E0505".into(),
                                                                    message: format!(
                                                                        "type `{}` does not satisfy interface bound `{}` for type parameter `{}` of `{}.{}`",
                                                                        ta.display_name(),
                                                                        b,
                                                                        tp,
                                                                        tname,
                                                                        field
                                                                    ),
                                                                    span: expr.span,
                                                                    notes: vec![format!("add `impl {} for {} {{ ... }}`", b, ta.display_name())],
                                                                    counterexample: BTreeMap::new(),
                                                                });
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                        let inst = self.instantiate_assoc_method_from_args(&inst0, args, var_types);
                                        self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                        self.record_hir_method_call(
                                            expr,
                                            inst_ty.clone(),
                                            field,
                                            false,
                                            &inst,
                                            type_args.clone(),
                                            inst0.span,
                                        );
                                        self.check_method_call_contract(
                                            &format!("{}.{}", inst_ty.display_name(), field),
                                            &inst,
                                            None,
                                            args,
                                            cur_fn,
                                            env,
                                            smt_int_vars,
                                            smt_premises,
                                            var_types,
                                            mutable_vars,
                                            active_mutate,
                                            expr.span,
                                        );
                                        lambdas_checked = true;
                                    }
                                    Err(diag) => {
                                        self.diagnostics.push(diag);
                                        lambdas_checked = true;
                                    }
                                }
                            } else if field == "empty"
                                && args.is_empty()
                                && matches!(
                                    tname.as_str(),
                                    "GhostSeq" | "GhostMap" | "GhostSet" | "GhostMultiset"
                                )
                            {
                                lambdas_checked = true;
                            } else {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0207".into(),
                                    message: format!(
                                        "unknown associated method `{}` on type `{}`",
                                        field, tname
                                    ),
                                    span: expr.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        }
                    }
                } else if let ExprKind::Ident(tname) = &target.kind {
                    if !var_types.contains_key(tname) && self.is_known_type_name(tname) {
                        if let Some(def_fid) = self.lookup_type_def_file_id(tname) {
                            self.check_symbol_visible(tname, def_fid, target.span);
                        }
                        // Built-in Ghost Mathematical Views: `GhostSeq.empty()`, `GhostMap.empty()`,
                        // `GhostSet.empty()`, `GhostMultiset.empty()`
                        if field == "empty"
                            && args.is_empty()
                            && matches!(
                                tname.as_str(),
                                "GhostSeq" | "GhostMap" | "GhostSet" | "GhostMultiset"
                            )
                        {
                            lambdas_checked = true;
                        // Bitfield `from_raw(val)` constructor
                        } else if field == "from_raw" && self.bitfields.contains_key(tname) {
                            if args.len() != 1 {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0202".into(),
                                    message: format!(
                                        "`{}.from_raw` expects 1 argument, found {}",
                                        tname,
                                        args.len()
                                    ),
                                    span: expr.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                            lambdas_checked = true;
                        } else if let Some(res) = self.resolve_assoc_method_overload(tname, field, &[], args, var_types, expr.span) {
                            match res {
                                Ok(mdecl) => {
                                    let inst = self.instantiate_assoc_method_from_args(&mdecl, args, var_types);
                                    self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                    self.record_hir_method_call(
                                        expr,
                                        named_ty(tname),
                                        field,
                                        false,
                                        &inst,
                                        Vec::new(),
                                        mdecl.span,
                                    );
                                    self.check_method_call_contract(
                                        &format!("{}.{}", tname, field),
                                        &inst,
                                        None,
                                        args,
                                        cur_fn,
                                        env,
                                        smt_int_vars,
                                        smt_premises,
                                        var_types,
                                        mutable_vars,
                                        active_mutate,
                                        expr.span,
                                    );
                                }
                                Err(diag) => self.diagnostics.push(diag),
                            }
                            lambdas_checked = true;
                        } else {
                            self.diagnostics.push(Diagnostic {
                                code: "E0207".into(),
                                message: format!(
                                    "unknown associated method `{}` on type `{}`",
                                    field, tname
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    } else if !var_types.contains_key(tname)
                        && self
                            .file_visibility
                            .get(if target.span.file_id != 0 {
                                target.span.file_id as usize
                            } else {
                                self.cur_file_id as usize
                            })
                            .is_some_and(|v| v.imported_namespaces.contains_key(tname))
                    {
                        let use_fid = if target.span.file_id != 0 {
                            target.span.file_id
                        } else {
                            self.cur_file_id
                        };
                        let imp_path = self.file_visibility[use_fid as usize]
                            .imported_namespaces
                            .get(tname)
                            .map(|(_, p)| p.clone())
                            .unwrap_or_default();
                        self.diagnostics.push(Diagnostic {
                            code: "E0106".into(),
                            message: format!(
                                "item `{}` not found in module `{}` (`{}`)",
                                field, tname, imp_path
                            ),
                            span: expr.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(),
                        });
                        lambdas_checked = true;
                    } else {
                        // Receiver method call on variable `target.field(args)` (or callable record field!)
                        self.check_expr(
                            target,
                            cur_fn,
                            env,
                            smt_int_vars,
                            smt_premises,
                            var_types,
                            mutable_vars,
                            active_mutate,
                            saw_return,
                        );
                        let recv_ty = self.infer_expr_type(target, var_types);
                        self.record_semantic_expr_end_type(target.span, &recv_ty);
                        if field == "raw"
                            && matches!(self.resolve_base_type(&recv_ty), TypeExpr::Named { ref name, .. } if self.bitfields.contains_key(name))
                        {
                            if !args.is_empty() {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0202".into(),
                                    message: "bitfield `.raw()` expects 0 arguments".into(),
                                    span: expr.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                            lambdas_checked = true;
                        } else if let Some(res) = self.resolve_method_overload(&recv_ty, field, &[], args, var_types, expr.span) {
                            match res {
                                Ok(mdecl) => {
                                    let inst = self.instantiate_method_from_args(&mdecl, true, args, var_types);
                                    self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                    self.record_hir_method_call(
                                        expr,
                                        recv_ty.clone(),
                                        field,
                                        true,
                                        &inst,
                                        Vec::new(),
                                        mdecl.span,
                                    );
                                    self.check_method_call_contract(
                                        &format!("{}.{}", recv_ty.display_name(), field),
                                        &inst,
                                        Some(target),
                                        args,
                                        cur_fn,
                                        env,
                                        smt_int_vars,
                                        smt_premises,
                                        var_types,
                                        mutable_vars,
                                        active_mutate,
                                        expr.span,
                                    );
                                }
                                Err(diag) => self.diagnostics.push(diag),
                            }
                            lambdas_checked = true;
                        } else {
                            let raw_fty = self.infer_expr_type(callee, var_types);
                            if let TypeExpr::Fn { params, .. } = self.resolve_base_type(&raw_fty) {
                                self.check_indirect_fn_call(
                                    &format!("{}.{}", recv_ty.display_name(), field),
                                    &params,
                                    args,
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                    var_types,
                                    expr.span,
                                );
                                lambdas_checked = true;
                            } else if let Some(res) = self.resolve_method_overload(&raw_fty, "call", &[], args, var_types, expr.span) {
                                match res {
                                    Ok(cm) => {
                                        let inst = self.instantiate_method_from_args(&cm, true, args, var_types);
                                        self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                        self.record_hir_method_call(
                                            expr,
                                            raw_fty.clone(),
                                            "call",
                                            true,
                                            &inst,
                                            Vec::new(),
                                            cm.span,
                                        );
                                        self.check_method_call_contract(
                                            &format!("{}.call", raw_fty.display_name()),
                                            &inst,
                                            Some(callee),
                                            args,
                                            cur_fn,
                                            env,
                                            smt_int_vars,
                                            smt_premises,
                                            var_types,
                                            mutable_vars,
                                            active_mutate,
                                            expr.span,
                                        );
                                    }
                                    Err(diag) => self.diagnostics.push(diag),
                                }
                                lambdas_checked = true;
                            } else if self.builtin_structural_method_ret(&recv_ty, field, args.len()).is_some()
                                || (field == "into" && args.is_empty() && self.has_any_from_impl_for_src(&recv_ty))
                            {
                                lambdas_checked = true;
                            } else if recv_ty.display_name() != "Any" {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0207".into(),
                                    message: format!(
                                        "unknown method `{}` on type `{}`",
                                        field,
                                        recv_ty.display_name()
                                    ),
                                    span: expr.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        }
                    }
                } else {
                    // Receiver method call on arbitrary expression `(expr).field(args)`
                    self.check_expr(
                        target,
                        cur_fn,
                        env,
                        smt_int_vars,
                        smt_premises,
                        var_types,
                        mutable_vars,
                        active_mutate,
                        saw_return,
                    );
                    let recv_ty = self.infer_expr_type(target, var_types);
                    self.record_semantic_expr_end_type(target.span, &recv_ty);
                    if let Some(res) = self.resolve_method_overload(&recv_ty, field, &[], args, var_types, expr.span) {
                        match res {
                            Ok(mdecl) => {
                                let inst = self.instantiate_method_from_args(&mdecl, true, args, var_types);
                                self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                self.record_hir_method_call(
                                    expr,
                                    recv_ty.clone(),
                                    field,
                                    true,
                                    &inst,
                                    Vec::new(),
                                    mdecl.span,
                                );
                                self.check_method_call_contract(
                                    &format!("{}.{}", recv_ty.display_name(), field),
                                    &inst,
                                    Some(target),
                                    args,
                                    cur_fn,
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                    var_types,
                                    mutable_vars,
                                    active_mutate,
                                    expr.span,
                                );
                            }
                            Err(diag) => self.diagnostics.push(diag),
                        }
                        lambdas_checked = true;
                    } else {
                        let raw_fty = self.infer_expr_type(callee, var_types);
                        if let TypeExpr::Fn { params, .. } = self.resolve_base_type(&raw_fty) {
                            self.check_indirect_fn_call(
                                &format!("{}.{}", recv_ty.display_name(), field),
                                &params,
                                args,
                                env,
                                smt_int_vars,
                                smt_premises,
                                var_types,
                                expr.span,
                            );
                            lambdas_checked = true;
                        } else if let Some(res) = self.resolve_method_overload(&raw_fty, "call", &[], args, var_types, expr.span) {
                            match res {
                                Ok(cm) => {
                                    let inst = self.instantiate_method_from_args(&cm, true, args, var_types);
                                    self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                    self.record_hir_method_call(
                                        expr,
                                        raw_fty.clone(),
                                        "call",
                                        true,
                                        &inst,
                                        Vec::new(),
                                        cm.span,
                                    );
                                    self.check_method_call_contract(
                                        &format!("{}.call", raw_fty.display_name()),
                                        &inst,
                                        Some(callee),
                                        args,
                                        cur_fn,
                                        env,
                                        smt_int_vars,
                                        smt_premises,
                                        var_types,
                                        mutable_vars,
                                        active_mutate,
                                        expr.span,
                                    );
                                }
                                Err(diag) => self.diagnostics.push(diag),
                            }
                            lambdas_checked = true;
                        } else if self.builtin_structural_method_ret(&recv_ty, field, args.len()).is_some()
                            || (field == "into" && args.is_empty() && self.has_any_from_impl_for_src(&recv_ty))
                        {
                            lambdas_checked = true;
                        } else if recv_ty.display_name() != "Any" {
                            self.diagnostics.push(Diagnostic {
                                code: "E0207".into(),
                                message: format!(
                                    "unknown method `{}` on type `{}`",
                                    field,
                                    recv_ty.display_name()
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                }
            }
            ExprKind::GenericInst { expr: inner, type_args } => {
                if let ExprKind::Ident(fname) = &inner.kind {
                    if fname == "refine_cast" && args.len() == 1 {
                        let dst_ty = type_args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                        match self.eval_refinement_cast(
                            &args[0].value,
                            &dst_ty,
                            env,
                            smt_int_vars,
                            smt_premises,
                        ) {
                            CastVerdict::Infallible => {
                                let src_ty = self.infer_expr_type(&args[0].value, var_types);
                                let ty_dep = self.type_depends_on_active_tparam(&src_ty)
                                    || self.type_depends_on_active_tparam(&dst_ty);
                                self.record_infallible_cast(expr.id, ty_dep);
                                if expr.id.is_valid() {
                                    self.refine_cast_types.insert(expr.id, dst_ty.clone());
                                }
                                self.proofs.push(ProofRecord {
                                    obligation: format!(
                                        "refine_cast[{}] proved infallible (direct `{}`)",
                                        dst_ty.display_name(),
                                        dst_ty.display_name()
                                    ),
                                    tier: ProofTier::L0Fast,
                                    span: expr.span,
                                });
                            }
                            CastVerdict::Fallible => {
                                if expr.id.is_valid() {
                                    self.refine_cast_types.insert(
                                        expr.id,
                                        generic_ty("Result", vec![dst_ty, named_ty("Text")]),
                                    );
                                }
                            }
                            CastVerdict::Disjoint(reason) => {
                                if expr.id.is_valid() {
                                    self.refine_cast_types.insert(
                                        expr.id,
                                        generic_ty("Result", vec![dst_ty.clone(), named_ty("Text")]),
                                    );
                                }
                                self.diagnostics.push(Diagnostic {
                                    code: "E0416".into(),
                                    message: format!(
                                        "impossible `refine_cast[{}]`: source and target refinements are provably disjoint",
                                        dst_ty.display_name()
                                    ),
                                    span: expr.span,
                                    notes: vec![reason],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        }
                    } else if let Some(res) = self.resolve_fn_overload(fname, type_args, args, var_types, inner.span, expr.span) {
                        match res {
                            Ok(fdecl) => {
                                let mut tsubst = BTreeMap::new();
                                for (tp, ta) in fdecl.type_params.iter().zip(type_args.iter()) {
                                    tsubst.insert(tp.clone(), ta.clone());
                                    if let Some(bounds) = fdecl.type_param_bounds.get(tp) {
                                        for b in bounds {
                                            if !self.type_implements(ta, b) {
                                                self.diagnostics.push(Diagnostic {
                                                    code: "E0505".into(),
                                                    message: format!(
                                                        "type `{}` does not satisfy interface bound `{}` for type parameter `{}` of `{}`",
                                                        ta.display_name(),
                                                        b,
                                                        tp,
                                                        fname
                                                    ),
                                                    span: expr.span,
                                                    notes: vec![format!("add `impl {} for {} {{ ... }}`", b, ta.display_name())],
                                                    counterexample: BTreeMap::new(),
                                                });
                                            }
                                        }
                                    }
                                }
                                if !fdecl.type_param_where.is_empty() {
                                    self.check_type_param_where_clauses(
                                        fname,
                                        &fdecl.type_params,
                                        &fdecl.type_param_where,
                                        &tsubst,
                                        expr.span,
                                    );
                                }
                                self.record_generic_instantiation(&fdecl, &tsubst);
                                let mut inst_fn = fdecl.clone();
                                for p in &mut inst_fn.params {
                                    p.ty = subst_type_expr(&p.ty, &tsubst);
                                }
                                if let Some(rt) = &inst_fn.ret_ty {
                                    inst_fn.ret_ty = Some(subst_type_expr(rt, &tsubst));
                                }
                                self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst_fn.clone());
                                self.record_hir_generic_call(
                                    expr,
                                    &fdecl.name,
                                    &inst_fn,
                                    type_args.clone(),
                                    fdecl.span,
                                );
                                self.check_method_call_contract(
                                    fname,
                                    &inst_fn,
                                    None,
                                    args,
                                    cur_fn,
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                    var_types,
                                    mutable_vars,
                                    active_mutate,
                                    expr.span,
                                );
                            }
                            Err(diag) => self.diagnostics.push(diag),
                        }
                        lambdas_checked = true;
                    } else if !var_types.contains_key(fname) && self.is_known_type_name(fname) {
                        let inst_ty = generic_ty(fname, type_args.clone());
                        self.check_type_bounds(&inst_ty, expr.span);
                        let raw_cands = self.resolve_assoc_method_candidates(fname, "new");
                        if !raw_cands.is_empty() {
                            let inst_cands: Vec<FnDecl> = raw_cands
                                .iter()
                                .map(|m| self.instantiate_container_method(m, fname, type_args))
                                .collect();
                            match self.select_overload(
                                &format!("{}.new", inst_ty.display_name()),
                                &inst_cands,
                                false,
                                &[],
                                args,
                                var_types,
                                expr.span,
                            ) {
                                Ok(inst0) => {
                                    let inst = self.instantiate_assoc_method_from_args(&inst0, args, var_types);
                                    self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                    self.record_hir_method_call(
                                        expr,
                                        inst_ty.clone(),
                                        "new",
                                        false,
                                        &inst,
                                        type_args.clone(),
                                        inst0.span,
                                    );
                                    self.check_method_call_contract(
                                        &format!("{}.new", inst_ty.display_name()),
                                        &inst,
                                        None,
                                        args,
                                        cur_fn,
                                        env,
                                        smt_int_vars,
                                        smt_premises,
                                        var_types,
                                        mutable_vars,
                                        active_mutate,
                                        expr.span,
                                    );
                                }
                                Err(diag) => self.diagnostics.push(diag),
                            }
                            lambdas_checked = true;
                        }
                    }
                } else if let ExprKind::Field { target, field } = &inner.kind {
                    let mut handled_assoc = false;
                    if let ExprKind::Ident(tname) = &target.kind {
                        if !var_types.contains_key(tname) {
                            if let Some(res) = self.resolve_assoc_method_overload(tname, field, type_args, args, var_types, expr.span) {
                                match res {
                                    Ok(mdecl) => {
                                        let mut tsubst = BTreeMap::new();
                                        for (tp, ta) in mdecl.type_params.iter().zip(type_args.iter()) {
                                            tsubst.insert(tp.clone(), ta.clone());
                                            if let Some(bounds) = mdecl.type_param_bounds.get(tp) {
                                                for b in bounds {
                                                    if !self.type_implements(ta, b) {
                                                        self.diagnostics.push(Diagnostic {
                                                            code: "E0505".into(),
                                                            message: format!(
                                                                "type `{}` does not satisfy interface bound `{}` for type parameter `{}` of `{}.{}`",
                                                                ta.display_name(),
                                                                b,
                                                                tp,
                                                                tname,
                                                                field
                                                            ),
                                                            span: expr.span,
                                                            notes: vec![format!("add `impl {} for {} {{ ... }}`", b, ta.display_name())],
                                                            counterexample: BTreeMap::new(),
                                                        });
                                                    }
                                                }
                                            }
                                        }
                                        let mut pre = mdecl.clone();
                                        for p in &mut pre.params {
                                            p.ty = subst_type_expr(&p.ty, &tsubst);
                                        }
                                        if let Some(rt) = &pre.ret_ty {
                                            pre.ret_ty = Some(subst_type_expr(rt, &tsubst));
                                        }
                                        pre.type_params.retain(|tp| !tsubst.contains_key(tp));
                                        let inst = self.instantiate_assoc_method_from_args(&pre, args, var_types);
                                        self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                        self.record_hir_method_call(
                                            expr,
                                            named_ty(tname),
                                            field,
                                            false,
                                            &inst,
                                            type_args.clone(),
                                            mdecl.span,
                                        );
                                        self.check_method_call_contract(
                                            &format!("{}.{}", tname, field),
                                            &inst,
                                            None,
                                            args,
                                            cur_fn,
                                            env,
                                            smt_int_vars,
                                            smt_premises,
                                            var_types,
                                            mutable_vars,
                                            active_mutate,
                                            expr.span,
                                        );
                                    }
                                    Err(diag) => self.diagnostics.push(diag),
                                }
                                lambdas_checked = true;
                                handled_assoc = true;
                            }
                        }
                    }
                    if !handled_assoc {
                        self.check_expr(
                            target,
                            cur_fn,
                            env,
                            smt_int_vars,
                            smt_premises,
                            var_types,
                            mutable_vars,
                            active_mutate,
                            saw_return,
                        );
                        let recv_ty = self.infer_expr_type(target, var_types);
                        self.record_semantic_expr_end_type(target.span, &recv_ty);
                        if let Some(res) = self.resolve_method_overload(&recv_ty, field, type_args, args, var_types, expr.span) {
                            match res {
                                Ok(mdecl) => {
                                    let mut tsubst = BTreeMap::new();
                                    for (tp, ta) in mdecl.type_params.iter().zip(type_args.iter()) {
                                        tsubst.insert(tp.clone(), ta.clone());
                                        if let Some(bounds) = mdecl.type_param_bounds.get(tp) {
                                            for b in bounds {
                                                if !self.type_implements(ta, b) {
                                                    self.diagnostics.push(Diagnostic {
                                                        code: "E0505".into(),
                                                        message: format!(
                                                            "type `{}` does not satisfy interface bound `{}` for type parameter `{}` of `{}.{}`",
                                                            ta.display_name(),
                                                            b,
                                                            tp,
                                                            recv_ty.display_name(),
                                                            field
                                                        ),
                                                        span: expr.span,
                                                        notes: vec![format!("add `impl {} for {} {{ ... }}`", b, ta.display_name())],
                                                        counterexample: BTreeMap::new(),
                                                    });
                                                }
                                            }
                                        }
                                    }
                                    let mut pre = mdecl.clone();
                                    for p in &mut pre.params {
                                        p.ty = subst_type_expr(&p.ty, &tsubst);
                                    }
                                    if let Some(rt) = &pre.ret_ty {
                                        pre.ret_ty = Some(subst_type_expr(rt, &tsubst));
                                    }
                                    pre.type_params.retain(|tp| !tsubst.contains_key(tp));
                                    let inst = self.instantiate_method_from_args(&pre, true, args, var_types);
                                    self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                    self.record_hir_method_call(
                                        expr,
                                        recv_ty.clone(),
                                        field,
                                        true,
                                        &inst,
                                        type_args.clone(),
                                        mdecl.span,
                                    );
                                    self.check_method_call_contract(
                                        &format!("{}.{}", recv_ty.display_name(), field),
                                        &inst,
                                        Some(target),
                                        args,
                                        cur_fn,
                                        env,
                                        smt_int_vars,
                                        smt_premises,
                                        var_types,
                                        mutable_vars,
                                        active_mutate,
                                        expr.span,
                                    );
                                }
                                Err(diag) => self.diagnostics.push(diag),
                            }
                            lambdas_checked = true;
                        } else if self.builtin_structural_method_ret(&recv_ty, field, args.len()).is_some()
                            || (field == "into" && args.is_empty() && self.has_any_from_impl_for_src(&recv_ty))
                        {
                            lambdas_checked = true;
                        } else if recv_ty.display_name() != "Any" {
                            self.diagnostics.push(Diagnostic {
                                code: "E0207".into(),
                                message: format!(
                                    "unknown method `{}` on type `{}`",
                                    field,
                                    recv_ty.display_name()
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                }
            }
            ExprKind::Ident(fname) => {
                if let Some(vty) = var_types.get(fname).cloned() {
                    if let TypeExpr::Fn { params, effects, .. } = self.resolve_base_type(&vty) {
                        if cur_fn.is_pure && !effects.is_empty() {
                            self.diagnostics.push(Diagnostic {
                                code: "E0601".into(),
                                message: format!(
                                    "pure function `{}` cannot invoke effectful function value `{}` (effects: {})",
                                    cur_fn.name,
                                    fname,
                                    effects.join(", ")
                                ),
                                span: expr.span,
                                notes: vec!["remove `pure` or accept an effect-free function parameter".into()],
                                counterexample: BTreeMap::new(),
                            });
                        }
                        self.check_indirect_fn_call(
                            fname,
                            &params,
                            args,
                            env,
                            smt_int_vars,
                            smt_premises,
                            var_types,
                            expr.span,
                        );
                        lambdas_checked = true;
                    } else if let Some(res) = self.resolve_method_overload(&vty, "call", &[], args, var_types, expr.span) {
                        match res {
                            Ok(cm) => {
                                let inst = self.instantiate_method_from_args(&cm, true, args, var_types);
                                self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                self.record_hir_method_call(
                                    expr,
                                    vty.clone(),
                                    "call",
                                    true,
                                    &inst,
                                    Vec::new(),
                                    cm.span,
                                );
                                self.check_method_call_contract(
                                    &format!("{}.call", vty.display_name()),
                                    &inst,
                                    Some(callee),
                                    args,
                                    cur_fn,
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                    var_types,
                                    mutable_vars,
                                    active_mutate,
                                    expr.span,
                                );
                            }
                            Err(diag) => self.diagnostics.push(diag),
                        }
                        lambdas_checked = true;
                    } else if let Some(res) = self.resolve_fn_overload(fname, &[], args, var_types, callee.span, expr.span) {
                        match res {
                            Ok(fdecl) => {
                                self.cur_resolved_calls.insert((expr.span.start, expr.span.end), fdecl.clone());
                                self.record_hir_direct_fn_call(expr, &fdecl, args, var_types);
                                self.check_direct_fn_call(
                                    fname,
                                    &fdecl,
                                    args,
                                    cur_fn,
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                    var_types,
                                    mutable_vars,
                                    active_mutate,
                                    expr.span,
                                );
                            }
                            Err(diag) => self.diagnostics.push(diag),
                        }
                        lambdas_checked = true;
                    } else {
                        self.diagnostics.push(Diagnostic {
                            code: "E0201".into(),
                            message: format!(
                                "`{}` of type `{}` is not callable",
                                fname,
                                vty.display_name()
                            ),
                            span: expr.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(),
                        });
                    }
                } else if let Some(res) = self.resolve_fn_overload(fname, &[], args, var_types, callee.span, expr.span) {
                    let is_overloaded = self.fn_overloads.get(fname).is_some_and(|v| v.len() > 1);
                    match res {
                        Ok(fdecl) => {
                            self.cur_resolved_calls.insert((expr.span.start, expr.span.end), fdecl.clone());
                            self.record_hir_direct_fn_call(expr, &fdecl, args, var_types);
                            if is_overloaded {
                                if fdecl.is_async && !cur_fn.is_async {
                                    self.diagnostics.push(Diagnostic {
                                        code: "E0601".into(),
                                        message: format!(
                                            "async effect violation: `{}` is `async` and cannot be called directly from sync fn `{}`",
                                            fname, cur_fn.name
                                        ),
                                        span: expr.span,
                                        notes: vec![format!("use `await {}(...)` inside an `async fn` or `block_on({}(...))`", fname, fname)],
                                        counterexample: BTreeMap::new(),
                                    });
                                }
                                if cur_fn.is_pure {
                                    let eff_params = fdecl.effect_params();
                                    let decl_effs = fdecl.declared_effects();
                                    let is_effect_poly_pure = !eff_params.is_empty()
                                        && decl_effs.iter().all(|e| e == "pure" || eff_params.contains(e));
                                    let has_impure_decl = decl_effs
                                        .iter()
                                        .any(|e| matches!(e.as_str(), "io" | "net" | "db" | "async"));
                                    if has_impure_decl || (!fdecl.is_pure && !is_effect_poly_pure) {
                                        self.diagnostics.push(Diagnostic {
                                            code: "E0610".into(),
                                            message: format!(
                                                "purity violation: `pure fn {}` cannot call non-pure function `{}`",
                                                cur_fn.name, fname
                                            ),
                                            span: expr.span,
                                            notes: vec![],
                                            counterexample: BTreeMap::new(),
                                        });
                                    }
                                }
                                if cur_fn.attrs.iter().any(|a| a.name == "mem.no_heap")
                                    && !fdecl.attrs.iter().any(|a| a.name == "mem.no_heap")
                                {
                                    self.diagnostics.push(Diagnostic {
                                        code: "E0701".into(),
                                        message: format!(
                                            "`@mem.no_heap` contract violated in `{}`: callee `{}` is not annotated `@mem.no_heap`",
                                            cur_fn.name, fname
                                        ),
                                        span: expr.span,
                                        notes: vec![format!("annotate `{}` with `@mem.no_heap` to call it from a no-alloc hot path", fname)],
                                        counterexample: BTreeMap::new(),
                                    });
                                }
                            }
                            if fdecl.is_unsafe && !self.in_unsafe {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0800".into(),
                                    message: format!(
                                        "calling `unsafe fn {}` requires an `unsafe` block or `unsafe fn`",
                                        fname
                                    ),
                                    span: expr.span,
                                    notes: vec!["wrap the call in `unsafe { ... }`".into()],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                            if !self.same_package(self.cur_file_id, fdecl.span.file_id)
                                && !fdecl.is_pub
                                && !(fdecl.is_pub_pkg
                                    && self.same_pkg_root(self.cur_file_id, fdecl.span.file_id))
                                && !fdecl.name.starts_with("__")
                            {
                                let (msg, note) = if fdecl.is_pub_pkg {
                                    (
                                        format!(
                                            "package-private (`pub(pkg)`) function `{}` cannot be accessed outside its package root",
                                            fname
                                        ),
                                        format!("mark `pub fn {}` to export it outside its package", fname),
                                    )
                                } else {
                                    (
                                        format!(
                                            "private function `{}` cannot be accessed outside its defining package",
                                            fname
                                        ),
                                        format!("mark `pub fn {}` to export it", fname),
                                    )
                                };
                                self.diagnostics.push(Diagnostic {
                                    code: "E0105".into(),
                                    message: msg,
                                    span: expr.span,
                                    notes: vec![note],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                            if self.cur_file_id != 0
                                && !self.test_file_ids.contains(&self.cur_file_id)
                                && self.test_file_ids.contains(&fdecl.span.file_id)
                            {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0107".into(),
                                    message: format!(
                                        "production code cannot depend on test-only function `{}`",
                                        fname
                                    ),
                                    span: expr.span,
                                    notes: vec!["move shared helpers out of `*_test.taut` into a production file".into()],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                            // MVS Send thread-safety boundary check on `thread_start` / `sched.spawn` / `spawn_async_int`
                            let base_fn = strip_pkg_prefix(fname);
                            let is_concurrent_spawn_fn = matches!(
                                base_fn,
                                "thread_start" | "spawn_async_int"
                            ) || (base_fn == "spawn"
                                && fdecl.params.first().is_some_and(|p| {
                                    matches!(self.resolve_base_type(&p.ty), TypeExpr::Fn { .. })
                                }));
                            if is_concurrent_spawn_fn {
                                if let Some(arg0) = args.first() {
                                    self.check_spawn_closure_send(&arg0.value, base_fn, var_types);
                                }
                            }
                            let is_ffi_scoped_slice_fn = matches!(
                                base_fn,
                                "with_bytes_slice"
                                    | "with_text_cstr"
                                    | "with_list_i32_slice"
                                    | "with_list_u32_slice"
                                    | "with_list_f32_slice"
                                    | "with_list_i64_slice"
                                    | "with_list_u64_slice"
                                    | "with_list_f64_slice"
                                    | "with_list_int_slice"
                                    | "with_list_raw_slice"
                            ) && self
                                .source_files
                                .get(fdecl.span.file_id as usize)
                                .is_some_and(|p| {
                                    p.ends_with("std/ffi/ffi.taut")
                                        || p.ends_with("std\\ffi\\ffi.taut")
                                });
                            if is_ffi_scoped_slice_fn && args.len() >= 2 {
                                let call_ret_ty = self.infer_expr_type(expr, var_types);
                                self.check_ffi_slice_no_ptr_escape(
                                    base_fn,
                                    &args[1].value,
                                    &call_ret_ty,
                                    var_types,
                                    expr.span,
                                );
                            }
                            self.check_direct_fn_call(
                                fname,
                                &fdecl,
                                args,
                                cur_fn,
                                env,
                                smt_int_vars,
                                smt_premises,
                                var_types,
                                mutable_vars,
                                active_mutate,
                                expr.span,
                            );
                        }
                        Err(diag) => self.diagnostics.push(diag),
                    }
                    lambdas_checked = true;
                } else if let Some(ef) = self.extern_fns.get(fname).cloned() {
                    if !self.in_unsafe {
                        self.diagnostics.push(Diagnostic {
                            code: "E0800".into(),
                            message: format!(
                                "calling `extern \"{}\"` function `{}` requires an `unsafe` block",
                                ef.abi, fname
                            ),
                            span: expr.span,
                            notes: vec!["wrap C FFI calls in `unsafe { ... }`".into()],
                            counterexample: BTreeMap::new(),
                        });
                    }
                    let arity_ok = if ef.is_variadic {
                        args.len() >= ef.params.len()
                    } else {
                        args.len() == ef.params.len()
                    };
                    if !arity_ok {
                        self.diagnostics.push(Diagnostic {
                            code: "E0202".into(),
                            message: format!(
                                "extern function `{}` expects {} argument(s), found {}",
                                fname,
                                ef.params.len(),
                                args.len()
                            ),
                            span: expr.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(),
                        });
                    }
                    for (p, a) in ef.params.iter().zip(args.iter()) {
                        let actual = self.infer_expr_type_expected(&a.value, Some(&p.ty), var_types);
                        if !self.types_compatible(&p.ty, &actual) {
                            self.diagnostics.push(Diagnostic {
                                code: "E0205".into(),
                                message: format!(
                                    "extern `{}` argument `{}` expects `{}`, found `{}`",
                                    fname,
                                    p.name,
                                    p.ty.display_name(),
                                    actual.display_name()
                                ),
                                span: a.value.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                    lambdas_checked = true;
                } else if let Some(vi) = self.enum_variants.get(fname).cloned() {
                    self.check_variant_ctor_args(fname, &vi, args, var_types, expr.span);
                    for a in args {
                        self.check_unsealed_record_escape(
                            &a.value,
                            active_mutate,
                            var_types,
                            env,
                            smt_int_vars,
                            smt_premises,
                            &format!("enum constructor `{}` argument", fname),
                            a.value.span,
                        );
                    }
                } else if let Some(b) = lookup_builtin(fname) {
                    for a in args {
                        if fname != "mutex_set" && fname != "mutex_new" {
                            self.check_unsealed_record_escape(
                                &a.value,
                                active_mutate,
                                var_types,
                                env,
                                smt_int_vars,
                                smt_premises,
                                &format!("builtin `{}` argument", fname),
                                a.value.span,
                            );
                        }
                    }
                    if is_firewalled_std_intrinsic(fname)
                        && self.cur_file_enforces_intrinsic_firewall(expr.span)
                    {
                        self.diagnostics.push(Diagnostic {
                            code: "E0217".into(),
                            message: format!(
                                "low-level stdlib intrinsic `{}` cannot be called directly outside `std/`",
                                fname
                            ),
                            span: expr.span,
                            notes: vec![std_intrinsic_replacement_hint(fname).into()],
                            counterexample: BTreeMap::new(),
                        });
                    }
                    if fname == "thread_spawn" || fname == "task_spawn" {
                        if let Some(arg0) = args.first() {
                            self.check_spawn_closure_send(&arg0.value, fname, var_types);
                        }
                    }
                    if fname == "push" && args.len() == 2 {
                        let lty = self.infer_expr_type(&args[0].value, var_types);
                        if let TypeExpr::Named { name, args: la, .. } = self.resolve_base_type(&lty) {
                            if name == "List" && la.len() == 1 {
                                self.check_expr_satisfies_type(
                                    &args[1].value,
                                    &la[0],
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                    &format!("element pushed to `{}`", lty.display_name()),
                                    args[1].value.span,
                                );
                            }
                        }
                    } else if fname == "chan_send" && args.len() == 2 {
                        let cty = self.infer_expr_type(&args[0].value, var_types);
                        if let TypeExpr::Named { name, args: ca, .. } = self.resolve_base_type(&cty) {
                            if name == "Channel" && ca.len() == 1 {
                                self.check_expr_satisfies_type(
                                    &args[1].value,
                                    &ca[0],
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                    &format!("value sent on `{}`", cty.display_name()),
                                    args[1].value.span,
                                );
                            }
                        }
                    } else if fname == "mutex_set" && args.len() == 2 {
                        let mty = self.infer_expr_type(&args[0].value, var_types);
                        if let TypeExpr::Named { name, args: ma, .. } = self.resolve_base_type(&mty) {
                            if name == "Mutex" {
                                if let Some(inner_ty) = ma.first() {
                                    self.verify_mutex_value_invariants(
                                        inner_ty,
                                        &args[1].value,
                                        true,
                                        env,
                                        smt_int_vars,
                                        smt_premises,
                                        "mutex_set",
                                        args[1].value.span,
                                    );
                                }
                            }
                        }
                    } else if fname == "mutex_new" && args.len() == 1 {
                        let vty = self.infer_expr_type(&args[0].value, var_types);
                        self.verify_mutex_value_invariants(
                            &vty,
                            &args[0].value,
                            true,
                            env,
                            smt_int_vars,
                            smt_premises,
                            "mutex_new",
                            args[0].value.span,
                        );
                    }
                    if is_unsafe_builtin(fname) && !self.in_unsafe {
                        self.diagnostics.push(Diagnostic {
                            code: "E0800".into(),
                            message: format!(
                                "calling unsafe memory/pointer builtin `{}` requires an `unsafe` block",
                                fname
                            ),
                            span: expr.span,
                            notes: vec!["wrap raw pointer/memory calls in `unsafe { ... }`".into()],
                            counterexample: BTreeMap::new(),
                        });
                    }
                    if fname == "c_fn_ptr" && args.len() == 1 {
                        match &args[0].value.kind {
                            ExprKind::Ident(target_fn) => {
                                if let Some(fdecl) = self.all_fns.get(target_fn) {
                                    if !fdecl.type_params.is_empty()
                                        || fdecl.is_async
                                        || fdecl.params.iter().any(|p| p.is_inout)
                                    {
                                        self.diagnostics.push(Diagnostic {
                                            code: "E0801".into(),
                                            message: format!(
                                                "`c_fn_ptr({})` requires a concrete synchronous function without `inout` parameters",
                                                target_fn
                                            ),
                                            span: args[0].value.span,
                                            notes: vec![],
                                            counterexample: BTreeMap::new(),
                                        });
                                    }
                                } else {
                                    self.diagnostics.push(Diagnostic {
                                        code: "E0801".into(),
                                        message: format!(
                                            "`c_fn_ptr` target `{}` is not a top-level function",
                                            target_fn
                                        ),
                                        span: args[0].value.span,
                                        notes: vec!["pass the name of a top-level `fn` (capturing closures cannot be converted to C function pointers)".into()],
                                        counterexample: BTreeMap::new(),
                                    });
                                }
                            }
                            _ => {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0801".into(),
                                    message: "`c_fn_ptr` expects a top-level function identifier".into(),
                                    span: args[0].value.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        }
                    }
                    self.check_runtime_primitive_call(
                        fname,
                        args,
                        cur_fn,
                        env,
                        smt_int_vars,
                        smt_premises,
                        var_types,
                        expr.span,
                    );
                    if fname == "offset_of" && args.len() == 2 {
                        match (&args[0].value.kind, &args[1].value.kind) {
                            (ExprKind::Ident(tname), ExprKind::Str(field_name)) => {
                                if self.layout.offset_of(tname, field_name).is_none() {
                                    self.diagnostics.push(Diagnostic {
                                        code: "E0206".into(),
                                        message: format!(
                                            "unknown field `{}` on type `{}` in `offset_of`",
                                            field_name, tname
                                        ),
                                        span: expr.span,
                                        notes: vec![],
                                        counterexample: BTreeMap::new(),
                                    });
                                }
                            }
                            _ => {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: "`offset_of` expects `(TypeName, \"field_name\")`".into(),
                                    span: expr.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        }
                    }
                    if fname == "push" && args.len() == 2 {
                        let list_ty = self.resolve_base_type(&self.infer_expr_type(&args[0].value, var_types));
                        if let TypeExpr::Named { name: ln, args: la, .. } = list_ty {
                            if ln == "List" && la.len() == 1 {
                                let item_ty = self.infer_expr_type(&args[1].value, var_types);
                                if let TypeExpr::Dyn { interface, .. } = &la[0] {
                                    if !self.type_implements(&item_ty, interface) {
                                        self.diagnostics.push(Diagnostic {
                                            code: "E0505".into(),
                                            message: format!(
                                                "cannot push `{}` into `List[dyn {}]`: `{}` does not implement `{}`",
                                                item_ty.display_name(),
                                                interface,
                                                item_ty.display_name(),
                                                interface
                                            ),
                                            span: args[1].value.span,
                                            notes: vec![format!("add `impl {} for {} {{ ... }}`", interface, item_ty.display_name())],
                                            counterexample: BTreeMap::new(),
                                        });
                                    }
                                }
                            }
                        }
                    }
                    if fname == "print" {
                        if args.is_empty() {
                            self.diagnostics.push(Diagnostic {
                                code: "E0202".into(),
                                message: "builtin `print` expects at least 1 argument, found 0".into(),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                        for a in args {
                            if let Some(ref k) = a.name {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0202".into(),
                                    message: format!("unknown named argument `{}` for builtin `print`", k),
                                    span: a.value.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                            let actual = self.infer_expr_type(&a.value, var_types);
                            let base = self.resolve_base_type(&actual);
                            let supported = match &base {
                                TypeExpr::Named { name, args: ta, .. } if ta.is_empty() => {
                                    name == "Any"
                                        || name == "Bool"
                                        || name == "Text"
                                        || ScalarKind::from_name(name).is_some()
                                        || self.cur_type_params.contains(name)
                                }
                                _ => false,
                            };
                            if !supported {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: format!(
                                        "builtin `print` expects `Int`, `Float`, `Bool`, or `Text`, found `{}`",
                                        actual.display_name()
                                    ),
                                    span: a.value.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        }
                    } else if fname == "c_call_ptr" || fname == "c_call_ptr_pair" {
                        self.check_c_call_ptr_call(fname, args, var_types, expr.span);
                    } else {
                        if args.len() != b.arity {
                            self.diagnostics.push(Diagnostic {
                                code: "E0202".into(),
                                message: format!(
                                    "builtin `{}` expects {} argument(s), found {}",
                                    fname,
                                    b.arity,
                                    args.len()
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                        for (pt, a) in b.param_types.iter().zip(args.iter()) {
                            let expected = named_ty(pt);
                            let actual =
                                self.infer_expr_type_expected(&a.value, Some(&expected), var_types);
                            if !self.types_compatible(&expected, &actual) {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: format!(
                                        "builtin `{}` argument expects `{}`, found `{}`",
                                        fname,
                                        pt,
                                        actual.display_name()
                                    ),
                                    span: a.value.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        }
                    }
                } else if self.is_known_type_name(fname) {
                    if let Some(def_fid) = self.lookup_type_def_file_id(fname) {
                        self.check_symbol_visible(fname, def_fid, callee.span);
                    }
                    if let Some(res) = self.resolve_assoc_method_overload(fname, "new", &[], args, var_types, expr.span) {
                        match res {
                            Ok(mdecl) => {
                                let inst = self.instantiate_assoc_method_from_args(&mdecl, args, var_types);
                                self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                self.record_hir_method_call(
                                    expr,
                                    named_ty(fname),
                                    "new",
                                    false,
                                    &inst,
                                    Vec::new(),
                                    mdecl.span,
                                );
                                self.check_method_call_contract(
                                    &format!("{}.new", fname),
                                    &inst,
                                    None,
                                    args,
                                    cur_fn,
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                    var_types,
                                    mutable_vars,
                                    active_mutate,
                                    expr.span,
                                );
                            }
                            Err(diag) => self.diagnostics.push(diag),
                        }
                        lambdas_checked = true;
                    } else {
                        self.diagnostics.push(Diagnostic {
                            code: "E0201".into(),
                            message: format!(
                                "type `{}` is not directly callable (no associated `new` method)",
                                fname
                            ),
                            span: expr.span,
                            notes: vec![format!("define `impl {} {{ pub fn new(...) {} }}` or use record literal `{} {{ ... }}`", fname, fname, fname)],
                            counterexample: BTreeMap::new(),
                        });
                    }
                } else if let Some(hidden_fid) = self
                    .fn_overloads
                    .get(fname)
                    .and_then(|cs| cs.iter().find(|c| c.is_pub).or_else(|| cs.first()))
                    .map(|c| c.span.file_id)
                {
                    self.check_symbol_visible(fname, hidden_fid, callee.span);
                } else {
                    self.diagnostics.push(Diagnostic {
                        code: "E0201".into(),
                        message: format!("call to undefined function `{}`", fname),
                        span: expr.span,
                        notes: vec![],
                        counterexample: BTreeMap::new(),
                    });
                }
            }
            ExprKind::Index { target, index }
                if matches!(&target.kind, ExprKind::Ident(fname) if !var_types.contains_key(fname) && self.all_fns.contains_key(fname)) =>
            {
                if let ExprKind::Ident(fname) = &target.kind {
                    if let Some(fdecl) = self.all_fns.get(fname).cloned() {
                        let const_int = match &index.kind {
                            ExprKind::Int(n) => Some(*n),
                            ExprKind::Unary { op: UnOp::Neg, expr: inner } => match &inner.kind {
                                ExprKind::Int(n) => Some(-*n),
                                _ => None,
                            },
                            _ => None,
                        };
                        if let (Some(n), Some(tp0)) = (const_int, fdecl.type_params.first()) {
                            let mut tsubst = BTreeMap::new();
                            tsubst.insert(tp0.clone(), named_ty(&n.to_string()));
                            if !fdecl.type_param_where.is_empty() {
                                self.check_type_param_where_clauses(
                                    fname,
                                    &fdecl.type_params,
                                    &fdecl.type_param_where,
                                    &tsubst,
                                    expr.span,
                                );
                            }
                        }
                    }
                }
            }
            _ => {
                self.check_expr(
                    callee,
                    cur_fn,
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
                    mutable_vars,
                    active_mutate,
                    saw_return,
                );
                let raw_cty = self.infer_expr_type(callee, var_types);
                if let TypeExpr::Fn { params, .. } = self.resolve_base_type(&raw_cty) {
                    self.check_indirect_fn_call(
                        "<fn>",
                        &params,
                        args,
                        env,
                        smt_int_vars,
                        smt_premises,
                        var_types,
                        expr.span,
                    );
                    lambdas_checked = true;
                } else if let Some(res) = self.resolve_method_overload(&raw_cty, "call", &[], args, var_types, expr.span) {
                    match res {
                        Ok(cm) => {
                            let inst = self.instantiate_method_from_args(&cm, true, args, var_types);
                            self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                            self.record_hir_method_call(
                                expr,
                                raw_cty.clone(),
                                "call",
                                true,
                                &inst,
                                Vec::new(),
                                cm.span,
                            );
                            self.check_method_call_contract(
                                &format!("{}.call", raw_cty.display_name()),
                                &inst,
                                Some(callee),
                                args,
                                cur_fn,
                                env,
                                smt_int_vars,
                                smt_premises,
                                var_types,
                                mutable_vars,
                                active_mutate,
                                expr.span,
                            );
                        }
                        Err(diag) => self.diagnostics.push(diag),
                    }
                    lambdas_checked = true;
                }
            }
        }
        if !lambdas_checked {
            for a in args {
                if let ExprKind::Lambda { params, ret_ty, body } = &a.value.kind {
                    self.check_lambda(
                        params,
                        ret_ty.as_ref(),
                        body,
                        None,
                        var_types,
                        a.value.span,
                    );
                }
            }
        }
    }


}
