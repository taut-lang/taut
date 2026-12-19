use super::*;

impl CheckerCtx {
    pub(super) fn push_elem_bounds_quantifier(
        var_name: &str,
        eabs: AbsInt,
        span: Span,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        if var_name.contains('.') {
            return;
        }
        let has_lo = eabs.interval.min > i64::MIN as i128 && eabs.interval.min <= i64::MAX as i128;
        let has_hi = eabs.interval.max < i64::MAX as i128 && eabs.interval.max >= i64::MIN as i128;
        if !has_lo && !has_hi {
            return;
        }
        let idx_expr = Expr {
            kind: ExprKind::Index {
                target: Box::new(Expr {
                    kind: ExprKind::Ident(var_name.to_string()),
                    span,
                 id: Default::default() }),
                index: Box::new(Expr {
                    kind: ExprKind::Ident("__q_elem_i".into()),
                    span,
                 id: Default::default() }),
            },
            span,
         id: Default::default() };
        let lo_cond = if has_lo {
            Some(Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Le,
                    left: Box::new(Expr {
                        kind: ExprKind::Int(eabs.interval.min as i64),
                        span,
                     id: Default::default() }),
                    right: Box::new(idx_expr.clone()),
                },
                span,
             id: Default::default() })
        } else {
            None
        };
        let hi_cond = if has_hi {
            Some(Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Le,
                    left: Box::new(idx_expr),
                    right: Box::new(Expr {
                        kind: ExprKind::Int(eabs.interval.max as i64),
                        span,
                     id: Default::default() }),
                },
                span,
             id: Default::default() })
        } else {
            None
        };
        let body = match (lo_cond, hi_cond) {
            (Some(a), Some(b)) => Expr {
                kind: ExprKind::Binary {
                    op: BinOp::And,
                    left: Box::new(a),
                    right: Box::new(b),
                },
                span,
             id: Default::default() },
            (Some(a), None) => a,
            (None, Some(b)) => b,
            (None, None) => return,
        };
        let q = Expr {
            kind: ExprKind::Quantifier {
                is_forall: true,
                var: "__q_elem_i".into(),
                var_ty: None,
                triggers: Vec::new(),
                lo: Box::new(Expr { kind: ExprKind::Int(0), span , id: Default::default() }),
                hi: Box::new(Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr { kind: ExprKind::Ident("len".into()), span , id: Default::default() }),
                        args: vec![CallArg {
                            name: None,
                            value: Expr {
                                kind: ExprKind::Ident(var_name.to_string()),
                                span,
                             id: Default::default() },
                        }],
                    },
                    span,
                 id: Default::default() }),
                body: Box::new(body),
            },
            span,
         id: Default::default() };
        smt_premises.push((q, BTreeMap::new()));
    }

    pub(crate) fn new_smt_query(&self) -> SmtQuery {
        let mut no_auto = BTreeSet::new();
        if let Some(cur) = &self.fn_state.cur_fn_name {
            no_auto.insert(cur.clone());
            if let Some(&scc_id) = self.defs.recursive_sccs.get(cur) {
                for (fname, &sid) in self.defs.recursive_sccs.iter() {
                    if sid == scc_id {
                        no_auto.insert(fname.clone());
                    }
                }
            }
        }
        if let Some(cur_span) = self.fn_state.cur_fn_span
            && let Some(smt_key) = self.smt.smt_pure_span_to_key.get(&cur_span)
        {
            no_auto.insert(smt_key.clone());
        }
        SmtQuery::new(Arc::clone(&self.smt.smt_pure_fns))
            .with_type_aliases(Arc::clone(&self.defs.type_aliases))
            .with_pure_fn_overloads(Arc::clone(&self.smt.smt_pure_overloads))
            .with_pure_methods(Arc::clone(&self.smt.smt_pure_methods))
            .with_precomputed_sorts(
                Arc::clone(&self.smt.smt_float_fns),
                Arc::clone(&self.smt.smt_fn_param_sorts),
            )
            .with_revealed_fns(self.fn_state.cur_revealed_fns.clone())
            .with_no_auto_opaque_fns(no_auto)
            .with_adt_registry(Arc::clone(&self.smt.adt_registry))
            .with_const_ints(Arc::clone(&self.smt.smt_const_ints))
            .with_const_int_kinds(Arc::clone(&self.smt.smt_const_int_kinds))
            .with_bitfields(Arc::clone(&self.smt.smt_bitfields))
            .with_ptr_width_bits(self.defs.ptr_width_bits)
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_assert_by_proof(
        &mut self,
        cond: &Expr,
        pblk: &Block,
        span: Span,
        cur_fn: &FnDecl,
        env: &mut L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
        mutable_vars: &BTreeSet<String>,
        active_mutate: &mut Option<String>,
    ) {
        let prev_ghost = self.fn_state.in_ghost;
        let diag_before = self.acc.diagnostics.len();
        let prev_revealed = self.fn_state.cur_revealed_fns.clone();
        let prev_gv = self.fn_state.cur_ghost_view_sorts.clone();
        let prev_ghost_locals = self.fn_state.cur_ghost_local_vars.clone();
        self.fn_state.in_ghost = true;
        let mut p_env = env.clone();
        let mut p_int_vars = smt_int_vars.clone();
        let mut p_premises = smt_premises.clone();
        let mut p_types = var_types.clone();
        let mut p_mut = BTreeSet::new();
        let mut p_sr = false;
        let _ = self.check_block(
            pblk,
            cur_fn,
            &mut p_env,
            &mut p_int_vars,
            &mut p_premises,
            &mut p_types,
            &mut p_mut,
            active_mutate,
            &mut p_sr,
        );
        self.check_expr(
            cond,
            cur_fn,
            &mut p_env,
            &mut p_int_vars,
            &mut p_premises,
            &p_types,
            mutable_vars,
            active_mutate,
            &mut p_sr,
        );
        self.check_predicate_obligation(
            cond,
            None,
            &p_env,
            &p_int_vars,
            &p_premises,
            &format!("scoped `assert ... by` proof in `{}`", cur_fn.name),
            "E0434",
            "E0434",
            span,
        );
        self.fn_state.in_ghost = prev_ghost;
        self.fn_state.cur_revealed_fns = prev_revealed;
        self.fn_state.cur_ghost_view_sorts = prev_gv;
        self.fn_state.cur_ghost_local_vars = prev_ghost_locals;
        if self.acc.diagnostics.len() == diag_before {
            env.assume_expr(cond, None);
            env.assume_float_expr(cond, None);
            smt_premises.push((cond.clone(), BTreeMap::new()));
        }
    }

    /// Scoped forward proof block (`assert { stmts...; P }`, Milestone M1):
    /// Executes local setup statements, intermediate `assert`s, and `reveal(...)` inside an
    /// isolated ghost scope, verifies the trailing boolean expression `tail_p` (`E0434`),
    /// discards all inner locals/reveals, and exports ONLY the conclusion `tail_p` (with pure
    /// block-local `let` bindings inlined) into the outer environment.
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_assert_scoped_block(
        &mut self,
        blk: &Block,
        tail_p: &Expr,
        span: Span,
        cur_fn: &FnDecl,
        env: &mut L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
        mutable_vars: &BTreeSet<String>,
        active_mutate: &mut Option<String>,
    ) {
        let prev_ghost = self.fn_state.in_ghost;
        let diag_before = self.acc.diagnostics.len();
        let prev_revealed = self.fn_state.cur_revealed_fns.clone();
        let prev_gv = self.fn_state.cur_ghost_view_sorts.clone();
        let prev_ghost_locals = self.fn_state.cur_ghost_local_vars.clone();
        self.fn_state.in_ghost = true;
        let mut p_env = env.clone();
        let mut p_int_vars = smt_int_vars.clone();
        let mut p_premises = smt_premises.clone();
        let mut p_types = var_types.clone();
        let mut p_mut = BTreeSet::new();
        let mut p_sr = false;
        let stmts_only = Block {
            stmts: blk.stmts.clone(),
            tail: None,
            span: blk.span,
        };
        let _ = self.check_block(
            &stmts_only,
            cur_fn,
            &mut p_env,
            &mut p_int_vars,
            &mut p_premises,
            &mut p_types,
            &mut p_mut,
            active_mutate,
            &mut p_sr,
        );
        self.check_expr(
            tail_p,
            cur_fn,
            &mut p_env,
            &mut p_int_vars,
            &mut p_premises,
            &p_types,
            mutable_vars,
            active_mutate,
            &mut p_sr,
        );
        self.check_predicate_obligation(
            tail_p,
            None,
            &p_env,
            &p_int_vars,
            &p_premises,
            &format!("scoped `assert {{ ... }}` proof in `{}`", cur_fn.name),
            "E0434",
            "E0434",
            span,
        );
        // Inline immutable block-local `let` aliases into `tail_p` so the exported conclusion
        // contains only outer-scope variables.
        let mut vt_nc = non_callable_idents_from_type_map(&p_types);
        let mut local_subst: BTreeMap<String, Expr> = BTreeMap::new();
        let mut mutated_locals: BTreeSet<String> = BTreeSet::new();
        for s in &blk.stmts {
            if let Stmt::Let {
                name,
                ty,
                value,
                is_mut,
                ..
            } = s
            {
                if *is_mut {
                    mutated_locals.insert(name.clone());
                } else {
                    let inlined_val =
                        substitute_expr_idents_with_non_callable(value, &local_subst, &vt_nc);
                    if ty
                        .as_ref()
                        .is_some_and(type_expr_is_definitely_non_callable)
                        || expr_is_definitely_non_callable_in_scope(value, &vt_nc)
                        || expr_is_definitely_non_callable_in_scope(&inlined_val, &vt_nc)
                    {
                        vt_nc.insert(name.clone());
                    }
                    local_subst.insert(name.clone(), inlined_val);
                }
            }
        }
        let exported = substitute_expr_idents_with_non_callable(tail_p, &local_subst, &vt_nc);
        let mut exp_refs = BTreeSet::new();
        collect_expr_var_refs(&exported, &BTreeMap::new(), &mut exp_refs);
        let safe_to_export = exp_refs
            .iter()
            .all(|v| !mutated_locals.contains(v) && !local_subst.contains_key(v));
        self.fn_state.in_ghost = prev_ghost;
        self.fn_state.cur_revealed_fns = prev_revealed;
        self.fn_state.cur_ghost_view_sorts = prev_gv;
        self.fn_state.cur_ghost_local_vars = prev_ghost_locals;
        if safe_to_export && self.acc.diagnostics.len() == diag_before {
            env.assume_expr(&exported, None);
            env.assume_float_expr(&exported, None);
            smt_premises.push((exported, BTreeMap::new()));
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_ensures_with_auto_induction(
        &mut self,
        f_canon: &FnDecl,
        ens: &Expr,
        tail_expr: Option<&Expr>,
        alpha_body: &Block,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        var_types: &BTreeMap<String, TypeExpr>,
        pre_body_env: &L0Env,
        pre_body_smt_vars: &BTreeSet<String>,
        pre_body_premises: &[(Expr, BTreeMap<String, String>)],
        pre_body_var_types: &BTreeMap<String, TypeExpr>,
        pre_body_mut_vars: &BTreeSet<String>,
        pre_body_adt_vars: &BTreeMap<String, String>,
    ) {
        let diag_before = self.acc.diagnostics.len();
        self.check_ensures(f_canon, ens, tail_expr, env, smt_int_vars, smt_premises, var_types);
        if self.acc.diagnostics.len() > diag_before {
            // 1. Path-sensitive per-branch `ensures` verification (handles recursive `if`/`match`
            // functions & lemmas, structural ADT induction like `rev(rev xs) == xs` / Hutton's Razor,
            // and `if`/`else` contradiction branches with zero new annotations!).
            let has_branching_body = matches!(
                alpha_body.tail.as_deref().map(|e| &e.kind),
                Some(ExprKind::If { .. } | ExprKind::Match { .. })
            ) || matches!(
                alpha_body.stmts.last(),
                Some(Stmt::Expr { expr, .. })
                    if matches!(&expr.kind, ExprKind::If { .. } | ExprKind::Match { .. })
            ) || alpha_body.stmts.iter().any(|s| {
                matches!(
                    s,
                    Stmt::Expr { expr, .. } if matches!(&expr.kind, ExprKind::If { .. })
                )
            });
            let has_exhaust_err = self.acc.diagnostics[..diag_before]
                .iter()
                .any(|d| d.code == "E0301" || d.code == "E0305" || d.code == "E0306");
            if has_branching_body && !has_exhaust_err {
                let prev_adt = self.fn_state.cur_adt_vars.clone();
                let prev_vtn = self.fn_state.cur_var_type_names.clone();
                let prev_sub = self.fn_state.cur_adt_subterms.clone();
                let prev_arr_sorts = self.fn_state.cur_array_elem_sorts.clone();
                self.fn_state.cur_adt_vars = pre_body_adt_vars.clone();
                self.fn_state.cur_adt_subterms.clear();
                let proofs_before_branch = self.acc.proofs.len();
                let ok_branch = self.try_prove_ensures_per_branch_block(
                    f_canon,
                    ens,
                    alpha_body,
                    pre_body_env,
                    pre_body_smt_vars,
                    pre_body_premises,
                    pre_body_var_types,
                    pre_body_mut_vars,
                );
                self.fn_state.cur_adt_vars = prev_adt;
                self.fn_state.cur_var_type_names = prev_vtn;
                self.fn_state.cur_adt_subterms = prev_sub;
                self.fn_state.cur_array_elem_sorts = prev_arr_sorts;
                if ok_branch {
                    self.acc.diagnostics.truncate(diag_before);
                    let branch_all_l0 = self.acc.proofs.len() > proofs_before_branch
                        && self.acc.proofs[proofs_before_branch..]
                            .iter()
                            .all(|p| matches!(p.tier, ProofTier::L0Fast));
                    let ens_kind = if expr_contains_old(ens) || f_canon.params.iter().any(|p| p.is_inout) {
                        ObligationKind::StateTransition
                    } else {
                        ObligationKind::FunctionalContract
                    };
                    self.push_proof(
                        ens_kind,
                        ObligationCategory::Postcondition,
                        if branch_all_l0 {
                            ProofTier::L0Fast
                        } else {
                            ProofTier::L1Smt
                        },
                        ens.span,
                        format!("path-sensitive branch induction for ensures on `{}`", f_canon.name),
                    );
                    return;
                }
            }
            // 2. Automatic Nat base+step induction fallback: when direct L0/Z3 fails
            // on an `ensures` referencing a structurally well-founded recursive pure function (or
            // when `f_canon` itself is well-founded recursive), try base+step induction across all
            // non-negative integer parameters automatically (no attribute required).
            let mut rec_calls = Vec::new();
            collect_expr_fn_calls_for_induct(ens, &mut rec_calls);
            if let Some(te) = tail_expr {
                collect_expr_fn_calls_for_induct(te, &mut rec_calls);
            }
            let has_wf_rec = is_well_founded_nat_rec_fn(f_canon)
                || rec_calls.iter().any(|(fname, _)| {
                    self.smt.smt_pure_fns
                        .get(fname)
                        .is_some_and(|rf| is_well_founded_nat_rec_fn(rf))
                });
            if has_wf_rec
                && self.try_prove_ensures_by_induction(
                    f_canon,
                    ens,
                    tail_expr,
                    smt_int_vars,
                    smt_premises,
                )
            {
                self.acc.diagnostics.truncate(diag_before);
            }
        }
    }

    /// Sound path-sensitive per-branch `ensures` verification over top-level `if` / exhaustive `match`
    /// bodies and one-armed early-return guards (`if cond { return e1 }; rest`): verifies `ens`
    /// independently on EVERY reachable exit path with branch conditions, ADT constructor equalities
    /// (`xs == Cons(h, t)`), and termination-guarded recursive IHs!
    #[allow(clippy::too_many_arguments)]
    pub(super) fn try_prove_ensures_per_branch_block(
        &mut self,
        f_canon: &FnDecl,
        ens: &Expr,
        blk: &Block,
        base_env: &L0Env,
        base_smt_vars: &BTreeSet<String>,
        base_premises: &[(Expr, BTreeMap<String, String>)],
        base_var_types: &BTreeMap<String, TypeExpr>,
        base_mut_vars: &BTreeSet<String>,
    ) -> bool {
        let prev_lean_fallback =
            std::mem::replace(&mut self.fn_state.cur_fn_lean_fallback_active, false);
        let prev_unsealed = self.fn_state.cur_unsealed_records.clone();
        let ok = self.try_prove_ensures_per_branch_block_depth(
            f_canon,
            ens,
            blk,
            base_env,
            base_smt_vars,
            base_premises,
            base_var_types,
            base_mut_vars,
            0,
        );
        self.fn_state.cur_fn_lean_fallback_active = prev_lean_fallback;
        self.fn_state.cur_unsealed_records = prev_unsealed;
        ok
    }

    #[allow(clippy::too_many_arguments)]
    fn try_prove_ensures_per_branch_block_depth(
        &mut self,
        f_canon: &FnDecl,
        ens: &Expr,
        blk: &Block,
        base_env: &L0Env,
        base_smt_vars: &BTreeSet<String>,
        base_premises: &[(Expr, BTreeMap<String, String>)],
        base_var_types: &BTreeMap<String, TypeExpr>,
        base_mut_vars: &BTreeSet<String>,
        depth: usize,
    ) -> bool {
        let diag_save = self.acc.diagnostics.len();
        let proofs_save = self.acc.proofs.len();
        let mut env = base_env.clone();
        let mut smt_vars = base_smt_vars.clone();
        let mut premises = base_premises.to_vec();
        let mut var_types = base_var_types.clone();
        let mut mut_vars = base_mut_vars.clone();
        let mut active_mut = None;
        let mut saw_ret = false;

        // Split off trailing branching expression (either `blk.tail` or final `Stmt::Expr(If|Match|Block|Unsafe|Wrapping)`)
        let (prefix_stmts, branch_expr_opt, leaf_tail_opt): (&[Stmt], Option<&Expr>, Option<&Expr>) =
            if let Some(te) = blk.tail.as_deref() {
                if matches!(
                    &te.kind,
                    ExprKind::If { .. }
                        | ExprKind::Match { .. }
                        | ExprKind::Block(_)
                        | ExprKind::Unsafe(_)
                        | ExprKind::Wrapping(_)
                ) {
                    (&blk.stmts[..], Some(te), None)
                } else {
                    (&blk.stmts[..], None, Some(te))
                }
            } else if let Some((Stmt::Expr { expr, .. }, rest)) = blk.stmts.split_last() {
                if matches!(
                    &expr.kind,
                    ExprKind::If { .. }
                        | ExprKind::Match { .. }
                        | ExprKind::Block(_)
                        | ExprKind::Unsafe(_)
                        | ExprKind::Wrapping(_)
                ) {
                    (rest, Some(expr), None)
                } else {
                    (&blk.stmts[..], None, None)
                }
            } else {
                (&blk.stmts[..], None, None)
            };

        // DEF-230: If `prefix_stmts` contains a one-armed early-return guard `if cond { ... return ... }`
        // followed by a continuation (`rest + tail`), verify BOTH the early-return exit (under `cond`)
        // AND the fallthrough continuation (under `!cond`) independently so valid early-return guards
        // prove cleanly while invalid fallthroughs fail closed!
        if depth < 12
            && let Some(guard_idx) = prefix_stmts.iter().position(|s| {
                matches!(
                    s,
                    Stmt::Expr {
                        expr: Expr {
                            kind: ExprKind::If {
                                then_block,
                                else_branch: None,
                                ..
                            },
                            ..
                        },
                        ..
                    } if block_always_returns(then_block)
                )
            })
        {
            let before_guard = &prefix_stmts[..guard_idx];
            if !before_guard.is_empty() {
                let before_blk = Block {
                    stmts: before_guard.to_vec(),
                    tail: None,
                    span: blk.span,
                };
                let _ = self.check_block(
                    &before_blk,
                    f_canon,
                    &mut env,
                    &mut smt_vars,
                    &mut premises,
                    &mut var_types,
                    &mut mut_vars,
                    &mut active_mut,
                    &mut saw_ret,
                );
                if self.acc.diagnostics.len() > diag_save {
                    self.acc.diagnostics.truncate(diag_save);
                    self.acc.proofs.truncate(proofs_save);
                    return false;
                }
                if stmts_always_return(before_guard) {
                    return true;
                }
            }
            if let Stmt::Expr {
                expr:
                    Expr {
                        kind:
                            ExprKind::If {
                                cond,
                                then_block,
                                else_branch: None,
                            },
                        ..
                    },
                ..
            } = &prefix_stmts[guard_idx]
            {
                self.check_expr(
                    cond,
                    f_canon,
                    &mut env,
                    &mut smt_vars,
                    &mut premises,
                    &var_types,
                    &mut_vars,
                    &active_mut,
                    &mut saw_ret,
                );
                if self.acc.diagnostics.len() > diag_save {
                    self.acc.diagnostics.truncate(diag_save);
                    self.acc.proofs.truncate(proofs_save);
                    return false;
                }
                if expr_always_returns(cond) {
                    return true;
                }
                let cond_anf = self.replace_call_ret_syms(cond);
                // Branch 1: early-return guard taken (`cond` holds)
                let mut then_env = env.clone();
                then_env.assume_expr(cond, None);
                then_env.assume_float_expr(cond, None);
                let mut then_premises = premises.clone();
                then_premises.push((cond_anf.clone(), BTreeMap::new()));
                let ok_then = self.try_prove_ensures_per_branch_block_depth(
                    f_canon,
                    ens,
                    then_block,
                    &then_env,
                    &smt_vars,
                    &then_premises,
                    &var_types,
                    &mut_vars,
                    depth + 1,
                );
                if !ok_then {
                    self.acc.diagnostics.truncate(diag_save);
                    self.acc.proofs.truncate(proofs_save);
                    return false;
                }
                // Branch 2: fallthrough continuation (`!cond` holds)
                let neg_cond_raw = Expr {
                    kind: ExprKind::Unary {
                        op: UnOp::Not,
                        expr: cond.clone(),
                    },
                    span: cond.span,
                    id: Default::default(),
                };
                let neg_cond_anf = Expr {
                    kind: ExprKind::Unary {
                        op: UnOp::Not,
                        expr: Box::new(cond_anf),
                    },
                    span: cond.span,
                    id: Default::default(),
                };
                let mut fall_env = env.clone();
                fall_env.assume_expr(&neg_cond_raw, None);
                fall_env.assume_float_expr(&neg_cond_raw, None);
                let mut fall_premises = premises.clone();
                fall_premises.push((neg_cond_anf, BTreeMap::new()));
                let rest_blk = Block {
                    stmts: blk.stmts[guard_idx + 1..].to_vec(),
                    tail: blk.tail.clone(),
                    span: blk.span,
                };
                let ok_fall = self.try_prove_ensures_per_branch_block_depth(
                    f_canon,
                    ens,
                    &rest_blk,
                    &fall_env,
                    &smt_vars,
                    &fall_premises,
                    &var_types,
                    &mut_vars,
                    depth + 1,
                );
                if !ok_fall {
                    self.acc.diagnostics.truncate(diag_save);
                    self.acc.proofs.truncate(proofs_save);
                    return false;
                }
                return true;
            }
        }

        // Sound path-sensitive split for non-returning `if cond { ... } [else { ... }]` statements
        // followed by a continuation (`rest + tail`), e.g. `if rem == 1 && pos < nkeys { pos += 1 }; pos`.
        // Verifies BOTH branches (with their exact post-branch mutated state) against `rest + tail`!
        if depth < 6
            && let Some(if_idx) = prefix_stmts.iter().position(|s| {
                matches!(
                    s,
                    Stmt::Expr {
                        expr: Expr {
                            kind: ExprKind::If { .. },
                            ..
                        },
                        ..
                    }
                )
            })
        {
            let before_if = &prefix_stmts[..if_idx];
            if !before_if.is_empty() {
                let before_blk = Block {
                    stmts: before_if.to_vec(),
                    tail: None,
                    span: blk.span,
                };
                let _ = self.check_block(
                    &before_blk,
                    f_canon,
                    &mut env,
                    &mut smt_vars,
                    &mut premises,
                    &mut var_types,
                    &mut mut_vars,
                    &mut active_mut,
                    &mut saw_ret,
                );
                if self.acc.diagnostics.len() > diag_save {
                    self.acc.diagnostics.truncate(diag_save);
                    self.acc.proofs.truncate(proofs_save);
                    return false;
                }
                if stmts_always_return(before_if) {
                    return true;
                }
            }
            if let Stmt::Expr {
                expr:
                    Expr {
                        kind:
                            ExprKind::If {
                                cond,
                                then_block,
                                else_branch,
                            },
                        ..
                    },
                ..
            } = &prefix_stmts[if_idx]
            {
                self.check_expr(
                    cond,
                    f_canon,
                    &mut env,
                    &mut smt_vars,
                    &mut premises,
                    &var_types,
                    &mut_vars,
                    &active_mut,
                    &mut saw_ret,
                );
                if self.acc.diagnostics.len() > diag_save {
                    self.acc.diagnostics.truncate(diag_save);
                    self.acc.proofs.truncate(proofs_save);
                    return false;
                }
                if expr_always_returns(cond) {
                    return true;
                }
                let cond_anf = self.replace_call_ret_syms(cond);
                let rest_blk = Block {
                    stmts: blk.stmts[if_idx + 1..].to_vec(),
                    tail: blk.tail.clone(),
                    span: blk.span,
                };
                // Branch 1: `cond` holds
                let mut then_env = env.clone();
                then_env.assume_expr(cond, None);
                then_env.assume_float_expr(cond, None);
                let mut then_smt_vars = smt_vars.clone();
                let mut then_premises = premises.clone();
                then_premises.push((cond_anf.clone(), BTreeMap::new()));
                let mut then_var_types = var_types.clone();
                let mut then_mut_vars = mut_vars.clone();
                let mut then_active_mut = active_mut.clone();
                let mut then_saw_ret = false;
                let ok_then = if block_always_returns(then_block) {
                    self.try_prove_ensures_per_branch_block_depth(
                        f_canon,
                        ens,
                        then_block,
                        &then_env,
                        &then_smt_vars,
                        &then_premises,
                        &then_var_types,
                        &then_mut_vars,
                        depth + 1,
                    )
                } else {
                    let d_then = self.acc.diagnostics.len();
                    let _ = self.check_block(
                        then_block,
                        f_canon,
                        &mut then_env,
                        &mut then_smt_vars,
                        &mut then_premises,
                        &mut then_var_types,
                        &mut then_mut_vars,
                        &mut then_active_mut,
                        &mut then_saw_ret,
                    );
                    if self.acc.diagnostics.len() > d_then {
                        false
                    } else {
                        self.try_prove_ensures_per_branch_block_depth(
                            f_canon,
                            ens,
                            &rest_blk,
                            &then_env,
                            &then_smt_vars,
                            &then_premises,
                            &then_var_types,
                            &then_mut_vars,
                            depth + 1,
                        )
                    }
                };
                if !ok_then {
                    self.acc.diagnostics.truncate(diag_save);
                    self.acc.proofs.truncate(proofs_save);
                    return false;
                }
                // Branch 2: `!cond` holds
                let neg_cond_raw = Expr {
                    kind: ExprKind::Unary {
                        op: UnOp::Not,
                        expr: cond.clone(),
                    },
                    span: cond.span,
                    id: Default::default(),
                };
                let neg_cond_anf = Expr {
                    kind: ExprKind::Unary {
                        op: UnOp::Not,
                        expr: Box::new(cond_anf),
                    },
                    span: cond.span,
                    id: Default::default(),
                };
                let mut else_env = env.clone();
                else_env.assume_expr(&neg_cond_raw, None);
                else_env.assume_float_expr(&neg_cond_raw, None);
                let mut else_smt_vars = smt_vars.clone();
                let mut else_premises = premises.clone();
                else_premises.push((neg_cond_anf, BTreeMap::new()));
                let else_var_types = var_types.clone();
                let else_mut_vars = mut_vars.clone();
                let mut else_saw_ret = false;
                let ok_else = if let Some(eb) = else_branch {
                    if expr_always_returns(eb) {
                        self.try_prove_ensures_per_branch_expr_depth(
                            f_canon,
                            ens,
                            eb,
                            &else_env,
                            &else_smt_vars,
                            &else_premises,
                            &else_var_types,
                            &else_mut_vars,
                            depth + 1,
                        )
                    } else {
                        let d_else = self.acc.diagnostics.len();
                        self.check_expr(
                            eb,
                            f_canon,
                            &mut else_env,
                            &mut else_smt_vars,
                            &mut else_premises,
                            &else_var_types,
                            &else_mut_vars,
                            &active_mut,
                            &mut else_saw_ret,
                        );
                        if self.acc.diagnostics.len() > d_else {
                            false
                        } else {
                            self.try_prove_ensures_per_branch_block_depth(
                                f_canon,
                                ens,
                                &rest_blk,
                                &else_env,
                                &else_smt_vars,
                                &else_premises,
                                &else_var_types,
                                &else_mut_vars,
                                depth + 1,
                            )
                        }
                    }
                } else {
                    self.try_prove_ensures_per_branch_block_depth(
                        f_canon,
                        ens,
                        &rest_blk,
                        &else_env,
                        &else_smt_vars,
                        &else_premises,
                        &else_var_types,
                        &else_mut_vars,
                        depth + 1,
                    )
                };
                if !ok_else {
                    self.acc.diagnostics.truncate(diag_save);
                    self.acc.proofs.truncate(proofs_save);
                    return false;
                }
                return true;
            }
        }

        if !prefix_stmts.is_empty() {
            let prefix_blk = Block {
                stmts: prefix_stmts.to_vec(),
                tail: None,
                span: blk.span,
            };
            let _ = self.check_block(
                &prefix_blk,
                f_canon,
                &mut env,
                &mut smt_vars,
                &mut premises,
                &mut var_types,
                &mut mut_vars,
                &mut active_mut,
                &mut saw_ret,
            );
            if self.acc.diagnostics.len() > diag_save {
                self.acc.diagnostics.truncate(diag_save);
                self.acc.proofs.truncate(proofs_save);
                return false;
            }
            // DEF-230: MUST check conservative `must_return` (`stmts_always_return`), NEVER
            // `may_return` (`saw_ret`), so one-armed early returns or loops NEVER skip the tail!
            if stmts_always_return(prefix_stmts) {
                return true;
            }
        }

        if let Some(bexpr) = branch_expr_opt {
            let ok = self.try_prove_ensures_per_branch_expr_depth(
                f_canon,
                ens,
                bexpr,
                &env,
                &smt_vars,
                &premises,
                &var_types,
                &mut_vars,
                depth + 1,
            );
            if !ok {
                self.acc.diagnostics.truncate(diag_save);
                self.acc.proofs.truncate(proofs_save);
            }
            return ok;
        }

        // Leaf: check leaf tail expression (if any), then verify `ens` in this branch!
        let mut eff_tail_owned: Option<Expr> = None;
        if let Some(te) = leaf_tail_opt {
            self.check_expr(
                te,
                f_canon,
                &mut env,
                &mut smt_vars,
                &mut premises,
                &var_types,
                &mut_vars,
                &active_mut,
                &mut saw_ret,
            );
            if self.acc.diagnostics.len() > diag_save {
                self.acc.diagnostics.truncate(diag_save);
                self.acc.proofs.truncate(proofs_save);
                return false;
            }
            // DEF-230: Only short-circuit when `te` unconditionally returns on ALL paths.
            if expr_always_returns(te) {
                return true;
            }
            // Replace verified recursive calls inside `te` with their `__call_ret_*` symbols so
            // Z3 binds `result` directly to the inductive hypothesis return value!
            eff_tail_owned = Some(self.subst_rec_calls_with_ret_syms(te, &f_canon.name));
        }
        let d_before_ens = self.acc.diagnostics.len();
        self.check_ensures(
            f_canon,
            ens,
            eff_tail_owned.as_ref(),
            &env,
            &smt_vars,
            &premises,
            &var_types,
        );
        if self.acc.diagnostics.len() > d_before_ens {
            self.acc.diagnostics.truncate(diag_save);
            self.acc.proofs.truncate(proofs_save);
            return false;
        }
        true
    }

    #[allow(clippy::too_many_arguments)]
    fn try_prove_ensures_per_branch_expr_depth(
        &mut self,
        f_canon: &FnDecl,
        ens: &Expr,
        expr: &Expr,
        base_env: &L0Env,
        base_smt_vars: &BTreeSet<String>,
        base_premises: &[(Expr, BTreeMap<String, String>)],
        base_var_types: &BTreeMap<String, TypeExpr>,
        base_mut_vars: &BTreeSet<String>,
        depth: usize,
    ) -> bool {
        match &expr.kind {
            ExprKind::Block(blk) => self.try_prove_ensures_per_branch_block_depth(
                f_canon,
                ens,
                blk,
                base_env,
                base_smt_vars,
                base_premises,
                base_var_types,
                base_mut_vars,
                depth,
            ),
            ExprKind::Unsafe(blk) => {
                let prev = self.fn_state.in_unsafe;
                self.fn_state.in_unsafe = true;
                let pre_kinds = self.snapshot_lexical_kind_maps();
                let ok = self.try_prove_ensures_per_branch_block_depth(
                    f_canon,
                    ens,
                    blk,
                    base_env,
                    base_smt_vars,
                    base_premises,
                    base_var_types,
                    base_mut_vars,
                    depth,
                );
                self.restore_lexical_kind_maps(pre_kinds, true);
                self.fn_state.in_unsafe = prev;
                ok
            }
            ExprKind::Wrapping(blk) => {
                let prev = self.fn_state.in_wrapping;
                self.fn_state.in_wrapping = true;
                let pre_kinds = self.snapshot_lexical_kind_maps();
                let ok = self.try_prove_ensures_per_branch_block_depth(
                    f_canon,
                    ens,
                    blk,
                    base_env,
                    base_smt_vars,
                    base_premises,
                    base_var_types,
                    base_mut_vars,
                    depth,
                );
                self.restore_lexical_kind_maps(pre_kinds, true);
                self.fn_state.in_wrapping = prev;
                ok
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                // Branch 1: `cond` holds
                let mut then_env = base_env.clone();
                then_env.assume_expr(cond, None);
                then_env.assume_float_expr(cond, None);
                let mut then_premises = base_premises.to_vec();
                then_premises.push(((**cond).clone(), BTreeMap::new()));
                let ok_then = self.try_prove_ensures_per_branch_block_depth(
                    f_canon,
                    ens,
                    then_block,
                    &then_env,
                    base_smt_vars,
                    &then_premises,
                    base_var_types,
                    base_mut_vars,
                    depth + 1,
                );
                if !ok_then {
                    return false;
                }
                // Branch 2: `!cond` holds
                let neg_cond = Expr {
                    kind: ExprKind::Unary {
                        op: UnOp::Not,
                        expr: cond.clone(),
                    },
                    span: cond.span,
                    id: Default::default(),
                };
                let mut else_env = base_env.clone();
                else_env.assume_expr(&neg_cond, None);
                else_env.assume_float_expr(&neg_cond, None);
                let mut else_premises = base_premises.to_vec();
                else_premises.push((neg_cond, BTreeMap::new()));
                if let Some(eb) = else_branch {
                    self.try_prove_ensures_per_branch_expr_depth(
                        f_canon,
                        ens,
                        eb,
                        &else_env,
                        base_smt_vars,
                        &else_premises,
                        base_var_types,
                        base_mut_vars,
                        depth + 1,
                    )
                } else {
                    let empty_blk = Block {
                        stmts: vec![],
                        tail: None,
                        span: expr.span,
                    };
                    self.try_prove_ensures_per_branch_block_depth(
                        f_canon,
                        ens,
                        &empty_blk,
                        &else_env,
                        base_smt_vars,
                        &else_premises,
                        base_var_types,
                        base_mut_vars,
                        depth + 1,
                    )
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                if arms.is_empty() {
                    return false;
                }
                let st = self.infer_expr_type(scrutinee, base_var_types);
                for arm in arms {
                    if arm.guard.is_some() {
                        return false;
                    }
                    let mut arm_vars = base_var_types.clone();
                    self.bind_match_arm_types(&st, arm, &mut arm_vars);
                    let mut arm_env = base_env.clone();
                    let mut arm_smt_vars = base_smt_vars.clone();
                    let mut arm_premises = base_premises.to_vec();
                    let mut bound_names = BTreeSet::new();
                    for p in &arm.patterns {
                        collect_pattern_bindings(p, &mut bound_names);
                    }
                    let prev_adt = self.fn_state.cur_adt_vars.clone();
                    let prev_vtn = self.fn_state.cur_var_type_names.clone();
                    let prev_sub = self.fn_state.cur_adt_subterms.clone();
                    let prev_arr_sorts = self.fn_state.cur_array_elem_sorts.clone();
                    for bname in &bound_names {
                        if let Some(bty) = arm_vars.get(bname).cloned() {
                            self.assume_type_facts(
                                bname,
                                &bty,
                                &mut arm_env,
                                &mut arm_smt_vars,
                                &mut arm_premises,
                            );
                        }
                    }
                    self.assume_adt_match_arm_facts(
                        scrutinee,
                        &st,
                        arm,
                        &mut arm_smt_vars,
                        &mut arm_premises,
                    );
                    let ok_arm = self.try_prove_ensures_per_branch_expr_depth(
                        f_canon,
                        ens,
                        &arm.body,
                        &arm_env,
                        &arm_smt_vars,
                        &arm_premises,
                        &arm_vars,
                        base_mut_vars,
                        depth + 1,
                    );
                    self.fn_state.cur_adt_vars = prev_adt;
                    self.fn_state.cur_var_type_names = prev_vtn;
                    self.fn_state.cur_adt_subterms = prev_sub;
                    self.fn_state.cur_array_elem_sorts = prev_arr_sorts;
                    if !ok_arm {
                        return false;
                    }
                }
                true
            }
            _ => {
                let single_blk = Block {
                    stmts: vec![],
                    tail: Some(Box::new(expr.clone())),
                    span: expr.span,
                };
                self.try_prove_ensures_per_branch_block_depth(
                    f_canon,
                    ens,
                    &single_blk,
                    base_env,
                    base_smt_vars,
                    base_premises,
                    base_var_types,
                    base_mut_vars,
                    depth + 1,
                )
            }
        }
    }

    pub(super) fn subst_rec_calls_with_ret_syms(&self, expr: &Expr, rec_fn_name: &str) -> Expr {
        if let ExprKind::Call { callee, .. } = &expr.kind {
            if matches!(&callee.kind, ExprKind::Ident(n) if n == rec_fn_name) {
                if let Some(sym) = self.fn_state.cur_call_ret_syms.get(&(expr.span.start, expr.span.end)) {
                    return Expr {
                        kind: ExprKind::Ident(sym.clone()),
                        span: expr.span,
                        id: expr.id,
                    };
                }
            }
        }
        let kind = match &expr.kind {
            ExprKind::Binary { op, left, right } => ExprKind::Binary {
                op: *op,
                left: Box::new(self.subst_rec_calls_with_ret_syms(left, rec_fn_name)),
                right: Box::new(self.subst_rec_calls_with_ret_syms(right, rec_fn_name)),
            },
            ExprKind::Unary { op, expr: inner } => ExprKind::Unary {
                op: *op,
                expr: Box::new(self.subst_rec_calls_with_ret_syms(inner, rec_fn_name)),
            },
            ExprKind::Call { callee, args } => ExprKind::Call {
                callee: callee.clone(),
                args: args
                    .iter()
                    .map(|a| CallArg {
                        name: a.name.clone(),
                        value: self.subst_rec_calls_with_ret_syms(&a.value, rec_fn_name),
                    })
                    .collect(),
            },
            other => other.clone(),
        };
        Expr {
            kind,
            span: expr.span,
            id: expr.id,
        }
    }

    /// Records ADT constructor equality (`scrutinee == Ctor(f0, ...)`) and strict structural
    /// subterm relationships (`f_i -> scrutinee`) for a single `match` arm over a user-defined ADT.
    pub(super) fn assume_adt_match_arm_facts(
        &mut self,
        scrutinee: &Expr,
        scrutinee_ty: &TypeExpr,
        arm: &MatchArm,
        arm_smt_vars: &mut BTreeSet<String>,
        arm_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        if arm.patterns.len() != 1 {
            return;
        }
        let Some(ename) = self
            .smt.adt_registry
            .adt_name_for_type(scrutinee_ty, &self.defs.type_aliases)
        else {
            return;
        };
        let sc_ident = match &scrutinee.kind {
            ExprKind::Ident(v) => Some(v.clone()),
            _ => None,
        };
        let pat = &arm.patterns[0];
        let (vname, sub_pats): (String, Vec<Option<String>>) = match pat {
            Pattern::Ident(v, _) => {
                if self.smt.adt_registry.lookup_qualified(&ename, v).is_some() {
                    (v.clone(), vec![])
                } else {
                    return;
                }
            }
            Pattern::Variant { name, binding, .. } => {
                let short = name.rsplit('.').next().unwrap_or(name).to_string();
                let b = match binding {
                    Some(x) if x != "_" => vec![Some(x.clone())],
                    Some(_) => vec![None],
                    None => vec![],
                };
                (short, b)
            }
            Pattern::VariantMulti { name, patterns, .. } => {
                let short = name.rsplit('.').next().unwrap_or(name).to_string();
                let mut bs = Vec::with_capacity(patterns.len());
                for sp in patterns {
                    match sp {
                        Pattern::Ident(x, _) if x != "_" => bs.push(Some(x.clone())),
                        Pattern::Wildcard(_) | Pattern::Ident(_, _) => bs.push(None),
                        _ => return,
                    }
                }
                (short, bs)
            }
            _ => return,
        };
        let Some(vi) = self.smt.adt_registry.lookup_qualified(&ename, &vname).cloned() else {
            return;
        };
        if sub_pats.len() != vi.field_sorts.len() {
            return;
        }
        let mut arg_exprs: Vec<CallArg> = Vec::with_capacity(sub_pats.len());
        for (idx, bopt) in sub_pats.iter().enumerate() {
            let sym = match bopt {
                Some(b) => b.clone(),
                None => self.fresh_internal_name(&format!("__adt_w_{}", idx)),
            };
            if let Some(ref field_en) = vi.field_enum_refs[idx] {
                self.fn_state.cur_adt_vars.insert(sym.clone(), field_en.clone());
                self.fn_state
                    .cur_var_type_names
                    .insert(sym.clone(), field_en.clone());
                if field_en == &ename {
                    if let Some(ref parent_var) = sc_ident {
                        self.fn_state.cur_adt_subterms.insert(sym.clone(), parent_var.clone());
                    }
                }
            } else if vi.field_sorts[idx] == "Bool" {
                self.fn_state.cur_bool_vars.insert(sym.clone());
            } else {
                arm_smt_vars.insert(sym.clone());
            }
            arg_exprs.push(CallArg {
                name: None,
                value: Expr {
                    kind: ExprKind::Ident(sym),
                    span: arm.span,
                    id: Default::default(),
                },
            });
        }
        let ctor_expr = if arg_exprs.is_empty() {
            Expr {
                kind: ExprKind::Field {
                    target: Box::new(Expr {
                        kind: ExprKind::Ident(ename.clone()),
                        span: arm.span,
                        id: Default::default(),
                    }),
                    field: vname.clone(),
                },
                span: arm.span,
                id: Default::default(),
            }
        } else {
            Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Field {
                            target: Box::new(Expr {
                                kind: ExprKind::Ident(ename.clone()),
                                span: arm.span,
                                id: Default::default(),
                            }),
                            field: vname.clone(),
                        },
                        span: arm.span,
                        id: Default::default(),
                    }),
                    args: arg_exprs,
                },
                span: arm.span,
                id: Default::default(),
            }
        };
        let eq_prem = Expr {
            kind: ExprKind::Binary {
                op: BinOp::Eq,
                left: Box::new(scrutinee.clone()),
                right: Box::new(ctor_expr),
            },
            span: arm.span,
            id: Default::default(),
        };
        arm_premises.push((eq_prem, BTreeMap::new()));
    }

    /// Automatic mathematical induction prover for structurally well-founded recursive lemmas/functions:
    /// Tries EVERY non-negative integer parameter `n` (`n >= 0`) by checking:
    ///   1. Base case: `requires[n := 0] => ens[n := 0]`
    ///   2. Inductive step: `requires && n > 0 && ens[n := n - 1, result := f(params[n := n - 1])] => ens`
    /// Strictly Fail-Closed: returns `true` ONLY when BOTH base case and inductive step return `SmtOutcome::Proved`.
    pub(super) fn try_prove_ensures_by_induction(
        &mut self,
        f: &FnDecl,
        ens: &Expr,
        tail_expr: Option<&Expr>,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
    ) -> bool {
        let int_params: Vec<_> = f
            .params
            .iter()
            .filter(|p| self.is_int_type_name(&self.resolve_base_type(&p.ty).display_name()))
            .collect();
        if int_params.is_empty() {
            return false;
        }

        // Collect well-founded recursive pure functions referenced in `ens` / `tail_expr`
        // so base & inductive step queries share ONE exact uninterpreted symbol per recursive fn
        // paired with its sound one-step defining unfolding equation (avoiding k=4 fuel mismatch).
        let mut rec_calls: Vec<(String, Vec<Expr>)> = Vec::new();
        collect_expr_fn_calls_for_induct(ens, &mut rec_calls);
        if let Some(te) = tail_expr {
            collect_expr_fn_calls_for_induct(te, &mut rec_calls);
        }
        let mut wf_rec_fns: BTreeSet<String> = BTreeSet::new();
        let mut wf_unfoldings: Vec<(String, Vec<Expr>)> = Vec::new();
        for (fname, args) in rec_calls {
            let Some(rf) = self.smt.smt_pure_fns.get(&fname) else {
                continue;
            };
            let is_opaque = rf.attrs.iter().any(|a| {
                let n = a.name.as_str();
                n == "verify.opaque" || n == "opaque" || n.ends_with(".opaque")
            }) && !self.fn_state.cur_revealed_fns.contains(&rf.name);
            if is_opaque {
                continue;
            }
            if is_well_founded_nat_rec_fn(rf) {
                wf_rec_fns.insert(fname.clone());
                wf_unfoldings.push((fname, args));
            }
        }
        let self_is_wf_val = f.ret_ty.is_some()
            && self.smt.smt_pure_fns.contains_key(&f.name)
            && is_well_founded_nat_rec_fn(f);
        if self_is_wf_val {
            wf_rec_fns.insert(f.name.clone());
        }

        for ind_param in int_params {
            let n_name = &ind_param.name;
            let n_ge_0 = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Ge,
                    left: Box::new(Expr {
                        kind: ExprKind::Ident(n_name.clone()),
                        span: f.span,
                        id: Default::default(),
                    }),
                    right: Box::new(Expr {
                        kind: ExprKind::Int(0),
                        span: f.span,
                        id: Default::default(),
                    }),
                },
                span: f.span,
                id: Default::default(),
            };
            let mut q_wf = self.new_smt_query();
            q_wf.need_model = false;
            self.declare_query_vars(&mut q_wf, smt_int_vars);
            for (p, s) in smt_premises {
                let _ = q_wf.add_premise_expr(p, s);
            }
            if q_wf.set_goal_expr(&n_ge_0, &BTreeMap::new()).is_err()
                || !matches!(q_wf.solve(), SmtOutcome::Proved)
            {
                continue;
            }

            // 1. Base case (`n == 0`)
            let mut q_base = self.new_smt_query().with_uninterpreted_rec_fns(wf_rec_fns.clone());
            q_base.need_model = false;
            self.declare_query_vars(&mut q_base, smt_int_vars);
            if f.ret_ty.is_some() {
                q_base.declare_int("result".to_string());
            }
            for (p, s) in smt_premises {
                let _ = q_base.add_premise_expr(p, s);
            }
            q_base.premises.push(format!("(= {} 0)", crate::smt::smt_ident(n_name)));
            for (fname, args) in &wf_unfoldings {
                let _ = q_base.add_rec_fn_unfolding_premise(fname, args);
            }
            if let Some(te) = tail_expr {
                let _ = q_base.add_binding_eq("result", te, &BTreeMap::new());
            }
            if q_base.set_goal_expr(ens, &BTreeMap::new()).is_err()
                || !matches!(q_base.solve(), SmtOutcome::Proved)
            {
                continue;
            }

            // 2. Inductive step (`n > 0` and IH `ens[n := n - 1]` -> `ens`)
            let n_minus_1 = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Sub,
                    left: Box::new(Expr {
                        kind: ExprKind::Ident(n_name.clone()),
                        span: ens.span,
                        id: Default::default(),
                    }),
                    right: Box::new(Expr {
                        kind: ExprKind::Int(1),
                        span: ens.span,
                        id: Default::default(),
                    }),
                },
                span: ens.span,
                id: Default::default(),
            };
            let mut ih_map = BTreeMap::new();
            ih_map.insert(n_name.clone(), n_minus_1.clone());
            if self_is_wf_val {
                let rec_args: Vec<CallArg> = f
                    .params
                    .iter()
                    .map(|p| CallArg {
                        name: None,
                        value: if &p.name == n_name {
                            n_minus_1.clone()
                        } else {
                            Expr {
                                kind: ExprKind::Ident(p.name.clone()),
                                span: ens.span,
                                id: Default::default(),
                            }
                        },
                    })
                    .collect();
                ih_map.insert(
                    "result".to_string(),
                    Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident(f.name.clone()),
                                span: ens.span,
                                id: Default::default(),
                            }),
                            args: rec_args,
                        },
                        span: ens.span,
                        id: Default::default(),
                    },
                );
            }
            let f_nc = non_callable_idents_from_fn_decl(f);
            let ih_expr = substitute_expr_idents_with_non_callable(ens, &ih_map, &f_nc);
            let mut q_step = self.new_smt_query().with_uninterpreted_rec_fns(wf_rec_fns.clone());
            q_step.need_model = false;
            self.declare_query_vars(&mut q_step, smt_int_vars);
            if f.ret_ty.is_some() {
                q_step.declare_int("result".to_string());
            }
            for (p, s) in smt_premises {
                let _ = q_step.add_premise_expr(p, s);
            }
            q_step.premises.push(format!("(> {} 0)", crate::smt::smt_ident(n_name)));
            if q_step.add_premise_expr(&ih_expr, &BTreeMap::new()).is_err() {
                continue;
            }
            for (fname, args) in &wf_unfoldings {
                let _ = q_step.add_rec_fn_unfolding_premise(fname, args);
            }
            if let Some(te) = tail_expr {
                let _ = q_step.add_binding_eq("result", te, &BTreeMap::new());
            }
            if q_step.set_goal_expr(ens, &BTreeMap::new()).is_err()
                || !matches!(q_step.solve(), SmtOutcome::Proved)
            {
                continue;
            }

            let ens_kind = if expr_contains_old(ens) || f.params.iter().any(|p| p.is_inout) {
                ObligationKind::StateTransition
            } else {
                ObligationKind::FunctionalContract
            };
            self.push_proof(
                ens_kind,
                ObligationCategory::Postcondition,
                ProofTier::L1Smt,
                ens.span,
                format!(
                    "auto base+step induction on `{}` for ensures on `{}`",
                    n_name, f.name
                ),
            );
            return true;
        }
        false
    }

    pub(super) fn float_scalar_of_ty(&self, ty: &TypeExpr) -> Option<ScalarKind> {
        let base = self.resolve_base_type(ty);
        if let TypeExpr::Named { name, .. } = base {
            if let Some(sk) = ScalarKind::from_name(&name) {
                if sk.is_float() {
                    return Some(sk);
                }
            }
        }
        None
    }

    pub(crate) fn assume_type_facts(
        &mut self,
        var_name: &str,
        ty: &TypeExpr,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        if let TypeExpr::Fn { ret: Some(r), .. } = ty {
            env.fn_var_ret_tys.insert(var_name.to_string(), (**r).clone());
            return;
        }
        if let TypeExpr::Tuple(elems, _) = ty {
            if var_name != "_" && var_name.matches('.').count() < 6 {
                for (idx, elem_ty) in elems.iter().enumerate() {
                    let elem_var = format!("{}.{}", var_name, idx);
                    self.assume_type_facts(&elem_var, elem_ty, env, smt_int_vars, smt_premises);
                }
            }
            return;
        }
        if let TypeExpr::Array { elem, len, span } = ty {
            if var_name != "_" {
                self.register_container_array_sorts(var_name, ty);
                if let Some(esk) = self.repr_scalar_kind_of_ty(elem).filter(|sk| sk.is_int()) {
                    self.fn_state
                        .cur_elem_int_kinds
                        .insert(var_name.to_string(), esk);
                }
                let lk = format!("__len__{}", var_name.replace('.', "__"));
                let n = *len as i64;
                env.set_int(lk.clone(), AbsInt::exact(n as i128));
                smt_int_vars.insert(lk.clone());
                smt_premises.push((
                    Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(Expr { kind: ExprKind::Ident(lk), span: *span , id: Default::default() }),
                            right: Box::new(Expr { kind: ExprKind::Int(n), span: *span , id: Default::default() }),
                        },
                        span: *span,
                     id: Default::default() },
                    BTreeMap::new(),
                ));
            }
            if let Some(eabs) = self.compute_elem_abs_int(elem, env) {
                env.elem_ints.insert(var_name.to_string(), eabs);
                Self::push_elem_bounds_quantifier(var_name, eabs, *span, smt_premises);
            }
            return;
        }
        if let TypeExpr::Named { name, args, span, .. } = ty {
            if name == "Bool" && args.is_empty() {
                if var_name != "_" {
                    self.fn_state.cur_bool_vars.insert(var_name.to_string());
                    self.fn_state
                        .cur_var_type_names
                        .insert(var_name.to_string(), name.clone());
                    // When cast to Int (`flag as Int`), a Bool is strictly in `{0, 1}` (bitmask `(0, 1)`).
                    env.set_bit_mask(var_name.to_string(), 0, 1);
                }
                return;
            }
            if args.is_empty() && self.smt.adt_registry.enums.contains_key(name) {
                if var_name != "_" {
                    self.fn_state.cur_adt_vars.insert(var_name.to_string(), name.clone());
                    self.fn_state
                        .cur_var_type_names
                        .insert(var_name.to_string(), name.clone());
                    // For unit enums with non-negative discriminants (e.g. `@ffi.repr(UInt8)` opcodes),
                    // seed exact discriminant known-bits `(must_ones, possible_ones)` so `pack_bits`
                    // & `(op as Int)` discharge in 100% L0Fast (`KernelRule::BvBoundsUnsat`).
                    if let Some(ed) = self.defs.enums.get(name)
                        && !ed.variants.is_empty()
                        && let Some(repr_ty) = taut_syntax::layout::explicit_int_repr_attr(&ed.attrs)
                        && ed.variants.iter().all(|v| v.fields.is_empty())
                    {
                        if let Some(sk) = self.scalar_kind_of_ty(&repr_ty).filter(|s| s.is_int()) {
                            env.int_kinds.insert(var_name.to_string(), sk);
                        }
                        if let Ok(discs) = taut_syntax::layout::enum_variant_discriminants(ed)
                            && !discs.is_empty()
                        {
                            let mut min_d = i64::MAX;
                            let mut max_d = i64::MIN;
                            let mut must: u64 = u64::MAX;
                            let mut poss: u64 = 0;
                            let mut all_nonneg = true;
                            for (_, d) in discs {
                                min_d = min_d.min(d);
                                max_d = max_d.max(d);
                                if d < 0 {
                                    all_nonneg = false;
                                } else {
                                    let u = d as u64;
                                    must &= u;
                                    poss |= u;
                                }
                            }
                            env.set_int(
                                var_name.to_string(),
                                AbsInt::from_interval(Interval {
                                    min: min_d as i128,
                                    max: max_d as i128,
                                }),
                            );
                            if all_nonneg && poss <= i64::MAX as u64 {
                                env.set_bit_mask(var_name.to_string(), must, poss);
                            }
                        }
                    }
                }
                return;
            }
            if let Some(gvs) = self.ghost_view_sort_of_ty(ty) {
                if var_name != "_" {
                    self.fn_state.cur_ghost_view_sorts.insert(var_name.to_string(), gvs);
                }
                return;
            }
            if name == "List" && args.len() == 1 {
                if var_name != "_" {
                    self.fn_state
                        .cur_var_type_names
                        .insert(var_name.to_string(), name.clone());
                    self.register_container_array_sorts(var_name, ty);
                    let lk = format!("__len__{}", var_name.replace('.', "__"));
                    let cur = env.get_int(&lk);
                    env.set_int(
                        lk,
                        cur.refine_interval(Interval {
                            min: 0,
                            max: i64::MAX as i128,
                        }),
                    );
                }
                if var_name != "_"
                    && let Some(esk) = self.repr_scalar_kind_of_ty(&args[0]).filter(|sk| sk.is_int())
                {
                    self.fn_state
                        .cur_elem_int_kinds
                        .insert(var_name.to_string(), esk);
                }
                if let Some(eabs) = self.compute_elem_abs_int(&args[0], env) {
                    env.elem_ints.insert(var_name.to_string(), eabs);
                    Self::push_elem_bounds_quantifier(var_name, eabs, *span, smt_premises);
                }
                if var_name != "_" && self.fn_state.cur_uses_list_view {
                    self.seed_list_view_bridge(var_name, ty, *span, smt_int_vars, smt_premises);
                }
                return;
            }
            if matches!(name.as_str(), "Span" | "MutSpan") && args.len() == 1 {
                if var_name != "_" {
                    self.fn_state
                        .cur_var_type_names
                        .insert(var_name.to_string(), name.clone());
                    self.register_container_array_sorts(var_name, ty);
                    let lk = format!("__len__{}", var_name.replace('.', "__"));
                    let cur = env.get_int(&lk);
                    env.set_int(
                        lk,
                        cur.refine_interval(Interval {
                            min: 0,
                            max: i64::MAX as i128,
                        }),
                    );
                }
                if var_name != "_"
                    && let Some(esk) = self.repr_scalar_kind_of_ty(&args[0]).filter(|sk| sk.is_int())
                {
                    self.fn_state
                        .cur_elem_int_kinds
                        .insert(var_name.to_string(), esk);
                }
            }
            if matches!(name.as_str(), "Bytes" | "BytesSlice") && args.is_empty() {
                if var_name != "_" {
                    self.fn_state
                        .cur_var_type_names
                        .insert(var_name.to_string(), name.clone());
                    self.register_container_array_sorts(var_name, ty);
                    let lk = format!("__len__{}", var_name.replace('.', "__"));
                    let cur = env.get_int(&lk);
                    env.set_int(
                        lk,
                        cur.refine_interval(Interval {
                            min: 0,
                            max: i64::MAX as i128,
                        }),
                    );
                    self.fn_state
                        .cur_elem_int_kinds
                        .insert(var_name.to_string(), ScalarKind::U8);
                }
                return;
            }
            if name == "Text" && args.is_empty() {
                if var_name != "_" {
                    let lk = format!("__len__{}", var_name.replace('.', "__"));
                    let cur = env.get_int(&lk);
                    env.set_int(
                        lk,
                        cur.refine_interval(Interval {
                            min: 0,
                            max: i64::MAX as i128,
                        }),
                    );
                }
                return;
            }
            if let Some(ir) = self.target_int_domain(name) {
                let sk = ir.to_scalar_kind();
                if var_name != "_" && args.is_empty() {
                    self.fn_state
                        .cur_var_type_names
                        .insert(var_name.to_string(), name.clone());
                }
                if var_name != "_" {
                    smt_int_vars.insert(var_name.to_string());
                    env.int_kinds.insert(var_name.to_string(), sk);
                    self.fn_state
                        .cur_int_var_kinds
                        .insert(var_name.to_string(), sk);
                }
                if ir.is_narrow_or_unsigned() {
                    env.set_int(
                        var_name,
                        AbsInt::from_interval(Interval {
                            min: ir.min,
                            max: ir.max,
                        }),
                    );
                    if var_name != "_" {
                        if sk == ScalarKind::U64 {
                            self.fn_state.cur_uint64_vars.insert(var_name.to_string());
                        }
                        let (ge_expr, le_expr) = ir.to_bounds_exprs(var_name, *span);
                        smt_premises.push((ge_expr, BTreeMap::new()));
                        smt_premises.push((le_expr, BTreeMap::new()));
                    }
                }
            } else if let Some(sk) = ScalarKind::from_name(name) {
                if var_name != "_" && args.is_empty() {
                    self.fn_state
                        .cur_var_type_names
                        .insert(var_name.to_string(), name.clone());
                }
                if sk.is_float() {
                    if var_name != "_" {
                        env.float_precisions.insert(var_name.to_string(), sk);
                        let fsort = if sk == ScalarKind::F32 {
                            crate::smt::SmtSort::Float32
                        } else {
                            crate::smt::SmtSort::Float64
                        };
                        self.fn_state.cur_float_sorts.insert(var_name.to_string(), fsort);
                    }
                }
            } else if let Some(alias) = self.defs.type_aliases.get(name).cloned() {
                let ty_args: &[TypeExpr] = match ty {
                    TypeExpr::Named { args, .. } => args.as_slice(),
                    _ => &[],
                };
                let inst_base = instantiate_alias_base(&alias, ty_args);
                self.assume_type_facts(var_name, &inst_base, env, smt_int_vars, smt_premises);
                if var_name != "_" && args.is_empty() {
                    self.fn_state
                        .cur_var_type_names
                        .insert(var_name.to_string(), name.clone());
                }
                if let Some(pred) = instantiate_alias_predicate(&alias, ty_args) {
                    env.assume_expr(&pred, Some(var_name));
                    if self.is_float_ty(&inst_base) {
                        env.assume_float_expr(&pred, Some(var_name));
                    }
                    let mut subst = BTreeMap::new();
                    subst.insert("self".into(), var_name.to_string());
                    smt_premises.push((pred, subst));
                }
            } else if let Some(bounds) = self.fn_state.cur_type_param_bounds.get(name).cloned() {
                let all_bounds = self.expand_supertraits(&bounds);
                if all_bounds.iter().any(|b| b == "UnsignedInt") {
                    env.set_int(
                        var_name,
                        AbsInt::from_interval(Interval {
                            min: 0,
                            max: u64::MAX as i128,
                        }),
                    );
                    if var_name != "_" {
                        smt_int_vars.insert(var_name.to_string());
                        let ge0 = Expr::new(
                            ExprKind::Binary {
                                op: BinOp::Ge,
                                left: Box::new(Expr::new(ExprKind::Ident(var_name.to_string()), *span)),
                                right: Box::new(Expr::new(ExprKind::Int(0), *span)),
                            },
                            *span,
                        );
                        smt_premises.push((ge0, BTreeMap::new()));
                    }
                } else if all_bounds.iter().any(|b| b == "Floating") {
                    if var_name != "_" {
                        env.float_precisions.insert(var_name.to_string(), ScalarKind::F64);
                        self.fn_state
                            .cur_float_sorts
                            .insert(var_name.to_string(), crate::smt::SmtSort::Float64);
                    }
                }
                if var_name != "_" && all_bounds.iter().any(|b| b == "Bounded") {
                    smt_int_vars.insert(var_name.to_string());
                    let mk_bound = |field: &str| {
                        Expr::new(
                            ExprKind::Call {
                                callee: Box::new(Expr::new(
                                    ExprKind::Field {
                                        target: Box::new(Expr::new(ExprKind::Ident(name.clone()), *span)),
                                        field: field.into(),
                                    },
                                    *span,
                                )),
                                args: Vec::new(),
                            },
                            *span,
                        )
                    };
                    let ge_min = Expr::new(
                        ExprKind::Binary {
                            op: BinOp::Ge,
                            left: Box::new(Expr::new(ExprKind::Ident(var_name.to_string()), *span)),
                            right: Box::new(mk_bound("min_value")),
                        },
                        *span,
                    );
                    let le_max = Expr::new(
                        ExprKind::Binary {
                            op: BinOp::Le,
                            left: Box::new(Expr::new(ExprKind::Ident(var_name.to_string()), *span)),
                            right: Box::new(mk_bound("max_value")),
                        },
                        *span,
                    );
                    env.assume_expr(&ge_min, None);
                    env.assume_expr(&le_max, None);
                    smt_premises.push((ge_min, BTreeMap::new()));
                    smt_premises.push((le_max, BTreeMap::new()));
                }
                if var_name != "_" && !all_bounds.iter().any(|b| b == "Eq") {
                    env.non_reflexive_eq_vars.insert(var_name.to_string());
                    self.fn_state.cur_non_reflexive_eq_vars.insert(var_name.to_string());
                }
            } else if var_name != "_" && self.fn_state.cur_type_params.contains(name) {
                env.non_reflexive_eq_vars.insert(var_name.to_string());
                self.fn_state.cur_non_reflexive_eq_vars.insert(var_name.to_string());
            } else if let Some(rec) = self.defs.records.get(name).cloned() {
                if var_name != "_" && self.is_std_int_map_ty(ty) {
                    self.fn_state
                        .cur_map_vars
                        .insert(var_name.replace('.', "__"));
                }
                if var_name.matches('.').count() >= 6 {
                    return;
                }
                let mut tp_subst = BTreeMap::new();
                if !rec.type_params.is_empty() && args.len() == rec.type_params.len() {
                    for (tp, arg) in rec.type_params.iter().zip(args.iter()) {
                        tp_subst.insert(tp.clone(), arg.clone());
                    }
                }
                let mut field_subst = BTreeMap::new();
                field_subst.insert("self".into(), var_name.to_string());
                for field in &rec.fields {
                    let fvar = format!("{}.{}", var_name, field.name);
                    field_subst.insert(field.name.clone(), fvar.clone());
                    let field_ty = if tp_subst.is_empty() {
                        field.ty.clone()
                    } else {
                        subst_type_expr(&field.ty, &tp_subst)
                    };
                    self.assume_type_facts(&fvar, &field_ty, env, smt_int_vars, smt_premises);
                    if let Some(fpred) = &field.predicate {
                        let rewritten = substitute_field_idents(fpred, &rec.fields, var_name);
                        env.assume_expr(&rewritten, Some(&fvar));
                        let mut s = field_subst.clone();
                        s.insert("self".into(), fvar.clone());
                        push_smt_premise_conjuncts(smt_premises, fpred.clone(), s, false);
                    }
                }
                for wc in &rec.where_clauses {
                    let rewritten = substitute_field_idents(wc, &rec.fields, var_name);
                    env.assume_expr(&rewritten, Some(var_name));
                    push_smt_premise_conjuncts(smt_premises, rewritten, BTreeMap::new(), false);
                }
            } else if let Some(bf) = self.defs.bitfields.get(name).cloned() {
                // Expose the packed bitfield value to L1 SMT (`QF_BV`) so `pte.raw()` and
                // `let pte = Bitfield { ... }` pack cleanly via shift/mask/OR (`DEF-66`).
                if var_name != "_" && args.is_empty() {
                    self.fn_state
                        .cur_var_type_names
                        .insert(var_name.to_string(), name.clone());
                }
                smt_int_vars.insert(var_name.to_string());
                if let Some(sk) = self.scalar_kind_of_ty(&bf.backing_ty).filter(|sk| sk.is_int()) {
                    if var_name != "_" {
                        env.int_kinds.insert(var_name.to_string(), sk);
                        self.fn_state
                            .cur_int_var_kinds
                            .insert(var_name.to_string(), sk);
                    }
                    if sk == ScalarKind::U64 {
                        self.fn_state.cur_uint64_vars.insert(var_name.to_string());
                    }
                }
                for field in &bf.fields {
                    let fvar = format!("{}.{}", var_name, field.name);
                    let fty = field.ty.clone().unwrap_or_else(|| bf.backing_ty.clone());
                    self.assume_type_facts(&fvar, &fty, env, smt_int_vars, smt_premises);
                    if !self.is_bool_ty(&fty) {
                        let max_v = if field.bits >= 64 {
                            u64::MAX as i128
                        } else {
                            ((1u64 << field.bits) - 1) as i128
                        };
                        let cur = env.get_int(&fvar);
                        env.set_int(
                            fvar.clone(),
                            cur.refine_interval(Interval { min: 0, max: max_v }),
                        );
                        smt_int_vars.insert(fvar.clone());
                    }
                    if let Some(fpred) = &field.predicate {
                        let mut bf_sm = BTreeMap::new();
                        let fv_expr = Expr {
                            kind: ExprKind::Ident(fvar.clone()),
                            span: fpred.span,
                            id: Default::default(),
                        };
                        bf_sm.insert("self".into(), fv_expr.clone());
                        bf_sm.insert(field.name.clone(), fv_expr);
                        let mut bf_nc = BTreeSet::new();
                        bf_nc.insert("self".into());
                        bf_nc.insert(field.name.clone());
                        bf_nc.insert(fvar.clone());
                        let fpred_hygienic = substitute_expr_idents_with_non_callable_env(
                            fpred,
                            &bf_sm,
                            &bf_nc,
                            &bf_nc,
                        );
                        env.assume_expr(&fpred_hygienic, Some(&fvar));
                        smt_premises.push((fpred_hygienic, BTreeMap::new()));
                    }
                }
            }
        }
    }

    /// Monotonically auto-projects `rec`'s `where` invariants and field refinements onto a sealed
    /// receiver path `tpath` when reading `r.field` (zero manual `assert` needed; never weakens
    /// existing flow-sensitive facts in `env` and never projects on unsealed records `D-65`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn project_sealed_record_where(
        &mut self,
        rec: &RecordDecl,
        ty_args: &[TypeExpr],
        tpath: &str,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        if tpath == "_" || tpath.matches('.').count() >= 6 {
            return;
        }
        let mut tp_subst = BTreeMap::new();
        if !rec.type_params.is_empty() && ty_args.len() == rec.type_params.len() {
            for (tp, arg) in rec.type_params.iter().zip(ty_args.iter()) {
                tp_subst.insert(tp.clone(), arg.clone());
            }
        }
        let persist_fn_state = !tpath.starts_with("__tmp_");
        let mut field_subst = BTreeMap::new();
        field_subst.insert("self".into(), tpath.to_string());
        for fl in &rec.fields {
            let fvar = format!("{}.{}", tpath, fl.name);
            field_subst.insert(fl.name.clone(), fvar.clone());
            let fty = if tp_subst.is_empty() {
                fl.ty.clone()
            } else {
                subst_type_expr(&fl.ty, &tp_subst)
            };
            if self.is_repr_int_ty(&fty) {
                smt_int_vars.insert(fvar.clone());
                if let Some(sk) = self.repr_scalar_kind_of_ty(&fty).filter(|sk| sk.is_int()) {
                    env.int_kinds.entry(fvar.clone()).or_insert(sk);
                    if persist_fn_state {
                        self.fn_state
                            .cur_int_var_kinds
                            .entry(fvar.clone())
                            .or_insert(sk);
                        if sk == ScalarKind::U64 {
                            self.fn_state.cur_uint64_vars.insert(fvar.clone());
                        }
                    }
                    if sk != ScalarKind::I64
                        && let (Some(lo), Some(hi)) = (sk.min_i128(), sk.max_i128())
                    {
                        let cur = env.get_int(&fvar).refine_interval(Interval { min: lo, max: hi });
                        env.set_int(fvar.clone(), cur);
                    }
                }
            } else if let Some(fsort) = self.float_sort_of_ty(&fty) {
                if let Some(sk) = self.float_scalar_of_ty(&fty) {
                    env.float_precisions.entry(fvar.clone()).or_insert(sk);
                }
                if persist_fn_state {
                    self.fn_state
                        .cur_float_sorts
                        .entry(fvar.clone())
                        .or_insert(fsort);
                }
            } else if self.is_bool_ty(&fty) && persist_fn_state {
                self.fn_state.cur_bool_vars.insert(fvar.clone());
            }
            // Project refined type-alias predicate on the field (monotone refinement only).
            if let TypeExpr::Named {
                name: aname,
                args: aargs,
                ..
            } = &fty
                && let Some(alias) = self.defs.type_aliases.get(aname).cloned()
                && let Some(pred) = instantiate_alias_predicate(&alias, aargs)
            {
                env.assume_expr(&pred, Some(&fvar));
                if self.is_float_ty(&fty) {
                    env.assume_float_expr(&pred, Some(&fvar));
                }
                let mut subst = BTreeMap::new();
                subst.insert("self".into(), fvar.clone());
                let dup = smt_premises
                    .iter()
                    .any(|(p, s)| s == &subst && p.span == pred.span && p.kind == pred.kind);
                if !dup {
                    smt_premises.push((pred, subst));
                }
            }
            if let Some(fpred) = &fl.predicate {
                let rewritten = substitute_field_idents(fpred, &rec.fields, tpath);
                env.assume_expr(&rewritten, Some(&fvar));
                let mut s = field_subst.clone();
                s.insert("self".into(), fvar.clone());
                push_smt_premise_conjuncts(smt_premises, fpred.clone(), s, true);
            }
        }
        for wc in &rec.where_clauses {
            let rewritten = substitute_field_idents(wc, &rec.fields, tpath);
            env.assume_expr(&rewritten, Some(tpath));
            push_smt_premise_conjuncts(smt_premises, rewritten, BTreeMap::new(), true);
        }
    }
}

/// Flattens top-level `&&` conjunctions into separate `smt_premises` entries so
/// frame invalidation when mutating one field (e.g. `self.buf.clear()`) never drops
/// unrelated conjuncts (e.g. `self.cap >= 0`) from the same `where` / `requires` clause (`DEF-204`).
pub(super) fn push_smt_premise_conjuncts(
    smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    expr: Expr,
    subst: BTreeMap<String, String>,
    dedup: bool,
) {
    if let ExprKind::Binary {
        op: BinOp::And,
        left,
        right,
    } = expr.kind
    {
        push_smt_premise_conjuncts(smt_premises, *left, subst.clone(), dedup);
        push_smt_premise_conjuncts(smt_premises, *right, subst, dedup);
    } else {
        if dedup
            && smt_premises
                .iter()
                .any(|(p, ps)| ps == &subst && p.span == expr.span && p.kind == expr.kind)
        {
            return;
        }
        smt_premises.push((expr, subst));
    }
}
