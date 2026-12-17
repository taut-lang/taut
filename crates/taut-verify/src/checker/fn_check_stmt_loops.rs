use super::*;

impl CheckerCtx {
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_stmt_while(
        &mut self,
        label: &Option<String>,
        cond: &Expr,
        invariants: &[Expr],
        decreases: &Option<Box<Expr>>,
        body: &Block,
        span: &Span,
        cur_fn: &FnDecl,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &mut BTreeMap<String, TypeExpr>,
        mutable_vars: &mut BTreeSet<String>,
        active_mutate: &mut Option<String>,
        saw_return: &mut bool,
    ) {
                    // Soundness gate for `ghost` total correctness:
                    // Ghost lemmas are erased at runtime and their `ensures` are trusted as axioms
                    // by callers. Without termination (`decreases`), an infinite loop like
                    // `while x >= 0 invariant x >= 0 { x = 0 }` exits vacuously (`!(x >= 0) && x >= 0`)
                    // and proves `ensures false`! Therefore every `while` inside `ghost` MUST carry
                    // an explicit verified `decreases` measure.
                    if (cur_fn.is_ghost || self.fn_state.in_ghost) && decreases.is_none() {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0433".into(),
                            message: format!(
                                "`while` loop inside `ghost`/proof context in `{}` requires an explicit `decreases` clause for total correctness",
                                cur_fn.name
                            ),
                            span: *span,
                            notes: vec![
                                "ghost lemmas are erased at runtime; non-terminating loops can vacuously prove `false`".into(),
                                "add `decreases <non-negative integer variant>` to prove termination".into(),
                            ],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                    // Merge any untrusted Z3 Spacer CHC candidate invariants for this loop during a
                    // Spacer retry so BOTH Step 1 (Base Case) and Step 5 (Inductive Step) verify
                    // them identically to user-written `invariant`s (Spacer stays 100% outside TCB!).
                    let merged_invs_owned: Vec<Expr>;
                    let effective_invs: &[Expr] = if let Some(sp_invs) =
                        self.fn_state.spacer_loop_invs.get(&(span.start, span.end))
                        && !sp_invs.is_empty()
                    {
                        let mut v = Vec::with_capacity(invariants.len() + sp_invs.len());
                        v.extend(invariants.iter().cloned());
                        v.extend(sp_invs.iter().cloned());
                        merged_invs_owned = v;
                        &merged_invs_owned
                    } else {
                        invariants
                    };

                    // 1. Base Case: BEFORE widening loop-mutated variables, prove every `invariant` holds on loop entry!
                    let base_inv_ctx = format!("while invariant (base case) in `{}`", cur_fn.name);
                    let base_inv_items: Vec<(Expr, String, Span)> = effective_invs
                        .iter()
                        .map(|inv| (inv.clone(), base_inv_ctx.clone(), inv.span))
                        .collect();
                    self.check_predicate_obligations_batched(
                        &base_inv_items,
                        env,
                        smt_int_vars,
                        smt_premises,
                        "E0431",
                        "E0431",
                    );

                    // 1b. Sound Canonical Counting Loop Auto-Invariant Synthesis (`0 <= i && i <= bound`):
                    // Automatically infers sound invariants for canonical loops like `var i = 0; while i < n { ...; i += 1 }`
                    // BEFORE widening mutated variables, so `@verify.checkfree` and bounds-check elision work effortlessly!
                    let mut cond_muts = BTreeSet::new();
                    self.collect_mutated_targets_in_expr(cond, var_types, &mut cond_muts);
                    let mut mutated = cond_muts.clone();
                    self.collect_mutated_targets_in_block(body, var_types, &mut mutated);
                    if !self.fn_state.in_spacer_retry
                        && cond_muts.is_empty()
                        && !mutated.is_empty()
                        && mutated.len() <= 8
                        && self.fn_state.spacer_loop_snapshots.len() < 4
                        && !block_contains_break(body)
                        && mutated.iter().all(|v| self.is_plain_int_var(v, var_types))
                    {
                        self.fn_state.spacer_loop_snapshots.push(
                            super::helpers_loops_spacer::SpacerLoopSnapshot {
                                span: *span,
                                cond: cond.clone(),
                                body: body.clone(),
                                mutated: mutated.clone(),
                                pre_env: env.clone(),
                                pre_smt_premises: smt_premises.clone(),
                                var_types: var_types.clone(),
                            },
                        );
                    }
                    let mut auto_invariants = if cond_muts.is_empty() {
                        self.synthesize_canonical_loop_invariants(cond, body, &mutated, env, var_types)
                    } else {
                        Vec::new()
                    };
                    if effective_invs.is_empty() && cond_muts.is_empty() {
                        auto_invariants.extend(self.synthesize_houdini_loop_invariants(
                            cur_fn, cond, body, &mutated, env, smt_int_vars, smt_premises, &auto_invariants, var_types,
                        ));
                    }
                    let mono_len_invs = self.synthesize_monotonic_list_len_invariants(
                        Some(cond),
                        body,
                        &mutated,
                        env,
                        var_types,
                        *span,
                    );
                    auto_invariants.extend(mono_len_invs.iter().cloned());

                    // 2. Soundly widen variables mutated inside cond & body BEFORE checking cond & body!
                    // Check `cond` in a cloned environment so any side effect in `cond` cannot
                    // re-establish a stale constant in post-loop `env` when `body` also mutates it!
                    self.widen_mutated_targets(&mutated, env, smt_int_vars, smt_premises, var_types);
                    let mut body_env = env.clone();
                    let mut body_vars = smt_int_vars.clone();
                    let mut body_premises = smt_premises.clone();
                    let mut body_types = var_types.clone();
                    let mut body_mut = mutable_vars.clone();
                    let pre_while_kinds = self.snapshot_lexical_kind_maps();
                    // 2b. Loop Header Invariants: by induction (proved in Step 1 base case and Step 5 inductive step),
                    // every `invariant` and sound `auto_invariant` holds BEFORE evaluating the loop condition `cond`.
                    for inv in effective_invs.iter().chain(auto_invariants.iter()) {
                        body_env.assume_expr(inv, None);
                        body_env.assume_float_expr(inv, None);
                        body_premises.push((inv.clone(), BTreeMap::new()));
                    }
                    self.check_expr(
                        cond,
                        cur_fn,
                        &mut body_env,
                        &mut body_vars,
                        &mut body_premises,
                        &body_types,
                        &body_mut,
                        active_mutate,
                        saw_return,
                    );

                    // 3. Inductive Hypothesis: inside body, assume `cond` holds (and re-trigger L0 invariant
                    // narrowing when `cond` is side-effect-free so `cond`-gated invariant facts propagate).
                    body_env.assume_expr(cond, None);
                    if self.expr_smt_encodable(cond) {
                        body_premises.push((cond.clone(), BTreeMap::new()));
                    }
                    if cond_muts.is_empty() {
                        for inv in effective_invs.iter().chain(auto_invariants.iter()) {
                            body_env.assume_expr(inv, None);
                            body_env.assume_float_expr(inv, None);
                        }
                    }

                    // 4. Termination (`decreases`): prove `measure >= 0` at body entry and snapshot `__dec_entry`.
                    let dec_entry_name = if let Some(dec) = decreases.as_deref() {
                        let ge0 = Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Ge,
                                left: Box::new(dec.clone()),
                                right: Box::new(Expr { kind: ExprKind::Int(0), span: dec.span , id: Default::default() }),
                            },
                            span: dec.span,
                         id: Default::default() };
                        self.check_predicate_obligation(
                            &ge0,
                            None,
                            &body_env,
                            &body_vars,
                            &body_premises,
                            &format!("while `decreases` measure >= 0 in `{}`", cur_fn.name),
                            "E0433",
                            "E0433",
                            dec.span,
                        );
                        let dname = self.fresh_internal_name("__dec_entry");
                        body_vars.insert(dname.clone());
                        let dec_eq = Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Eq,
                                left: Box::new(Expr { kind: ExprKind::Ident(dname.clone()), span: dec.span , id: Default::default() }),
                                right: Box::new(dec.clone()),
                            },
                            span: dec.span,
                            id: Default::default(),
                        };
                        let dec_abs = body_env.eval_abs_int(dec, None);
                        body_env.set_int(dname.clone(), dec_abs);
                        body_env.assume_expr(&dec_eq, None);
                        body_premises.push((dec_eq, BTreeMap::new()));
                        Some(dname)
                    } else {
                        None
                    };

                    let mut body_saw_return = false;
                    self.fn_state.loop_stack.push((label.clone(), false));
                    if let Some(btail) = self.check_block(
                        body,
                        cur_fn,
                        &mut body_env,
                        &mut body_vars,
                        &mut body_premises,
                        &mut body_types,
                        &mut body_mut,
                        active_mutate,
                        &mut body_saw_return,
                    ) {
                        self.check_unused_must_use_expr(&btail, &cur_fn.name, &body_types, btail.span);
                    }
                    self.fn_state.loop_stack.pop();
                    // DEF-186: propagate any early `return` inside the `while` body to the enclosing
                    // function so Phase-1 pure-summary inference never summarizes only the post-loop tail!
                    *saw_return = *saw_return || body_saw_return;

                    // D-65: Speculatively seal records whose invariants were restored by the loop body.
                    if !block_always_diverges(body) {
                        self.try_speculative_seal_unsealed(
                            None,
                            &mut body_env,
                            &body_vars,
                            &mut body_premises,
                            *span,
                        );
                    }

                    // 5. Inductive Step & Termination Decrease at end of loop body!
                    if !block_always_diverges(body) {
                        let step_inv_ctx =
                            format!("while invariant (inductive step) in `{}`", cur_fn.name);
                        let step_inv_items: Vec<(Expr, String, Span)> = effective_invs
                            .iter()
                            .map(|inv| (inv.clone(), step_inv_ctx.clone(), inv.span))
                            .collect();
                        self.check_predicate_obligations_batched(
                            &step_inv_items,
                            &body_env,
                            &body_vars,
                            &body_premises,
                            "E0432",
                            "E0432",
                        );
                        if let (Some(dec), Some(dname)) = (decreases.as_deref(), dec_entry_name) {
                            let strictly_dec = Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::And,
                                    left: Box::new(Expr {
                                        kind: ExprKind::Binary {
                                            op: BinOp::Ge,
                                            left: Box::new(dec.clone()),
                                            right: Box::new(Expr { kind: ExprKind::Int(0), span: dec.span , id: Default::default() }),
                                        },
                                        span: dec.span,
                                     id: Default::default() }),
                                    right: Box::new(Expr {
                                        kind: ExprKind::Binary {
                                            op: BinOp::Lt,
                                            left: Box::new(dec.clone()),
                                            right: Box::new(Expr { kind: ExprKind::Ident(dname), span: dec.span , id: Default::default() }),
                                        },
                                        span: dec.span,
                                     id: Default::default() }),
                                },
                                span: dec.span,
                             id: Default::default() };
                            self.check_predicate_obligation(
                                &strictly_dec,
                                None,
                                &body_env,
                                &body_vars,
                                &body_premises,
                                &format!("while `decreases` strictly decreases in `{}`", cur_fn.name),
                                "E0433",
                                "E0433",
                                dec.span,
                            );
                        }
                    }
                    self.restore_lexical_kind_maps(pre_while_kinds, false);

                    // 6. Post-Loop Exit Propagation: assume all proved `invariants` & `auto_invariants`, plus `!cond` if no `break`!
                    for inv in effective_invs.iter().chain(auto_invariants.iter()) {
                        env.assume_expr(inv, None);
                        env.assume_float_expr(inv, None);
                        smt_premises.push((inv.clone(), BTreeMap::new()));
                    }
                    if (!effective_invs.is_empty() || !auto_invariants.is_empty())
                        && cond_muts.is_empty()
                        && !block_contains_break(body)
                    {
                        let neg_cond = Expr {
                            kind: ExprKind::Unary {
                                op: UnOp::Not,
                                expr: Box::new(cond.clone()),
                            },
                            span: cond.span,
                         id: Default::default() };
                        env.assume_expr(&neg_cond, None);
                        smt_premises.push((neg_cond, BTreeMap::new()));
                    }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_stmt_for(
        &mut self,
        label: &Option<String>,
        binding: &ForBinding,
        iter: &Expr,
        step: &Option<Box<Expr>>,
        invariants: &[Expr],
        decreases: &Option<Box<Expr>>,
        body: &Block,
        span: &Span,
        cur_fn: &FnDecl,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &mut BTreeMap<String, TypeExpr>,
        mutable_vars: &mut BTreeSet<String>,
        active_mutate: &mut Option<String>,
        saw_return: &mut bool,
    ) {
                    // 1. Check the once-evaluated `iter` (and optional `step`) expression FIRST in the pre-loop environment,
                    // BEFORE widening variables mutated by `body`, so mutations inside `iter`
                    // (e.g. `for i in { x = 1.0; 0..n } { x = y }`) are properly widened for both
                    // loop entry and post-loop exit!
                    self.check_expr(
                        iter,
                        cur_fn,
                        env,
                        smt_int_vars,
                        smt_premises,
                        var_types,
                        mutable_vars,
                        active_mutate,
                        saw_return,
                    );
                    let step_is_positive = if let Some(se) = step {
                        self.check_expr(
                            se,
                            cur_fn,
                            env,
                            smt_int_vars,
                            smt_premises,
                            var_types,
                            mutable_vars,
                            active_mutate,
                            saw_return,
                        );
                        env.eval_abs_int(se, None).interval.min > 0
                    } else {
                        true
                    };
                    if !invariants.is_empty() {
                        self.check_for_invariants_base(
                            invariants,
                            binding,
                            iter,
                            cur_fn,
                            env,
                            smt_int_vars,
                            smt_premises,
                        );
                    }
                    let iter_ty = if matches!(iter.kind, ExprKind::Range { .. }) {
                        named_ty("Range")
                    } else {
                        self.resolve_base_type(&self.infer_expr_type(iter, var_types))
                    };
                    // Pre-compute loop-body variable types including `binding` so method calls on
                    // the loop element receiver resolve `inout` arguments accurately.
                    let mut mut_scan_types = var_types.clone();
                    match (&iter_ty, binding) {
                        (TypeExpr::Named { name, .. }, ForBinding::Ident(v))
                            if name == "Range" && v != "_" =>
                        {
                            mut_scan_types.insert(v.clone(), named_ty("Int"));
                        }
                        (TypeExpr::Array { elem, .. }, ForBinding::Ident(v)) if v != "_" => {
                            mut_scan_types.insert(v.clone(), (**elem).clone());
                        }
                        (TypeExpr::Named { name, args, .. }, ForBinding::Ident(v))
                            if name == "List" && args.len() == 1 && v != "_" =>
                        {
                            mut_scan_types.insert(v.clone(), args[0].clone());
                        }
                        _ => {
                            if let Some(elem_ty) = self.resolve_iterator_elem_ty(&iter_ty) {
                                match binding {
                                    ForBinding::Ident(v) if v != "_" => {
                                        mut_scan_types.insert(v.clone(), elem_ty);
                                    }
                                    ForBinding::Tuple(names) => {
                                        if let TypeExpr::Tuple(elems, _) = self.resolve_base_type(&elem_ty) {
                                            for (i, n) in names.iter().enumerate() {
                                                if n != "_" {
                                                    if let Some(et) = elems.get(i) {
                                                        mut_scan_types.insert(n.clone(), et.clone());
                                                    }
                                                }
                                            }
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                    let mut mutated = BTreeSet::new();
                    self.collect_mutated_targets_in_block(body, &mut_scan_types, &mut mutated);
                    let for_bound_names: Vec<&str> = match binding {
                        ForBinding::Ident(v) if v != "_" => vec![v.as_str()],
                        ForBinding::Tuple(ns) => ns
                            .iter()
                            .filter(|n| n.as_str() != "_")
                            .map(String::as_str)
                            .collect(),
                        _ => Vec::new(),
                    };
                    // Snapshot pre-loop range endpoints if `body` mutates OR the `for` binder
                    // shadows any variable mentioned in `start` or `end` (so `for x in 0..x` never
                    // emits contradictory `x < x`!).
                    let range_bounds_snap: Option<(Expr, Expr, AbsInt, AbsInt, bool)> =
                        if step_is_positive {
                        if let ExprKind::Range { start, end } = &iter.kind {
                            let start_abs = env.eval_abs_int(start, None);
                            let end_abs = env.eval_abs_int(end, None);
                            let start_mutated = mutated
                                .iter()
                                .any(|mv| premise_mentions_target(start, &BTreeMap::new(), mv));
                            let end_mutated = mutated
                                .iter()
                                .any(|mv| premise_mentions_target(end, &BTreeMap::new(), mv));
                            let start_shadowed = for_bound_names
                                .iter()
                                .any(|bn| premise_mentions_target(start, &BTreeMap::new(), bn));
                            let end_shadowed = for_bound_names
                                .iter()
                                .any(|bn| premise_mentions_target(end, &BTreeMap::new(), bn));
                            let eff_start = if start_mutated || start_shadowed {
                                let lo_sym = self.fresh_internal_name("__for_lo");
                                Expr { kind: ExprKind::Ident(lo_sym), span: start.span , id: Default::default() }
                            } else {
                                (**start).clone()
                            };
                            let eff_end = if end_mutated || end_shadowed {
                                let hi_sym = self.fresh_internal_name("__for_hi");
                                Expr { kind: ExprKind::Ident(hi_sym), span: end.span , id: Default::default() }
                            } else {
                                (**end).clone()
                            };
                            Some((eff_start, eff_end, start_abs, end_abs, end_shadowed))
                        } else {
                            None
                        }
                        } else {
                            None
                        };
                    // Snapshot unit-step `for _ in 0..n` push-length postconditions BEFORE widening!
                    let for_push_posts: Vec<Expr> = if step.is_none()
                        && let Some((_, ref eff_end, ref start_abs, _, _)) = range_bounds_snap
                        && start_abs.interval.min == 0
                        && start_abs.interval.max == 0
                        && !matches!(&eff_end.kind, ExprKind::Ident(s) if s.starts_with("__for_hi_"))
                    {
                        self.synthesize_for_range_push_postconditions(body, eff_end, env, var_types, *span)
                    } else {
                        Vec::new()
                    };
                    let for_mono_len_invs = self.synthesize_monotonic_list_len_invariants(
                        None,
                        body,
                        &mutated,
                        env,
                        var_types,
                        *span,
                    );
                    // 2. Now soundly widen all targets mutated inside `body` for both loop entry and post-loop exit!
                    self.widen_mutated_targets(&mutated, env, smt_int_vars, smt_premises, var_types);
                    let mut body_env = env.clone();
                    let mut body_vars = smt_int_vars.clone();
                    let mut body_premises = smt_premises.clone();
                    for inv in &for_mono_len_invs {
                        body_env.assume_expr(inv, None);
                        body_premises.push((inv.clone(), BTreeMap::new()));
                    }
                    let mut body_types = var_types.clone();
                    let mut body_mut = mutable_vars.clone();
                    let pre_for_kinds = self.snapshot_lexical_kind_maps();
                    // Clear stale outer scalar kinds & rename any shadowed outer variable in `body_premises`
                    // before binding fresh `for` loop variable(s) into `body_env`.
                    for bn in &for_bound_names {
                        body_env.remove_var_and_fields(bn);
                        if var_types.contains_key(*bn) || smt_int_vars.contains(*bn) {
                            let outer_alias = self.fresh_internal_name(&format!("__for_outer_{}", bn));
                            if let Some(&sk) = self.fn_state.cur_int_var_kinds.get(*bn) {
                                self.fn_state.cur_int_var_kinds.insert(outer_alias.clone(), sk);
                            }
                            if let Some(&esk) = self.fn_state.cur_elem_int_kinds.get(*bn) {
                                self.fn_state.cur_elem_int_kinds.insert(outer_alias.clone(), esk);
                            }
                            rename_ident_in_premises(&mut body_premises, bn, &outer_alias);
                            if body_vars.remove(*bn) {
                                body_vars.insert(outer_alias);
                            }
                        }
                        self.clear_var_and_field_kinds(bn);
                    }

                    match &iter_ty {
                        TypeExpr::Named { name, .. } if name == "Range" => match binding {
                            ForBinding::Ident(v) => {
                                if v != "_" {
                                    body_types.insert(v.clone(), named_ty("Int"));
                                    body_mut.remove(v);
                                    body_vars.insert(v.clone());
                                    body_env.int_kinds.insert(v.clone(), ScalarKind::I64);
                                    self.fn_state.cur_int_var_kinds.insert(v.clone(), ScalarKind::I64);
                                    if let Some((eff_start, eff_end, start_abs, end_abs, end_shadowed)) =
                                        range_bounds_snap
                                    {
                                        if let ExprKind::Ident(ref s) = eff_start.kind {
                                            if s.starts_with("__for_lo_") {
                                                body_env.set_int(s.clone(), start_abs);
                                                body_vars.insert(s.clone());
                                            }
                                        }
                                        if let ExprKind::Ident(ref s) = eff_end.kind {
                                            if s.starts_with("__for_hi_") {
                                                body_env.set_int(s.clone(), end_abs);
                                                body_vars.insert(s.clone());
                                                if !end_shadowed
                                                    && let ExprKind::Range { end: raw_end, .. } = &iter.kind
                                                    && let Some(le) = self.non_shrinking_for_len_upper_bound_expr(raw_end, &eff_end, body, var_types, *span)
                                                {
                                                    body_env.assume_expr(&le, None);
                                                    body_premises.push((le, BTreeMap::new()));
                                                }
                                            }
                                        }
                                        let ge = Expr {
                                            kind: ExprKind::Binary {
                                                op: BinOp::Ge,
                                                left: Box::new(Expr {
                                                    kind: ExprKind::Ident(v.clone()),
                                                    span: *span,
                                                 id: Default::default() }),
                                                right: Box::new(eff_start),
                                            },
                                            span: *span,
                                         id: Default::default() };
                                        let lt = Expr {
                                            kind: ExprKind::Binary {
                                                op: BinOp::Lt,
                                                left: Box::new(Expr {
                                                    kind: ExprKind::Ident(v.clone()),
                                                    span: *span,
                                                 id: Default::default() }),
                                                right: Box::new(eff_end),
                                            },
                                            span: *span,
                                         id: Default::default() };
                                        body_env.assume_expr(&ge, None);
                                        body_env.assume_expr(&lt, None);
                                        body_premises.push((ge, BTreeMap::new()));
                                        body_premises.push((lt, BTreeMap::new()));
                                    }
                                }
                            }
                            ForBinding::Tuple(_) => {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: "cannot destructure `Int` range item as tuple in `for` loop".into(),
                                    span: *span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                });
                            }
                        },
                        TypeExpr::Array { elem, .. } => match binding {
                            ForBinding::Ident(v) => {
                                if v != "_" {
                                    let ety: TypeExpr = (**elem).clone();
                                    body_types.insert(v.clone(), ety.clone());
                                    body_mut.remove(v);
                                    self.assume_type_facts(
                                        v,
                                        &ety,
                                        &mut body_env,
                                        &mut body_vars,
                                        &mut body_premises,
                                    );
                                }
                            }
                            ForBinding::Tuple(_) => {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: "tuple destructuring in `for` over fixed array requires tuple elements".into(),
                                    span: *span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                });
                            }
                        },
                        TypeExpr::Named { name, args, .. } if name == "List" => {
                            let elem_ty = args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                            match binding {
                                ForBinding::Ident(v) => {
                                    if v != "_" {
                                        body_types.insert(v.clone(), elem_ty.clone());
                                        body_mut.remove(v);
                                        self.assume_type_facts(
                                            v,
                                            &elem_ty,
                                            &mut body_env,
                                            &mut body_vars,
                                            &mut body_premises,
                                        );
                                    }
                                }
                                ForBinding::Tuple(names) => {
                                    let eb = self.resolve_base_type(&elem_ty);
                                    match eb {
                                        TypeExpr::Tuple(elems, _) => {
                                            if elems.len() != names.len() {
                                                self.acc.diagnostics.push(Diagnostic {
                                                    code: "E0205".into(),
                                                    message: format!(
                                                        "for-loop tuple pattern expects {} element(s), found {}",
                                                        elems.len(),
                                                        names.len()
                                                    ),
                                                    span: *span,
                                                    notes: vec![],
                                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                                });
                                            }
                                            for (i, n) in names.iter().enumerate() {
                                                if n != "_" {
                                                    let ety = elems.get(i).cloned().unwrap_or_else(|| named_ty("Any"));
                                                    body_types.insert(n.clone(), ety.clone());
                                                    body_mut.remove(n);
                                                    self.assume_type_facts(
                                                        n,
                                                        &ety,
                                                        &mut body_env,
                                                        &mut body_vars,
                                                        &mut body_premises,
                                                    );
                                                }
                                            }
                                        }
                                        TypeExpr::Named { ref name, .. } if name == "Any" => {
                                            for n in names {
                                                if n != "_" {
                                                    body_types.insert(n.clone(), named_ty("Any"));
                                                    body_mut.remove(n);
                                                }
                                            }
                                        }
                                        other => {
                                            self.acc.diagnostics.push(Diagnostic {
                                                code: "E0205".into(),
                                                message: format!(
                                                    "cannot destructure list element `{}` as tuple in `for` loop",
                                                    other.display_name()
                                                ),
                                                span: *span,
                                                notes: vec![],
                                                counterexample: BTreeMap::new(), counterexample_kind: None,
                                            });
                                        }
                                    }
                                }
                            }
                        }
                        TypeExpr::Named { name, args, .. } if name == "Map" => {
                            let k_ty = args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                            let v_ty = args.get(1).cloned().unwrap_or_else(|| named_ty("Any"));
                            match binding {
                                ForBinding::Tuple(names) if names.len() == 2 => {
                                    if names[0] != "_" {
                                        body_types.insert(names[0].clone(), k_ty.clone());
                                        body_mut.remove(&names[0]);
                                        self.assume_type_facts(
                                            &names[0],
                                            &k_ty,
                                            &mut body_env,
                                            &mut body_vars,
                                            &mut body_premises,
                                        );
                                    }
                                    if names[1] != "_" {
                                        body_types.insert(names[1].clone(), v_ty.clone());
                                        body_mut.remove(&names[1]);
                                        self.assume_type_facts(
                                            &names[1],
                                            &v_ty,
                                            &mut body_env,
                                            &mut body_vars,
                                            &mut body_premises,
                                        );
                                    }
                                }
                                ForBinding::Ident(k) => {
                                    if k != "_" {
                                        body_types.insert(k.clone(), k_ty.clone());
                                        body_mut.remove(k);
                                        self.assume_type_facts(
                                            k,
                                            &k_ty,
                                            &mut body_env,
                                            &mut body_vars,
                                            &mut body_premises,
                                        );
                                    }
                                }
                                _ => {
                                    self.acc.diagnostics.push(Diagnostic {
                                        code: "E0205".into(),
                                        message: "`for` over `Map` expects `for (k, v) in m` or `for k in m`".into(),
                                        span: *span,
                                        notes: vec![],
                                        counterexample: BTreeMap::new(), counterexample_kind: None,
                                    });
                                }
                            }
                        }
                        TypeExpr::Named { name, .. } if name == "Any" => match binding {
                            ForBinding::Ident(v) => {
                                if v != "_" {
                                    body_types.insert(v.clone(), named_ty("Any"));
                                    body_mut.remove(v);
                                }
                            }
                            ForBinding::Tuple(names) => {
                                for n in names {
                                    if n != "_" {
                                        body_types.insert(n.clone(), named_ty("Any"));
                                        body_mut.remove(n);
                                    }
                                }
                            }
                        },
                        other => {
                            if let Some(elem_ty) = self.resolve_iterator_elem_ty(other) {
                                match binding {
                                    ForBinding::Ident(v) => {
                                        if v != "_" {
                                            body_types.insert(v.clone(), elem_ty.clone());
                                            body_mut.remove(v);
                                            self.assume_type_facts(
                                                v,
                                                &elem_ty,
                                                &mut body_env,
                                                &mut body_vars,
                                                &mut body_premises,
                                            );
                                        }
                                    }
                                    ForBinding::Tuple(names) => {
                                        let eb = self.resolve_base_type(&elem_ty);
                                        match eb {
                                            TypeExpr::Tuple(elems, _) => {
                                                if elems.len() != names.len() {
                                                    self.acc.diagnostics.push(Diagnostic {
                                                        code: "E0205".into(),
                                                        message: format!(
                                                            "for-loop tuple pattern expects {} element(s), found {}",
                                                            elems.len(),
                                                            names.len()
                                                        ),
                                                        span: *span,
                                                        notes: vec![],
                                                        counterexample: BTreeMap::new(), counterexample_kind: None,
                                                    });
                                                }
                                                for (i, n) in names.iter().enumerate() {
                                                    if n != "_" {
                                                        let ety = elems.get(i).cloned().unwrap_or_else(|| named_ty("Any"));
                                                        body_types.insert(n.clone(), ety.clone());
                                                        body_mut.remove(n);
                                                        self.assume_type_facts(
                                                            n,
                                                            &ety,
                                                            &mut body_env,
                                                            &mut body_vars,
                                                            &mut body_premises,
                                                        );
                                                    }
                                                }
                                            }
                                            TypeExpr::Named { ref name, .. } if name == "Any" => {
                                                for n in names {
                                                    if n != "_" {
                                                        body_types.insert(n.clone(), named_ty("Any"));
                                                        body_mut.remove(n);
                                                    }
                                                }
                                            }
                                            other_el => {
                                                self.acc.diagnostics.push(Diagnostic {
                                                    code: "E0205".into(),
                                                    message: format!(
                                                        "cannot destructure iterator item `{}` as tuple in `for` loop",
                                                        other_el.display_name()
                                                    ),
                                                    span: *span,
                                                    notes: vec![],
                                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                                });
                                            }
                                        }
                                    }
                                }
                            } else {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: format!(
                                        "cannot iterate over `{}` in `for` loop (expected Range, List, Map, or Iterator)",
                                        other.display_name()
                                    ),
                                    span: *span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                });
                            }
                        }
                    }
                    {
                        let mut for_scope_vars = BTreeMap::new();
                        match binding {
                            ForBinding::Ident(v) => {
                                if let Some(clean) = unshadow_semantic_name(v) {
                                    self.push_semantic_binding_def(body.span, clean.clone(), *span);
                                    if let Some(ty) = body_types.get(v) {
                                        if let Some(disp) = semantic_display_type(ty) {
                                            for_scope_vars.insert(clean, disp);
                                        }
                                    }
                                }
                            }
                            ForBinding::Tuple(names) => {
                                for n in names {
                                    if let Some(clean) = unshadow_semantic_name(n) {
                                        self.push_semantic_binding_def(body.span, clean.clone(), *span);
                                        if let Some(ty) = body_types.get(n) {
                                            if let Some(disp) = semantic_display_type(ty) {
                                                for_scope_vars.insert(clean, disp);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        self.push_semantic_scope(body.span, for_scope_vars);
                    }
                    let dec_entry_name = if !invariants.is_empty() || decreases.is_some() {
                        self.setup_for_body_contracts(
                            invariants,
                            decreases.as_deref(),
                            cur_fn,
                            &mut body_env,
                            &mut body_vars,
                            &mut body_premises,
                        )
                    } else {
                        None
                    };
                    self.fn_state.loop_stack.push((label.clone(), false));
                    if let Some(btail) = self.check_block(
                        body,
                        cur_fn,
                        &mut body_env,
                        &mut body_vars,
                        &mut body_premises,
                        &mut body_types,
                        &mut body_mut,
                        active_mutate,
                        saw_return,
                    ) {
                        self.check_unused_must_use_expr(&btail, &cur_fn.name, &body_types, btail.span);
                    }
                    self.fn_state.loop_stack.pop();
                    if !block_always_diverges(body) {
                        self.try_speculative_seal_unsealed(
                            None,
                            &mut body_env,
                            &body_vars,
                            &mut body_premises,
                            *span,
                        );
                    }
                    if !invariants.is_empty() || decreases.is_some() {
                        self.check_for_inductive_and_post(
                            invariants,
                            decreases.as_deref(),
                            dec_entry_name,
                            binding,
                            &iter_ty,
                            step.as_deref(),
                            body,
                            cur_fn,
                            &mut body_env,
                            &mut body_vars,
                            &mut body_premises,
                            env,
                            smt_premises,
                        );
                    }
                    self.restore_lexical_kind_maps(pre_for_kinds, false);
                    for post in for_push_posts.iter().chain(for_mono_len_invs.iter()) {
                        env.assume_expr(post, None);
                        smt_premises.push((post.clone(), BTreeMap::new()));
                    }
    }
}
