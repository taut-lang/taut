use super::*;

impl CheckerCtx {
    pub(super) fn find_must_use_type_reason(&self, ty: &TypeExpr) -> Option<(String, Option<String>)> {
        let mut cur = ty;
        for _ in 0..8 {
            if let TypeExpr::Named { name, .. } = cur {
                if self.linear_records.contains(name) {
                    // `@linear` already enforces stricter E0821 consumption rules.
                    return None;
                }
                if let Some(reason) = self.must_use_types.get(name) {
                    return Some((name.clone(), reason.clone()));
                }
                if let Some(alias) = self.type_aliases.get(name) {
                    cur = &alias.base;
                    continue;
                }
            }
            break;
        }
        None
    }

    pub(super) fn check_unused_must_use_expr(
        &mut self,
        expr: &Expr,
        fn_name: &str,
        var_types: &BTreeMap<String, TypeExpr>,
        stmt_span: Span,
    ) {
        if self.in_ghost {
            return;
        }
        match &expr.kind {
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
                if let Some(t) = &b.tail {
                    let mut inner_vars = var_types.clone();
                    for st in &b.stmts {
                        if let Stmt::Let { name, ty, value, .. } = st {
                            let lty = ty
                                .clone()
                                .unwrap_or_else(|| self.infer_expr_type(value, &inner_vars));
                            inner_vars.insert(name.clone(), lty);
                        }
                    }
                    self.check_unused_must_use_expr(t, fn_name, &inner_vars, t.span);
                }
                return;
            }
            ExprKind::If {
                then_block,
                else_branch,
                ..
            } => {
                if let Some(t) = &then_block.tail {
                    let mut inner_vars = var_types.clone();
                    for st in &then_block.stmts {
                        if let Stmt::Let { name, ty, value, .. } = st {
                            let lty = ty
                                .clone()
                                .unwrap_or_else(|| self.infer_expr_type(value, &inner_vars));
                            inner_vars.insert(name.clone(), lty);
                        }
                    }
                    self.check_unused_must_use_expr(t, fn_name, &inner_vars, t.span);
                }
                if let Some(eb) = else_branch {
                    self.check_unused_must_use_expr(eb, fn_name, var_types, eb.span);
                }
                return;
            }
            ExprKind::Match { arms, .. } => {
                for arm in arms {
                    self.check_unused_must_use_expr(&arm.body, fn_name, var_types, arm.body.span);
                }
                return;
            }
            _ => {}
        }

        // 1. Direct call to a `@must_use` function / method / extern function
        if let ExprKind::Call { callee, .. } = &expr.kind {
            if let Some(fd) = self.cur_resolved_calls.get(&(expr.span.start, expr.span.end)) {
                if let Some(reason) = extract_must_use_attr(&fd.attrs) {
                    let mut notes = Vec::new();
                    if let Some(r) = reason {
                        notes.push(r);
                    }
                    notes.push(
                        "handle the return value, bind it with `let`, or explicitly ignore it with `discard <expr>`"
                            .into(),
                    );
                    self.diagnostics.push(Diagnostic {
                        code: "E0822".into(),
                        message: format!(
                            "unused return value of `@must_use` function `{}` in `{}`",
                            fd.name, fn_name
                        ),
                        span: stmt_span,
                        notes,
                        counterexample: BTreeMap::new(),
                    });
                    return;
                }
            }
            if let ExprKind::Ident(cname) = &callee.kind {
                if let Some(ef) = self.extern_fns.get(cname) {
                    if let Some(reason) = extract_must_use_attr(&ef.attrs) {
                        let mut notes = Vec::new();
                        if let Some(r) = reason {
                            notes.push(r);
                        }
                        notes.push(
                            "handle the return value, bind it with `let`, or explicitly ignore it with `discard <expr>`"
                                .into(),
                        );
                        self.diagnostics.push(Diagnostic {
                            code: "E0822".into(),
                            message: format!(
                                "unused return value of `@must_use` extern function `{}` in `{}`",
                                ef.name, fn_name
                            ),
                            span: stmt_span,
                            notes,
                            counterexample: BTreeMap::new(),
                        });
                        return;
                    }
                }
            }
        }

        // 2. Expression whose type is `@must_use` (including built-in `Result[T, E]`,
        //    `@must_use type Errno = Int`, `@must_use record`, `@must_use enum`)
        let raw_ty = self.infer_expr_type(expr, var_types);
        if let Some((_mu_name, reason)) = self.find_must_use_type_reason(&raw_ty) {
            let mut notes = Vec::new();
            if let Some(r) = reason {
                notes.push(r);
            }
            notes.push(
                "handle the value (e.g. with `match`, `?`, or `let`), or explicitly ignore it with `discard <expr>`"
                    .into(),
            );
            self.diagnostics.push(Diagnostic {
                code: "E0822".into(),
                message: format!(
                    "unused `@must_use` value of type `{}` in `{}`",
                    raw_ty.display_name(),
                    fn_name
                ),
                span: stmt_span,
                notes,
                counterexample: BTreeMap::new(),
            });
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn verify_record_invariants_after_mutate(
        &mut self,
        var: &str,
        rec: &RecordDecl,
        body: &Block,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        post_premises: &[(Expr, BTreeMap<String, String>)],
        span: Span,
    ) {
        let mut sym_fields: BTreeMap<String, String> = BTreeMap::new();
        for f in &rec.fields {
            sym_fields.insert(
                f.name.clone(),
                crate::smt::smt_ident(&format!("{}.{}", var, f.name)),
            );
        }
        let mut mutated_any = false;
        let real_var_names: BTreeSet<String> = self.cur_float_sorts.keys().cloned().collect();
        apply_mutate_block_symbolic(
            var,
            body,
            &mut sym_fields,
            &real_var_names,
            &mut mutated_any,
        );

        let mut subst = BTreeMap::new();
        subst.insert("self".into(), var.to_string());
        for f in &rec.fields {
            let post_expr = sym_fields
                .get(&f.name)
                .cloned()
                .unwrap_or_else(|| crate::smt::smt_ident(&format!("{}.{}", var, f.name)));
            subst.insert(f.name.clone(), post_expr.clone());
            subst.insert(format!("{}.{}", var, f.name), post_expr);
        }

        let mut post_subst = BTreeMap::new();
        post_subst.insert("self".into(), var.to_string());
        for f in &rec.fields {
            let fpath = format!("{}.{}", var, f.name);
            post_subst.insert(f.name.clone(), fpath.clone());
            post_subst.insert(fpath.clone(), fpath);
        }

        for f in &rec.fields {
            let mut field_preds: Vec<Expr> = Vec::new();
            if let TypeExpr::Named { name: fnm, .. } = &f.ty {
                if let Some(alias) = self.type_aliases.get(fnm) {
                    // DEF-91: `@distinct ... where` fields are self-validated at construction.
                    if !alias.is_distinct
                        && let Some(ap) = &alias.predicate
                    {
                        field_preds.push(ap.clone());
                    }
                }
            }
            if let Some(pred) = &f.predicate {
                field_preds.push(pred.clone());
            }
            for pred in &field_preds {
                let fkey = format!("{}.{}", var, f.name);
                let rewritten = substitute_field_idents(pred, &rec.fields, var);
                let l0_raw = env.check_predicate(&rewritten, Some(&fkey));
                let l0_res = if mutated_any && matches!(l0_raw, L0Result::Disproved(_)) {
                    L0Result::Unknown
                } else {
                    l0_raw
                };
                match l0_res {
                    L0Result::Proved => {
                        let ob = format!("record({}) invariant `{}.{}`", var, rec.name, f.name);
                        if let Some((label, rule)) = self.try_audit_l0_predicate_kernel(
                            &rewritten,
                            Some(&fkey),
                            env,
                            post_premises,
                            &ob,
                        ) {
                            self.record_farkas_audit(label, rule);
                        }
                        self.proofs.push(ProofRecord {
                            obligation: ob,
                            tier: ProofTier::L0Fast,
                            span,
                        });
                    }
                    L0Result::Disproved(reason) => {
                        self.diagnostics.push(Diagnostic {
                            code: "E0421".into(),
                            message: format!(
                                "mutation of `{}` violates field invariant `{}.{}`",
                                var, rec.name, f.name
                            ),
                            span,
                            notes: vec![reason],
                            counterexample: BTreeMap::new(),
                        });
                    }
                    L0Result::Unknown => {
                        // D-65: Try SSA `post_premises` FIRST (handles arbitrary `if`/`else`,
                        // `while`, and direct multi-field mutations without `mutate` blocks!).
                        let mut post_outcome: Option<SmtOutcome> = None;
                        {
                            let mut q_post = self.new_smt_query();
                            self.declare_query_vars(&mut q_post, smt_int_vars);
                            for (p, s) in post_premises {
                                if var == "self" && !s.contains_key("self") {
                                    let mut s2 = s.clone();
                                    s2.insert("self".into(), "self".into());
                                    let _ = q_post.add_premise_expr(p, &s2);
                                } else {
                                    let _ = q_post.add_premise_expr(p, s);
                                }
                            }
                            let mut pfs = post_subst.clone();
                            pfs.insert("self".into(), fkey.clone());
                            if q_post.set_goal_expr(pred, &pfs).is_ok() {
                                post_outcome = Some(q_post.solve());
                            }
                        }
                        if matches!(post_outcome, Some(SmtOutcome::Proved)) {
                            self.proofs.push(ProofRecord {
                                obligation: format!(
                                    "record({}) invariant `{}.{}`",
                                    var, rec.name, f.name
                                ),
                                tier: ProofTier::L1Smt,
                                span,
                            });
                            continue;
                        }
                        // Fallback to symbolic block replay over `pre_premises` when available.
                        let final_outcome = if mutated_any {
                            let mut q = self.new_smt_query();
                            self.declare_query_vars(&mut q, smt_int_vars);
                            for (p, s) in smt_premises {
                                if var == "self" && !s.contains_key("self") {
                                    let mut s2 = s.clone();
                                    s2.insert("self".into(), "self".into());
                                    let _ = q.add_premise_expr(p, &s2);
                                } else {
                                    let _ = q.add_premise_expr(p, s);
                                }
                            }
                            let mut fs = subst.clone();
                            fs.insert(
                                "self".into(),
                                sym_fields
                                    .get(&f.name)
                                    .cloned()
                                    .unwrap_or_else(|| crate::smt::smt_ident(&fkey)),
                            );
                            if q.set_goal_expr(pred, &fs).is_ok() {
                                Some(q.solve())
                            } else {
                                post_outcome
                            }
                        } else {
                            post_outcome
                        };
                        if let Some(outcome) = final_outcome {
                            match outcome {
                                SmtOutcome::Proved => {
                                    self.proofs.push(ProofRecord {
                                        obligation: format!(
                                            "record({}) invariant `{}.{}`",
                                            var, rec.name, f.name
                                        ),
                                        tier: ProofTier::L1Smt,
                                        span,
                                    });
                                }
                                SmtOutcome::Counterexample(ce) => {
                                    self.diagnostics.push(Diagnostic {
                                        code: "E0421".into(),
                                        message: format!(
                                            "mutation of `{}` may violate field invariant `{}.{}`",
                                            var, rec.name, f.name
                                        ),
                                        span,
                                        notes: vec!["counterexample found by L1 SMT (Z3)".into()],
                                        counterexample: ce,
                                    });
                                }
                                SmtOutcome::Unknown(msg) => {
                                    self.diagnostics.push(Diagnostic {
                                        code: "E0422".into(),
                                        message: format!(
                                            "unproved record `{}` field invariant `{}.{}` (Fail-Closed)",
                                            var, rec.name, f.name
                                        ),
                                        span,
                                        notes: vec![msg],
                                        counterexample: BTreeMap::new(),
                                    });
                                }
                            }
                        }
                    }
                }
            }
        }

        for wc in &rec.where_clauses {
            // Fast path: try pure-Rust L0 (interval + diff + RREF affine linear equalities) FIRST,
            // enabling full conservation invariants (`avail + reserved == total`) to prove in-process & in-browser without Z3!
            let rewritten_wc = substitute_field_idents(wc, &rec.fields, var);
            if matches!(env.check_predicate(&rewritten_wc, Some(var)), L0Result::Proved) {
                let ob = format!("mutate({}) record invariant `{}`", var, rec.name);
                if let Some((label, rule)) = self.try_audit_l0_predicate_kernel(
                    &rewritten_wc,
                    Some(var),
                    env,
                    post_premises,
                    &ob,
                ) {
                    self.record_farkas_audit(label, rule);
                }
                self.proofs.push(ProofRecord {
                    obligation: ob,
                    tier: ProofTier::L0Fast,
                    span,
                });
                continue;
            }
            // Check post-body SSA premises first (handles list length ops `push`/`list_pop_shrink`/`list_filled`,
            // `let`, `if/else`, `while`, and scalar field mutations uniformly in SSA form).
            let mut q = self.new_smt_query();
            self.declare_query_vars(&mut q, smt_int_vars);
            for (p, s) in post_premises {
                if var == "self" && !s.contains_key("self") {
                    let mut s2 = s.clone();
                    s2.insert("self".into(), "self".into());
                    let _ = q.add_premise_expr(p, &s2);
                } else {
                    let _ = q.add_premise_expr(p, s);
                }
            }
            match q.set_goal_expr(wc, &post_subst) {
                Ok(()) => match q.solve() {
                    SmtOutcome::Proved => {
                        self.proofs.push(ProofRecord {
                            obligation: format!("mutate({}) record invariant `{}`", var, rec.name),
                            tier: ProofTier::L1Smt,
                            span,
                        });
                    }
                    SmtOutcome::Counterexample(ce) => {
                        self.diagnostics.push(Diagnostic {
                            code: "E0421".into(),
                            message: format!(
                                "mutation of `{}` may violate record invariant on `{}`",
                                var, rec.name
                            ),
                            span,
                            notes: vec!["counterexample found by L1 SMT (Z3)".into()],
                            counterexample: ce,
                        });
                    }
                    SmtOutcome::Unknown(msg) => {
                        self.diagnostics.push(Diagnostic {
                            code: "E0422".into(),
                            message: format!(
                                "unproved record `{}` invariant on `{}` (Fail-Closed)",
                                var, rec.name
                            ),
                            span,
                            notes: vec![msg],
                            counterexample: BTreeMap::new(),
                        });
                    }
                },
                Err(err_msg) => {
                    self.diagnostics.push(Diagnostic {
                        code: "E0422".into(),
                        message: format!(
                            "cannot statically prove record `{}` invariant on `{}` (Fail-Closed)",
                            var, rec.name
                        ),
                        span,
                        notes: vec![err_msg],
                        counterexample: BTreeMap::new(),
                    });
                }
            }
        }
    }

    /// Returns `true` iff `rec` carries a record-level `where` clause or non-`@distinct`
    /// field-level refinement that requires automatic restoration checking (`D-65`, `DEF-91`).
    pub(super) fn record_has_field_or_where_invariant(&self, rec: &RecordDecl) -> bool {
        !rec.where_clauses.is_empty()
            || rec.fields.iter().any(|f| {
                f.predicate.is_some()
                    || self
                        .type_aliases
                        .get(&f.ty.display_name())
                        .is_some_and(|a| a.predicate.is_some() && !a.is_distinct)
            })
    }

    /// Marks an invariant-bearing record variable as unsealed (dirty) until its `where` / field
    /// invariants are proved restored at scope exit, early `return`, or whole-value escape (`D-65`).
    pub(super) fn mark_record_unsealed(
        &mut self,
        var: &str,
        rec: &RecordDecl,
        span: Span,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
    ) {
        self.cur_unsealed_records
            .entry(var.to_string())
            .or_insert_with(|| (rec.clone(), span, smt_premises.to_vec()));
    }

    /// Re-assumes `rec`'s `where` clauses and field predicates into `env` and `smt_premises`
    /// right after proving restoration and sealing `var`.
    pub(super) fn reassume_sealed_record_invariants(
        &self,
        var: &str,
        rec: &RecordDecl,
        env: &mut L0Env,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        for f in &rec.fields {
            if let Some(fpred) = &f.predicate {
                let fvar = format!("{}.{}", var, f.name);
                let rewritten = substitute_field_idents(fpred, &rec.fields, var);
                env.assume_expr(&rewritten, Some(&fvar));
                let mut s = BTreeMap::new();
                s.insert("self".into(), fvar);
                smt_premises.push((rewritten, s));
            }
        }
        for wc in &rec.where_clauses {
            let rewritten = substitute_field_idents(wc, &rec.fields, var);
            env.assume_expr(&rewritten, Some(var));
            smt_premises.push((rewritten, BTreeMap::new()));
        }
    }

    /// Speculatively tries to prove and seal currently unsealed records (e.g. at branch/loop exit):
    /// records whose invariants already hold are sealed with proofs preserved; records still in the
    /// middle of multi-step updates stay unsealed without emitting premature diagnostics.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn try_speculative_seal_unsealed(
        &mut self,
        only_vars: Option<&[String]>,
        env: &mut L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        span: Span,
    ) {
        let candidates: Vec<String> = match only_vars {
            Some(vs) => vs
                .iter()
                .filter(|v| self.cur_unsealed_records.contains_key(v.as_str()))
                .cloned()
                .collect(),
            None => self.cur_unsealed_records.keys().cloned().collect(),
        };
        if candidates.is_empty() {
            return;
        }
        let empty_blk = Block {
            stmts: Vec::new(),
            tail: None,
            span,
        };
        for v in candidates {
            let Some((rec, mut_span, pre_prems)) = self.cur_unsealed_records.get(&v).cloned() else {
                continue;
            };
            let diag_before = self.diagnostics.len();
            let proofs_before = self.proofs.len();
            self.verify_record_invariants_after_mutate(
                &v,
                &rec,
                &empty_blk,
                env,
                smt_int_vars,
                &pre_prems,
                smt_premises,
                mut_span,
            );
            if self.diagnostics.len() == diag_before {
                self.cur_unsealed_records.remove(&v);
                self.reassume_sealed_record_invariants(&v, &rec, env, smt_premises);
            } else {
                self.diagnostics.truncate(diag_before);
                self.proofs.truncate(proofs_before);
            }
        }
    }

    /// Force-verifies (and seals if valid, or emits `E0421`/`E0422`) all unsealed records matching
    /// `filter_vars` (or all unsealed records when `filter_vars.is_none()`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn seal_unsealed_records(
        &mut self,
        body_for_sym: Option<&Block>,
        filter_vars: Option<&BTreeSet<String>>,
        remove_after: bool,
        env: &mut L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        fallback_span: Span,
    ) {
        let targets: Vec<String> = self
            .cur_unsealed_records
            .keys()
            .filter(|v| filter_vars.is_none_or(|fv| fv.contains(v.as_str())))
            .cloned()
            .collect();
        if targets.is_empty() {
            return;
        }
        let empty_blk = Block {
            stmts: Vec::new(),
            tail: None,
            span: fallback_span,
        };
        let blk = body_for_sym.unwrap_or(&empty_blk);
        for v in targets {
            let entry = if remove_after {
                self.cur_unsealed_records.remove(&v)
            } else {
                self.cur_unsealed_records.get(&v).cloned()
            };
            let Some((rec, mut_span, pre_prems)) = entry else {
                continue;
            };
            let diag_before = self.diagnostics.len();
            self.verify_record_invariants_after_mutate(
                &v,
                &rec,
                blk,
                env,
                smt_int_vars,
                &pre_prems,
                smt_premises,
                mut_span,
            );
            if self.diagnostics.len() == diag_before {
                self.reassume_sealed_record_invariants(&v, &rec, env, smt_premises);
            }
        }
    }

    /// Enforces fine-grained `io[Cap]` capability boundaries (`E0860`, docs/05 §2.1 & ADR-0001 D04).
    pub(super) fn check_call_io_caps(
        &mut self,
        fname: &str,
        args: &[CallArg],
        allowed_caps: &BTreeSet<String>,
        fn_name: &str,
        span: Span,
    ) {
        if let Some(target_fn) = self.all_fns.get(fname).cloned() {
            if target_fn.is_pure {
                return;
            }
            let eff_params = target_fn.effect_params();
            let decl_effs = target_fn.declared_effects();
            if let Some(req_caps) = target_fn.declared_io_caps() {
                for cap in &req_caps {
                    if !allowed_caps.contains(cap) {
                        self.diagnostics.push(Diagnostic {
                            code: "E0860".into(),
                            message: format!(
                                "capability violation in `{}`: calling `{}` requires `io[{}]`, but `{}` only declares `{}`",
                                fn_name,
                                fname,
                                cap,
                                fn_name,
                                format_io_caps(allowed_caps)
                            ),
                            span,
                            notes: vec![format!(
                                "add `{}` to `{}`'s `/ io[...]` capability clause or refactor `{}`",
                                cap, fn_name, fname
                            )],
                            counterexample: BTreeMap::new(),
                        });
                    }
                }
                return;
            }
            let is_effect_poly = !eff_params.is_empty()
                && decl_effs
                    .iter()
                    .all(|e| e == "pure" || eff_params.contains(e));
            if is_effect_poly {
                // Propagate callback function arguments' capability requirements through effect polymorphism.
                for a in args {
                    if let ExprKind::Ident(cb_name) = &a.value.kind {
                        if self.all_fns.contains_key(cb_name) || builtin_required_io_cap(cb_name).is_some() {
                            self.check_call_io_caps(cb_name, &[], allowed_caps, fn_name, a.value.span);
                        }
                    }
                }
                return;
            }
            // Fail-Closed: unrestricted impure function cannot be called from an explicit `/ io[...]` function.
            self.diagnostics.push(Diagnostic {
                code: "E0860".into(),
                message: format!(
                    "capability violation in `{}`: calling unrestricted impure function `{}` from `{}` declaring `{}`",
                    fn_name,
                    fname,
                    fn_name,
                    format_io_caps(allowed_caps)
                ),
                span,
                notes: vec![format!(
                    "annotate `{}` with `pure fn` or an explicit `/ io[...]` capability subset of `{}`",
                    fname,
                    format_io_caps(allowed_caps)
                )],
                counterexample: BTreeMap::new(),
            });
            return;
        }
        if let Some(req_cap) = builtin_required_io_cap(fname) {
            if !allowed_caps.contains(req_cap) {
                self.diagnostics.push(Diagnostic {
                    code: "E0860".into(),
                    message: format!(
                        "capability violation in `{}`: builtin `{}` requires `io[{}]`, but `{}` only declares `{}`",
                        fn_name,
                        fname,
                        req_cap,
                        fn_name,
                        format_io_caps(allowed_caps)
                    ),
                    span,
                    notes: vec![format!(
                        "add `{}` to `{}`'s `/ io[...]` capability list",
                        req_cap, fn_name
                    )],
                    counterexample: BTreeMap::new(),
                });
            }
        }
    }

    /// Enforces `phase(store)` non-escaping view invariant (`E0863`, docs/05 §1.2 & ADR-0001 D03/D09).
    pub(super) fn check_phase_escape(&mut self, blk: &Block, store_var: &str, fn_name: &str) {
        let mut local_bindings: BTreeSet<String> = BTreeSet::new();
        let mut view_aliases: BTreeSet<String> = BTreeSet::new();
        view_aliases.insert(store_var.to_string());
        self.check_phase_escape_block(blk, store_var, fn_name, &mut local_bindings, &mut view_aliases);
    }

    pub(super) fn check_phase_escape_block(
        &mut self,
        blk: &Block,
        store_var: &str,
        fn_name: &str,
        local_bindings: &mut BTreeSet<String>,
        view_aliases: &mut BTreeSet<String>,
    ) {
        let is_store_view_expr = |e: &Expr, aliases: &BTreeSet<String>| -> bool {
            match &e.kind {
                ExprKind::Ident(id) => aliases.contains(id),
                ExprKind::Field { target, field } => {
                    matches!(field.as_str(), "items" | "sparse" | "gens")
                        && expr_root_ident(target).is_some_and(|r| aliases.contains(r))
                }
                ExprKind::Call { callee, .. } => {
                    if let ExprKind::Field { target, field } = &callee.kind {
                        matches!(field.as_str(), "values" | "items" | "iter" | "slice")
                            && expr_root_ident(target).is_some_and(|r| aliases.contains(r))
                    } else {
                        false
                    }
                }
                _ => false,
            }
        };

        for st in &blk.stmts {
            match st {
                Stmt::Let { name, value, .. } => {
                    local_bindings.insert(name.clone());
                    if is_store_view_expr(value, view_aliases) {
                        view_aliases.insert(name.clone());
                    }
                }
                Stmt::LetTuple { names, .. } => {
                    for n in names {
                        local_bindings.insert(n.clone());
                    }
                }
                Stmt::Assign { target, value, span, .. } => {
                    if let Some(root) = expr_root_ident(target) {
                        if !local_bindings.contains(root) && is_store_view_expr(value, view_aliases) {
                            self.diagnostics.push(Diagnostic {
                                code: "E0863".into(),
                                message: format!(
                                    "phase view escape in `{}`: cannot assign store `{}` or its phase view to outer variable `{}` inside `phase({})`",
                                    fn_name, store_var, root, store_var
                                ),
                                span: *span,
                                notes: vec![
                                    "extract concrete scalar/copied values rather than escaping the pinned store or its view out of `phase(...)`".into(),
                                ],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                }
                Stmt::Return { value: Some(e), span } => {
                    if is_store_view_expr(e, view_aliases) {
                        self.diagnostics.push(Diagnostic {
                            code: "E0863".into(),
                            message: format!(
                                "phase view escape in `{}`: cannot return pinned store `{}` or its phase view from inside `phase({})`",
                                fn_name, store_var, store_var
                            ),
                            span: *span,
                            notes: vec![
                                "exit the `phase(...)` block before returning the store, or return an extracted element value".into(),
                            ],
                            counterexample: BTreeMap::new(),
                        });
                    }
                }
                Stmt::While { body, .. }
                | Stmt::For { body, .. }
               
                | Stmt::Phase { body, .. }
                | Stmt::Defer { body, .. } => {
                    self.check_phase_escape_block(body, store_var, fn_name, local_bindings, view_aliases);
                }
                Stmt::Expr { expr, .. } => {
                    self.check_phase_escape_expr(expr, store_var, fn_name, local_bindings, view_aliases);
                }
                _ => {}
            }
        }
        if let Some(t) = &blk.tail {
            self.check_phase_escape_expr(t, store_var, fn_name, local_bindings, view_aliases);
        }
    }

    pub(super) fn check_phase_escape_expr(
        &mut self,
        expr: &Expr,
        store_var: &str,
        fn_name: &str,
        local_bindings: &mut BTreeSet<String>,
        view_aliases: &mut BTreeSet<String>,
    ) {
        match &expr.kind {
            ExprKind::If {
                then_block,
                else_branch,
                ..
            } => {
                self.check_phase_escape_block(then_block, store_var, fn_name, local_bindings, view_aliases);
                if let Some(eb) = else_branch {
                    self.check_phase_escape_expr(eb, store_var, fn_name, local_bindings, view_aliases);
                }
            }
            ExprKind::Block(b) => {
                self.check_phase_escape_block(b, store_var, fn_name, local_bindings, view_aliases);
            }
            ExprKind::Match { arms, .. } => {
                for a in arms {
                    self.check_phase_escape_expr(&a.body, store_var, fn_name, local_bindings, view_aliases);
                }
            }
            _ => {}
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_for_invariants_base(
        &mut self,
        invariants: &[Expr],
        binding: &ForBinding,
        iter: &Expr,
        cur_fn: &FnDecl,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
    ) {
        let mut base_env = env.clone();
        let mut base_vars = smt_int_vars.clone();
        let mut base_premises = smt_premises.to_vec();
        if let (ExprKind::Range { start, .. }, ForBinding::Ident(v)) = (&iter.kind, binding) {
            if v != "_" {
                let start_abs = base_env.eval_abs_int(start, None);
                base_env.set_int(v.clone(), start_abs);
                base_vars.insert(v.clone());
                if self.expr_smt_encodable(start) {
                    base_premises.push((
                        Self::make_bind_eq(v.clone(), (**start).clone(), start.span),
                        BTreeMap::new(),
                    ));
                }
            }
        }
        for inv in invariants {
            self.check_predicate_obligation(
                inv,
                None,
                &base_env,
                &base_vars,
                &base_premises,
                &format!("for invariant (base case) in `{}`", cur_fn.name),
                "E0431",
                "E0431",
                inv.span,
            );
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn setup_for_body_contracts(
        &mut self,
        invariants: &[Expr],
        decreases: Option<&Expr>,
        cur_fn: &FnDecl,
        body_env: &mut L0Env,
        body_vars: &mut BTreeSet<String>,
        body_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) -> Option<String> {
        for inv in invariants {
            body_env.assume_expr(inv, None);
            body_env.assume_float_expr(inv, None);
            body_premises.push((inv.clone(), BTreeMap::new()));
        }
        if let Some(dec) = decreases {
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
                body_env,
                body_vars,
                body_premises,
                &format!("for `decreases` measure >= 0 in `{}`", cur_fn.name),
                "E0433",
                "E0433",
                dec.span,
            );
            let dname = self.fresh_internal_name("__dec_entry");
            body_vars.insert(dname.clone());
            body_premises.push((
                Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Eq,
                        left: Box::new(Expr { kind: ExprKind::Ident(dname.clone()), span: dec.span , id: Default::default() }),
                        right: Box::new(dec.clone()),
                    },
                    span: dec.span,
                 id: Default::default() },
                BTreeMap::new(),
            ));
            Some(dname)
        } else {
            None
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_for_inductive_and_post(
        &mut self,
        invariants: &[Expr],
        decreases: Option<&Expr>,
        dec_entry_name: Option<String>,
        binding: &ForBinding,
        iter_ty: &TypeExpr,
        step: Option<&Expr>,
        body: &Block,
        cur_fn: &FnDecl,
        body_env: &mut L0Env,
        body_vars: &mut BTreeSet<String>,
        body_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        env: &mut L0Env,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        if !block_always_diverges(body) {
            if matches!(iter_ty, TypeExpr::Named { name, .. } if name == "Range") {
                if let ForBinding::Ident(v) = binding {
                    if v != "_" {
                        let step_expr = step
                            .cloned()
                            .unwrap_or_else(|| Expr { kind: ExprKind::Int(1), span: body.span , id: Default::default() });
                        let next_expr = Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Add,
                                left: Box::new(Expr {
                                    kind: ExprKind::Ident(v.clone()),
                                    span: body.span,
                                 id: Default::default() }),
                                right: Box::new(step_expr),
                            },
                            span: body.span,
                         id: Default::default() };
                        let next_abs = body_env.eval_abs_int(&next_expr, None);
                        body_env.set_int(v.clone(), next_abs);
                        if self.expr_smt_encodable(&next_expr) {
                            let prev_name = self.fresh_internal_name(&format!("__ssa_{}", v));
                            body_vars.insert(prev_name.clone());
                            body_vars.insert(v.clone());
                            let mut rhs_renamed = next_expr;
                            rename_ident_in_expr(&mut rhs_renamed, v, &prev_name);
                            rename_ident_in_premises(body_premises, v, &prev_name);
                            body_premises.push((
                                Self::make_bind_eq(v.clone(), rhs_renamed, body.span),
                                BTreeMap::new(),
                            ));
                        }
                    }
                }
            }
            for inv in invariants {
                self.check_predicate_obligation(
                    inv,
                    None,
                    body_env,
                    body_vars,
                    body_premises,
                    &format!("for invariant (inductive step) in `{}`", cur_fn.name),
                    "E0432",
                    "E0432",
                    inv.span,
                );
            }
            if let (Some(dec), Some(dname)) = (decreases, dec_entry_name) {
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
                    body_env,
                    body_vars,
                    body_premises,
                    &format!("for `decreases` strictly decreases in `{}`", cur_fn.name),
                    "E0433",
                    "E0433",
                    dec.span,
                );
            }
        }
        // Post-loop propagation: split top-level `&&` conjuncts and assume every proved
        // conjunct that does not reference a loop-local binding.
        fn split_conjuncts<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
            if let ExprKind::Binary { op: BinOp::And, left, right } = &e.kind {
                split_conjuncts(left, out);
                split_conjuncts(right, out);
            } else {
                out.push(e);
            }
        }
        let loop_locals: Vec<&str> = match binding {
            ForBinding::Ident(v) if v != "_" => vec![v.as_str()],
            ForBinding::Tuple(vs) => vs.iter().filter(|s| s.as_str() != "_").map(|s| s.as_str()).collect(),
            _ => vec![],
        };
        for inv in invariants {
            let mut conjs = Vec::new();
            split_conjuncts(inv, &mut conjs);
            for conj in conjs {
                let mentions_local = loop_locals
                    .iter()
                    .any(|lb| premise_mentions_target(conj, &BTreeMap::new(), lb));
                if !mentions_local {
                    env.assume_expr(conj, None);
                    env.assume_float_expr(conj, None);
                    smt_premises.push((conj.clone(), BTreeMap::new()));
                }
            }
        }
    }

}


pub(super) fn expr_root_ident(expr: &Expr) -> Option<&str> {
    match &expr.kind {
        ExprKind::Ident(s) => Some(s.as_str()),
        ExprKind::Field { target, .. } | ExprKind::Index { target, .. } => expr_root_ident(target),
        _ => None,
    }
}

pub(super) fn format_io_caps(caps: &BTreeSet<String>) -> String {
    if caps.is_empty() {
        "io[]".to_string()
    } else {
        let items: Vec<&str> = caps.iter().map(|s| s.as_str()).collect();
        format!("io[{}]", items.join(", "))
    }
}

/// Maps impure builtins / syscalls to their fine-grained `io[Cap]` capability category.
pub(super) fn builtin_required_io_cap(name: &str) -> Option<&'static str> {
    if matches!(
        name,
        "sys_read_file" | "sys_write_file" | "sys_file_ok" | "read_file" | "write_file"
    ) || name.starts_with("sys_fs_")
    {
        return Some("Fs");
    }
    if name.starts_with("net_")
        || name.starts_with("reactor_")
        || name.starts_with("sys_http_")
        || name.starts_with("sys_tcp_")
        || name.starts_with("sys_udp_")
        || name.starts_with("sys_dns_")
        || name.starts_with("sys_tls_")
        || name.starts_with("sys_unix_")
    {
        return Some("Net");
    }
    if matches!(
        name,
        "time_now_ms"
            | "time_now_ns"
            | "time_unix_secs"
            | "time_local_offset_secs"
            | "thread_sleep_ms"
            | "async_sleep"
            | "async_sleep_cancellable"
    ) || name.starts_with("sys_time_")
    {
        return Some("Clock");
    }
    if name.starts_with("sys_sqlite_")
        || name.starts_with("sys_pg_")
        || name.starts_with("sqlite_")
        || name.starts_with("pg_")
    {
        return Some("Db");
    }
    if matches!(name, "sys_env" | "sys_set_env" | "sys_args" | "sys_cwd") {
        return Some("Env");
    }
    if matches!(
        name,
        "sys_exec" | "sys_exec_args" | "sys_exec_stderr" | "sys_exec_exit_code" | "sys_exit" | "sys_pid"
    ) {
        return Some("Process");
    }
    if matches!(
        name,
        "print"
            | "println"
            | "eprint"
            | "eprintln"
            | "dbg"
            | "sys_write_stdout"
            | "sys_write_stderr"
            | "sys_read_line"
            | "sys_is_eof"
    ) {
        return Some("Stdio");
    }
    if name.starts_with("win_") || name.starts_with("metal_") {
        return Some("Gpu");
    }
    if let Some(b) = lookup_builtin(name) {
        if !b.is_pure {
            if name.starts_with("gpu_") || name.starts_with("tg_") {
                return Some("Gpu");
            }
            return Some("Io");
        }
    }
    None
}

// =========================================================================
// E1: Interprocedural Pure Function Summary Inference (Zero-Syntax)
// =========================================================================

fn collect_direct_callees_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match &expr.kind {
        ExprKind::Call { callee, args } => {
            if let ExprKind::Ident(n) = &callee.kind {
                out.insert(n.clone());
            }
            collect_direct_callees_expr(callee, out);
            for a in args {
                collect_direct_callees_expr(&a.value, out);
            }
        }
        ExprKind::Binary { left, right, .. } | ExprKind::Range { start: left, end: right } => {
            collect_direct_callees_expr(left, out);
            collect_direct_callees_expr(right, out);
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::GenericInst { expr: e, .. } => collect_direct_callees_expr(e, out),
        ExprKind::Index { target, index } => {
            collect_direct_callees_expr(target, out);
            collect_direct_callees_expr(index, out);
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            collect_direct_callees_expr(cond, out);
            collect_direct_callees_block(then_block, out);
            if let Some(eb) = else_branch {
                collect_direct_callees_expr(eb, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_direct_callees_expr(scrutinee, out);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    collect_direct_callees_expr(g, out);
                }
                collect_direct_callees_expr(&arm.body, out);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
            collect_direct_callees_block(b, out);
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => {
            for e in es {
                collect_direct_callees_expr(e, out);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                collect_direct_callees_expr(v, out);
            }
        }
        _ => {}
    }
}

fn collect_direct_callees_block(b: &Block, out: &mut BTreeSet<String>) {
    for s in &b.stmts {
        match s {
            Stmt::Let { value, .. } | Stmt::LetTuple { value, .. } => {
                collect_direct_callees_expr(value, out)
            }
            Stmt::Assign { target, value, .. } => {
                collect_direct_callees_expr(target, out);
                collect_direct_callees_expr(value, out);
            }
            Stmt::Return { value: Some(v), .. } | Stmt::Expr { expr: v, .. } => {
                collect_direct_callees_expr(v, out)
            }
            Stmt::While { cond, body, .. } => {
                collect_direct_callees_expr(cond, out);
                collect_direct_callees_block(body, out);
            }
            Stmt::For { iter, body, .. } => {
                collect_direct_callees_expr(iter, out);
                collect_direct_callees_block(body, out);
            }
            _ => {}
        }
    }
    if let Some(t) = &b.tail {
        collect_direct_callees_expr(t, out);
    }
}

/// Partitions Phase-1 unannotated `pure fn` items into bottom-up acyclic topological waves
/// (safe to verify & cache-lookup in parallel within each wave because every callee lives
/// in an earlier wave) plus any remaining cyclic/post-cycle items in deterministic DFS order.
pub(super) fn group_phase1_pure_fns_into_waves<'a>(
    items: Vec<&'a Item>,
) -> (Vec<Vec<&'a Item>>, Vec<&'a Item>) {
    let n = items.len();
    if n == 0 {
        return (Vec::new(), Vec::new());
    }
    let fns: Vec<&'a FnDecl> = items
        .iter()
        .map(|it| match it {
            Item::Fn(f) => f,
            _ => unreachable!("Phase 1 contains only Item::Fn"),
        })
        .collect();
    let mut name_to_indices: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (idx, f) in fns.iter().enumerate() {
        name_to_indices.entry(f.name.as_str()).or_default().push(idx);
    }
    // `deps[u]` = Phase-1 callees that must finish BEFORE `u`.
    // `rdeps[v]` = callers waiting on `v`.
    let mut deps: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut rdeps: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (idx, f) in fns.iter().enumerate() {
        let mut callees = BTreeSet::new();
        collect_direct_callees_block(&f.body, &mut callees);
        for cname in callees {
            if let Some(targets) = name_to_indices.get(cname.as_str()) {
                for &t in targets {
                    if t != idx {
                        deps[idx].push(t);
                    }
                }
            }
        }
        deps[idx].sort_unstable();
        deps[idx].dedup();
        for &t in &deps[idx] {
            rdeps[t].push(idx);
        }
    }
    let mut indeg: Vec<usize> = deps.iter().map(|d| d.len()).collect();
    let mut assigned = vec![false; n];
    let mut current: Vec<usize> = (0..n).filter(|&i| indeg[i] == 0).collect();
    let mut waves: Vec<Vec<&'a Item>> = Vec::new();
    while !current.is_empty() {
        current.sort_unstable();
        let mut next: Vec<usize> = Vec::new();
        let mut wave_items = Vec::with_capacity(current.len());
        for &u in &current {
            assigned[u] = true;
            wave_items.push(items[u]);
            for &caller in &rdeps[u] {
                if indeg[caller] > 0 {
                    indeg[caller] -= 1;
                    if indeg[caller] == 0 {
                        next.push(caller);
                    }
                }
            }
        }
        waves.push(wave_items);
        current = next;
    }
    // Any nodes remaining unassigned participate in (or depend on) mutual-recursion cycles.
    // Emit them in deterministic bottom-up DFS order for sequential verification.
    let mut rem_visited = vec![0u8; n];
    let mut rem_order = Vec::new();
    fn dfs_rem(
        u: usize,
        deps: &[Vec<usize>],
        assigned: &[bool],
        visited: &mut [u8],
        order: &mut Vec<usize>,
    ) {
        if assigned[u] || visited[u] != 0 {
            return;
        }
        visited[u] = 1;
        for &v in &deps[u] {
            dfs_rem(v, deps, assigned, visited, order);
        }
        visited[u] = 2;
        order.push(u);
    }
    for i in 0..n {
        if !assigned[i] {
            dfs_rem(i, &deps, &assigned, &mut rem_visited, &mut rem_order);
        }
    }
    let cyclic_seq: Vec<&'a Item> = rem_order.into_iter().map(|i| items[i]).collect();
    (waves, cyclic_seq)
}

fn inline_simple_pure_tail(f: &FnDecl) -> Option<Expr> {
    let tail = f.body.tail.as_ref()?;
    let param_names: BTreeSet<&str> = f.params.iter().map(|p| p.name.as_str()).collect();
    let mut env_map: BTreeMap<String, Expr> = BTreeMap::new();
    for stmt in &f.body.stmts {
        match stmt {
            Stmt::Let {
                name,
                is_mut: false,
                value,
                ..
            } => {
                if param_names.contains(name.as_str()) || env_map.contains_key(name) {
                    return None;
                }
                let inlined_val = if env_map.is_empty() {
                    value.clone()
                } else {
                    substitute_expr_idents(value, &env_map)
                };
                env_map.insert(name.clone(), inlined_val);
            }
            _ => return None,
        }
    }
    if env_map.is_empty() {
        Some((**tail).clone())
    } else {
        Some(substitute_expr_idents(tail, &env_map))
    }
}

fn is_pure_param_affine_expr(
    e: &Expr,
    int_params: &BTreeSet<&str>,
    seq_params: &BTreeSet<&str>,
    depth: usize,
) -> bool {
    if depth > 12 {
        return false;
    }
    match &e.kind {
        ExprKind::Int(_) => true,
        ExprKind::Ident(name) => int_params.contains(name.as_str()),
        ExprKind::Unary {
            op: UnOp::Neg,
            expr: inner,
        } => is_pure_param_affine_expr(inner, int_params, seq_params, depth + 1),
        ExprKind::Binary {
            op: BinOp::Add | BinOp::Sub | BinOp::Mul,
            left,
            right,
        } => {
            is_pure_param_affine_expr(left, int_params, seq_params, depth + 1)
                && is_pure_param_affine_expr(right, int_params, seq_params, depth + 1)
        }
        ExprKind::Call { callee, args } if args.len() == 1 => {
            if let ExprKind::Ident(cname) = &callee.kind {
                if cname == "len" {
                    if let ExprKind::Ident(arg_n) = &args[0].value.kind {
                        return seq_params.contains(arg_n.as_str());
                    }
                }
            }
            false
        }
        ExprKind::Call { callee, args } if args.is_empty() => {
            if let ExprKind::Field { target, field } = &callee.kind {
                if field == "len" {
                    if let ExprKind::Ident(arg_n) = &target.kind {
                        return seq_params.contains(arg_n.as_str());
                    }
                }
            }
            false
        }
        _ => false,
    }
}

fn expr_contains_branch(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::If { .. } | ExprKind::Match { .. } => true,
        ExprKind::Binary { left, right, .. } => {
            expr_contains_branch(left) || expr_contains_branch(right)
        }
        ExprKind::Unary { expr: i, .. } => expr_contains_branch(i),
        ExprKind::Block(b) => b.tail.as_deref().is_some_and(expr_contains_branch),
        _ => false,
    }
}

fn collect_ident_refs_in_expr(e: &Expr, out: &mut BTreeSet<String>) {
    match &e.kind {
        ExprKind::Ident(s) => {
            out.insert(s.clone());
        }
        ExprKind::Binary { left, right, .. } => {
            collect_ident_refs_in_expr(left, out);
            collect_ident_refs_in_expr(right, out);
        }
        ExprKind::Unary { expr: i, .. }
        | ExprKind::Field { target: i, .. }
        | ExprKind::Cast { expr: i, .. } => collect_ident_refs_in_expr(i, out),
        ExprKind::Call { callee, args } => {
            collect_ident_refs_in_expr(callee, out);
            for a in args {
                collect_ident_refs_in_expr(&a.value, out);
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            collect_ident_refs_in_expr(cond, out);
            if let Some(t) = &then_block.tail {
                collect_ident_refs_in_expr(t, out);
            }
            if let Some(eb) = else_branch {
                collect_ident_refs_in_expr(eb, out);
            }
        }
        ExprKind::Block(b) => {
            if let Some(t) = &b.tail {
                collect_ident_refs_in_expr(t, out);
            }
        }
        _ => {}
    }
}

fn mk_len_call_expr(target: Expr, sp: Span) -> Expr {
    Expr {
        kind: ExprKind::Call {
            callee: Box::new(Expr {
                kind: ExprKind::Ident("len".into()),
                span: sp,
                id: Default::default(),
            }),
            args: vec![CallArg {
                name: None,
                value: target,
            }],
        },
        span: sp,
        id: Default::default(),
    }
}

impl CheckerCtx {
    /// Silently verifies a candidate `ensures` predicate via L0 + Z3 SMT without emitting
    /// any diagnostics or inflating proof records (100% sound-by-construction filter).
    pub(super) fn verify_candidate_ensures_silent(
        &self,
        f_canon: &FnDecl,
        cand: &Expr,
        tail_expr: &Expr,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
    ) -> bool {
        let ret_sym = "result".to_string();
        let mut check_env = env.clone();
        let abs = eval_abs_int_branch_sensitive(env, tail_expr);
        check_env.ints.insert(ret_sym.clone(), abs);
        if matches!(
            check_env.check_predicate(cand, Some(&ret_sym)),
            L0Result::Proved
        ) {
            return true;
        }
        let mut q = self.new_smt_query();
        q.speculative = true;
        q.rlimit = 60_000;
        self.declare_query_vars(&mut q, smt_int_vars);
        q.declare_int(ret_sym.clone());
        for (p, s) in smt_premises {
            let _ = q.add_premise_expr(p, s);
        }
        if q.add_binding_eq(&ret_sym, tail_expr, &BTreeMap::new()).is_err() {
            if q.is_block_declared(&f_canon.body, &BTreeMap::new()) {
                if let Ok(body_smt) = q.encode_block_with_default_fp(&f_canon.body, &BTreeMap::new(), None) {
                    q.premises.push(format!("(= {} {})", ret_sym, body_smt));
                } else {
                    return false;
                }
            } else {
                return false;
            }
        }
        if q.set_goal_expr(cand, &BTreeMap::new()).is_err() {
            return false;
        }
        matches!(q.solve(), SmtOutcome::Proved)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn infer_pure_relational_and_length_ensures(
        &self,
        f: &FnDecl,
        f_canon: &FnDecl,
        ret_expr_canon: &Expr,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        inferred_lo: Option<i64>,
    ) -> Vec<Expr> {
        let mut out = Vec::new();
        let sp = f.span;
        let Some(ret_ty) = f.ret_ty.as_ref() else {
            return out;
        };
        let base_ret = self.resolve_base_type(ret_ty);
        let ret_name = match &base_ret {
            TypeExpr::Named { name, .. } => name.as_str(),
            _ => return out,
        };

        let mut int_params: BTreeSet<&str> = BTreeSet::new();
        let mut seq_params: BTreeSet<&str> = BTreeSet::new();
        for p in &f.params {
            let pb = self.resolve_base_type(&p.ty);
            if let TypeExpr::Named { name, .. } = pb {
                if self.is_int_type_name(&name) {
                    int_params.insert(p.name.as_str());
                } else if name == "List" || name == "Text" {
                    seq_params.insert(p.name.as_str());
                }
            }
        }

        let res_id = Expr {
            kind: ExprKind::Ident("result".into()),
            span: sp,
            id: Default::default(),
        };

        // Case 1: Integer-returning pure functions
        if self.is_int_type_name(ret_name) {
            if let Some(inlined) = inline_simple_pure_tail(f) {
                // 1a. Exact affine / length expression (`i + 1`, `a - b`, `len(xs)`, `2 * x + 1`)
                if !matches!(inlined.kind, ExprKind::Int(_))
                    && is_pure_param_affine_expr(&inlined, &int_params, &seq_params, 0)
                {
                    let eq_cand = Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(res_id.clone()),
                            right: Box::new(inlined),
                        },
                        span: sp,
                        id: Default::default(),
                    };
                    if self.verify_candidate_ensures_silent(
                        f_canon,
                        &eq_cand,
                        ret_expr_canon,
                        env,
                        smt_int_vars,
                        smt_premises,
                    ) {
                        out.push(eq_cand);
                        return out;
                    }
                }
            }

            // 1b. Branching / piecewise relational bounds (`abs`, `min`, `max`, `clamp`, etc.)
            if expr_contains_branch(ret_expr_canon) && f.params.len() <= 5 {
                let mut referenced = BTreeSet::new();
                collect_ident_refs_in_expr(ret_expr_canon, &mut referenced);
                let mut candidates: Vec<Expr> = Vec::new();
                if inferred_lo.is_none_or(|lo| lo < 0) {
                    candidates.push(Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Ge,
                            left: Box::new(res_id.clone()),
                            right: Box::new(Expr {
                                kind: ExprKind::Int(0),
                                span: sp,
                                id: Default::default(),
                            }),
                        },
                        span: sp,
                        id: Default::default(),
                    });
                }
                for p in &f.params {
                    if !referenced.contains(&p.name) {
                        continue;
                    }
                    if int_params.contains(p.name.as_str()) {
                        let pid = Expr {
                            kind: ExprKind::Ident(p.name.clone()),
                            span: sp,
                            id: Default::default(),
                        };
                        candidates.push(Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Ge,
                                left: Box::new(res_id.clone()),
                                right: Box::new(pid.clone()),
                            },
                            span: sp,
                            id: Default::default(),
                        });
                        candidates.push(Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Le,
                                left: Box::new(res_id.clone()),
                                right: Box::new(pid),
                            },
                            span: sp,
                            id: Default::default(),
                        });
                    } else if seq_params.contains(p.name.as_str()) {
                        let plen = mk_len_call_expr(
                            Expr {
                                kind: ExprKind::Ident(p.name.clone()),
                                span: sp,
                                id: Default::default(),
                            },
                            sp,
                        );
                        candidates.push(Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Le,
                                left: Box::new(res_id.clone()),
                                right: Box::new(plen),
                            },
                            span: sp,
                            id: Default::default(),
                        });
                    }
                }
                for cand in candidates {
                    if self.verify_candidate_ensures_silent(
                        f_canon,
                        &cand,
                        ret_expr_canon,
                        env,
                        smt_int_vars,
                        smt_premises,
                    ) {
                        out.push(cand);
                    }
                }
            }
            return out;
        }

        // Case 2: Collection (`List[T]` / `Text`) length preservation & construction summaries
        let Some(inlined) = inline_simple_pure_tail(f) else {
            return out;
        };
        let res_len = mk_len_call_expr(res_id, sp);
        if ret_name == "List" {
            match &inlined.kind {
                ExprKind::Ident(p) if seq_params.contains(p.as_str()) => {
                    out.push(Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(res_len),
                            right: Box::new(mk_len_call_expr(
                                Expr {
                                    kind: ExprKind::Ident(p.clone()),
                                    span: sp,
                                    id: Default::default(),
                                },
                                sp,
                            )),
                        },
                        span: sp,
                        id: Default::default(),
                    });
                }
                ExprKind::List(elems) => {
                    out.push(Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(res_len),
                            right: Box::new(Expr {
                                kind: ExprKind::Int(elems.len() as i64),
                                span: sp,
                                id: Default::default(),
                            }),
                        },
                        span: sp,
                        id: Default::default(),
                    });
                }
                ExprKind::Call { callee, args } => {
                    // `push(xs, v)` or `xs.push(v)` -> `len(result) == len(xs) + 1`
                    let push_src = match &callee.kind {
                        ExprKind::Ident(c) if c == "push" && args.len() == 2 => {
                            if let ExprKind::Ident(p) = &args[0].value.kind {
                                seq_params.contains(p.as_str()).then(|| p.clone())
                            } else {
                                None
                            }
                        }
                        ExprKind::Field { target, field }
                            if field == "push" && args.len() == 1 =>
                        {
                            if let ExprKind::Ident(p) = &target.kind {
                                seq_params.contains(p.as_str()).then(|| p.clone())
                            } else {
                                None
                            }
                        }
                        _ => None,
                    };
                    if let Some(src_p) = push_src {
                        out.push(Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Eq,
                                left: Box::new(res_len),
                                right: Box::new(Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::Add,
                                        left: Box::new(mk_len_call_expr(
                                            Expr {
                                                kind: ExprKind::Ident(src_p),
                                                span: sp,
                                                id: Default::default(),
                                            },
                                            sp,
                                        )),
                                        right: Box::new(Expr {
                                            kind: ExprKind::Int(1),
                                            span: sp,
                                            id: Default::default(),
                                        }),
                                    },
                                    span: sp,
                                    id: Default::default(),
                                }),
                            },
                            span: sp,
                            id: Default::default(),
                        });
                    }
                }
                _ => {}
            }
        } else if ret_name == "Text" {
            match &inlined.kind {
                ExprKind::Str(s) => {
                    out.push(Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(res_len),
                            right: Box::new(Expr {
                                kind: ExprKind::Int(s.len() as i64),
                                span: sp,
                                id: Default::default(),
                            }),
                        },
                        span: sp,
                        id: Default::default(),
                    });
                }
                ExprKind::Ident(p) if seq_params.contains(p.as_str()) => {
                    out.push(Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(res_len),
                            right: Box::new(mk_len_call_expr(
                                Expr {
                                    kind: ExprKind::Ident(p.clone()),
                                    span: sp,
                                    id: Default::default(),
                                },
                                sp,
                            )),
                        },
                        span: sp,
                        id: Default::default(),
                    });
                }
                _ => {}
            }
        }
        out
    }
}

pub(super) fn collect_expr_fn_calls_for_induct(e: &Expr, out: &mut Vec<(String, Vec<Expr>)>) {
    match &e.kind {
        ExprKind::Call { callee, args } => {
            if let ExprKind::Ident(fname) = &callee.kind {
                let arg_exprs: Vec<Expr> = args.iter().map(|a| a.value.clone()).collect();
                out.push((fname.clone(), arg_exprs));
            }
            for a in args {
                collect_expr_fn_calls_for_induct(&a.value, out);
            }
        }
        ExprKind::Binary { left, right, .. } => {
            collect_expr_fn_calls_for_induct(left, out);
            collect_expr_fn_calls_for_induct(right, out);
        }
        ExprKind::Unary { expr, .. } => collect_expr_fn_calls_for_induct(expr, out),
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            collect_expr_fn_calls_for_induct(cond, out);
            if let Some(t) = &then_block.tail {
                collect_expr_fn_calls_for_induct(t, out);
            }
            if let Some(eb) = else_branch {
                collect_expr_fn_calls_for_induct(eb, out);
            }
        }
        ExprKind::Block(b) => {
            if let Some(t) = &b.tail {
                collect_expr_fn_calls_for_induct(t, out);
            }
        }
        ExprKind::Quantifier { body, .. } => collect_expr_fn_calls_for_induct(body, out),
        _ => {}
    }
}

fn expr_contains_call_to(e: &Expr, target: &str) -> bool {
    match &e.kind {
        ExprKind::Call { callee, args } => {
            if matches!(&callee.kind, ExprKind::Ident(n) if n == target) {
                return true;
            }
            args.iter().any(|a| expr_contains_call_to(&a.value, target))
        }
        ExprKind::Binary { left, right, .. } => {
            expr_contains_call_to(left, target) || expr_contains_call_to(right, target)
        }
        ExprKind::Unary { expr, .. } => expr_contains_call_to(expr, target),
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            expr_contains_call_to(cond, target)
                || block_contains_call_to(then_block, target)
                || else_branch
                    .as_deref()
                    .is_some_and(|eb| expr_contains_call_to(eb, target))
        }
        ExprKind::Block(b) => block_contains_call_to(b, target),
        _ => false,
    }
}

fn block_contains_call_to(b: &Block, target: &str) -> bool {
    b.stmts.iter().any(|s| match s {
        Stmt::Let { value, .. } => expr_contains_call_to(value, target),
        Stmt::Return { value: Some(v), .. } => expr_contains_call_to(v, target),
        Stmt::Expr { expr, .. } => expr_contains_call_to(expr, target),
        _ => false,
    }) || b.tail.as_deref().is_some_and(|t| expr_contains_call_to(t, target))
}

pub(super) fn all_self_calls_strictly_decrease_param(
    e: &Expr,
    target: &str,
    param_idx: usize,
    param_name: &str,
) -> bool {
    match &e.kind {
        ExprKind::Call { callee, args } => {
            if matches!(&callee.kind, ExprKind::Ident(n) if n == target) {
                let Some(arg) = args.get(param_idx) else {
                    return false;
                };
                let strictly_smaller = matches!(
                    &arg.value.kind,
                    ExprKind::Binary { op: BinOp::Sub, left, right }
                        if matches!(&left.kind, ExprKind::Ident(v) if v == param_name)
                        && matches!(&right.kind, ExprKind::Int(k) if *k >= 1)
                );
                if !strictly_smaller {
                    return false;
                }
            }
            args.iter()
                .all(|a| all_self_calls_strictly_decrease_param(&a.value, target, param_idx, param_name))
        }
        ExprKind::Binary { left, right, .. } => {
            all_self_calls_strictly_decrease_param(left, target, param_idx, param_name)
                && all_self_calls_strictly_decrease_param(right, target, param_idx, param_name)
        }
        ExprKind::Unary { expr, .. } => {
            all_self_calls_strictly_decrease_param(expr, target, param_idx, param_name)
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            !expr_contains_call_to(cond, target)
                && then_block.stmts.is_empty()
                && then_block.tail.as_deref().is_none_or(|t| {
                    all_self_calls_strictly_decrease_param(t, target, param_idx, param_name)
                })
                && else_branch.as_deref().is_none_or(|eb| {
                    all_self_calls_strictly_decrease_param(eb, target, param_idx, param_name)
                })
        }
        ExprKind::Block(b) => {
            b.stmts.is_empty()
                && b.tail.as_deref().is_none_or(|t| {
                    all_self_calls_strictly_decrease_param(t, target, param_idx, param_name)
                })
        }
        _ => true,
    }
}

/// Sound structural well-foundedness check for natural-number recursive `pure fn`s:
/// verifies that the function is genuinely self-recursive with a terminating base guard
/// (`p <= c`, `p < c`, or `p == 0` with `c >= 0`) and that EVERY recursive self-call
/// strictly decreases `p` by a positive integer literal `k >= 1` (`p - k`).
/// Non-terminating definitions like `fn bogus(n Int) Int { 1 + bogus(n) }` are strictly rejected.
pub(super) fn is_well_founded_nat_rec_fn(f: &FnDecl) -> bool {
    if !f.is_pure || f.params.is_empty() {
        return false;
    }
    if !block_contains_call_to(&f.body, &f.name) {
        return false;
    }
    if !f.body.stmts.is_empty() {
        return false;
    }
    let Some(tail) = f.body.tail.as_deref() else {
        return false;
    };
    let ExprKind::If {
        cond,
        then_block,
        else_branch: Some(else_expr),
    } = &tail.kind
    else {
        return false;
    };
    if expr_contains_call_to(cond, &f.name) {
        return false;
    }
    for (pidx, p) in f.params.iter().enumerate() {
        let pname = &p.name;
        let is_base_then = match &cond.kind {
            ExprKind::Binary { op: BinOp::Le, left, right } => {
                matches!(&left.kind, ExprKind::Ident(v) if v == pname)
                    && matches!(&right.kind, ExprKind::Int(c) if *c >= 0)
            }
            ExprKind::Binary { op: BinOp::Lt, left, right } => {
                matches!(&left.kind, ExprKind::Ident(v) if v == pname)
                    && matches!(&right.kind, ExprKind::Int(c) if *c >= 1)
            }
            ExprKind::Binary { op: BinOp::Eq, left, right } => {
                matches!(&left.kind, ExprKind::Ident(v) if v == pname)
                    && matches!(&right.kind, ExprKind::Int(0))
            }
            _ => false,
        };
        if is_base_then
            && !block_contains_call_to(then_block, &f.name)
            && expr_contains_call_to(else_expr, &f.name)
            && all_self_calls_strictly_decrease_param(else_expr, &f.name, pidx, pname)
        {
            return true;
        }
        let is_rec_then = match &cond.kind {
            ExprKind::Binary { op: BinOp::Gt, left, right } => {
                matches!(&left.kind, ExprKind::Ident(v) if v == pname)
                    && matches!(&right.kind, ExprKind::Int(c) if *c >= 0)
            }
            ExprKind::Binary { op: BinOp::Ge, left, right } => {
                matches!(&left.kind, ExprKind::Ident(v) if v == pname)
                    && matches!(&right.kind, ExprKind::Int(c) if *c >= 1)
            }
            _ => false,
        };
        if is_rec_then
            && !expr_contains_call_to(else_expr, &f.name)
            && block_contains_call_to(then_block, &f.name)
            && then_block.stmts.is_empty()
            && then_block.tail.as_deref().is_some_and(|t| {
                all_self_calls_strictly_decrease_param(t, &f.name, pidx, pname)
            })
        {
            return true;
        }
    }
    false
}
