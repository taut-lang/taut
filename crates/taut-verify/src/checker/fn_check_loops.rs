use super::*;

impl CheckerCtx {
    pub(super) fn find_must_use_type_reason(&self, ty: &TypeExpr) -> Option<(String, Option<String>)> {
        let mut cur = ty.clone();
        for _ in 0..8 {
            if let TypeExpr::Named { ref name, ref args, .. } = cur {
                if self.defs.linear_records.contains(name) {
                    // `@linear` already enforces stricter E0821 consumption rules.
                    return None;
                }
                if let Some(reason) = self.defs.must_use_types.get(name) {
                    return Some((name.clone(), reason.clone()));
                }
                if let Some(alias) = self.defs.type_aliases.get(name) {
                    cur = instantiate_alias_base(alias, args);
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
        if self.fn_state.in_ghost {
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
            if let Some(fd) = self.fn_state.cur_resolved_calls.get(&(expr.span.start, expr.span.end)) {
                if let Some(reason) = extract_must_use_attr(&fd.attrs) {
                    let mut notes = Vec::new();
                    if let Some(r) = reason {
                        notes.push(r);
                    }
                    notes.push(
                        "handle the return value, bind it with `let`, or explicitly ignore it with `discard <expr>`"
                            .into(),
                    );
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0822".into(),
                        message: format!(
                            "unused return value of `@must_use` function `{}` in `{}`",
                            fd.name, fn_name
                        ),
                        span: stmt_span,
                        notes,
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                    return;
                }
            }
            if let ExprKind::Ident(cname) = &callee.kind {
                if let Some(ef) = self.defs.extern_fns.get(cname) {
                    if let Some(reason) = extract_must_use_attr(&ef.attrs) {
                        let mut notes = Vec::new();
                        if let Some(r) = reason {
                            notes.push(r);
                        }
                        notes.push(
                            "handle the return value, bind it with `let`, or explicitly ignore it with `discard <expr>`"
                                .into(),
                        );
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0822".into(),
                            message: format!(
                                "unused return value of `@must_use` extern function `{}` in `{}`",
                                ef.name, fn_name
                            ),
                            span: stmt_span,
                            notes,
                            counterexample: BTreeMap::new(), counterexample_kind: None,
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
            self.acc.diagnostics.push(Diagnostic {
                code: "E0822".into(),
                message: format!(
                    "unused `@must_use` value of type `{}` in `{}`",
                    raw_ty.display_name(),
                    fn_name
                ),
                span: stmt_span,
                notes,
                counterexample: BTreeMap::new(), counterexample_kind: None,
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
        let real_var_names: BTreeSet<String> = self.fn_state.cur_float_sorts.keys().cloned().collect();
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
                if let Some(alias) = self.defs.type_aliases.get(fnm) {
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
                        self.audit_l0_predicate_kernel(
                            &rewritten,
                            Some(&fkey),
                            env,
                            post_premises,
                            &ob,
                        );
                        self.push_proof(
                            ObligationKind::FunctionalContract,
                            ObligationCategory::Invariant,
                            ProofTier::L0Fast,
                            span,
                            ob,
                        );
                    }
                    L0Result::Disproved(reason) => {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0421".into(),
                            message: format!(
                                "mutation of `{}` violates field invariant `{}.{}`",
                                var, rec.name, f.name
                            ),
                            span,
                            notes: vec![reason],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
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
                            self.push_proof(
                                ObligationKind::FunctionalContract,
                                ObligationCategory::Invariant,
                                ProofTier::L1Smt,
                                span,
                                format!(
                                    "record({}) invariant `{}.{}`",
                                    var, rec.name, f.name
                                ),
                            );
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
                                    self.push_proof(
                                        ObligationKind::FunctionalContract,
                                        ObligationCategory::Invariant,
                                        ProofTier::L1Smt,
                                        span,
                                        format!(
                                            "record({}) invariant `{}.{}`",
                                            var, rec.name, f.name
                                        ),
                                    );
                                }
                                SmtOutcome::Counterexample(ce) => {
                                    let mut diag = Diagnostic {
                                        code: "E0421".into(),
                                        message: format!(
                                            "mutation of `{}` may violate field invariant `{}.{}`",
                                            var, rec.name, f.name
                                        ),
                                        span,
                                        notes: vec!["counterexample found by L1 SMT (Z3)".into()],
                                        counterexample: ce, counterexample_kind: None,
                                    };
                                    self.annotate_counterexample_diag(&mut diag, &[&rewritten]);
                                    self.acc.diagnostics.push(diag);
                                }
                                SmtOutcome::Unknown(msg) => {
                                    self.acc.diagnostics.push(Diagnostic {
                                        code: "E0422".into(),
                                        message: format!(
                                            "unproved record `{}` field invariant `{}.{}` (Fail-Closed)",
                                            var, rec.name, f.name
                                        ),
                                        span,
                                        notes: vec![msg],
                                        counterexample: BTreeMap::new(), counterexample_kind: None,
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
                self.audit_l0_predicate_kernel(
                    &rewritten_wc,
                    Some(var),
                    env,
                    post_premises,
                    &ob,
                );
                self.push_proof(
                    ObligationKind::FunctionalContract,
                    ObligationCategory::Invariant,
                    ProofTier::L0Fast,
                    span,
                    ob,
                );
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
                Ok(()) => {
                    if let Some(ce) = q.try_probe_counterexample() {
                        let mut diag = Diagnostic {
                            code: "E0421".into(),
                            message: format!(
                                "mutation of `{}` may violate record invariant on `{}`",
                                var, rec.name
                            ),
                            span,
                            notes: vec!["concrete counterexample found by L0 verifier".into()],
                            counterexample: ce, counterexample_kind: None,
                        };
                        self.annotate_counterexample_diag(&mut diag, &[&rewritten_wc]);
                        self.acc.diagnostics.push(diag);
                        continue;
                    }
                    match q.solve() {
                        SmtOutcome::Proved => {
                            self.push_proof(
                                ObligationKind::FunctionalContract,
                                ObligationCategory::Invariant,
                                ProofTier::L1Smt,
                                span,
                                format!("mutate({}) record invariant `{}`", var, rec.name),
                            );
                        }
                        SmtOutcome::Counterexample(ce) => {
                            let mut diag = Diagnostic {
                                code: "E0421".into(),
                                message: format!(
                                    "mutation of `{}` may violate record invariant on `{}`",
                                    var, rec.name
                                ),
                                span,
                                notes: vec!["counterexample found by L1 SMT (Z3)".into()],
                                counterexample: ce, counterexample_kind: None,
                            };
                            self.annotate_counterexample_diag(&mut diag, &[&rewritten_wc]);
                            self.acc.diagnostics.push(diag);
                        }
                        SmtOutcome::Unknown(msg) => {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0422".into(),
                                message: format!(
                                    "unproved record `{}` invariant on `{}` (Fail-Closed)",
                                    var, rec.name
                                ),
                                span,
                                notes: vec![msg],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                    }
                }
                Err(err_msg) => {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0422".into(),
                        message: format!(
                            "cannot statically prove record `{}` invariant on `{}` (Fail-Closed)",
                            var, rec.name
                        ),
                        span,
                        notes: vec![err_msg],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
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
                    || matches!(
                        &f.ty,
                        TypeExpr::Named { name, .. }
                            if self
                                .defs
                                .type_aliases
                                .get(name)
                                .is_some_and(|a| a.predicate.is_some() && !a.is_distinct)
                    )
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
        self.fn_state.cur_unsealed_records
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
                push_smt_premise_conjuncts(smt_premises, rewritten, s, false);
            }
        }
        for wc in &rec.where_clauses {
            let rewritten = substitute_field_idents(wc, &rec.fields, var);
            env.assume_expr(&rewritten, Some(var));
            push_smt_premise_conjuncts(smt_premises, rewritten, BTreeMap::new(), false);
        }
    }

    /// After merging control-flow branches (`if` / `match`), re-assumes record invariants for
    /// any invariant-bearing record variable touched by `mutated` that is sealed across all
    /// surviving branches (not in `cur_unsealed_records` and not inside an active `mutate`).
    pub(super) fn reassume_sealed_mutated_records(
        &self,
        mutated: &BTreeSet<String>,
        var_types: &BTreeMap<String, TypeExpr>,
        active_mutate: &Option<String>,
        env: &mut L0Env,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        let mut roots: BTreeSet<&str> = BTreeSet::new();
        for m in mutated {
            let root = m.split('.').next().unwrap_or(m.as_str());
            if !root.is_empty() && !root.starts_with("__") {
                roots.insert(root);
            }
        }
        for root in roots {
            if self.fn_state.cur_unsealed_records.contains_key(root)
                || active_mutate.as_deref() == Some(root)
            {
                continue;
            }
            if let Some(ty) = var_types.get(root)
                && let TypeExpr::Named { name: rname, .. } = self.resolve_base_type(ty)
                && let Some(rec) = self.defs.records.get(&rname)
                && self.record_has_field_or_where_invariant(rec)
            {
                self.reassume_sealed_record_invariants(root, rec, env, smt_premises);
            }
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
                .filter(|v| self.fn_state.cur_unsealed_records.contains_key(v.as_str()))
                .cloned()
                .collect(),
            None => self.fn_state.cur_unsealed_records.keys().cloned().collect(),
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
            let Some((rec, mut_span, pre_prems)) = self.fn_state.cur_unsealed_records.get(&v).cloned() else {
                continue;
            };
            let diag_before = self.acc.diagnostics.len();
            let proofs_before = self.acc.proofs.len();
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
            if self.acc.diagnostics.len() == diag_before {
                self.fn_state.cur_unsealed_records.remove(&v);
                self.reassume_sealed_record_invariants(&v, &rec, env, smt_premises);
            } else {
                self.acc.diagnostics.truncate(diag_before);
                self.acc.proofs.truncate(proofs_before);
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
            .fn_state.cur_unsealed_records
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
                self.fn_state.cur_unsealed_records.remove(&v)
            } else {
                self.fn_state.cur_unsealed_records.get(&v).cloned()
            };
            let Some((rec, mut_span, pre_prems)) = entry else {
                continue;
            };
            let diag_before = self.acc.diagnostics.len();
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
            if self.acc.diagnostics.len() == diag_before {
                self.reassume_sealed_record_invariants(&v, &rec, env, smt_premises);
            }
        }
    }

    /// Checks a `TypeExpr::Fn` effect row against active `allowed_caps` and `cur_effect_params`.
    pub(super) fn check_fn_type_effects_against_caps(
        &mut self,
        effects: &[String],
        cb_label: &str,
        via_combinator: Option<&str>,
        allowed_caps: &BTreeSet<String>,
        fn_name: &str,
        span: Span,
    ) {
        let via_str = via_combinator
            .map(|c| format!(" (passed via `{}`)", c))
            .unwrap_or_default();
        for eff in effects {
            if eff == "pure" || eff == "io[]" || self.fn_state.cur_effect_params.contains(eff) {
                continue;
            }
            if let Some(inner) = eff.strip_prefix("io[").and_then(|s| s.strip_suffix(']')) {
                for cap in inner.split(',').map(str::trim).filter(|c| !c.is_empty()) {
                    if !allowed_caps.contains(cap) {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0860".into(),
                            message: format!(
                                "capability violation in `{}`: callback `{}`{} requires `io[{}]`, but `{}` only declares `{}`",
                                fn_name,
                                cb_label,
                                via_str,
                                cap,
                                fn_name,
                                format_io_caps(allowed_caps)
                            ),
                            span,
                            notes: vec![format!(
                                "add `{}` to `{}`'s `/ io[...]` capability clause or pass a callback within `{}`",
                                cap,
                                fn_name,
                                format_io_caps(allowed_caps)
                            )],
                            counterexample: BTreeMap::new(),
                            counterexample_kind: None,
                        });
                    }
                }
            } else {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0860".into(),
                    message: format!(
                        "capability violation in `{}`: callback `{}`{} requires effect `{}`, which is not permitted by `{}` declaring `{}`",
                        fn_name,
                        cb_label,
                        via_str,
                        eff,
                        fn_name,
                        format_io_caps(allowed_caps)
                    ),
                    span,
                    notes: vec![format!(
                        "constrain `{}` to a subset of `{}`",
                        cb_label,
                        format_io_caps(allowed_caps)
                    )],
                    counterexample: BTreeMap::new(),
                    counterexample_kind: None,
                });
            }
        }
    }

    /// Enforces fine-grained `io[Cap]` capability boundaries (`E0860`, docs/05 §2.1 & ADR-0001 D04).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_call_io_caps(
        &mut self,
        fname: &str,
        callee_expr: Option<&Expr>,
        args: &[CallArg],
        enclosing_locals: &BTreeSet<String>,
        allowed_caps: &BTreeSet<String>,
        fn_name: &str,
        via_combinator: Option<&str>,
        span: Span,
    ) {
        if enclosing_locals.contains(fname) {
            if let Some(ce) = callee_expr
                && let Some(ty) = self
                    .fn_state
                    .cur_expr_types
                    .get(&ce.id)
                    .or_else(|| self.acc.hir.expr_type(ce.id))
                    .cloned()
                && let TypeExpr::Fn { effects, .. } = self.resolve_base_type(&ty)
            {
                self.check_fn_type_effects_against_caps(
                    &effects,
                    fname,
                    via_combinator,
                    allowed_caps,
                    fn_name,
                    span,
                );
            }
            return;
        }
        let via_str = via_combinator
            .map(|c| format!(" (callback passed to `{}`)", c))
            .unwrap_or_default();
        if let Some(target_fn) = self.defs.all_fns.get(fname).cloned() {
            let eff_params = target_fn.effect_params();
            let decl_effs = target_fn.declared_effects();
            let req_caps_opt = target_fn.declared_io_caps();
            if let Some(ref req_caps) = req_caps_opt {
                for cap in req_caps {
                    if !allowed_caps.contains(cap) {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0860".into(),
                            message: format!(
                                "capability violation in `{}`: calling `{}`{} requires `io[{}]`, but `{}` only declares `{}`",
                                fn_name,
                                fname,
                                via_str,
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
                            counterexample_kind: None,
                        });
                    }
                }
            }
            let has_poly_eff = !eff_params.is_empty()
                && decl_effs.iter().any(|e| eff_params.contains(e));
            let has_unrestricted_eff = decl_effs
                .iter()
                .any(|e| matches!(e.as_str(), "io" | "net" | "db" | "async"));
            let all_decl_accounted = !decl_effs.is_empty()
                && decl_effs.iter().all(|e| {
                    e == "pure"
                        || e == "io[]"
                        || (e.starts_with("io[") && e.ends_with(']'))
                        || eff_params.contains(e)
                });
            let target_is_pure = target_fn.is_pure || self.defs.inferred_pure_fns.contains(fname);
            if !target_is_pure
                && (has_unrestricted_eff || (req_caps_opt.is_none() && !all_decl_accounted))
            {
                // Fail-Closed: unrestricted impure function cannot be called from an explicit `/ io[...]` or `/ E` function.
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0860".into(),
                    message: format!(
                        "capability violation in `{}`: calling unrestricted impure function `{}`{} from `{}` declaring `{}`",
                        fn_name,
                        fname,
                        via_str,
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
                    counterexample_kind: None,
                });
            }
            if has_poly_eff || target_is_pure {
                // Propagate callback function arguments' capability requirements through effect polymorphism.
                let resolved_slots = resolve_call_args_best_effort(&target_fn.params, args);
                for (p, opt_ra) in target_fn.params.iter().zip(resolved_slots.iter()) {
                    let Some(ra) = opt_ra else { continue; };
                    if !matches!(self.resolve_base_type(&p.ty), TypeExpr::Fn { .. }) {
                        continue;
                    }
                    let a = &ra.arg;
                    if let ExprKind::Ident(cb_name) = &a.value.kind {
                        if enclosing_locals.contains(cb_name) {
                            if let Some(ty) = self
                                .fn_state
                                .cur_expr_types
                                .get(&a.value.id)
                                .or_else(|| self.acc.hir.expr_type(a.value.id))
                                .cloned()
                                && let TypeExpr::Fn { effects, .. } = self.resolve_base_type(&ty)
                            {
                                self.check_fn_type_effects_against_caps(
                                    &effects,
                                    cb_name,
                                    Some(fname),
                                    allowed_caps,
                                    fn_name,
                                    a.value.span,
                                );
                            }
                        } else if self.defs.all_fns.contains_key(cb_name)
                            || builtin_required_io_cap(cb_name).is_some()
                        {
                            self.check_call_io_caps(
                                cb_name,
                                None,
                                &[],
                                enclosing_locals,
                                allowed_caps,
                                fn_name,
                                Some(fname),
                                a.value.span,
                            );
                        }
                    }
                }
            }
            return;
        }
        if let Some(req_cap) = builtin_required_io_cap(fname) {
            if !allowed_caps.contains(req_cap) {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0860".into(),
                    message: format!(
                        "capability violation in `{}`: builtin `{}`{} requires `io[{}]`, but `{}` only declares `{}`",
                        fn_name,
                        fname,
                        via_str,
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
                    counterexample_kind: None,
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
                Stmt::LetRecord { fields, .. } => {
                    for (_, b, _) in fields {
                        if b != "_" {
                            local_bindings.insert(b.clone());
                        }
                    }
                }
                Stmt::Assign { target, value, span, .. } => {
                    if let Some(root) = expr_root_ident(target) {
                        if !local_bindings.contains(root) && is_store_view_expr(value, view_aliases) {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0863".into(),
                                message: format!(
                                    "phase view escape in `{}`: cannot assign store `{}` or its phase view to outer variable `{}` inside `phase({})`",
                                    fn_name, store_var, root, store_var
                                ),
                                span: *span,
                                notes: vec![
                                    "extract concrete scalar/copied values rather than escaping the pinned store or its view out of `phase(...)`".into(),
                                ],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                    }
                }
                Stmt::Return { value: Some(e), span } => {
                    if is_store_view_expr(e, view_aliases) {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0863".into(),
                            message: format!(
                                "phase view escape in `{}`: cannot return pinned store `{}` or its phase view from inside `phase({})`",
                                fn_name, store_var, store_var
                            ),
                            span: *span,
                            notes: vec![
                                "exit the `phase(...)` block before returning the store, or return an extracted element value".into(),
                            ],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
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


