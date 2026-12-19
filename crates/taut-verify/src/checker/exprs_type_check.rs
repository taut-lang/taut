use super::*;

impl CheckerCtx {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_expr_satisfies_type(
        &mut self,
        expr: &Expr,
        ty: &TypeExpr,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        var_types: &BTreeMap<String, TypeExpr>,
        context: &str,
        span: Span,
    ) {
        // Recursive Structural Refinement Chokepoint:
        // Propagate expected element/payload refinements into composite constructors
        // (`Tuple`, `Array`, `List`, `Option.Some`, `Result.Ok`/`Err`, user generic `Enum[T]`,
        // and pure branching `if`/`block` expressions) so no unrefined value can enter a refined
        // container or wrapper (`List[Pos]`, `Option[Pos]`, `Result[Pos, E]`).
        match ty {
            TypeExpr::Tuple(elem_tys, _) => {
                if let ExprKind::Tuple(elems) = &expr.kind {
                    for (idx, (e, ety)) in elems.iter().zip(elem_tys.iter()).enumerate() {
                        self.check_expr_satisfies_type(
                            e,
                            ety,
                            env,
                            smt_int_vars,
                            smt_premises,
                            var_types,
                            &format!("tuple element #{} of {}", idx, context),
                            e.span,
                        );
                    }
                }
                return;
            }
            TypeExpr::Array { elem: elem_ty, .. } => {
                match &expr.kind {
                    ExprKind::List(elems) => {
                        for (idx, e) in elems.iter().enumerate() {
                            self.check_expr_satisfies_type(
                                e,
                                elem_ty,
                                env,
                                smt_int_vars,
                                smt_premises,
                                var_types,
                                &format!("array element #{} of {}", idx, context),
                                e.span,
                            );
                        }
                    }
                    ExprKind::ArrayRepeat { value, .. } => {
                        self.check_expr_satisfies_type(
                            value,
                            elem_ty,
                            env,
                            smt_int_vars,
                            smt_premises,
                            var_types,
                            &format!("array repeat element of {}", context),
                            value.span,
                        );
                    }
                    _ => {}
                }
                return;
            }
            _ => {}
        }

        let TypeExpr::Named { name, args: ty_args, .. } = ty else {
            return;
        };

        // Handle structural container / generic wrapper expressions BEFORE alias lookup:
        let is_structural_wrapper = !ty_args.is_empty()
            && (matches!(name.as_str(), "List" | "Option" | "Result")
                || self.defs.enums.contains_key(name));
        if is_structural_wrapper {
            match &expr.kind {
                ExprKind::Block(blk) => {
                    if blk.stmts.is_empty() {
                        if let Some(tail) = &blk.tail {
                            self.check_expr_satisfies_type(
                                tail,
                                ty,
                                env,
                                smt_int_vars,
                                smt_premises,
                                var_types,
                                context,
                                tail.span,
                            );
                        }
                    }
                    return;
                }
                ExprKind::Match { arms, .. } => {
                    for arm in arms {
                        let mut arm_env = env.clone();
                        let mut arm_prems = smt_premises.to_vec();
                        let mut arm_vt = var_types.clone();
                        let mut arm_bound = BTreeSet::new();
                        for pat in &arm.patterns {
                            collect_pattern_bindings(pat, &mut arm_bound);
                        }
                        for b in &arm_bound {
                            arm_vt.remove(b);
                        }
                        if let Some(g) = &arm.guard {
                            let mut gmuts = BTreeSet::new();
                            self.collect_mutated_targets_in_expr_opt(g, None, &mut gmuts);
                            if gmuts.is_empty() {
                                arm_env.assume_expr(g, None);
                                if self.expr_smt_encodable(g) {
                                    arm_prems.push((g.clone(), BTreeMap::new()));
                                }
                            }
                        }
                        self.check_expr_satisfies_type(
                            &arm.body,
                            ty,
                            &arm_env,
                            smt_int_vars,
                            &arm_prems,
                            &arm_vt,
                            context,
                            arm.body.span,
                        );
                    }
                    return;
                }
                ExprKind::If {
                    cond,
                    then_block,
                    else_branch: Some(eb),
                } => {
                    let mut cond_muts = BTreeSet::new();
                    self.collect_mutated_targets_in_expr_opt(cond, None, &mut cond_muts);
                    if cond_muts.is_empty() {
                        let mut then_env = env.clone();
                        then_env.assume_expr(cond, None);
                        let mut then_prems = smt_premises.to_vec();
                        if self.expr_smt_encodable(cond) {
                            then_prems.push((cond.as_ref().clone(), BTreeMap::new()));
                        }
                        let neg_cond = Expr {
                            kind: ExprKind::Unary {
                                op: UnOp::Not,
                                expr: cond.clone(),
                            },
                            span: cond.span,
                            id: Default::default(),
                        };
                        let mut else_env = env.clone();
                        else_env.assume_expr(&neg_cond, None);
                        let mut else_prems = smt_premises.to_vec();
                        if self.expr_smt_encodable(&neg_cond) {
                            else_prems.push((neg_cond, BTreeMap::new()));
                        }
                        if let Some(tt) = &then_block.tail {
                            if then_block.stmts.is_empty() {
                                self.check_expr_satisfies_type(
                                    tt,
                                    ty,
                                    &then_env,
                                    smt_int_vars,
                                    &then_prems,
                                    var_types,
                                    context,
                                    tt.span,
                                );
                            }
                        }
                        self.check_expr_satisfies_type(
                            eb,
                            ty,
                            &else_env,
                            smt_int_vars,
                            &else_prems,
                            var_types,
                            context,
                            eb.span,
                        );
                    }
                    return;
                }
                ExprKind::List(elems) if name == "List" && ty_args.len() == 1 => {
                    for (idx, e) in elems.iter().enumerate() {
                        self.check_expr_satisfies_type(
                            e,
                            &ty_args[0],
                            env,
                            smt_int_vars,
                            smt_premises,
                            var_types,
                            &format!("list element #{} of {}", idx, context),
                            e.span,
                        );
                    }
                    return;
                }
                ExprKind::Call { callee, args } => {
                    let ctor_name: Option<(&str, Option<&str>)> = match &callee.kind {
                        ExprKind::Ident(n) => Some((n.as_str(), None)),
                        ExprKind::Field { target, field } => {
                            if let ExprKind::Ident(en) = &target.kind {
                                Some((field.as_str(), Some(en.as_str())))
                            } else {
                                None
                            }
                        }
                        _ => None,
                    };
                    if let Some((cname, qualifier)) = ctor_name {
                        if name == "List" && ty_args.len() == 1 {
                            if (cname == "list_filled"
                                || (cname == "filled" && qualifier == Some("List"))
                                || cname == "push")
                                && args.len() == 2
                            {
                                self.check_expr_satisfies_type(
                                    &args[1].value,
                                    &ty_args[0],
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                    var_types,
                                    &format!("element of {}", context),
                                    args[1].value.span,
                                );
                                return;
                            }
                        } else if name == "Option" && ty_args.len() == 1 {
                            if cname == "Some"
                                && (qualifier.is_none() || qualifier == Some("Option"))
                                && args.len() == 1
                            {
                                self.check_expr_satisfies_type(
                                    &args[0].value,
                                    &ty_args[0],
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                    var_types,
                                    &format!("`Some` payload of {}", context),
                                    args[0].value.span,
                                );
                                return;
                            }
                        } else if name == "Result" && ty_args.len() == 2 {
                            if cname == "Ok"
                                && (qualifier.is_none() || qualifier == Some("Result"))
                                && args.len() == 1
                            {
                                self.check_expr_satisfies_type(
                                    &args[0].value,
                                    &ty_args[0],
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                    var_types,
                                    &format!("`Ok` payload of {}", context),
                                    args[0].value.span,
                                );
                                return;
                            }
                            if cname == "Err"
                                && (qualifier.is_none() || qualifier == Some("Result"))
                                && args.len() == 1
                            {
                                self.check_expr_satisfies_type(
                                    &args[0].value,
                                    &ty_args[1],
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                    var_types,
                                    &format!("`Err` payload of {}", context),
                                    args[0].value.span,
                                );
                                return;
                            }
                        } else if let Some(ed) = self.defs.enums.get(name).cloned() {
                            if ed.type_params.len() == ty_args.len()
                                && (qualifier.is_none() || qualifier == Some(name.as_str()))
                            {
                                if let Some(var_decl) = ed.variants.iter().find(|v| v.name == cname) {
                                    let tsubst: BTreeMap<String, TypeExpr> = ed
                                        .type_params
                                        .iter()
                                        .cloned()
                                        .zip(ty_args.iter().cloned())
                                        .collect();
                                    for (idx, (a, fdecl)) in
                                        args.iter().zip(var_decl.fields.iter()).enumerate()
                                    {
                                        let inst_fty = subst_type_expr(&fdecl.ty, &tsubst);
                                        self.check_expr_satisfies_type(
                                            &a.value,
                                            &inst_fty,
                                            env,
                                            smt_int_vars,
                                            smt_premises,
                                            var_types,
                                            &format!(
                                                "`{}.{}` field #{} of {}",
                                                name, cname, idx, context
                                            ),
                                            a.value.span,
                                        );
                                    }
                                    return;
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        // Check exact-width scalar range bounds (e.g. `let x UInt8 = 256` rejected at L0!)
        if let Some(ir) = self.target_int_domain(name) {
            let sk = ir.to_scalar_kind();
            if ir.is_narrow_or_unsigned() {
                let (lo, hi) = (ir.min, ir.max);
                let abs = if sk == ScalarKind::U64 {
                    if let ExprKind::Int(n) = &expr.kind {
                        AbsInt::exact((*n as u64) as i128)
                    } else {
                        self.eval_checked_expr_abs_int(expr, env)
                    }
                } else {
                    self.eval_checked_expr_abs_int(expr, env)
                };
                if abs.interval.max < lo || abs.interval.min > hi {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0410".into(),
                        message: format!(
                            "{} violates range of `{}` ({}..={})",
                            context, name, lo, hi
                        ),
                        span,
                        notes: vec![format!(
                            "value interval [{}, {}] is outside {}..={}",
                            abs.interval.min, abs.interval.max, lo, hi
                        )],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                } else if abs.interval.min >= lo && abs.interval.max <= hi {
                    let ob = format!("{} fits in `{}` ({}..={})", context, name, lo, hi);
                    if let (Ok(alo), Ok(ahi), Ok(rlo), Ok(rhi)) = (
                        i64::try_from(abs.interval.min),
                        i64::try_from(abs.interval.max),
                        i64::try_from(lo),
                        i64::try_from(hi),
                    ) {
                        let rule = taut_prove::proof_kernel::KernelRule::IntervalContains {
                            lo: alo,
                            hi: ahi,
                            req_lo: Some(rlo),
                            req_hi: Some(rhi),
                        };
                        if taut_prove::proof_kernel::verify_kernel_rule(&rule, None).is_ok() {
                            self.record_farkas_audit(ob.clone(), rule);
                        }
                    } else if lo >= 0 && hi <= u64::MAX as i128 {
                        // Exact i128 unsigned 64-bit bitvector bounds witness (`UInt64`/`USize` where `hi > i64::MAX`).
                        let rule = taut_prove::proof_kernel::KernelRule::BvBoundsUnsat {
                            bits: 64,
                            signed: false,
                            op: taut_prove::proof_kernel::KernelBvOp::Add,
                            a_lo: abs.interval.min,
                            a_hi: abs.interval.max,
                            b_lo: 0,
                            b_hi: 0,
                            out_lo: lo,
                            out_hi: hi,
                            require_no_wrap: true,
                            forbid_lo: None,
                            forbid_hi: None,
                            a_mask: None,
                            b_mask: None,
                        };
                        if taut_prove::proof_kernel::verify_kernel_rule(&rule, None).is_ok() {
                            self.record_farkas_audit(ob.clone(), rule);
                        }
                    }
                    self.push_proof(
                        ObligationKind::Safety,
                        ObligationCategory::Precondition,
                        ProofTier::L0Fast,
                        span,
                        ob,
                    );
                }
            }
            return;
        }
        if ScalarKind::from_name(name).is_some() {
            return;
        }
        // DEF-95 / DEF-99: A pure nominal `@distinct` type with a `where` refinement (no stricter
        // outer transparent refinement predicate) is already verified at every `T.from(...)` /
        // `T.new(...)` / `@derive(Add/Sub)` boundary, and `types_compatible` enforces strict
        // nominal isolation. Trust already-typed expressions (`loops[i].header`, `fn(x).idx`,
        // `match` arms returning `T`) without re-proving `where` in SMT.
        if let Some(dname) = self.is_pure_distinct_refinement(ty) {
            self.push_proof(
                ObligationKind::Safety,
                ObligationCategory::Precondition,
                ProofTier::L0Fast,
                span,
                format!("{} satisfies nominal `type` refinement `{}`", context, dname),
            );
            return;
        }
        let Some(pred_owned) = self.resolve_alias_predicate(ty) else {
            return;
        };
        let pred = &pred_owned;

        // Float refinement verification: structural branch/block/match decomposition -> L0 -> L1 Z3 IEEE-754!
        if self.is_float_ty(ty) {
            if let ExprKind::If { cond, then_block, else_branch: Some(eb) } = &expr.kind {
                let mut cond_muts = BTreeSet::new();
                self.collect_mutated_targets_in_expr_opt(cond, None, &mut cond_muts);
                if cond_muts.is_empty() {
                    let diag_before = self.acc.diagnostics.len();
                    let proofs_before = self.acc.proofs.len();
                    let mut then_env = env.clone();
                    then_env.assume_expr(cond, None);
                    then_env.assume_float_expr(cond, None);
                    let mut then_prems = smt_premises.to_vec();
                    if self.expr_smt_encodable(cond) {
                        then_prems.push((cond.as_ref().clone(), BTreeMap::new()));
                    }
                    let neg_cond = Expr {
                        kind: ExprKind::Unary {
                            op: UnOp::Not,
                            expr: cond.clone(),
                        },
                        span: cond.span,
                     id: Default::default() };
                    let mut else_env = env.clone();
                    else_env.assume_expr(&neg_cond, None);
                    else_env.assume_float_expr(&neg_cond, None);
                    let mut else_prems = smt_premises.to_vec();
                    if self.expr_smt_encodable(&neg_cond) {
                        else_prems.push((neg_cond, BTreeMap::new()));
                    }
                    let then_expr = Expr {
                        kind: ExprKind::Block(then_block.clone()),
                        span: then_block.span,
                     id: Default::default() };
                    self.check_expr_satisfies_type(
                        &then_expr,
                        ty,
                        &then_env,
                        smt_int_vars,
                        &then_prems,
                        var_types,
                        context,
                        span,
                    );
                    self.check_expr_satisfies_type(
                        eb,
                        ty,
                        &else_env,
                        smt_int_vars,
                        &else_prems,
                        var_types,
                        context,
                        span,
                    );
                    if self.acc.diagnostics.len() == diag_before {
                        return;
                    }
                    self.acc.diagnostics.truncate(diag_before);
                    self.acc.proofs.truncate(proofs_before);
                }
            } else if let ExprKind::Block(blk) = &expr.kind {
                let only_pure_lets = blk
                    .stmts
                    .iter()
                    .all(|s| matches!(s, Stmt::Let { .. } | Stmt::Expr { .. }));
                if only_pure_lets {
                    if let Some(tail_e) = &blk.tail {
                        let mut invalidated: BTreeSet<String> = blk
                            .stmts
                            .iter()
                            .filter_map(|s| match s {
                                Stmt::Let { name, .. } => Some(name.clone()),
                                _ => None,
                            })
                            .collect();
                        self.collect_mutated_targets_in_block_opt(blk, None, &mut invalidated);
                        let mut inner_env = env.clone();
                        for s in &invalidated {
                            inner_env.remove_var_and_fields(s);
                        }
                        let inner_prems: Vec<(Expr, BTreeMap<String, String>)> = if invalidated.is_empty() {
                            smt_premises.to_vec()
                        } else {
                            smt_premises
                                .iter()
                                .filter(|(p, sub)| {
                                    !invalidated
                                        .iter()
                                        .any(|tgt| premise_mentions_target(p, sub, tgt))
                                })
                                .cloned()
                                .collect()
                        };
                        let mut inner_vt = var_types.clone();
                        for s in &invalidated {
                            inner_vt.remove(s);
                        }
                        let diag_before = self.acc.diagnostics.len();
                        let proofs_before = self.acc.proofs.len();
                        self.check_expr_satisfies_type(
                            tail_e,
                            ty,
                            &inner_env,
                            smt_int_vars,
                            &inner_prems,
                            &inner_vt,
                            context,
                            span,
                        );
                        if self.acc.diagnostics.len() == diag_before {
                            return;
                        }
                        self.acc.diagnostics.truncate(diag_before);
                        self.acc.proofs.truncate(proofs_before);
                    }
                }
            } else if let ExprKind::Match { scrutinee, arms } = &expr.kind {
                if !arms.is_empty() {
                    let diag_before = self.acc.diagnostics.len();
                    let proofs_before = self.acc.proofs.len();
                    let mut prior_muts = BTreeSet::new();
                    self.collect_mutated_targets_in_expr_opt(scrutinee, None, &mut prior_muts);
                    for arm in arms {
                        if let Some(g) = &arm.guard {
                            self.collect_mutated_targets_in_expr_opt(g, None, &mut prior_muts);
                        }
                        let mut bound = BTreeSet::new();
                        for pat in &arm.patterns {
                            collect_pattern_bindings(pat, &mut bound);
                        }
                        let mut arm_env = env.clone();
                        for b in bound.iter().chain(prior_muts.iter()) {
                            arm_env.remove_var_and_fields(b);
                        }
                        let arm_prems: Vec<(Expr, BTreeMap<String, String>)> =
                            if bound.is_empty() && prior_muts.is_empty() {
                                smt_premises.to_vec()
                            } else {
                                smt_premises
                                    .iter()
                                    .filter(|(p, sub)| {
                                        !bound.iter().chain(prior_muts.iter()).any(|tgt| {
                                            premise_mentions_target(p, sub, tgt)
                                        })
                                    })
                                    .cloned()
                                    .collect()
                            };
                        let mut arm_vt = var_types.clone();
                        for b in &bound {
                            arm_vt.remove(b);
                        }
                        self.check_expr_satisfies_type(
                            &arm.body,
                            ty,
                            &arm_env,
                            smt_int_vars,
                            &arm_prems,
                            &arm_vt,
                            context,
                            span,
                        );
                    }
                    if self.acc.diagnostics.len() == diag_before {
                        return;
                    }
                    self.acc.diagnostics.truncate(diag_before);
                    self.acc.proofs.truncate(proofs_before);
                }
            }
            let val_fscalar = self.float_scalar_of_ty(ty);
            let val_fsort = self
                .float_sort_of_ty(ty)
                .unwrap_or(crate::smt::SmtSort::Float64);
            if let Some(fval) = eval_const_float_for_scalar(
                expr,
                &self.defs.consts,
                &self.fn_state.cur_shadowed_consts,
                val_fscalar,
            ) {
                match check_float_refinement_l0(pred, fval) {
                    Some(true) => {
                        let ob = format!("{} satisfies float refinement `{}`", context, name);
                        if fval.is_finite() {
                            let scaled = (fval.clamp(-1e12, 1e12) * 1000.0).trunc() as i64;
                            let rule = taut_prove::proof_kernel::KernelRule::IntervalContains {
                                lo: scaled,
                                hi: scaled,
                                req_lo: None,
                                req_hi: None,
                            };
                            if taut_prove::proof_kernel::verify_kernel_rule(&rule, None).is_ok() {
                                self.record_farkas_audit(ob.clone(), rule);
                            }
                        }
                        self.push_proof(
                            ObligationKind::Safety,
                            ObligationCategory::Precondition,
                            ProofTier::L0Fast,
                            span,
                            ob,
                        );
                        return;
                    }
                    Some(false) => {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0410".into(),
                            message: format!(
                                "{} ({}) violates float refinement `{}`",
                                context, fval, name
                            ),
                            span,
                            notes: vec![],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                        return;
                    }
                    None => {}
                }
            }
            // Strip `is_finite(self)` conjuncts when L0 already proves `expr` is finite (in its actual precision!).
            let expr_is_finite = env.eval_is_finite_with_prec(expr, None, val_fscalar);
            let stripped_pred_owned: Option<Expr> = if expr_is_finite {
                strip_is_finite_conjuncts(pred)
            } else {
                None
            };
            let effective_pred: &Expr = match &stripped_pred_owned {
                Some(ep) => ep,
                None => pred,
            };
            let val_sym = self.alloc_val_symbol();
            // L0 symbolic finiteness & predicate check (handles `is_finite(self)` / `FiniteFloat`!)
            {
                let mut fenv = env.clone();
                fenv.remove_var_and_fields(&val_sym);
                if let Some(sk) = val_fscalar {
                    fenv.float_precisions.insert(val_sym.clone(), sk);
                }
                if expr_is_finite {
                    fenv.finite_floats.insert(val_sym.clone());
                }
                if taut_prove::l0::expr_var_name(expr, None)
                    .is_some_and(|v| env.nonzero_floats.contains(&v))
                {
                    fenv.nonzero_floats.insert(val_sym.clone());
                }
                if let Some((lo, hi)) = env.eval_abs_float_with_prec(expr, None, val_fscalar) {
                    fenv.floats.insert(val_sym.clone(), (lo, hi));
                }
                if fenv.check_predicate(effective_pred, Some(&val_sym)) == L0Result::Proved {
                    let ob = format!("{} satisfies float refinement `{}`", context, name);
                    if let Some((flo, fhi)) = env.eval_abs_float_with_prec(expr, None, val_fscalar) {
                        if flo.is_finite() && fhi.is_finite() && flo <= fhi {
                            let lo_i = (flo.clamp(-1e12, 1e12) * 1000.0).floor() as i64;
                            let hi_i = (fhi.clamp(-1e12, 1e12) * 1000.0).ceil() as i64;
                            let req_lo = if flo >= 0.0 { Some(0) } else { None };
                            let rule = taut_prove::proof_kernel::KernelRule::IntervalContains {
                                lo: lo_i,
                                hi: hi_i.max(lo_i),
                                req_lo,
                                req_hi: None,
                            };
                            if taut_prove::proof_kernel::verify_kernel_rule(&rule, None).is_ok() {
                                self.record_farkas_audit(ob.clone(), rule);
                            }
                        } else if flo.is_finite() && flo >= 0.0 {
                            let lo_i = (flo.clamp(-1e12, 1e12) * 1000.0).floor() as i128;
                            if let Some(rule) = Self::farkas_lower_bound_witness("fval", lo_i, 0) {
                                self.record_farkas_audit(ob.clone(), rule);
                            }
                        }
                    }
                    self.push_proof(
                        ObligationKind::Safety,
                        ObligationCategory::Precondition,
                        ProofTier::L0Fast,
                        span,
                        ob,
                    );
                    return;
                }
            }
            // L0 symbolic float interval check (strictly sound for convex predicates & finite intervals
            // computed in the expression's ACTUAL precision — `Float64` or `Float32`!)
            if matches!(val_fscalar, Some(ScalarKind::F64 | ScalarKind::F32)) {
                if let Some((lo, hi)) = env.eval_abs_float_with_prec(expr, None, val_fscalar) {
                    if lo.is_finite()
                        && hi.is_finite()
                        && lo <= hi
                        && check_float_interval_l0(effective_pred, lo, hi) == Some(true)
                    {
                        let ob = format!("{} satisfies float refinement `{}` (interval [{}, {}])", context, name, lo, hi);
                        let lo_i = (lo.clamp(-1e12, 1e12) * 1000.0).floor() as i64;
                        let hi_i = (hi.clamp(-1e12, 1e12) * 1000.0).ceil() as i64;
                        let req_lo = if lo >= 0.0 { Some(0) } else { None };
                        let rule = taut_prove::proof_kernel::KernelRule::IntervalContains {
                            lo: lo_i,
                            hi: hi_i.max(lo_i),
                            req_lo,
                            req_hi: None,
                        };
                        if taut_prove::proof_kernel::verify_kernel_rule(&rule, None).is_ok() {
                            self.record_farkas_audit(ob.clone(), rule);
                        }
                        self.push_proof(
                            ObligationKind::Safety,
                            ObligationCategory::Precondition,
                            ProofTier::L0Fast,
                            span,
                            ob,
                        );
                        return;
                    }
                }
            }
            // L1 Z3 IEEE-754 Floating-Point symbolic proof (`Float64`/`Float32`), with sound
            // Stage-1 dead-binding pruning (avoids bit-blasting unrelated `fp.div`/`fp.mul` locals)
            // and sound IEEE-754 RNE Real-abstraction fallback ONLY when `QF_FP` returns `Unknown`
            // on provably finite & bounded variables (never overriding a `Counterexample`!).
            let mut fail_note: String = "expression outside supported float SMT fragment".into();
            if self.expr_smt_encodable(expr) {
                let mut subst = BTreeMap::new();
                subst.insert("self".into(), val_sym.clone());
                let mut needed_vars = BTreeSet::new();
                collect_expr_var_refs(expr, &BTreeMap::new(), &mut needed_vars);
                collect_expr_var_refs(pred, &subst, &mut needed_vars);

                let run_float_smt = |prems: &[(Expr, BTreeMap<String, String>)]| -> Result<SmtOutcome, String> {
                    let mut q = self.new_smt_query();
                    self.declare_query_vars(&mut q, smt_int_vars);
                    match val_fsort {
                        crate::smt::SmtSort::Float32 => q.declare_f32(val_sym.clone()),
                        _ => q.declare_f64(val_sym.clone()),
                    }
                    for (p, s) in prems {
                        let _ = q.add_premise_expr(p, s);
                    }
                    q.add_binding_eq(&val_sym, expr, &BTreeMap::new())?;
                    q.set_goal_expr(pred, &subst)?;
                    Ok(q.solve())
                };

                // Stage 1 (strictly sound subset): keep only premises relevant to `needed_vars`
                // and drop dead `(__smt_bind_eq lhs rhs)` bindings for unrelated variables.
                let relevant_prems: Vec<(Expr, BTreeMap<String, String>)> = smt_premises
                    .iter()
                    .filter(|(p, s)| {
                        if let ExprKind::Call { callee, args } = &p.kind {
                            if matches!(&callee.kind, ExprKind::Ident(f) if f == "__smt_bind_eq")
                                && args.len() == 2
                            {
                                let mut lhs_vars = BTreeSet::new();
                                collect_expr_var_refs(&args[0].value, s, &mut lhs_vars);
                                return !lhs_vars.is_disjoint(&needed_vars);
                            }
                        }
                        let mut pvars = BTreeSet::new();
                        collect_expr_var_refs(p, s, &mut pvars);
                        !pvars.is_disjoint(&needed_vars)
                    })
                    .cloned()
                    .collect();

                let stage1_outcome = if relevant_prems.len() < smt_premises.len() {
                    run_float_smt(&relevant_prems)
                } else {
                    Err("skip".into())
                };
                if matches!(stage1_outcome, Ok(SmtOutcome::Proved)) {
                    self.push_proof(
                        ObligationKind::Safety,
                        ObligationCategory::Precondition,
                        ProofTier::L1Smt,
                        span,
                        format!("{} satisfies float refinement `{}`", context, name),
                    );
                    return;
                }

                // Stage 2: full premises (required before emitting Counterexample or Unknown!)
                match run_float_smt(smt_premises) {
                    Ok(SmtOutcome::Proved) => {
                        self.push_proof(
                            ObligationKind::Safety,
                            ObligationCategory::Precondition,
                            ProofTier::L1Smt,
                            span,
                            format!("{} satisfies float refinement `{}`", context, name),
                        );
                        return;
                    }
                    Ok(SmtOutcome::Counterexample(ce)) => {
                        let mut diag = Diagnostic {
                            code: "E0410".into(),
                            message: format!("{} may violate float refinement `{}`", context, name),
                            span,
                            notes: vec!["counterexample found by L1 SMT (Z3 IEEE-754)".into()],
                            counterexample: ce, counterexample_kind: None,
                        };
                        self.annotate_counterexample_diag(&mut diag, &[expr, effective_pred]);
                        self.acc.diagnostics.push(diag);
                        return;
                    }
                    Ok(SmtOutcome::Unknown(msg)) => {
                        if let Some(bounds) = self.collect_bounded_floats_for_expr(expr, env) {
                            if crate::smt::try_prove_bounded_ieee_real_abstraction(
                                expr,
                                effective_pred,
                                &subst,
                                &val_sym,
                                &bounds,
                                smt_premises,
                                &self.smt.smt_pure_fns,
                            ) {
                                self.push_proof(
                                    ObligationKind::Safety,
                                    ObligationCategory::Precondition,
                                    ProofTier::L1Smt,
                                    span,
                                    format!(
                                        "{} satisfies float refinement `{}`",
                                        context, name
                                    ),
                                );
                                return;
                            }
                        }
                        fail_note = msg;
                    }
                    Err(e) => {
                        fail_note = e;
                    }
                }
            }
            // Fail-Closed: never silently accept an unproved float refinement!
            self.acc.diagnostics.push(Diagnostic {
                code: "E0411".into(),
                message: format!(
                    "unproved float refinement `{}` for {} (Fail-Closed)",
                    name, context
                ),
                span,
                notes: vec![fail_note],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
            return;
        }

        // Record-level refinement alias fast path (e.g. `type Matrix[R, C] = Tensor2D where self.rows == R && self.cols == C`):
        // Supports `Ident(v)`, `RecordLit { fields }`, and `Call` (instantiating callee `ensures` & return refinement)!
        let pred_uses_self_field = expr_mentions_self_field(pred);
        if pred_uses_self_field {
            let mut extra_smt_premises: Vec<(Expr, BTreeMap<String, String>)> = Vec::new();
            let mut extra_smt_vars: BTreeSet<String> = BTreeSet::new();
            let (l0_res, l1_goal, l1_subst) = if let Some(crs) = self
                .fn_state.cur_call_ret_syms
                .get(&(expr.span.start, expr.span.end))
                .cloned()
            {
                let mut s = BTreeMap::new();
                s.insert("self".into(), crs.clone());
                (env.check_predicate(pred, Some(&crs)), pred.clone(), s)
            } else {
                match &expr.kind {
                ExprKind::Ident(vname) => {
                    let mut s = BTreeMap::new();
                    s.insert("self".into(), vname.clone());
                    (env.check_predicate(pred, Some(vname)), pred.clone(), s)
                }
                ExprKind::RecordLit { fields, .. } => {
                    let rewritten = substitute_self_fields_from_lit(pred, fields);
                    (env.check_predicate(&rewritten, None), rewritten, BTreeMap::new())
                }
                ExprKind::Call { callee, args } => {
                    let fd_opt = self
                        .fn_state.cur_resolved_calls
                        .get(&(expr.span.start, expr.span.end))
                        .cloned()
                        .or_else(|| match &callee.kind {
                            ExprKind::Ident(fnm) => self.defs.all_fns.get(fnm).cloned().or_else(|| {
                                if self.is_known_type_name(fnm) {
                                    self.resolve_assoc_method_sig(fnm, "new")
                                } else {
                                    None
                                }
                            }),
                            ExprKind::Field { target, field } => {
                                if let ExprKind::Ident(tname) = &target.kind {
                                    self.resolve_assoc_method_sig(tname, field)
                                } else {
                                    None
                                }
                            }
                            _ => None,
                        });
                    if let Some(fdecl) = fd_opt.filter(|fd| !self.is_in_same_rec_cycle(fd)) {
                        let mut call_env = env.clone();
                        let res_sym = "__call_res".to_string();
                        extra_smt_vars.insert(res_sym.clone());
                        if let Some(rt) = &fdecl.ret_ty {
                            self.assume_type_facts(
                                &res_sym,
                                rt,
                                &mut call_env,
                                &mut extra_smt_vars,
                                &mut extra_smt_premises,
                            );
                        }
                        if !fdecl.ensures.is_empty() {
                            if let Ok(resolved) = resolve_call_args(&fdecl.params, args, span) {
                                let mut map = BTreeMap::new();
                                map.insert(
                                    "result".to_string(),
                                    Expr { kind: ExprKind::Ident(res_sym.clone()), span , id: Default::default() },
                                );
                                for (p, ra) in fdecl.params.iter().zip(resolved.iter()) {
                                    map.insert(p.name.clone(), ra.arg.value.clone());
                                }
                                let fdecl_nc = non_callable_idents_from_fn_decl(&fdecl);
                                let caller_nc = non_callable_idents_from_type_map(var_types);
                                for ens in &fdecl.ensures {
                                    let inst = substitute_expr_idents_with_non_callable_env(
                                        ens,
                                        &map,
                                        &fdecl_nc,
                                        &caller_nc,
                                    );
                                    call_env.assume_expr(&inst, None);
                                    extra_smt_premises.push((inst, BTreeMap::new()));
                                }
                            }
                        }
                        let mut s = BTreeMap::new();
                        s.insert("self".into(), res_sym.clone());
                        (call_env.check_predicate(pred, Some(&res_sym)), pred.clone(), s)
                    } else {
                        (L0Result::Unknown, pred.clone(), BTreeMap::new())
                    }
                }
                _ => (L0Result::Unknown, pred.clone(), BTreeMap::new()),
            }
            };
            match l0_res {
                L0Result::Proved => {
                    let ob = format!("{} satisfies `{}`", context, name);
                    self.audit_l0_predicate_kernel(
                        &l1_goal,
                        l1_subst.get("self").map(|s| s.as_str()),
                        env,
                        smt_premises,
                        &ob,
                    );
                    self.push_proof(
                        ObligationKind::Safety,
                        ObligationCategory::Precondition,
                        ProofTier::L0Fast,
                        span,
                        ob,
                    );
                    return;
                }
                L0Result::Disproved(reason) => {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0410".into(),
                        message: format!("{} violates refinement type `{}`", context, name),
                        span,
                        notes: vec![reason],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                    return;
                }
                L0Result::Unknown => {
                    let mut q = self.new_smt_query();
                    self.declare_query_vars(&mut q, smt_int_vars);
                    for v in &extra_smt_vars {
                        if v != "_"
                            && !self.fn_state.cur_adt_vars.contains_key(v)
                            && !self.fn_state.cur_float_sorts.contains_key(v)
                            && !self.fn_state.cur_bool_vars.contains(v)
                        {
                            q.declare_int(v.clone());
                        }
                    }
                    for (p, s) in smt_premises.iter().chain(extra_smt_premises.iter()) {
                        let _ = q.add_premise_expr(p, s);
                    }
                    if let Err(e) = q.set_goal_expr(&l1_goal, &l1_subst) {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0411".into(),
                            message: format!("unproved refinement `{}` for {} (Fail-Closed)", name, context),
                            span,
                            notes: vec![e],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                        return;
                    }
                    if let Some(ce) = q.try_probe_counterexample() {
                        let mut diag = Diagnostic {
                            code: "E0410".into(),
                            message: format!("{} may violate refinement type `{}`", context, name),
                            span,
                            notes: vec!["concrete counterexample found by L0 verifier".into()],
                            counterexample: ce, counterexample_kind: None,
                        };
                        self.annotate_counterexample_diag(&mut diag, &[expr, &l1_goal]);
                        self.acc.diagnostics.push(diag);
                        return;
                    }
                    match q.solve() {
                        SmtOutcome::Proved => self.push_proof(
                            ObligationKind::Safety,
                            ObligationCategory::Precondition,
                            ProofTier::L1Smt,
                            span,
                            format!("{} satisfies `{}`", context, name),
                        ),
                        SmtOutcome::Counterexample(ce) => {
                            let mut diag = Diagnostic {
                                code: "E0410".into(),
                                message: format!("{} may violate refinement type `{}`", context, name),
                                span,
                                notes: vec!["counterexample found by L1 SMT (Z3)".into()],
                                counterexample: ce, counterexample_kind: None,
                            };
                            self.annotate_counterexample_diag(&mut diag, &[expr, &l1_goal]);
                            self.acc.diagnostics.push(diag);
                        }
                        SmtOutcome::Unknown(msg) => self.acc.diagnostics.push(Diagnostic {
                            code: "E0411".into(),
                            message: format!("unproved refinement `{}` for {} (Fail-Closed)", name, context),
                            span,
                            notes: vec![msg],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        }),
                    }
                    return;
                }
            }
        }

        let val_sym = self.alloc_val_symbol();
        let mut check_env = env.clone();
        check_env.remove_var_and_fields(&val_sym);
        let call_ret_opt = self
            .fn_state.cur_call_ret_syms
            .get(&(expr.span.start, expr.span.end))
            .cloned();
        if let Some(crs) = &call_ret_opt {
            check_env.rename_symbol(crs, &val_sym);
        } else {
            let abs = self.eval_checked_expr_abs_int(expr, env);
            check_env.set_int(val_sym.clone(), abs);
        }
        if let ExprKind::Ident(vname) = &expr.kind {
            let extra: Vec<String> = env
                .proved_calls
                .iter()
                .filter_map(|c| {
                    let pat = format!("({})", vname);
                    if c.ends_with(&pat) {
                        Some(format!("{}({})", &c[..c.len() - pat.len()], val_sym))
                    } else {
                        None
                    }
                })
                .collect();
            for e in extra {
                check_env.proved_calls.insert(e);
            }
        }

        match check_env.check_predicate(pred, Some(&val_sym)) {
            L0Result::Proved => {
                let ob = format!("{} satisfies `{}`", context, name);
                self.audit_l0_predicate_kernel(
                    pred,
                    Some(&val_sym),
                    &check_env,
                    smt_premises,
                    &ob,
                );
                self.push_proof(
                    ObligationKind::Safety,
                    ObligationCategory::Precondition,
                    ProofTier::L0Fast,
                    span,
                    ob,
                );
            }
            L0Result::Disproved(reason) => {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0410".into(),
                    message: format!("{} violates refinement type `{}`", context, name),
                    span,
                    notes: vec![reason],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
            L0Result::Unknown => {
                let mut q = self.new_smt_query();
                self.declare_query_vars(&mut q, smt_int_vars);
                q.declare_int(val_sym.clone());
                for (p, s) in smt_premises {
                    let _ = q.add_premise_expr(p, s);
                }
                if let Some(crs) = &call_ret_opt {
                    q.declare_int(crs.clone());
                    q.premises.push(format!("(= {} {})", val_sym, crs));
                } else if q.add_binding_eq(&val_sym, expr, &BTreeMap::new()).is_err() {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0411".into(),
                        message: format!("unproved refinement `{}` for {} (Fail-Closed)", name, context),
                        span,
                        notes: vec!["expression outside supported SMT fragment".into()],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                    return;
                }
                let mut subst = BTreeMap::new();
                subst.insert("self".into(), val_sym);
                if let Err(e) = q.set_goal_expr(pred, &subst) {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0411".into(),
                        message: format!("unproved refinement `{}` for {} (Fail-Closed)", name, context),
                        span,
                        notes: vec![e],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                    return;
                }
                if let Some(ce) = q.try_probe_counterexample() {
                    let mut diag = Diagnostic {
                        code: "E0410".into(),
                        message: format!("{} may violate refinement type `{}`", context, name),
                        span,
                        notes: vec!["concrete counterexample found by L0 verifier".into()],
                        counterexample: ce, counterexample_kind: None,
                    };
                    self.annotate_counterexample_diag(&mut diag, &[expr, pred]);
                    self.acc.diagnostics.push(diag);
                    return;
                }
                match q.solve() {
                    SmtOutcome::Proved => self.push_proof(
                        ObligationKind::Safety,
                        ObligationCategory::Precondition,
                        ProofTier::L1Smt,
                        span,
                        format!("{} satisfies `{}`", context, name),
                    ),
                    SmtOutcome::Counterexample(ce) => {
                        let mut diag = Diagnostic {
                            code: "E0410".into(),
                            message: format!("{} may violate refinement type `{}`", context, name),
                            span,
                            notes: vec!["counterexample found by L1 SMT (Z3)".into()],
                            counterexample: ce, counterexample_kind: None,
                        };
                        self.annotate_counterexample_diag(&mut diag, &[expr, pred]);
                        self.acc.diagnostics.push(diag);
                    }
                    SmtOutcome::Unknown(msg) => self.acc.diagnostics.push(Diagnostic {
                        code: "E0411".into(),
                        message: format!("unproved refinement `{}` for {} (Fail-Closed)", name, context),
                        span,
                        notes: vec![msg],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    }),
                }
            }
        }
    }

    pub(super) fn check_record_lit_expr(
        &mut self,
        name: &str,
        fields: &[(String, Expr)],
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        var_types: &BTreeMap<String, TypeExpr>,
        span: Span,
    ) {
        if let Some(rec) = self.defs.records.get(name).cloned() {
            let mut rsubst = BTreeMap::new();
            if !rec.type_params.is_empty() {
                fn unify_lit(
                    pat: &TypeExpr,
                    actual: &TypeExpr,
                    tps: &[String],
                    subst: &mut BTreeMap<String, TypeExpr>,
                ) {
                    match (pat, actual) {
                        (TypeExpr::Named { name, args, .. }, _)
                            if args.is_empty() && tps.contains(name) =>
                        {
                            if actual.display_name() != "Any" {
                                subst.entry(name.clone()).or_insert_with(|| actual.clone());
                            }
                        }
                        (
                            TypeExpr::Named { name: pn, args: pa, .. },
                            TypeExpr::Named { name: an, args: aa, .. },
                        ) if pn == an && pa.len() == aa.len() => {
                            for (x, y) in pa.iter().zip(aa.iter()) {
                                unify_lit(x, y, tps, subst);
                            }
                        }
                        _ => {}
                    }
                }
                for (fname, fval) in fields {
                    if let Some(fdecl) = rec.fields.iter().find(|f| f.name == *fname) {
                        let aty = self.infer_expr_type(fval, var_types);
                        unify_lit(&fdecl.ty, &aty, &rec.type_params, &mut rsubst);
                    }
                }
                for (tp, def) in &rec.type_param_defaults {
                    rsubst.entry(tp.clone()).or_insert_with(|| def.clone());
                }
            }
            // Check unknown & missing required fields + field type compatibility!
            let provided_names: BTreeSet<&str> =
                fields.iter().map(|(n, _)| n.as_str()).collect();
            let mut bf_width_failed: BTreeSet<String> = BTreeSet::new();
            for (fname, fval) in fields {
                if let Some(fdecl) = rec.fields.iter().find(|f| f.name == *fname) {
                    self.check_record_field_visible(&rec, fdecl, fval.span);
                    let expected_fty = if rsubst.is_empty() {
                        fdecl.ty.clone()
                    } else {
                        subst_type_expr(&fdecl.ty, &rsubst)
                    };
                    self.apply_expected_type_to_dot_variants(
                        fval,
                        Some(&expected_fty),
                        env,
                        smt_int_vars,
                        smt_premises,
                        var_types,
                    );
                    let actual_ty =
                        self.infer_expr_type_expected(fval, Some(&expected_fty), var_types);
                    if !self.is_reported_dot_variant_expr(fval)
                        && !self.types_compatible(&expected_fty, &actual_ty)
                    {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0205".into(),
                            message: format!(
                                "field `{}` of `{}` expects `{}`, found `{}`",
                                fname,
                                rec.name,
                                expected_fty.display_name(),
                                actual_ty.display_name()
                            ),
                            span: fval.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                        if fdecl.bit_width.is_some() {
                            bf_width_failed.insert(fname.clone());
                        }
                    } else if let Some(bw) = fdecl.bit_width {
                        if !self.is_bool_ty(&expected_fty) {
                            let abs = self.eval_checked_expr_abs_int(fval, env);
                            let wok = self.prove_bitfield_width_fit(
                                &rec.name,
                                fname,
                                bw,
                                &expected_fty,
                                fval,
                                abs,
                                env,
                                smt_int_vars,
                                smt_premises,
                                fval.span,
                            );
                            if !wok {
                                bf_width_failed.insert(fname.clone());
                            }
                        }
                    }
                } else {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0204".into(),
                        message: format!("unknown field `{}` in `{}` literal", fname, rec.name),
                        span: fval.span,
                        notes: vec![],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
            }
            for fdecl in &rec.fields {
                if !provided_names.contains(fdecl.name.as_str()) {
                    if let Some(def_expr) = &fdecl.default {
                        self.check_record_field_visible(&rec, fdecl, span);
                        if let Some(bw) = fdecl.bit_width
                            && !self.is_bool_ty(&fdecl.ty)
                        {
                            let expected_fty = if rsubst.is_empty() {
                                fdecl.ty.clone()
                            } else {
                                subst_type_expr(&fdecl.ty, &rsubst)
                            };
                            let abs = self.eval_checked_expr_abs_int(def_expr, env);
                            let wok = self.prove_bitfield_width_fit(
                                &rec.name,
                                &fdecl.name,
                                bw,
                                &expected_fty,
                                def_expr,
                                abs,
                                env,
                                smt_int_vars,
                                smt_premises,
                                def_expr.span,
                            );
                            if !wok {
                                bf_width_failed.insert(fdecl.name.clone());
                            }
                        }
                    } else {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0204".into(),
                            message: format!(
                                "missing required field `{}` in `{}` literal",
                                fdecl.name, rec.name
                            ),
                            span,
                            notes: vec![],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                }
            }
            self.check_record_construction(
                &rec,
                fields,
                &bf_width_failed,
                env,
                smt_int_vars,
                smt_premises,
                var_types,
                span,
            );
        } else if let Some(bf) = self.defs.bitfields.get(name).cloned() {
            self.check_bitfield_lit(
                &bf,
                fields,
                env,
                smt_int_vars,
                smt_premises,
                var_types,
                span,
            );
        } else if let Some(u) = self.defs.unions.get(name).cloned() {
            if fields.len() != 1 {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0204".into(),
                    message: format!(
                        "union `{}` literal must initialize exactly 1 field, found {}",
                        u.name,
                        fields.len()
                    ),
                    span,
                    notes: vec![],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
            for (fname, fval) in fields {
                if let Some(uf) = u.fields.iter().find(|f| f.name == *fname) {
                    let actual = self.infer_expr_type_expected(fval, Some(&uf.ty), var_types);
                    if !self.types_compatible(&uf.ty, &actual) {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0205".into(),
                            message: format!(
                                "union field `{}.{}` expects `{}`, found `{}`",
                                u.name,
                                fname,
                                uf.ty.display_name(),
                                actual.display_name()
                            ),
                            span: fval.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                } else {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0204".into(),
                        message: format!("unknown field `{}` in union `{}` literal", fname, u.name),
                        span: fval.span,
                        notes: vec![],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
            }
        }
    }
}
