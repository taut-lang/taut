//! Contract-bearing function types (`pure fn(x Int) Int requires ... ensures ...`)
//! Liskov behavioral subtyping (`E0504`) and indirect call-site contract verification.

use super::*;

impl CheckerCtx {
    /// Checks Liskov behavioral subtyping (`E0504`) when passing `arg_expr` to a target expecting
    /// `expected_ty` (if `expected_ty` resolves to a contract-bearing `TypeExpr::Fn`).
    ///
    /// Note: Lambda arguments (`ExprKind::Lambda`) verify their body directly against
    /// `expected_ty`'s contract inside `check_lambda` (which assumes `requires` and proves `ensures`).
    /// This method checks:
    ///   1. Named top-level functions (`ExprKind::Ident(fname)` -> `FnDecl`);
    ///   2. Function-typed local variables (`ExprKind::Ident(v)` -> `TypeExpr::Fn`);
    ///   3. Purity & `inout` parameter parity for all function values.
    #[inline(never)]
    pub(super) fn check_fn_arg_liskov_subsumption(
        &mut self,
        arg_expr: &Expr,
        expected_ty: &TypeExpr,
        var_types: &BTreeMap<String, TypeExpr>,
        context_label: &str,
        span: Span,
    ) {
        let TypeExpr::Fn {
            params: exp_params,
            ret: exp_ret,
            contract: exp_c_opt,
            ..
        } = self.resolve_base_type(expected_ty)
        else {
            return;
        };
        // Lambdas are verified directly in `check_lambda` (with `expected` passed in).
        if matches!(arg_expr.kind, ExprKind::Lambda { .. }) {
            return;
        }
        let ExprKind::Ident(name) = &arg_expr.kind else {
            return;
        };
        let exp_c = match exp_c_opt {
            Some(c) if !c.is_empty() => c,
            _ => {
                // Even when the expected function type carries no explicit contract (`requires true`),
                // passing a function value that requires a non-trivial precondition violates Liskov
                // contravariance (`true ==> act_requires`) and would bypass precondition verification.
                let has_act_reqs = if let Some(vty) = var_types.get(name) {
                    matches!(
                        self.resolve_base_type(vty),
                        TypeExpr::Fn { contract: Some(ref ac), .. } if !ac.requires.is_empty()
                    )
                } else {
                    self.defs
                        .all_fns
                        .get(name)
                        .is_some_and(|fd| !fd.requires.is_empty())
                };
                if !has_act_reqs {
                    return;
                }
                Box::new(FnTypeContract {
                    is_pure: false,
                    param_names: vec![None; exp_params.len()],
                    param_inout: vec![false; exp_params.len()],
                    requires: Vec::new(),
                    ensures: Vec::new(),
                })
            }
        };

        // Case 1: Function-typed local variable / parameter (`g: pure fn(...) requires ... ensures ...`).
        if let Some(vty) = var_types.get(name).cloned() {
            if let TypeExpr::Fn {
                params: act_params,
                ret: act_ret,
                contract: act_c,
                ..
            } = self.resolve_base_type(&vty)
            {
                let ac = act_c.as_deref();
                let act_is_pure = ac.is_some_and(|c| c.is_pure);
                if exp_c.is_pure && !act_is_pure {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0504".into(),
                        message: format!(
                            "Liskov purity violation for {}: expected `pure fn`, found non-pure `{}`",
                            context_label,
                            vty.display_name()
                        ),
                        span,
                        notes: vec!["annotate the function value type with `pure fn(...)`".into()],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
                for i in 0..act_params.len() {
                    let exp_io = exp_c.param_inout.get(i).copied().unwrap_or(false);
                    let act_io = ac
                        .and_then(|c| c.param_inout.get(i).copied())
                        .unwrap_or(false);
                    if exp_io != act_io {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0205".into(),
                            message: format!(
                                "`inout` mismatch for {} passing `{}`: parameter {} expected `inout={}`, found `inout={}`",
                                context_label, name, i, exp_io, act_io
                            ),
                            span,
                            notes: vec![],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                }
                let act_names: Vec<String> = (0..act_params.len())
                    .map(|i| {
                        ac.and_then(|c| c.param_names.get(i).and_then(|n| n.clone()))
                            .unwrap_or_else(|| format!("__fn_p{}", i))
                    })
                    .collect();
                let act_reqs = ac.map(|c| c.requires.clone()).unwrap_or_default();
                let act_enss = ac.map(|c| c.ensures.clone()).unwrap_or_default();
                self.check_fn_contract_liskov_pair(
                    &exp_params,
                    exp_ret.as_deref(),
                    &exp_c,
                    &act_params,
                    act_ret.as_deref(),
                    &act_names,
                    &act_reqs,
                    &act_enss,
                    None,
                    context_label,
                    span,
                );
            }
            return;
        }

        // Case 2: Named top-level function (`self.defs.all_fns.get(name)`).
        let Some(fdecl) = self.defs.all_fns.get(name).cloned() else {
            return;
        };
        let act_is_pure = fdecl.is_pure || self.defs.inferred_pure_fns.contains(name);
        if exp_c.is_pure && !act_is_pure {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0504".into(),
                message: format!(
                    "Liskov purity violation for {}: expected `pure fn`, but `{}` is not pure",
                    context_label, name
                ),
                span,
                notes: vec![format!("mark `{}` as `pure fn` to satisfy the `pure fn` parameter contract", name)],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }
        // Check `inout` parameter parity.
        for (i, fp) in fdecl.params.iter().enumerate() {
            let exp_io = exp_c.param_inout.get(i).copied().unwrap_or(false);
            if exp_io != fp.is_inout {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0205".into(),
                    message: format!(
                        "`inout` mismatch for {} passing `{}`: parameter {} expected `inout={}`, found `inout={}`",
                        context_label, name, i, exp_io, fp.is_inout
                    ),
                    span,
                    notes: vec![],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
        }
        let act_params: Vec<TypeExpr> = fdecl.params.iter().map(|p| p.ty.clone()).collect();
        let act_names: Vec<String> = fdecl.params.iter().map(|p| p.name.clone()).collect();
        // Also pull pure body tail expression when `fdecl` is a non-recursive pure fn with no `inout` params
        // so `pure fn inc(x Int) Int { x + 1 }` satisfies `ensures result >= 0` under `requires x >= 0`!
        let has_inout = fdecl.params.iter().any(|p| p.is_inout);
        let pure_body = if act_is_pure && !has_inout && !self.defs.recursive_sccs.contains_key(name)
        {
            self.defs
                .pure_fns
                .get(name)
                .and_then(|pf| pf.body.tail.as_deref().cloned().filter(|_| pf.body.stmts.is_empty()))
        } else {
            None
        };
        self.check_fn_contract_liskov_pair(
            &exp_params,
            exp_ret.as_deref(),
            &exp_c,
            &act_params,
            fdecl.ret_ty.as_ref(),
            &act_names,
            &fdecl.requires,
            &fdecl.ensures,
            pure_body.as_ref(),
            context_label,
            span,
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn check_fn_contract_liskov_pair(
        &mut self,
        exp_params: &[TypeExpr],
        exp_ret: Option<&TypeExpr>,
        exp_c: &FnTypeContract,
        act_params: &[TypeExpr],
        act_ret: Option<&TypeExpr>,
        act_names: &[String],
        act_reqs: &[Expr],
        act_enss: &[Expr],
        pure_tail_body: Option<&Expr>,
        context_label: &str,
        span: Span,
    ) {
        if exp_params.len() != act_params.len() {
            return;
        }
        // Alpha-rename `exp_c.requires` and `exp_c.ensures` from `exp_c.param_names` to `act_names`.
        let renamed_exp_reqs = Self::alpha_rename_fn_type_clauses(
            &exp_c.requires,
            &exp_c.param_names,
            act_names,
        );
        let renamed_exp_enss = Self::alpha_rename_fn_type_clauses(
            &exp_c.ensures,
            &exp_c.param_names,
            act_names,
        );

        // 1. Contravariant parameter refinements (`exp_param <: act_param`).
        for (i, (ep, ap)) in exp_params.iter().zip(act_params.iter()).enumerate() {
            if self.types_compatible(ep, ap)
                && self.resolve_alias_predicate(ap).is_some()
                && !matches!(self.eval_type_subsumption(ep, ap), CastVerdict::Infallible)
            {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0504".into(),
                    message: format!(
                        "Liskov parameter refinement violation for {}: parameter `{}` narrows `{}` to `{}`",
                        context_label,
                        act_names.get(i).map(|s| s.as_str()).unwrap_or("_"),
                        ep.display_name(),
                        ap.display_name()
                    ),
                    span,
                    notes: vec!["function parameter types must be contravariant (`E0504`)".into()],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
        }

        // Build verification environment assuming `exp_params` types and `renamed_exp_reqs`.
        let pre_kinds = self.snapshot_lexical_kind_maps();
        let mut env = L0Env {
            pure_fns: self.defs.pure_fns.clone(),
            pure_fn_overloads: self.defs.pure_fn_overloads.clone(),
            type_aliases: self.defs.type_aliases.clone(),
            overridden_distinct_ctors: self.defs.overridden_distinct_ctors.clone(),
            ..Default::default()
        };
        let mut smt_int_vars = BTreeSet::new();
        let mut smt_premises = Vec::new();
        for (i, ep) in exp_params.iter().enumerate() {
            if let Some(pname) = act_names.get(i) {
                self.assume_type_facts(pname, ep, &mut env, &mut smt_int_vars, &mut smt_premises);
            }
        }
        for req in &renamed_exp_reqs {
            env.assume_expr(req, None);
            env.assume_float_expr(req, None);
            if self.expr_smt_encodable(req) {
                smt_premises.push((req.clone(), BTreeMap::new()));
            }
        }

        // 2. Contravariant preconditions: `exp_requires ==> act_requires` (`E0504`).
        for act_req in act_reqs {
            self.check_predicate_obligation(
                act_req,
                None,
                &mut env,
                &mut smt_int_vars,
                &mut smt_premises,
                &format!("Liskov precondition contravariance for {}", context_label),
                "E0504",
                "E0504",
                span,
            );
        }

        // 3. Covariant postconditions: `pre_state(exp_requires) ∧ act_ensures (∧ result == pure_body) ==> exp_ensures` (`E0504`).
        //    CRITICAL SOUNDNESS: for any `inout` parameter `p`, pre-state facts MUST be separated
        //    from post-state `p` (rewritten to `old(p)` / havoced in post-state) so an `inout`
        //    implementation cannot inherit `requires p >= 0` onto its mutated post-state `p`!
        if !renamed_exp_enss.is_empty() {
            let inout_names: BTreeSet<String> = act_names
                .iter()
                .enumerate()
                .filter(|(i, _)| exp_c.param_inout.get(*i).copied().unwrap_or(false))
                .map(|(_, n)| n.clone())
                .collect();
            let (mut post_env, mut post_smt_vars, mut post_premises) = if inout_names.is_empty() {
                (env, smt_int_vars, smt_premises)
            } else {
                let mut pe = L0Env {
                    pure_fns: self.defs.pure_fns.clone(),
                    pure_fn_overloads: self.defs.pure_fn_overloads.clone(),
                    type_aliases: self.defs.type_aliases.clone(),
                    overridden_distinct_ctors: self.defs.overridden_distinct_ctors.clone(),
                    ..Default::default()
                };
                let mut pvars = BTreeSet::new();
                let mut pprems = Vec::new();
                for (i, ep) in exp_params.iter().enumerate() {
                    if let Some(pname) = act_names.get(i) {
                        // Post-state type facts (no pre-state `requires` value constraints on `inout` params!)
                        self.assume_type_facts(pname, ep, &mut pe, &mut pvars, &mut pprems);
                        if inout_names.contains(pname) {
                            let old_k = format!("old__{}", pname);
                            self.assume_type_facts(&old_k, ep, &mut pe, &mut pvars, &mut pprems);
                            if let TypeExpr::Named { name: rname, .. } = self.resolve_base_type(ep)
                                && let Some(rec) = self.defs.records.get(&rname).cloned()
                            {
                                for fld in &rec.fields {
                                    let ok = format!("old__{}__{}", pname, fld.name);
                                    self.assume_type_facts(&ok, &fld.ty, &mut pe, &mut pvars, &mut pprems);
                                }
                            }
                        }
                    }
                }
                for req in &renamed_exp_reqs {
                    let pre_req = Self::wrap_inout_idents_with_old(req, &inout_names);
                    pe.assume_expr(&pre_req, None);
                    pe.assume_float_expr(&pre_req, None);
                    if self.expr_smt_encodable(&pre_req) {
                        pprems.push((pre_req, BTreeMap::new()));
                    }
                }
                (pe, pvars, pprems)
            };

            if let Some(rt) = act_ret.or(exp_ret) {
                self.assume_type_facts("result", rt, &mut post_env, &mut post_smt_vars, &mut post_premises);
            }
            if inout_names.is_empty()
                && let Some(body_expr) = pure_tail_body
            {
                let is_float_body = post_env.expr_is_float(body_expr, None);
                let abs = post_env.eval_abs_int(body_expr, None);
                if abs.interval != Interval::TOP {
                    post_env.set_int("result", abs);
                }
                if !is_float_body {
                    let eq_expr = Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(Expr {
                                kind: ExprKind::Ident("result".into()),
                                span,
                                id: Default::default(),
                            }),
                            right: Box::new(body_expr.clone()),
                        },
                        span,
                        id: Default::default(),
                    };
                    post_env.assume_expr(&eq_expr, None);
                } else {
                    if let Some(sk) = post_env.expr_float_scalar(body_expr, None) {
                        post_env.float_precisions.insert("result".into(), sk);
                        if post_env.eval_is_finite_with_prec(body_expr, None, Some(sk)) {
                            post_env.finite_floats.insert("result".into());
                        }
                        if let Some((lo, hi)) = post_env.eval_abs_float_with_prec(body_expr, None, Some(sk)) {
                            post_env.floats.insert("result".into(), (lo, hi));
                        }
                    }
                    if let Some(v) = expr_simple_path(body_expr)
                        && post_env.non_nan_floats.contains(&v)
                    {
                        post_env.non_nan_floats.insert("result".into());
                    }
                }
                if self.expr_smt_encodable(body_expr) {
                    post_premises.push((
                        Self::make_bind_eq("result".into(), body_expr.clone(), span),
                        BTreeMap::new(),
                    ));
                }
            }
            for ens in act_enss {
                post_env.assume_expr(ens, None);
                post_env.assume_float_expr(ens, None);
                if self.expr_smt_encodable(ens) {
                    post_premises.push((ens.clone(), BTreeMap::new()));
                }
            }
            for exp_ens in &renamed_exp_enss {
                self.check_predicate_obligation(
                    exp_ens,
                    None,
                    &mut post_env,
                    &mut post_smt_vars,
                    &mut post_premises,
                    &format!("Liskov postcondition covariance for {}", context_label),
                    "E0504",
                    "E0504",
                    span,
                );
            }
        }
        self.restore_lexical_kind_maps(pre_kinds, false);
    }

    /// Rewrites pre-state occurrences of `inout` parameter identifiers (and their direct field
    /// accesses `p.f`) into `ExprKind::Old(...)` so pre-state `requires` never pollutes post-state.
    fn wrap_inout_idents_with_old(expr: &Expr, inout_names: &BTreeSet<String>) -> Expr {
        let sp = expr.span;
        let kind = match &expr.kind {
            ExprKind::Old(_) => return expr.clone(),
            ExprKind::Ident(s) if inout_names.contains(s) => ExprKind::Old(Box::new(expr.clone())),
            ExprKind::Field { target, field }
                if matches!(&target.kind, ExprKind::Ident(s) if inout_names.contains(s)) =>
            {
                let _ = field;
                ExprKind::Old(Box::new(expr.clone()))
            }
            ExprKind::Field { target, field } => ExprKind::Field {
                target: Box::new(Self::wrap_inout_idents_with_old(target, inout_names)),
                field: field.clone(),
            },
            ExprKind::Binary { op, left, right } => ExprKind::Binary {
                op: *op,
                left: Box::new(Self::wrap_inout_idents_with_old(left, inout_names)),
                right: Box::new(Self::wrap_inout_idents_with_old(right, inout_names)),
            },
            ExprKind::Unary { op, expr: e } => ExprKind::Unary {
                op: *op,
                expr: Box::new(Self::wrap_inout_idents_with_old(e, inout_names)),
            },
            ExprKind::Call { callee, args } => ExprKind::Call {
                callee: Box::new(Self::wrap_inout_idents_with_old(callee, inout_names)),
                args: args
                    .iter()
                    .map(|a| CallArg {
                        name: a.name.clone(),
                        value: Self::wrap_inout_idents_with_old(&a.value, inout_names),
                    })
                    .collect(),
            },
            ExprKind::Index { target, index } => ExprKind::Index {
                target: Box::new(Self::wrap_inout_idents_with_old(target, inout_names)),
                index: Box::new(Self::wrap_inout_idents_with_old(index, inout_names)),
            },
            ExprKind::TupleIndex { target, index } => ExprKind::TupleIndex {
                target: Box::new(Self::wrap_inout_idents_with_old(target, inout_names)),
                index: *index,
            },
            ExprKind::Cast { expr: e, ty, mode } => ExprKind::Cast {
                expr: Box::new(Self::wrap_inout_idents_with_old(e, inout_names)),
                ty: ty.clone(),
                mode: *mode,
            },
            ExprKind::Tuple(es) => ExprKind::Tuple(
                es.iter()
                    .map(|e| Self::wrap_inout_idents_with_old(e, inout_names))
                    .collect(),
            ),
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => ExprKind::If {
                cond: Box::new(Self::wrap_inout_idents_with_old(cond, inout_names)),
                then_block: Block {
                    stmts: then_block.stmts.clone(),
                    tail: then_block
                        .tail
                        .as_deref()
                        .map(|t| Box::new(Self::wrap_inout_idents_with_old(t, inout_names))),
                    span: then_block.span,
                },
                else_branch: else_branch
                    .as_deref()
                    .map(|e| Box::new(Self::wrap_inout_idents_with_old(e, inout_names))),
            },
            ExprKind::Quantifier {
                is_forall,
                var,
                var_ty,
                triggers,
                lo,
                hi,
                body,
            } => {
                let mut inner_io = inout_names.clone();
                inner_io.remove(var);
                ExprKind::Quantifier {
                    is_forall: *is_forall,
                    var: var.clone(),
                    var_ty: var_ty.clone(),
                    triggers: triggers
                        .iter()
                        .map(|t| Self::wrap_inout_idents_with_old(t, &inner_io))
                        .collect(),
                    lo: Box::new(Self::wrap_inout_idents_with_old(lo, inout_names)),
                    hi: Box::new(Self::wrap_inout_idents_with_old(hi, inout_names)),
                    body: Box::new(Self::wrap_inout_idents_with_old(body, &inner_io)),
                }
            }
            other => other.clone(),
        };
        Expr {
            kind,
            span: sp,
            id: expr.id,
        }
    }

    pub(super) fn alpha_rename_fn_type_clauses(
        clauses: &[Expr],
        from_names: &[Option<String>],
        to_names: &[String],
    ) -> Vec<Expr> {
        let mut out = clauses.to_vec();
        let renames: Vec<(String, String)> = from_names
            .iter()
            .zip(to_names.iter())
            .filter_map(|(old_opt, new_n)| {
                let old_n = old_opt.as_ref()?;
                if old_n != new_n && new_n != "_" {
                    Some((old_n.clone(), new_n.clone()))
                } else {
                    None
                }
            })
            .collect();
        if renames.is_empty() {
            return out;
        }
        for (idx, (old_n, _)) in renames.iter().enumerate() {
            let tmp = format!("__fn_liskov_p{}", idx);
            for e in &mut out {
                rename_ident_in_expr(e, old_n, &tmp);
            }
        }
        for (idx, (_, new_n)) in renames.iter().enumerate() {
            let tmp = format!("__fn_liskov_p{}", idx);
            for e in &mut out {
                rename_ident_in_expr(e, &tmp, new_n);
            }
        }
        out
    }

    /// Checks an indirect call `f(args...)` where `f` has a `TypeExpr::Fn` (optionally carrying
    /// `FnTypeContract` `requires`, `ensures`, and `inout` parameter flags).
    /// Verifies argument types, `inout` mutability, and `requires`, then injects `ensures`
    /// into both L0 (`env`) and L1 (`smt_premises`) via `apply_call_postconditions`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_indirect_fn_call_with_contract(
        &mut self,
        label: &str,
        expected_params: &[TypeExpr],
        expected_ret: Option<&TypeExpr>,
        contract: Option<&FnTypeContract>,
        args: &[CallArg],
        cur_fn: &FnDecl,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
        mutable_vars: &BTreeSet<String>,
        active_mutate: &Option<String>,
        span: Span,
    ) {
        let Some(c) = contract.filter(|c| !c.is_empty()) else {
            self.check_indirect_fn_call(
                label,
                expected_params,
                args,
                env,
                smt_int_vars,
                smt_premises,
                var_types,
                span,
            );
            return;
        };
        // Synthesize an authoritative `FnDecl` signature from the contract-bearing `TypeExpr::Fn`
        // so `check_direct_fn_call` enforces arity, param types, `inout` mutability/exclusivity,
        // `requires` (`E0440`/`E0441`), AND injects `ensures` into L0 + L1-SMT!
        let synth_params: Vec<ParamDecl> = expected_params
            .iter()
            .enumerate()
            .map(|(i, pty)| {
                let pname = c
                    .param_names
                    .get(i)
                    .and_then(|n| n.clone())
                    .unwrap_or_else(|| format!("__arg{}", i));
                let is_inout = c.param_inout.get(i).copied().unwrap_or(false);
                ParamDecl {
                    is_inout,
                    is_comptime: false,
                    is_variadic: false,
                    name: pname,
                    ty: pty.clone(),
                    predicate: None,
                    default: None,
                    span: pty.span(),
                }
            })
            .collect();
        let synth_decl = FnDecl {
            attrs: Vec::new(),
            is_pub: true,
            is_pub_pkg: false,
            is_pure: c.is_pure,
            is_async: false,
            is_test: false,
            is_unsafe: false,
            is_comptime: false,
            is_ghost: false,
            name: label.to_string(),
            type_params: Vec::new(),
            type_param_bounds: BTreeMap::new(),
            type_param_where: BTreeMap::new(),
            params: synth_params,
            ret_ty: expected_ret.cloned(),
            effects: Vec::new(),
            requires: c.requires.clone(),
            ensures: c.ensures.clone(),
            decreases: Vec::new(),
            body: Block {
                stmts: Vec::new(),
                tail: None,
                span,
            },
            span,
        };
        self.check_direct_fn_call(
            label,
            &synth_decl,
            args,
            cur_fn,
            env,
            smt_int_vars,
            smt_premises,
            var_types,
            mutable_vars,
            active_mutate,
            span,
        );
    }

    /// Checks `From.from` / `TryFrom.try_from` preconditions and records postcondition facts
    /// when a conversion is resolved on `ExprKind::Cast` / `ExprKind::TryCast` / `ExprKind::Try`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_conversion_fn_contract(
        &mut self,
        conv_fn: &FnDecl,
        conv_label: &str,
        arg_expr: Option<&Expr>,
        arg_ty: &TypeExpr,
        cur_fn: &FnDecl,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
        span: Span,
    ) {
        if cur_fn.is_pure && !conv_fn.is_pure && !self.defs.inferred_pure_fns.contains(&conv_fn.name) {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0601".into(),
                message: format!(
                    "pure function `{}` cannot invoke impure conversion `{}`",
                    cur_fn.name, conv_label
                ),
                span,
                notes: vec![format!("mark `{}` as `pure fn`", conv_label)],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }
        if conv_fn.requires.is_empty() && conv_fn.ensures.is_empty() {
            return;
        }
        let pname = conv_fn
            .params
            .first()
            .map(|p| p.name.clone())
            .unwrap_or_else(|| "val".into());
        if let Some(aexpr) = arg_expr {
            let mut param_arg_map = BTreeMap::new();
            param_arg_map.insert(pname.clone(), self.replace_call_ret_syms(aexpr));
            let mdecl_nc = non_callable_idents_from_params(&conv_fn.params);
            let caller_nc = non_callable_idents_from_type_map(var_types);
            for req in &conv_fn.requires {
                let inst = substitute_expr_idents_with_non_callable_env(
                    req,
                    &param_arg_map,
                    &mdecl_nc,
                    &caller_nc,
                );
                self.check_predicate_obligation(
                    &inst,
                    None,
                    env,
                    smt_int_vars,
                    smt_premises,
                    &format!("precondition `requires` of `{}`", conv_label),
                    "E0440",
                    "E0441",
                    span,
                );
            }
            if !conv_fn.ensures.is_empty() {
                let empty_io = BTreeSet::new();
                self.apply_call_postconditions(
                    conv_label,
                    conv_fn,
                    conv_fn.ret_ty.as_ref(),
                    true,
                    &empty_io,
                    &[],
                    &param_arg_map,
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
                    span,
                );
            }
        } else if !conv_fn.requires.is_empty() {
            // Symbolic `Err(e)` payload from `?`: verify `conv_fn.requires` in a COMPLETELY
            // ISOLATED environment with a guaranteed-fresh symbolic variable so unrelated caller
            // locals (e.g. a caller variable also named `val` or `e`) can NEVER pollute the proof!
            let pre_kinds = self.snapshot_lexical_kind_maps();
            let mut err_env = L0Env {
                pure_fns: self.defs.pure_fns.clone(),
                pure_fn_overloads: self.defs.pure_fn_overloads.clone(),
                type_aliases: self.defs.type_aliases.clone(),
                overridden_distinct_ctors: self.defs.overridden_distinct_ctors.clone(),
                ..Default::default()
            };
            let mut err_smt_vars = BTreeSet::new();
            let mut err_premises = Vec::new();
            let fresh_err = self.fresh_internal_name("__try_err");
            self.assume_type_facts(
                &fresh_err,
                arg_ty,
                &mut err_env,
                &mut err_smt_vars,
                &mut err_premises,
            );
            for req in &conv_fn.requires {
                let mut inst_req = req.clone();
                if pname != fresh_err {
                    rename_ident_in_expr(&mut inst_req, &pname, &fresh_err);
                }
                self.check_predicate_obligation(
                    &inst_req,
                    None,
                    &mut err_env,
                    &mut err_smt_vars,
                    &mut err_premises,
                    &format!("precondition `requires` of `{}`", conv_label),
                    "E0440",
                    "E0441",
                    span,
                );
            }
            self.restore_lexical_kind_maps(pre_kinds, false);
        }
    }
}
