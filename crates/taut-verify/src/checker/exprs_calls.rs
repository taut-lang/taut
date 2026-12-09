use super::*;

impl CheckerCtx {
    pub(super) fn canonicalize_call_args(
        &mut self,
        kind_word: &str,
        label: &str,
        params: &[ParamDecl],
        args: &[CallArg],
        span: Span,
    ) -> (Vec<Option<ResolvedCallArg>>, bool) {
        match resolve_call_args(params, args, span) {
            Ok(resolved) => (resolved.into_iter().map(Some).collect(), true),
            Err(errs) => {
                for e in errs {
                    let (msg, err_span) = match e {
                        CallArgError::PositionalAfterNamed { span: s } => (
                            format!(
                                "positional argument cannot follow named argument in call to `{}`",
                                label
                            ),
                            s,
                        ),
                        CallArgError::UnknownNamed { name, span: s } => (
                            format!(
                                "unknown named argument `{}` for {} `{}`",
                                name, kind_word, label
                            ),
                            s,
                        ),
                        CallArgError::DuplicateArg { name, span: s } => (
                            format!(
                                "duplicate argument `{}` for {} `{}`",
                                name, kind_word, label
                            ),
                            s,
                        ),
                        CallArgError::TooManyPositional {
                            expected_min,
                            expected_max,
                            found,
                            span: s,
                        } => {
                            if expected_min == expected_max {
                                (
                                    format!(
                                        "{} `{}` expects {} argument(s), found {}",
                                        kind_word, label, expected_max, found
                                    ),
                                    s,
                                )
                            } else {
                                (
                                    format!(
                                        "{} `{}` expects at most {} argument(s), found {}",
                                        kind_word, label, expected_max, found
                                    ),
                                    s,
                                )
                            }
                        }
                        CallArgError::MissingRequired {
                            missing,
                            expected_min,
                            expected_max,
                            found,
                            span: s,
                        } => {
                            if expected_min == expected_max {
                                (
                                    format!(
                                        "{} `{}` expects {} argument(s), found {}",
                                        kind_word, label, expected_min, found
                                    ),
                                    s,
                                )
                            } else if expected_max == usize::MAX {
                                (
                                    format!(
                                        "{} `{}` missing required argument(s) `{}` (expects at least {} argument(s), found {})",
                                        kind_word,
                                        label,
                                        missing.join("`, `"),
                                        expected_min,
                                        found
                                    ),
                                    s,
                                )
                            } else {
                                (
                                    format!(
                                        "{} `{}` missing required argument(s) `{}` (expects {}-{} argument(s), found {})",
                                        kind_word,
                                        label,
                                        missing.join("`, `"),
                                        expected_min,
                                        expected_max,
                                        found
                                    ),
                                    s,
                                )
                            }
                        }
                    };
                    self.diagnostics.push(Diagnostic {
                        code: "E0202".into(),
                        message: msg,
                        span: err_span,
                        notes: vec![],
                        counterexample: BTreeMap::new(),
                    });
                }
                (resolve_call_args_best_effort(params, args), false)
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_method_call_contract(
        &mut self,
        label: &str,
        mdecl: &FnDecl,
        recv: Option<&Expr>,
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
        if label == "TaskScope.spawn"
            || label == "AsyncScope.spawn_async"
            || ((label.ends_with(".spawn") || label.ends_with(".spawn_async"))
                && mdecl.params.get(1).is_some_and(|p| {
                    matches!(self.resolve_base_type(&p.ty), TypeExpr::Fn { .. })
                }))
        {
            if let Some(arg0) = args.first() {
                self.check_spawn_closure_send(&arg0.value, label, var_types);
            }
        }
        if mdecl.is_unsafe && !self.in_unsafe {
            self.diagnostics.push(Diagnostic {
                code: "E0800".into(),
                message: format!(
                    "calling unsafe method `{}` requires an `unsafe` block",
                    label
                ),
                span,
                notes: vec!["wrap unsafe calls in `unsafe { ... }`".into()],
                counterexample: BTreeMap::new(),
            });
        }
        if cur_fn.is_pure && !mdecl.is_pure {
            self.diagnostics.push(Diagnostic {
                code: "E0610".into(),
                message: format!(
                    "purity violation: `pure fn {}` cannot call non-pure method `{}`",
                    cur_fn.name, label
                ),
                span,
                notes: vec![],
                counterexample: BTreeMap::new(),
            });
        }
        if cur_fn.attrs.iter().any(|a| a.name == "mem.no_heap")
            && !mdecl.attrs.iter().any(|a| a.name == "mem.no_heap")
        {
            self.diagnostics.push(Diagnostic {
                code: "E0701".into(),
                message: format!(
                    "`@mem.no_heap` contract violated in `{}`: method `{}` is not `@mem.no_heap`",
                    cur_fn.name, label
                ),
                span,
                notes: vec![],
                counterexample: BTreeMap::new(),
            });
        }

        let has_self = recv.is_some() && mdecl.params.first().is_some_and(|p| p.name == "self");
        let explicit_params = if has_self {
            &mdecl.params[1..]
        } else {
            &mdecl.params[..]
        };

        if has_self {
            if let Some(r_expr) = recv {
                // Universal Unsealed-Record Escape Chokepoint: calling ANY method on `self` / `s`
                // while it is unsealed inside `mutate` / `inout self` must prove its `where`
                // invariant holds at the call point (prevents calling `self.check_sum()` while
                // `self.where` is broken!).
                self.check_unsealed_record_escape(
                    r_expr,
                    active_mutate,
                    var_types,
                    env,
                    smt_int_vars,
                    smt_premises,
                    &format!("method receiver of `{}`", label),
                    r_expr.span,
                );
                if mdecl.params[0].is_inout {
                    let root_var = super::expr_root_ident(r_expr);
                    if let Some(v) = root_var {
                        if !mutable_vars.contains(v) && var_types.contains_key(v) {
                            self.diagnostics.push(Diagnostic {
                                code: "E0203".into(),
                                message: format!(
                                    "cannot call `inout self` method `{}` on immutable binding `{}`",
                                    label, v
                                ),
                                span: r_expr.span,
                                notes: vec![format!("declare `{}` with `var` or `inout`", v)],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                }
            }
        }

        let (resolved_slots, arity_ok) =
            self.canonicalize_call_args("method", label, explicit_params, args, span);

        let mut param_arg_map: BTreeMap<String, Expr> = BTreeMap::new();
        let mut excl_inout_paths: Vec<(Vec<String>, Span, String)> = Vec::new();
        let mut excl_read_paths: Vec<(Vec<String>, Span, TypeExpr)> = Vec::new();
        let mut mutated_inout_targets: Vec<(String, TypeExpr)> = Vec::new();
        if let Some(r_expr) = recv {
            let eff_recv = if !matches!(r_expr.kind, ExprKind::Ident(_)) {
                self.cur_call_ret_syms
                    .get(&(r_expr.span.start, r_expr.span.end))
                    .map(|sym| Expr {
                        kind: ExprKind::Ident(sym.clone()),
                        span: r_expr.span,
                     id: Default::default() })
                    .unwrap_or_else(|| r_expr.clone())
            } else {
                r_expr.clone()
            };
            param_arg_map.insert("self".into(), eff_recv);
            if let Some(rp) = extract_access_path(r_expr) {
                if has_self && mdecl.params[0].is_inout {
                    excl_inout_paths.push((rp, r_expr.span, "self".into()));
                    if let Some(rpath) = expr_simple_path(r_expr) {
                        let rty = self.infer_expr_type(r_expr, var_types);
                        mutated_inout_targets.push((rpath, rty));
                    }
                } else {
                    let rty = self.infer_expr_type(r_expr, var_types);
                    excl_read_paths.push((rp, r_expr.span, rty));
                }
            }
        }
        for (p, opt_ra) in explicit_params.iter().zip(resolved_slots.iter()) {
            let Some(ra) = opt_ra else { continue; };
            let a = &ra.arg;
            let eff_arg = if !ra.is_default && !matches!(a.value.kind, ExprKind::Ident(_)) {
                self.cur_call_ret_syms
                    .get(&(a.value.span.start, a.value.span.end))
                    .map(|sym| Expr {
                        kind: ExprKind::Ident(sym.clone()),
                        span: a.value.span,
                     id: Default::default() })
                    .unwrap_or_else(|| a.value.clone())
            } else {
                a.value.clone()
            };
            param_arg_map.insert(p.name.clone(), eff_arg);
            if ra.is_default {
                self.check_expr_satisfies_type(
                    &a.value,
                    &p.ty,
                    env,
                    smt_int_vars,
                    smt_premises,
                    &format!("default argument `{}` of `{}`", p.name, label),
                    span,
                );
                if let Some(pred) = &p.predicate {
                    self.check_predicate_obligation(
                        pred,
                        Some(&a.value),
                        env,
                        smt_int_vars,
                        smt_premises,
                        &format!("parameter `{}` predicate of `{}`", p.name, label),
                        "E0440",
                        "E0441",
                        span,
                    );
                }
                continue;
            }
            let eff_pty = p.effective_type();
            if let ExprKind::Lambda { params, ret_ty, body } = &a.value.kind {
                self.check_lambda(params, ret_ty.as_ref(), body, Some(&eff_pty), var_types, a.value.span);
            }
            let actual_ty = self.infer_expr_type_expected(&a.value, Some(&eff_pty), var_types);
            if let Some(ap) = extract_access_path(&a.value) {
                if p.is_inout {
                    for (prev_p, _, prev_lbl) in &excl_inout_paths {
                        if access_paths_overlap(prev_p, &ap) {
                            self.diagnostics.push(Diagnostic {
                                code: "E0820".into(),
                                message: format!(
                                    "Law of Exclusivity violation in `{}`: `inout` parameter `{}` (`{}`) overlaps with `inout` `{}` (`{}`)",
                                    label,
                                    p.name,
                                    ap.join("."),
                                    prev_lbl,
                                    prev_p.join(".")
                                ),
                                span: a.value.span,
                                notes: vec!["disjoint fields (e.g. `r.a`, `r.b`) are permitted, but overlapping mutable projections are forbidden".into()],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                    excl_inout_paths.push((ap, a.value.span, p.name.clone()));
                } else {
                    excl_read_paths.push((ap, a.value.span, actual_ty.clone()));
                }
            }
            if let TypeExpr::Dyn { interface, .. } = &eff_pty {
                if !self.type_implements(&actual_ty, interface) {
                    self.diagnostics.push(Diagnostic {
                        code: "E0505".into(),
                        message: format!(
                            "argument `{}` of `{}`: type `{}` does not implement interface `{}`",
                            p.name,
                            label,
                            actual_ty.display_name(),
                            interface
                        ),
                        span: a.value.span,
                        notes: vec![],
                        counterexample: BTreeMap::new(),
                    });
                }
            } else if p.is_variadic {
                if let ExprKind::List(ref elems) = a.value.kind {
                    for elem in elems {
                        let ety = self.infer_expr_type_expected(elem, Some(&p.ty), var_types);
                        if !self.types_compatible(&p.ty, &ety) {
                            self.diagnostics.push(Diagnostic {
                                code: "E0205".into(),
                                message: format!(
                                    "type mismatch for variadic argument `{}` of `{}`: expected `{}`, found `{}`",
                                    p.name,
                                    label,
                                    p.ty.display_name(),
                                    ety.display_name()
                                ),
                                span: elem.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                        self.check_expr_satisfies_type(
                            elem,
                            &p.ty,
                            env,
                            smt_int_vars,
                            smt_premises,
                            &format!("variadic argument `{}` of `{}`", p.name, label),
                            elem.span,
                        );
                    }
                }
            } else if !self.types_compatible(&eff_pty, &actual_ty) {
                self.diagnostics.push(Diagnostic {
                    code: "E0205".into(),
                    message: format!(
                        "type mismatch for argument `{}` of `{}`: expected `{}`, found `{}`",
                        p.name,
                        label,
                        eff_pty.display_name(),
                        actual_ty.display_name()
                    ),
                    span: a.value.span,
                    notes: vec![],
                    counterexample: BTreeMap::new(),
                });
            }
            if p.is_inout {
                if let ExprKind::Ident(v) = &a.value.kind {
                    if active_mutate.as_deref() == Some(v.as_str()) {
                        self.diagnostics.push(Diagnostic {
                            code: "E0502".into(),
                            message: format!(
                                "cannot pass `{}` (currently unsealed inside `mutate {}`) to `{}`",
                                v, v, label
                            ),
                            span: a.value.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(),
                        });
                    }
                    if !mutable_vars.contains(v) && var_types.contains_key(v) {
                        self.diagnostics.push(Diagnostic {
                            code: "E0203".into(),
                            message: format!(
                                "cannot pass immutable binding `{}` to `inout` parameter `{}` of `{}`",
                                v, p.name, label
                            ),
                            span: a.value.span,
                            notes: vec![format!("declare `{}` with `var`", v)],
                            counterexample: BTreeMap::new(),
                        });
                    }
                }
                if let Some(tpath) = expr_simple_path(&a.value) {
                    mutated_inout_targets.push((tpath, p.ty.clone()));
                }
            }
            let is_mutex_publish = (mdecl.name == "set" || mdecl.name == "new")
                && (recv.is_some_and(|r| {
                    matches!(self.resolve_base_type(&self.infer_expr_type(r, var_types)), TypeExpr::Named { ref name, .. } if name == "Mutex")
                }) || label.starts_with("Mutex"));
            if !p.is_inout && !is_mutex_publish {
                self.check_unsealed_record_escape(
                    &a.value,
                    active_mutate,
                    var_types,
                    env,
                    smt_int_vars,
                    smt_premises,
                    &format!("argument `{}` of `{}`", p.name, label),
                    a.value.span,
                );
            }
            if !p.is_variadic {
                self.check_expr_satisfies_type(
                    &a.value,
                    &eff_pty,
                    env,
                    smt_int_vars,
                    smt_premises,
                    &format!("argument `{}` of `{}`", p.name, label),
                    a.value.span,
                );
            }
            if is_mutex_publish {
                self.verify_mutex_value_invariants(
                    &eff_pty,
                    &a.value,
                    false,
                    env,
                    smt_int_vars,
                    smt_premises,
                    label,
                    a.value.span,
                );
            }
            if let Some(pred) = &p.predicate {
                self.check_predicate_obligation(
                    pred,
                    Some(&a.value),
                    env,
                    smt_int_vars,
                    smt_premises,
                    &format!("parameter `{}` predicate of `{}`", p.name, label),
                    "E0440",
                    "E0441",
                    a.value.span,
                );
            }
        }
        for (ip, _, iname) in &excl_inout_paths {
            for (rp, rspan, rty) in &excl_read_paths {
                let is_scalar = matches!(
                    self.resolve_base_type(rty),
                    TypeExpr::Named { name, .. }
                        if matches!(
                            name.as_str(),
                            "Int" | "Int8" | "Int16" | "Int32" | "Int64" | "ISize"
                            | "UInt8" | "UInt16" | "UInt32" | "UInt64" | "USize" | "Byte"
                            | "Float" | "Float32" | "Float64" | "Bool"
                        )
                );
                if access_paths_overlap(ip, rp) && (!is_scalar || (ip.len() == 1 && rp.len() == 1 && ip[0] == rp[0])) {
                    self.diagnostics.push(Diagnostic {
                        code: "E0820".into(),
                        message: format!(
                            "Law of Exclusivity violation in `{}`: read argument `{}` aliases `inout` `{}` (`{}`)",
                            label,
                            rp.join("."),
                            iname,
                            ip.join(".")
                        ),
                        span: *rspan,
                        notes: vec!["copy the needed value into a separate `let` binding before mutating via `inout`".into()],
                        counterexample: BTreeMap::new(),
                    });
                }
            }
        }
        for req in &mdecl.requires {
            let instantiated = substitute_expr_idents(req, &param_arg_map);
            self.check_predicate_obligation(
                &instantiated,
                None,
                env,
                smt_int_vars,
                smt_premises,
                &format!("precondition `requires` of `{}`", label),
                "E0440",
                "E0441",
                span,
            );
        }
        let mut inout_param_names = BTreeSet::new();
        if has_self && mdecl.params[0].is_inout {
            inout_param_names.insert("self".to_string());
        }
        for p in explicit_params {
            if p.is_inout {
                inout_param_names.insert(p.name.clone());
            }
        }
        self.apply_call_postconditions(
            label,
            mdecl,
            mdecl.ret_ty.as_ref(),
            arity_ok,
            &inout_param_names,
            &mutated_inout_targets,
            &param_arg_map,
            env,
            smt_int_vars,
            smt_premises,
            span,
        );
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_direct_fn_call(
        &mut self,
        fname: &str,
        fdecl: &FnDecl,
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
        let (resolved_slots, arity_ok) =
            self.canonicalize_call_args("function", fname, &fdecl.params, args, span);
        // Infer generic type parameter bindings (two-pass: non-lambda then lambda) & verify interface bounds!
        let mut inferred_tp: BTreeMap<String, TypeExpr> = BTreeMap::new();
        if !fdecl.type_params.is_empty() {
            for (p, opt_ra) in fdecl.params.iter().zip(resolved_slots.iter()) {
                let Some(ra) = opt_ra else { continue; };
                let a = &ra.arg;
                if !matches!(a.value.kind, ExprKind::Lambda { .. }) {
                    let aty = self.infer_expr_type(&a.value, var_types);
                    self.unify_type_pattern(&p.ty, &aty, &fdecl.type_params, &mut inferred_tp);
                }
            }
            self.expand_assoc_projections(&mut inferred_tp);
            for (p, opt_ra) in fdecl.params.iter().zip(resolved_slots.iter()) {
                let Some(ra) = opt_ra else { continue; };
                let a = &ra.arg;
                if matches!(a.value.kind, ExprKind::Lambda { .. }) {
                    let expected_pty = subst_type_expr(&p.ty, &inferred_tp);
                    let aty = self.infer_expr_type_expected(&a.value, Some(&expected_pty), var_types);
                    self.unify_type_pattern(&p.ty, &aty, &fdecl.type_params, &mut inferred_tp);
                }
            }
            self.expand_assoc_projections(&mut inferred_tp);
            for (tp, concrete_ty) in &inferred_tp {
                if let Some(bounds) = fdecl.type_param_bounds.get(tp) {
                    for b in bounds {
                        if !self.type_implements(concrete_ty, b) {
                            self.diagnostics.push(Diagnostic {
                                code: "E0505".into(),
                                message: format!(
                                    "type `{}` does not implement interface `{}` required by `{}`",
                                    concrete_ty.display_name(),
                                    b,
                                    fname
                                ),
                                span,
                                notes: vec![format!("add `impl {} for {} {{ ... }}`", b, concrete_ty.display_name())],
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
                    &inferred_tp,
                    span,
                );
            }
            self.record_generic_instantiation(fdecl, &inferred_tp);
        }
        let mut inout_vars_seen = BTreeSet::new();
        let mut param_arg_map: BTreeMap<String, Expr> = BTreeMap::new();
        let mut mutated_inout_targets: Vec<(String, TypeExpr)> = Vec::new();
        for (p, opt_ra) in fdecl.params.iter().zip(resolved_slots.iter()) {
            let Some(ra) = opt_ra else { continue; };
            let a = &ra.arg;
            let eff_arg = if !ra.is_default && !matches!(a.value.kind, ExprKind::Ident(_)) {
                self.cur_call_ret_syms
                    .get(&(a.value.span.start, a.value.span.end))
                    .map(|sym| Expr {
                        kind: ExprKind::Ident(sym.clone()),
                        span: a.value.span,
                     id: Default::default() })
                    .unwrap_or_else(|| a.value.clone())
            } else {
                a.value.clone()
            };
            param_arg_map.insert(p.name.clone(), eff_arg);
            let raw_eff_pty = p.effective_type();
            let expected_pty = if inferred_tp.is_empty() {
                raw_eff_pty
            } else {
                subst_type_expr(&raw_eff_pty, &inferred_tp)
            };
            let expected_elem_pty = if inferred_tp.is_empty() {
                p.ty.clone()
            } else {
                subst_type_expr(&p.ty, &inferred_tp)
            };
            if ra.is_default {
                self.check_expr_satisfies_type(
                    &a.value,
                    &expected_pty,
                    env,
                    smt_int_vars,
                    smt_premises,
                    &format!("default argument `{}` of `{}`", p.name, fname),
                    span,
                );
                if let Some(pred) = &p.predicate {
                    self.check_predicate_obligation(
                        pred,
                        Some(&a.value),
                        env,
                        smt_int_vars,
                        smt_premises,
                        &format!("parameter `{}` predicate of `{}`", p.name, fname),
                        "E0440",
                        "E0441",
                        span,
                    );
                }
                continue;
            }
            if let ExprKind::Lambda { params, ret_ty, body } = &a.value.kind {
                self.check_lambda(params, ret_ty.as_ref(), body, Some(&expected_pty), var_types, a.value.span);
            }
            let actual_ty = self.infer_expr_type_expected(&a.value, Some(&expected_pty), var_types);
            if let TypeExpr::Dyn { interface, .. } = &expected_pty {
                if !self.type_implements(&actual_ty, interface) {
                    self.diagnostics.push(Diagnostic {
                        code: "E0505".into(),
                        message: format!(
                            "argument `{}` of `{}`: type `{}` does not implement interface `{}`",
                            p.name,
                            fname,
                            actual_ty.display_name(),
                            interface
                        ),
                        span: a.value.span,
                        notes: vec![format!("add `impl {} for {} {{ ... }}`", interface, actual_ty.display_name())],
                        counterexample: BTreeMap::new(),
                    });
                } else if !matches!(actual_ty, TypeExpr::Dyn { .. })
                    && cur_fn.attrs.iter().any(|at| at.name == "mem.no_heap")
                {
                    self.diagnostics.push(Diagnostic {
                        code: "E0701".into(),
                        message: format!(
                            "`@mem.no_heap` contract violated in `{}`: boxing `{}` into `dyn {}` allocates",
                            cur_fn.name,
                            actual_ty.display_name(),
                            interface
                        ),
                        span: a.value.span,
                        notes: vec![],
                        counterexample: BTreeMap::new(),
                    });
                }
            } else if p.is_variadic {
                if let ExprKind::List(ref elems) = a.value.kind {
                    for elem in elems {
                        let ety = self.infer_expr_type_expected(elem, Some(&expected_elem_pty), var_types);
                        if !self.types_compatible(&expected_elem_pty, &ety) {
                            self.diagnostics.push(Diagnostic {
                                code: "E0205".into(),
                                message: format!(
                                    "type mismatch for variadic argument `{}` of `{}`: expected `{}`, found `{}`",
                                    p.name,
                                    fname,
                                    expected_elem_pty.display_name(),
                                    ety.display_name()
                                ),
                                span: elem.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                        self.check_expr_satisfies_type(
                            elem,
                            &expected_elem_pty,
                            env,
                            smt_int_vars,
                            smt_premises,
                            &format!("variadic argument `{}` of `{}`", p.name, fname),
                            elem.span,
                        );
                    }
                }
            } else if !self.types_compatible(&expected_pty, &actual_ty) {
                self.diagnostics.push(Diagnostic {
                    code: "E0205".into(),
                    message: format!(
                        "type mismatch for argument `{}` of `{}`: expected `{}`, found `{}`",
                        p.name,
                        fname,
                        expected_pty.display_name(),
                        actual_ty.display_name()
                    ),
                    span: a.value.span,
                    notes: vec![],
                    counterexample: BTreeMap::new(),
                });
            }
            if p.is_inout {
                if let ExprKind::Ident(v) = &a.value.kind {
                    if !inout_vars_seen.insert(v.clone()) {
                        self.diagnostics.push(Diagnostic {
                            code: "E0501".into(),
                            message: format!(
                                "MVS exclusivity violation: variable `{}` passed to multiple `inout` parameters of `{}`",
                                v, fname
                            ),
                            span: a.value.span,
                            notes: vec!["Taut forbids overlapping mutable aliases".into()],
                            counterexample: BTreeMap::new(),
                        });
                    }
                    if active_mutate.as_deref() == Some(v.as_str()) {
                        self.diagnostics.push(Diagnostic {
                            code: "E0502".into(),
                            message: format!(
                                "cannot pass `{}` (currently unsealed inside `mutate {}`) to `{}`",
                                v, v, fname
                            ),
                            span: a.value.span,
                            notes: vec!["record invariant is temporarily suspended inside `mutate`".into()],
                            counterexample: BTreeMap::new(),
                        });
                    }
                    if !mutable_vars.contains(v) && var_types.contains_key(v) {
                        self.diagnostics.push(Diagnostic {
                            code: "E0203".into(),
                            message: format!(
                                "cannot pass immutable binding `{}` to `inout` parameter `{}` of `{}`",
                                v, p.name, fname
                            ),
                            span: a.value.span,
                            notes: vec![format!("declare `{}` with `var`", v)],
                            counterexample: BTreeMap::new(),
                        });
                    }
                }
                if let Some(tpath) = expr_simple_path(&a.value) {
                    mutated_inout_targets.push((tpath, expected_pty.clone()));
                }
            }
            if !p.is_inout {
                self.check_unsealed_record_escape(
                    &a.value,
                    active_mutate,
                    var_types,
                    env,
                    smt_int_vars,
                    smt_premises,
                    &format!("argument `{}` of `{}`", p.name, fname),
                    a.value.span,
                );
            }
            if !p.is_variadic {
                self.check_expr_satisfies_type(
                    &a.value,
                    &expected_pty,
                    env,
                    smt_int_vars,
                    smt_premises,
                    &format!("argument `{}` of `{}`", p.name, fname),
                    a.value.span,
                );
            }
            if let Some(pred) = &p.predicate {
                self.check_predicate_obligation(
                    pred,
                    Some(&a.value),
                    env,
                    smt_int_vars,
                    smt_premises,
                    &format!("parameter `{}` predicate of `{}`", p.name, fname),
                    "E0440",
                    "E0441",
                    a.value.span,
                );
            }
        }
        // Law of Exclusivity (`E0820`): reject overlapping `inout` projections (`f(r, r.x)`)
        // and simultaneous mutable + read aliases (`f(inout r, r)`).
        let mut fn_inout_paths: Vec<(Vec<String>, Span, String)> = Vec::new();
        let mut fn_read_paths: Vec<(Vec<String>, Span, TypeExpr)> = Vec::new();
        for (p, opt_ra) in fdecl.params.iter().zip(resolved_slots.iter()) {
            let Some(ra) = opt_ra else { continue; };
            if ra.is_default {
                continue;
            }
            let a = &ra.arg;
            if let Some(ap) = extract_access_path(&a.value) {
                if p.is_inout {
                    for (prev_p, _, prev_name) in &fn_inout_paths {
                        if access_paths_overlap(prev_p, &ap)
                            && !(prev_p.len() == 1 && ap.len() == 1 && prev_p[0] == ap[0])
                        {
                            self.diagnostics.push(Diagnostic {
                                code: "E0820".into(),
                                message: format!(
                                    "Law of Exclusivity violation in `{}`: `inout` argument `{}` (`{}`) overlaps with `inout` `{}` (`{}`)",
                                    fname,
                                    p.name,
                                    ap.join("."),
                                    prev_name,
                                    prev_p.join(".")
                                ),
                                span: a.value.span,
                                notes: vec!["disjoint fields (e.g. `r.a`, `r.b`) are permitted, but overlapping mutable projections are forbidden".into()],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                    fn_inout_paths.push((ap, a.value.span, p.name.clone()));
                } else {
                    let rty = self.infer_expr_type(&a.value, var_types);
                    fn_read_paths.push((ap, a.value.span, rty));
                }
            }
        }
        for (ip, _, iname) in &fn_inout_paths {
            for (rp, rspan, rty) in &fn_read_paths {
                let is_scalar = matches!(
                    self.resolve_base_type(rty),
                    TypeExpr::Named { name, .. }
                        if matches!(
                            name.as_str(),
                            "Int" | "Int8" | "Int16" | "Int32" | "Int64" | "ISize"
                            | "UInt8" | "UInt16" | "UInt32" | "UInt64" | "USize" | "Byte"
                            | "Float" | "Float32" | "Float64" | "Bool"
                        )
                );
                if access_paths_overlap(ip, rp) && (!is_scalar || (ip.len() == 1 && rp.len() == 1 && ip[0] == rp[0])) {
                    self.diagnostics.push(Diagnostic {
                        code: "E0820".into(),
                        message: format!(
                            "Law of Exclusivity violation in `{}`: read argument `{}` aliases `inout` parameter `{}` (`{}`)",
                            fname,
                            rp.join("."),
                            iname,
                            ip.join(".")
                        ),
                        span: *rspan,
                        notes: vec!["copy the needed value into a separate `let` binding before mutating via `inout`".into()],
                        counterexample: BTreeMap::new(),
                    });
                }
            }
        }
        for req in &fdecl.requires {
            let instantiated = substitute_expr_idents(req, &param_arg_map);
            self.check_predicate_obligation(
                &instantiated,
                None,
                env,
                smt_int_vars,
                smt_premises,
                &format!("precondition `requires` of `{}`", fname),
                "E0440",
                "E0441",
                span,
            );
        }
        let inout_param_names: BTreeSet<String> = fdecl
            .params
            .iter()
            .filter(|p| p.is_inout)
            .map(|p| p.name.clone())
            .collect();
        let inst_ret_ty = fdecl.ret_ty.as_ref().map(|rt| {
            if inferred_tp.is_empty() {
                rt.clone()
            } else {
                subst_type_expr(rt, &inferred_tp)
            }
        });
        self.apply_call_postconditions(
            fname,
            fdecl,
            inst_ret_ty.as_ref(),
            arity_ok,
            &inout_param_names,
            &mutated_inout_targets,
            &param_arg_map,
            env,
            smt_int_vars,
            smt_premises,
            span,
        );
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_indirect_fn_call(
        &mut self,
        label: &str,
        expected_params: &[TypeExpr],
        args: &[CallArg],
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        var_types: &BTreeMap<String, TypeExpr>,
        span: Span,
    ) {
        if args.len() != expected_params.len() {
            self.diagnostics.push(Diagnostic {
                code: "E0202".into(),
                message: format!(
                    "function value `{}` expects {} argument(s), found {}",
                    label,
                    expected_params.len(),
                    args.len()
                ),
                span,
                notes: vec![],
                counterexample: BTreeMap::new(),
            });
        }
        for (idx, (ep, a)) in expected_params.iter().zip(args.iter()).enumerate() {
            if let ExprKind::Lambda { params, ret_ty, body } = &a.value.kind {
                self.check_lambda(params, ret_ty.as_ref(), body, Some(ep), var_types, a.value.span);
            }
            let actual = self.infer_expr_type_expected(&a.value, Some(ep), var_types);
            if !self.types_compatible(ep, &actual) {
                self.diagnostics.push(Diagnostic {
                    code: "E0205".into(),
                    message: format!(
                        "type mismatch calling `{}`: expected `{}`, found `{}`",
                        label,
                        ep.display_name(),
                        actual.display_name()
                    ),
                    span: a.value.span,
                    notes: vec![],
                    counterexample: BTreeMap::new(),
                });
            } else {
                self.check_expr_satisfies_type(
                    &a.value,
                    ep,
                    env,
                    smt_int_vars,
                    smt_premises,
                    &format!("argument #{} of higher-order `{}`", idx + 1, label),
                    a.value.span,
                );
            }
        }
    }

    pub(super) fn check_variant_ctor_args(
        &mut self,
        label: &str,
        vi: &VariantInfo,
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
        span: Span,
    ) {
        if args.len() != vi.payload_tys.len() {
            self.diagnostics.push(Diagnostic {
                code: "E0202".into(),
                message: format!(
                    "variant `{}` expects {} argument(s), found {}",
                    label,
                    vi.payload_tys.len(),
                    args.len()
                ),
                span,
                notes: vec![],
                counterexample: BTreeMap::new(),
            });
        }
        let mut esubst = BTreeMap::new();
        if let Some(ed) = self.enums.get(&vi.enum_name).cloned() {
            if !ed.type_params.is_empty() {
                for (pty, a) in vi.payload_tys.iter().zip(args.iter()) {
                    let aty = self.infer_expr_type(&a.value, var_types);
                    self.unify_type_pattern(pty, &aty, &ed.type_params, &mut esubst);
                }
                for (tp, ta) in &esubst {
                    if ta.display_name() != "Any" && !self.cur_type_params.contains(&ta.display_name()) {
                        if let Some(bounds) = ed.type_param_bounds.get(tp) {
                            for b in bounds {
                                if !self.type_implements(ta, b) {
                                    self.diagnostics.push(Diagnostic {
                                        code: "E0505".into(),
                                        message: format!(
                                            "type `{}` does not satisfy interface bound `{}` for type parameter `{}` of `{}`",
                                            ta.display_name(),
                                            b,
                                            tp,
                                            ed.name
                                        ),
                                        span,
                                        notes: vec![format!("add `impl {} for {} {{ ... }}`", b, ta.display_name())],
                                        counterexample: BTreeMap::new(),
                                    });
                                }
                            }
                        }
                    }
                }
            }
        }
        for (pty, a) in vi.payload_tys.iter().zip(args.iter()) {
            let expected = if esubst.is_empty() {
                pty.clone()
            } else {
                subst_type_expr(pty, &esubst)
            };
            let actual_ty = self.infer_expr_type(&a.value, var_types);
            if !self.types_compatible(&expected, &actual_ty) {
                self.diagnostics.push(Diagnostic {
                    code: "E0205".into(),
                    message: format!(
                        "variant `{}` payload expects `{}`, found `{}`",
                        label,
                        expected.display_name(),
                        actual_ty.display_name()
                    ),
                    span: a.value.span,
                    notes: vec![],
                    counterexample: BTreeMap::new(),
                });
            }
        }
    }

    pub(super) fn check_lambda(
        &mut self,
        params: &[LambdaParam],
        ret_ty: Option<&TypeExpr>,
        body: &Expr,
        expected: Option<&TypeExpr>,
        outer_var_types: &BTreeMap<String, TypeExpr>,
        span: Span,
    ) {
        let (exp_params, exp_ret): (Vec<TypeExpr>, Option<TypeExpr>) =
            match expected.map(|t| self.resolve_base_type(t)) {
                Some(TypeExpr::Fn { params: ep, ret: er, .. }) => (ep, er.map(|r| *r)),
                _ => (Vec::new(), None),
            };
        let mut lam_vars = outer_var_types.clone();
        let mut lam_env = L0Env {
            pure_fns: self.pure_fns.clone(),
            pure_fn_overloads: self.pure_fn_overloads.clone(),
            type_aliases: self.type_aliases.clone(),
            ..Default::default()
        };
        let mut lam_smt_vars = BTreeSet::new();
        let mut lam_premises = Vec::new();
        let prev_shadowed_consts = self.cur_shadowed_consts.clone();
        let prev_used_idents = self.cur_used_idents.clone();
        let prev_call_ret_syms = std::mem::take(&mut self.cur_call_ret_syms);
        let mut lam_scope: BTreeSet<String> = outer_var_types.keys().cloned().collect();
        for cname in self.consts.keys() {
            lam_scope.insert(cname.clone());
            self.cur_used_idents.insert(cname.clone());
        }
        for k in outer_var_types.keys() {
            self.cur_used_idents.insert(k.clone());
        }
        for p in params {
            self.cur_used_idents.insert(p.name.clone());
        }
        collect_all_idents_expr(body, &mut self.cur_used_idents);
        for reserved in ["result", "__val", "self", "__elem__"] {
            lam_scope.insert(reserved.to_string());
            self.cur_used_idents.insert(reserved.to_string());
        }
        let mut lam_canon_map = BTreeMap::new();
        let mut lam_scope_vars = BTreeMap::new();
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
                if self.consts.contains_key(&p.name) {
                    self.cur_shadowed_consts.insert(p.name.clone());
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
                self.cur_used_idents.insert(eff_name.clone());
                lam_vars.insert(eff_name.clone(), pty.clone());
                self.assume_type_facts(&eff_name, &pty, &mut lam_env, &mut lam_smt_vars, &mut lam_premises);
            }
        }
        self.push_semantic_scope(span, lam_scope_vars);
        let empty_old = BTreeMap::new();
        let alpha_lam_body =
            self.alpha_rename_expr_with_init(body, &lam_scope, &lam_canon_map, &empty_old);
        let body = &alpha_lam_body;
        let effective_ret = ret_ty.cloned().or(exp_ret);
        let synth_fn = FnDecl {
            attrs: vec![],
            is_pub: false,
            is_pub_pkg: false,
            is_pure: false,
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
            ensures: vec![],
            decreases: vec![],
            body: Block { stmts: vec![], tail: None, span },
            span,
        };
        let mut lam_mut = self.cur_outer_mutable_vars.clone();
        for p in params {
            lam_mut.remove(&p.name);
        }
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
        if let Some(rt) = ret_ty {
            let actual = self.infer_expr_type_expected(body, Some(rt), &lam_vars);
            if !self.types_compatible(rt, &actual) {
                self.diagnostics.push(Diagnostic {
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
                "higher-order lambda return",
                body.span,
            );
        }
        let _ = &mut lam_mut;
        self.cur_shadowed_consts = prev_shadowed_consts;
        self.cur_used_idents = prev_used_idents;
        self.cur_call_ret_syms = prev_call_ret_syms;
    }

    #[allow(clippy::too_many_arguments)]
    /// Single Soundness Chokepoint (`E0502`):
    /// Whenever a record variable `v` is currently unsealed inside `mutate v { ... }` or an
    /// `inout self` method (`active_mutate == Some(v)`), field reads/writes `v.f` are allowed,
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
        let Some(unsealed) = active_mutate.as_deref() else {
            return;
        };
        let ExprKind::Ident(v) = &expr.kind else {
            return;
        };
        if v != unsealed {
            return;
        }
        let Some(vty) = var_types.get(v) else {
            return;
        };
        let TypeExpr::Named { name: rname, .. } = self.resolve_base_type(vty) else {
            return;
        };
        let Some(rec) = self.records.get(&rname).cloned() else {
            return;
        };
        if rec.where_clauses.is_empty() && !rec.fields.iter().any(|f| f.predicate.is_some()) {
            return;
        }
        for field in &rec.fields {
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
                &ctx_label,
                span,
            );
        }
        let base_ty = self.resolve_base_type(inner_ty);
        let TypeExpr::Named { name: rname, .. } = base_ty else {
            return;
        };
        let Some(rec) = self.records.get(&rname).cloned() else {
            return;
        };
        let has_inv = !rec.where_clauses.is_empty() || rec.fields.iter().any(|f| f.predicate.is_some());
        if !has_inv {
            return;
        }
        if let Some(vpath) = expr_simple_path(val_expr) {
            let diag_before = self.diagnostics.len();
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
            if self.diagnostics.len() == diag_before {
                self.proofs.push(ProofRecord {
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

    pub(super) fn check_expr_satisfies_type(
        &mut self,
        expr: &Expr,
        ty: &TypeExpr,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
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
                || self.enums.contains_key(name));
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
                                    &format!("`Err` payload of {}", context),
                                    args[0].value.span,
                                );
                                return;
                            }
                        } else if let Some(ed) = self.enums.get(name).cloned() {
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
        if let Some(sk) = ScalarKind::from_name(name) {
            if sk.is_int() && sk != ScalarKind::I64 {
                if let (Some(lo), Some(hi)) = (sk.min_i128(), sk.max_i128()) {
                    let abs = if sk == ScalarKind::U64 {
                        if let ExprKind::Int(n) = &expr.kind {
                            AbsInt::exact((*n as u64) as i128)
                        } else {
                            env.eval_abs_int(expr, None)
                        }
                    } else {
                        env.eval_abs_int(expr, None)
                    };
                    if abs.interval.max < lo || abs.interval.min > hi {
                        self.diagnostics.push(Diagnostic {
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
                            counterexample: BTreeMap::new(),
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
                        }
                        self.proofs.push(ProofRecord {
                            obligation: ob,
                            tier: ProofTier::L0Fast,
                            span,
                        });
                    }
                }
            }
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
                    let diag_before = self.diagnostics.len();
                    let proofs_before = self.proofs.len();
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
                        context,
                        span,
                    );
                    self.check_expr_satisfies_type(
                        eb,
                        ty,
                        &else_env,
                        smt_int_vars,
                        &else_prems,
                        context,
                        span,
                    );
                    if self.diagnostics.len() == diag_before {
                        return;
                    }
                    self.diagnostics.truncate(diag_before);
                    self.proofs.truncate(proofs_before);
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
                        let diag_before = self.diagnostics.len();
                        let proofs_before = self.proofs.len();
                        self.check_expr_satisfies_type(
                            tail_e,
                            ty,
                            &inner_env,
                            smt_int_vars,
                            &inner_prems,
                            context,
                            span,
                        );
                        if self.diagnostics.len() == diag_before {
                            return;
                        }
                        self.diagnostics.truncate(diag_before);
                        self.proofs.truncate(proofs_before);
                    }
                }
            } else if let ExprKind::Match { scrutinee, arms } = &expr.kind {
                if !arms.is_empty() {
                    let diag_before = self.diagnostics.len();
                    let proofs_before = self.proofs.len();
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
                        self.check_expr_satisfies_type(
                            &arm.body,
                            ty,
                            &arm_env,
                            smt_int_vars,
                            &arm_prems,
                            context,
                            span,
                        );
                    }
                    if self.diagnostics.len() == diag_before {
                        return;
                    }
                    self.diagnostics.truncate(diag_before);
                    self.proofs.truncate(proofs_before);
                }
            }
            let val_fscalar = self.float_scalar_of_ty(ty);
            let val_fsort = self
                .float_sort_of_ty(ty)
                .unwrap_or(crate::smt::SmtSort::Float64);
            if let Some(fval) = eval_const_float_for_scalar(
                expr,
                &self.consts,
                &self.cur_shadowed_consts,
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
                        self.proofs.push(ProofRecord {
                            obligation: ob,
                            tier: ProofTier::L0Fast,
                            span,
                        });
                        return;
                    }
                    Some(false) => {
                        self.diagnostics.push(Diagnostic {
                            code: "E0410".into(),
                            message: format!(
                                "{} ({}) violates float refinement `{}`",
                                context, fval, name
                            ),
                            span,
                            notes: vec![],
                            counterexample: BTreeMap::new(),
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
                    self.proofs.push(ProofRecord {
                        obligation: ob,
                        tier: ProofTier::L0Fast,
                        span,
                    });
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
                        self.proofs.push(ProofRecord {
                            obligation: ob,
                            tier: ProofTier::L0Fast,
                            span,
                        });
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
                    self.proofs.push(ProofRecord {
                        obligation: format!("{} satisfies float refinement `{}`", context, name),
                        tier: ProofTier::L1Smt,
                        span,
                    });
                    return;
                }

                // Stage 2: full premises (required before emitting Counterexample or Unknown!)
                match run_float_smt(smt_premises) {
                    Ok(SmtOutcome::Proved) => {
                        self.proofs.push(ProofRecord {
                            obligation: format!("{} satisfies float refinement `{}`", context, name),
                            tier: ProofTier::L1Smt,
                            span,
                        });
                        return;
                    }
                    Ok(SmtOutcome::Counterexample(ce)) => {
                        self.diagnostics.push(Diagnostic {
                            code: "E0410".into(),
                            message: format!("{} may violate float refinement `{}`", context, name),
                            span,
                            notes: vec!["counterexample found by L1 SMT (Z3 IEEE-754)".into()],
                            counterexample: ce,
                        });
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
                                &self.smt_pure_fns,
                            ) {
                                self.proofs.push(ProofRecord {
                                    obligation: format!(
                                        "{} satisfies float refinement `{}`",
                                        context, name
                                    ),
                                    tier: ProofTier::L1Smt,
                                    span,
                                });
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
            self.diagnostics.push(Diagnostic {
                code: "E0411".into(),
                message: format!(
                    "unproved float refinement `{}` for {} (Fail-Closed)",
                    name, context
                ),
                span,
                notes: vec![fail_note],
                counterexample: BTreeMap::new(),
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
                .cur_call_ret_syms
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
                        .cur_resolved_calls
                        .get(&(expr.span.start, expr.span.end))
                        .cloned()
                        .or_else(|| match &callee.kind {
                            ExprKind::Ident(fnm) => self.all_fns.get(fnm).cloned().or_else(|| {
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
                                for ens in &fdecl.ensures {
                                    let inst = substitute_expr_idents(ens, &map);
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
                    if let Some((label, rule)) = self.try_audit_l0_predicate_kernel(
                        &l1_goal,
                        l1_subst.get("self").map(|s| s.as_str()),
                        env,
                        smt_premises,
                        &ob,
                    ) {
                        self.record_farkas_audit(label, rule);
                    }
                    self.proofs.push(ProofRecord {
                        obligation: ob,
                        tier: ProofTier::L0Fast,
                        span,
                    });
                    return;
                }
                L0Result::Disproved(reason) => {
                    self.diagnostics.push(Diagnostic {
                        code: "E0410".into(),
                        message: format!("{} violates refinement type `{}`", context, name),
                        span,
                        notes: vec![reason],
                        counterexample: BTreeMap::new(),
                    });
                    return;
                }
                L0Result::Unknown => {
                    let mut q = self.new_smt_query();
                    self.declare_query_vars(&mut q, smt_int_vars);
                    for v in &extra_smt_vars {
                        if v != "_"
                            && !self.cur_float_sorts.contains_key(v)
                            && !self.cur_bool_vars.contains(v)
                        {
                            q.declare_int(v.clone());
                        }
                    }
                    for (p, s) in smt_premises.iter().chain(extra_smt_premises.iter()) {
                        let _ = q.add_premise_expr(p, s);
                    }
                    if let Err(e) = q.set_goal_expr(&l1_goal, &l1_subst) {
                        self.diagnostics.push(Diagnostic {
                            code: "E0411".into(),
                            message: format!("unproved refinement `{}` for {} (Fail-Closed)", name, context),
                            span,
                            notes: vec![e],
                            counterexample: BTreeMap::new(),
                        });
                        return;
                    }
                    match q.solve() {
                        SmtOutcome::Proved => self.proofs.push(ProofRecord {
                            obligation: format!("{} satisfies `{}`", context, name),
                            tier: ProofTier::L1Smt,
                            span,
                        }),
                        SmtOutcome::Counterexample(ce) => self.diagnostics.push(Diagnostic {
                            code: "E0410".into(),
                            message: format!("{} may violate refinement type `{}`", context, name),
                            span,
                            notes: vec!["counterexample found by L1 SMT (Z3)".into()],
                            counterexample: ce,
                        }),
                        SmtOutcome::Unknown(msg) => self.diagnostics.push(Diagnostic {
                            code: "E0411".into(),
                            message: format!("unproved refinement `{}` for {} (Fail-Closed)", name, context),
                            span,
                            notes: vec![msg],
                            counterexample: BTreeMap::new(),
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
            .cur_call_ret_syms
            .get(&(expr.span.start, expr.span.end))
            .cloned();
        if let Some(crs) = &call_ret_opt {
            check_env.rename_symbol(crs, &val_sym);
        } else {
            let abs = env.eval_abs_int(expr, None);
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
                if let Some((label, rule)) = self.try_audit_l0_predicate_kernel(
                    pred,
                    Some(&val_sym),
                    &check_env,
                    smt_premises,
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
                    code: "E0410".into(),
                    message: format!("{} violates refinement type `{}`", context, name),
                    span,
                    notes: vec![reason],
                    counterexample: BTreeMap::new(),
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
                    self.diagnostics.push(Diagnostic {
                        code: "E0411".into(),
                        message: format!("unproved refinement `{}` for {} (Fail-Closed)", name, context),
                        span,
                        notes: vec!["expression outside supported SMT fragment".into()],
                        counterexample: BTreeMap::new(),
                    });
                    return;
                }
                let mut subst = BTreeMap::new();
                subst.insert("self".into(), val_sym);
                if let Err(e) = q.set_goal_expr(pred, &subst) {
                    self.diagnostics.push(Diagnostic {
                        code: "E0411".into(),
                        message: format!("unproved refinement `{}` for {} (Fail-Closed)", name, context),
                        span,
                        notes: vec![e],
                        counterexample: BTreeMap::new(),
                    });
                    return;
                }
                match q.solve() {
                    SmtOutcome::Proved => self.proofs.push(ProofRecord {
                        obligation: format!("{} satisfies `{}`", context, name),
                        tier: ProofTier::L1Smt,
                        span,
                    }),
                    SmtOutcome::Counterexample(ce) => self.diagnostics.push(Diagnostic {
                        code: "E0410".into(),
                        message: format!("{} may violate refinement type `{}`", context, name),
                        span,
                        notes: vec!["counterexample found by L1 SMT (Z3)".into()],
                        counterexample: ce,
                    }),
                    SmtOutcome::Unknown(msg) => self.diagnostics.push(Diagnostic {
                        code: "E0411".into(),
                        message: format!("unproved refinement `{}` for {} (Fail-Closed)", name, context),
                        span,
                        notes: vec![msg],
                        counterexample: BTreeMap::new(),
                    }),
                }
            }
        }
    }

}
