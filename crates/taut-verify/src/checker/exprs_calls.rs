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
        if label.starts_with("Channel")
            && (label.ends_with(".new") || label.ends_with(".bounded"))
            && let Some(ret_ty) = &mdecl.ret_ty
            && let TypeExpr::Named { name, args: ca, .. } = self.resolve_base_type(ret_ty)
            && name == "Channel"
            && let Some(elem_ty) = ca.first()
        {
            self.check_channel_send_type(elem_ty, label, span);
        }
        if label.starts_with("Channel")
            && (label.ends_with(".send") || label.ends_with(".try_send"))
        {
            let mut checked_via_chan = false;
            if let Some(p_val) = mdecl.params.get(1) {
                let pbase = self.resolve_base_type(&p_val.ty);
                if !matches!(&pbase, TypeExpr::Named { name, .. } if name == "Any") {
                    self.check_channel_send_type(&p_val.ty, label, span);
                    checked_via_chan = true;
                }
            }
            if !checked_via_chan
                && let Some(arg0) = args.first()
            {
                let aty = self.infer_expr_type(&arg0.value, var_types);
                self.check_channel_send_type(&aty, label, arg0.value.span);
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
        let mut indexed_inout_prefixes: Vec<String> = Vec::new();
        let mut field_inout_exprs: Vec<Expr> = Vec::new();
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
                    } else if let Some(pfx) = Self::inout_indexed_prefix_path(r_expr) {
                        indexed_inout_prefixes.push(pfx);
                    }
                    if matches!(r_expr.kind, ExprKind::Field { .. }) {
                        field_inout_exprs.push(r_expr.clone());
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
                self.check_lambda(
                    params,
                    ret_ty.as_ref(),
                    body,
                    Some(&eff_pty),
                    var_types,
                    env,
                    smt_int_vars,
                    smt_premises,
                    a.value.span,
                );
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
                            "argument `{}` of `{}`: type `{}` does not implement trait `{}`",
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
                self.validate_inout_arg_place(
                    &a.value,
                    &p.name,
                    label,
                    var_types,
                    mutable_vars,
                    active_mutate,
                    env,
                    smt_int_vars,
                    smt_premises,
                );
                if let Some(tpath) = expr_simple_path(&a.value) {
                    mutated_inout_targets.push((tpath, p.ty.clone()));
                } else if let Some(pfx) = Self::inout_indexed_prefix_path(&a.value) {
                    indexed_inout_prefixes.push(pfx);
                }
                if matches!(a.value.kind, ExprKind::Field { .. }) {
                    field_inout_exprs.push(a.value.clone());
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
                // DEF-92: Unwrap `@distinct` via `resolve_repr_type` so `@distinct` over Copy
                // scalar/pointer/bitfield primitives counts as Copy for Law of Exclusivity (`E0820`).
                let is_scalar = matches!(
                    self.resolve_repr_type(rty),
                    TypeExpr::Named { name, .. }
                        if matches!(
                            name.as_str(),
                            "Int" | "Int8" | "Int16" | "Int32" | "Int64" | "ISize"
                            | "UInt8" | "UInt16" | "UInt32" | "UInt64" | "USize" | "Byte"
                            | "Float" | "Float16" | "BFloat16" | "Float32" | "Float64"
                            | "Bool" | "Ptr" | "MutPtr" | "CStr"
                        ) || self.bitfields.contains_key(&name)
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
        let req_arg_map: BTreeMap<String, Expr> = param_arg_map
            .iter()
            .map(|(k, v)| (k.clone(), self.replace_call_ret_syms(v)))
            .collect();
        for req in &mdecl.requires {
            let instantiated = substitute_expr_idents(req, &req_arg_map);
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
        for pfx in &indexed_inout_prefixes {
            self.invalidate_indexed_inout_prefix(pfx, env, smt_premises);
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
        for fexpr in &field_inout_exprs {
            if self.cur_defer_field_inv_check {
                self.pending_inout_field_inv_checks
                    .push((fexpr.clone(), label.to_string()));
            } else {
                self.check_inout_field_parent_invariants(
                    fexpr,
                    label,
                    active_mutate,
                    var_types,
                    env,
                    smt_int_vars,
                    smt_premises,
                );
            }
        }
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
                                    "type `{}` does not implement trait `{}` required by `{}`",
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
        let mut indexed_inout_prefixes: Vec<String> = Vec::new();
        let mut field_inout_exprs: Vec<Expr> = Vec::new();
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
                self.check_lambda(
                    params,
                    ret_ty.as_ref(),
                    body,
                    Some(&expected_pty),
                    var_types,
                    env,
                    smt_int_vars,
                    smt_premises,
                    a.value.span,
                );
            }
            let actual_ty = self.infer_expr_type_expected(&a.value, Some(&expected_pty), var_types);
            if let TypeExpr::Dyn { interface, .. } = &expected_pty {
                if !self.type_implements(&actual_ty, interface) {
                    self.diagnostics.push(Diagnostic {
                        code: "E0505".into(),
                        message: format!(
                            "argument `{}` of `{}`: type `{}` does not implement trait `{}`",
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
                }
                self.validate_inout_arg_place(
                    &a.value,
                    &p.name,
                    fname,
                    var_types,
                    mutable_vars,
                    active_mutate,
                    env,
                    smt_int_vars,
                    smt_premises,
                );
                if let Some(tpath) = expr_simple_path(&a.value) {
                    mutated_inout_targets.push((tpath, expected_pty.clone()));
                } else if let Some(pfx) = Self::inout_indexed_prefix_path(&a.value) {
                    indexed_inout_prefixes.push(pfx);
                }
                if matches!(a.value.kind, ExprKind::Field { .. }) {
                    field_inout_exprs.push(a.value.clone());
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
                // DEF-92: Unwrap `@distinct` via `resolve_repr_type` so `@distinct` over Copy
                // scalar/pointer/bitfield primitives counts as Copy for Law of Exclusivity (`E0820`).
                let is_scalar = matches!(
                    self.resolve_repr_type(rty),
                    TypeExpr::Named { name, .. }
                        if matches!(
                            name.as_str(),
                            "Int" | "Int8" | "Int16" | "Int32" | "Int64" | "ISize"
                            | "UInt8" | "UInt16" | "UInt32" | "UInt64" | "USize" | "Byte"
                            | "Float" | "Float16" | "BFloat16" | "Float32" | "Float64"
                            | "Bool" | "Ptr" | "MutPtr" | "CStr"
                        ) || self.bitfields.contains_key(&name)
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
        let req_arg_map: BTreeMap<String, Expr> = param_arg_map
            .iter()
            .map(|(k, v)| (k.clone(), self.replace_call_ret_syms(v)))
            .collect();
        for req in &fdecl.requires {
            let instantiated = substitute_expr_idents(req, &req_arg_map);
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
        for pfx in &indexed_inout_prefixes {
            self.invalidate_indexed_inout_prefix(pfx, env, smt_premises);
        }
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
        for fexpr in &field_inout_exprs {
            self.check_inout_field_parent_invariants(
                fexpr,
                fname,
                active_mutate,
                var_types,
                env,
                smt_int_vars,
                smt_premises,
            );
        }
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
                self.check_lambda(
                    params,
                    ret_ty.as_ref(),
                    body,
                    Some(ep),
                    var_types,
                    env,
                    smt_int_vars,
                    smt_premises,
                    a.value.span,
                );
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
                                            "type `{}` does not satisfy trait bound `{}` for type parameter `{}` of `{}`",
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
        let prev_bool_vars = self.cur_bool_vars.clone();
        let prev_float_sorts = self.cur_float_sorts.clone();
        let prev_adt_vars = self.cur_adt_vars.clone();
        let prev_uint64_vars = self.cur_uint64_vars.clone();
        let prev_unsealed = std::mem::take(&mut self.cur_unsealed_records);
        // DEF-88: Assume type facts (including `@distinct` & refinement `where` invariants) for
        // captured outer bindings not shadowed by lambda parameters.
        let lam_param_names: BTreeSet<&str> = params.iter().map(|p| p.name.as_str()).collect();
        for (oname, oty) in outer_var_types {
            if oname != "_" && !lam_param_names.contains(oname.as_str()) {
                self.assume_type_facts(oname, oty, &mut lam_env, &mut lam_smt_vars, &mut lam_premises);
            }
        }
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
        self.cur_shadowed_consts = prev_shadowed_consts;
        self.cur_used_idents = prev_used_idents;
        self.cur_call_ret_syms = prev_call_ret_syms;
        self.cur_bool_vars = prev_bool_vars;
        self.cur_float_sorts = prev_float_sorts;
        self.cur_adt_vars = prev_adt_vars;
        self.cur_uint64_vars = prev_uint64_vars;
        self.cur_unsealed_records = prev_unsealed;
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
        if self.cur_unsealed_records.is_empty() {
            return;
        }
        // Try to seal any records whose invariants are already restored before suspending.
        self.try_speculative_seal_unsealed(None, env, smt_int_vars, smt_premises, span);
        for v in self.cur_unsealed_records.keys().cloned().collect::<Vec<_>>() {
            self.diagnostics.push(Diagnostic {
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
        if self.cur_unsealed_records.is_empty() {
            return;
        }
        let mut body_idents = BTreeSet::new();
        collect_all_idents_expr(body, &mut body_idents);
        let param_names: BTreeSet<&str> = params.iter().map(|p| p.name.as_str()).collect();
        let captured: Vec<String> = self
            .cur_unsealed_records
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
        let ExprKind::Ident(v) = &expr.kind else {
            return;
        };
        let is_unsealed =
            self.cur_unsealed_records.contains_key(v) || active_mutate.as_deref() == Some(v.as_str());
        if !is_unsealed {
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
        if !self.record_has_field_or_where_invariant(&rec) {
            self.cur_unsealed_records.remove(v);
            return;
        }
        let diag_before = self.diagnostics.len();
        for field in &rec.fields {
            if let TypeExpr::Named { name: fnm, .. } = &field.ty
                && let Some(alias) = self.type_aliases.get(fnm).cloned()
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
        if self.diagnostics.len() == diag_before {
            self.cur_unsealed_records.remove(v);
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
    fn inout_indexed_prefix_path(expr: &Expr) -> Option<String> {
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
    fn validate_inout_arg_place(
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
            self.diagnostics.push(Diagnostic {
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
                && (self.cur_unsealed_records.contains_key(root)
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
                self.diagnostics.push(Diagnostic {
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
    fn invalidate_indexed_inout_prefix(
        &mut self,
        prefix: &str,
        env: &mut L0Env,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        env.remove_var_and_fields(prefix);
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
                if let Some(rec) = self.records.get(&rname).cloned() {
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

}
