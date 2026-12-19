use super::*;
use super::exprs_overflow_hir::scalar_int_bounds_and_bits;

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
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0202".into(),
                        message: msg,
                        span: err_span,
                        notes: vec![],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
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
        self.check_method_visible(label, mdecl, span);
        if mdecl.is_unsafe && !self.fn_state.in_unsafe {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0800".into(),
                message: format!(
                    "calling unsafe method `{}` requires an `unsafe` block",
                    label
                ),
                span,
                notes: vec!["wrap unsafe calls in `unsafe { ... }`".into()],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }
        let m_eff_params = mdecl.effect_params();
        let m_decl_effs = mdecl.declared_effects();
        let m_is_effect_poly_pure = !m_eff_params.is_empty()
            && m_decl_effs.iter().all(|e| e == "pure" || m_eff_params.contains(e));
        let m_has_impure_decl = m_decl_effs
            .iter()
            .any(|e| matches!(e.as_str(), "io" | "net" | "db" | "async"));
        if cur_fn.is_pure && (m_has_impure_decl || (!mdecl.is_pure && !m_is_effect_poly_pure)) {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0610".into(),
                message: format!(
                    "purity violation: `pure fn {}` cannot call non-pure method `{}`",
                    cur_fn.name, label
                ),
                span,
                notes: vec![],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }
        let is_inlined_no_heap_list_combinator = matches!(label, "List.fold" | "List.any" | "List.all")
            || (label.starts_with("List[")
                && matches!(mdecl.name.as_str(), "fold" | "any" | "all"));
        let caller_no_heap = cur_fn.attrs.iter().any(|a| a.name == "mem.no_heap");
        if caller_no_heap
            && !mdecl.attrs.iter().any(|a| a.name == "mem.no_heap")
            && !is_inlined_no_heap_list_combinator
        {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0701".into(),
                message: format!(
                    "`@mem.no_heap` contract violated in `{}`: method `{}` is not `@mem.no_heap`",
                    cur_fn.name, label
                ),
                span,
                notes: vec![],
                counterexample: BTreeMap::new(), counterexample_kind: None,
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
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0203".into(),
                                message: format!(
                                    "cannot call `inout self` method `{}` on immutable binding `{}`",
                                    label, v
                                ),
                                span: r_expr.span,
                                notes: vec![format!("declare `{}` with `var` or `inout`", v)],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                    }
                }
            }
        }

        let (resolved_slots, arity_ok) =
            self.canonicalize_call_args("method", label, explicit_params, args, span);

        let mut inferred_eff: BTreeMap<String, Vec<String>> = BTreeMap::new();
        if !m_eff_params.is_empty() {
            for ep in &m_eff_params {
                inferred_eff.entry(ep.clone()).or_default();
            }
            for (p, opt_ra) in explicit_params.iter().zip(resolved_slots.iter()) {
                let Some(ra) = opt_ra else { continue; };
                let p_base = self.resolve_base_type(&p.effective_type());
                let aty = self.infer_expr_type_expected(&ra.arg.value, Some(&p_base), var_types);
                let a_base = self.resolve_base_type(&aty);
                unify_effect_pattern(&p_base, &a_base, &m_eff_params, &mut inferred_eff);
            }
        }

        let mut param_arg_map: BTreeMap<String, Expr> = BTreeMap::new();
        let mut excl_inout_paths: Vec<(Vec<String>, Span, String)> = Vec::new();
        let mut excl_read_paths: Vec<(Vec<String>, Span, TypeExpr)> = Vec::new();
        let mut mutated_inout_targets: Vec<(String, TypeExpr)> = Vec::new();
        let mut indexed_inout_prefixes: Vec<String> = Vec::new();
        let mut field_inout_exprs: Vec<Expr> = Vec::new();
        if let Some(r_expr) = recv {
            let eff_recv = if !matches!(r_expr.kind, ExprKind::Ident(_)) {
                self.fn_state.cur_call_ret_syms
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
                self.fn_state.cur_call_ret_syms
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
                    var_types,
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
            let raw_eff_pty = p.effective_type();
            let eff_pty = if inferred_eff.is_empty() {
                raw_eff_pty
            } else {
                subst_type_expr_effects(&raw_eff_pty, &inferred_eff)
            };
            if matches!(self.resolve_base_type(&eff_pty), TypeExpr::Fn { .. })
                && let ExprKind::Ident(cb_name) = &a.value.kind
            {
                if cur_fn.is_pure && (mdecl.is_pure || m_is_effect_poly_pure) {
                    if let Some(vty) = var_types.get(cb_name) {
                        if let TypeExpr::Fn { effects, .. } = self.resolve_base_type(vty)
                            && !effects.is_empty()
                        {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0610".into(),
                                message: format!(
                                    "purity violation: `pure fn {}` cannot pass effectful callback `{}` (effects: {}) to `{}`",
                                    cur_fn.name,
                                    cb_name,
                                    effects.join(", "),
                                    label
                                ),
                                span: a.value.span,
                                notes: vec!["pass a pure callback or remove `pure` from the caller".into()],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                    } else if let Some(cb_fn) = self.defs.all_fns.get(cb_name) {
                        let cb_pure = cb_fn.is_pure || self.defs.inferred_pure_fns.contains(cb_name);
                        if !cb_pure {
                            let eff_desc = if cb_fn.effects.is_empty() {
                                "impure".to_string()
                            } else {
                                cb_fn.effects.join(", ")
                            };
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0610".into(),
                                message: format!(
                                    "purity violation: `pure fn {}` cannot pass non-pure callback `{}` ({}) to `{}`",
                                    cur_fn.name, cb_name, eff_desc, label
                                ),
                                span: a.value.span,
                                notes: vec![format!(
                                    "mark `{}` as `pure fn` or remove `pure` from `{}`",
                                    cb_name, cur_fn.name
                                )],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                    }
                }
                if caller_no_heap
                    && !var_types.contains_key(cb_name)
                    && self.defs.all_fns.contains_key(cb_name)
                    && !self.defs.no_heap_fns.contains(cb_name)
                {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0701".into(),
                        message: format!(
                            "`@mem.no_heap` contract violated in `{}`: callback `{}` passed to `{}` is not annotated `@mem.no_heap`",
                            cur_fn.name, cb_name, label
                        ),
                        span: a.value.span,
                        notes: vec![format!(
                            "annotate `{}` with `@mem.no_heap` to pass it on a no-alloc hot path",
                            cb_name
                        )],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
            }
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
            self.apply_expected_type_to_dot_variants(
                &a.value,
                Some(&eff_pty),
                env,
                smt_int_vars,
                smt_premises,
                var_types,
            );
            let actual_ty = self.infer_expr_type_expected(&a.value, Some(&eff_pty), var_types);
            self.record_hir_expr_type(&a.value, &actual_ty);
            self.upgrade_hir_expr_type_from_expected(&a.value, &actual_ty, &eff_pty);
            if let Some(ap) = extract_access_path(&a.value) {
                if p.is_inout {
                    for (prev_p, _, prev_lbl) in &excl_inout_paths {
                        if access_paths_overlap(prev_p, &ap) {
                            self.acc.diagnostics.push(Diagnostic {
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
                                counterexample: BTreeMap::new(), counterexample_kind: None,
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
                    self.acc.diagnostics.push(Diagnostic {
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
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                } else {
                    self.acc.generic_bound_uses.push((
                        interface.clone(),
                        type_head_name(&actual_ty),
                        a.value.span,
                    ));
                }
            } else if p.is_variadic {
                if let ExprKind::List(ref elems) = a.value.kind {
                    for elem in elems {
                        let ety = self.infer_expr_type_expected(elem, Some(&p.ty), var_types);
                        if !self.types_compatible(&p.ty, &ety) {
                            self.acc.diagnostics.push(Diagnostic {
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
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                        self.check_expr_satisfies_type(
                            elem,
                            &p.ty,
                            env,
                            smt_int_vars,
                            smt_premises,
                            var_types,
                            &format!("variadic argument `{}` of `{}`", p.name, label),
                            elem.span,
                        );
                    }
                }
            } else if !self.types_compatible(&eff_pty, &actual_ty) {
                self.acc.diagnostics.push(Diagnostic {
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
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            } else {
                self.check_fn_arg_liskov_subsumption(
                    &a.value,
                    &eff_pty,
                    var_types,
                    &format!("argument `{}` of `{}`", p.name, label),
                    a.value.span,
                );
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
                    var_types,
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
                    var_types,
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
                        ) || self.defs.bitfields.contains_key(&name)
                );
                if access_paths_overlap(ip, rp) && (!is_scalar || (ip.len() == 1 && rp.len() == 1 && ip[0] == rp[0])) {
                    self.acc.diagnostics.push(Diagnostic {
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
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
            }
        }
        self.check_nested_inout_exclusivity(label, recv, args);
        let req_arg_map: BTreeMap<String, Expr> = param_arg_map
            .iter()
            .map(|(k, v)| (k.clone(), self.replace_call_ret_syms(v)))
            .collect();
        let m_decl_key = (mdecl.span.file_id, mdecl.span.start, mdecl.span.end);
        let is_layer3_method = super::purity_ghost::is_erased_layer3_proof_fn(mdecl)
            || self.defs.erased_layer3_proof_spans.contains(&m_decl_key);
        let mdecl_nc = non_callable_idents_from_params(&mdecl.params);
        let caller_nc = non_callable_idents_from_type_map(var_types);
        let req_ctx = format!("precondition `requires` of `{}`", label);
        let mut req_items: Vec<(Expr, String, Span)> = Vec::with_capacity(mdecl.requires.len());
        for req in &mdecl.requires {
            if is_layer3_method && Self::has_unsafe_peano_quantifier(req) {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0752".into(),
                    message: format!(
                        "cannot bridge Layer-3 Peano theorem `{}` containing signed/bounded quantifier in `requires`",
                        label
                    ),
                    span,
                    notes: vec![
                        "quantify over `Nat` or `UInt64` in Layer-3 `requires` so Peano and L1 domains match".into(),
                    ],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
                continue;
            }
            let norm_req = if is_layer3_method {
                Self::normalize_peano_expr_for_l1(req)
            } else {
                req.clone()
            };
            let instantiated = substitute_expr_idents_with_non_callable_env(
                &norm_req,
                &req_arg_map,
                &mdecl_nc,
                &caller_nc,
            );
            req_items.push((instantiated, req_ctx.clone(), span));
        }
        self.check_predicate_obligations_batched(
            &req_items,
            env,
            smt_int_vars,
            smt_premises,
            "E0440",
            "E0441",
        );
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
            var_types,
            span,
        );
        for fexpr in &field_inout_exprs {
            if self.fn_state.cur_defer_field_inv_check {
                self.fn_state.pending_inout_field_inv_checks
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
        if arity_ok
            && !cur_fn.is_ghost
            && !self.fn_state.in_ghost
            && !fdecl.is_pub
            && !fdecl.is_pub_pkg
            && !fdecl.is_async
            && !fdecl.is_ghost
            && !fdecl.is_test
            && fdecl.name != "main"
            && fdecl.type_params.is_empty()
            && !self.defs.fn_overloads.get(fname).is_some_and(|v| v.len() > 1)
        {
            let mut arg_bounds = Vec::with_capacity(fdecl.params.len());
            for (p, opt_ra) in fdecl.params.iter().zip(resolved_slots.iter()) {
                if p.is_inout || !self.is_repr_int_ty(&p.ty) {
                    arg_bounds.push(None);
                } else if let Some(ra) = opt_ra {
                    let iv = env.eval_abs_int(&ra.arg.value, None).interval;
                    let (ty_min, ty_max, _, _) =
                        scalar_int_bounds_and_bits(self.scalar_kind_of_ty(&p.ty));
                    let lo = iv.min.max(ty_min);
                    let hi = iv.max.min(ty_max);
                    arg_bounds.push(if lo <= hi { Some((lo, hi)) } else { None });
                } else {
                    arg_bounds.push(None);
                }
            }
            let mut site_set = BTreeSet::new();
            site_set.insert((span.file_id, span.start, span.end));
            let mut single = BTreeMap::new();
            single.insert(fname.to_string(), (site_set, arg_bounds));
            merge_private_fn_call_bounds(&mut self.acc.private_fn_call_bounds, single);
        }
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
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0505".into(),
                                message: format!(
                                    "type `{}` does not implement trait `{}` required by `{}`",
                                    concrete_ty.display_name(),
                                    b,
                                    fname
                                ),
                                span,
                                notes: vec![format!("add `impl {} for {} {{ ... }}`", b, concrete_ty.display_name())],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        } else {
                            self.acc.generic_bound_uses.push((
                                b.clone(),
                                type_head_name(concrete_ty),
                                span,
                            ));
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
        let eff_params = fdecl.effect_params();
        let mut inferred_eff: BTreeMap<String, Vec<String>> = BTreeMap::new();
        if !eff_params.is_empty() {
            for ep in &eff_params {
                inferred_eff.entry(ep.clone()).or_default();
            }
            for (p, opt_ra) in fdecl.params.iter().zip(resolved_slots.iter()) {
                let Some(ra) = opt_ra else { continue; };
                let raw_p = p.effective_type();
                let inst_p = if inferred_tp.is_empty() {
                    raw_p
                } else {
                    subst_type_expr(&raw_p, &inferred_tp)
                };
                let p_base = self.resolve_base_type(&inst_p);
                let aty = self.infer_expr_type_expected(&ra.arg.value, Some(&p_base), var_types);
                let a_base = self.resolve_base_type(&aty);
                unify_effect_pattern(&p_base, &a_base, &eff_params, &mut inferred_eff);
            }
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
                self.fn_state.cur_call_ret_syms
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
            let tp_pty = if inferred_tp.is_empty() {
                raw_eff_pty
            } else {
                subst_type_expr(&raw_eff_pty, &inferred_tp)
            };
            let expected_pty = if inferred_eff.is_empty() {
                tp_pty
            } else {
                subst_type_expr_effects(&tp_pty, &inferred_eff)
            };
            let tp_elem_pty = if inferred_tp.is_empty() {
                p.ty.clone()
            } else {
                subst_type_expr(&p.ty, &inferred_tp)
            };
            let expected_elem_pty = if inferred_eff.is_empty() {
                tp_elem_pty
            } else {
                subst_type_expr_effects(&tp_elem_pty, &inferred_eff)
            };
            if ra.is_default {
                self.check_expr_satisfies_type(
                    &a.value,
                    &expected_pty,
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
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
            self.apply_expected_type_to_dot_variants(
                &a.value,
                Some(&expected_pty),
                env,
                smt_int_vars,
                smt_premises,
                var_types,
            );
            let actual_ty = self.infer_expr_type_expected(&a.value, Some(&expected_pty), var_types);
            self.record_hir_expr_type(&a.value, &actual_ty);
            self.upgrade_hir_expr_type_from_expected(&a.value, &actual_ty, &expected_pty);
            if let TypeExpr::Dyn { interface, .. } = &expected_pty {
                if !self.type_implements(&actual_ty, interface) {
                    self.acc.diagnostics.push(Diagnostic {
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
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                } else {
                    self.acc.generic_bound_uses.push((
                        interface.clone(),
                        type_head_name(&actual_ty),
                        a.value.span,
                    ));
                    if !matches!(actual_ty, TypeExpr::Dyn { .. })
                        && cur_fn.attrs.iter().any(|at| at.name == "mem.no_heap")
                    {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0701".into(),
                            message: format!(
                            "`@mem.no_heap` contract violated in `{}`: boxing `{}` into `dyn {}` allocates",
                            cur_fn.name,
                            actual_ty.display_name(),
                            interface
                        ),
                        span: a.value.span,
                        notes: vec![],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                }
            } else if p.is_variadic {
                if let ExprKind::List(ref elems) = a.value.kind {
                    for elem in elems {
                        let ety = self.infer_expr_type_expected(elem, Some(&expected_elem_pty), var_types);
                        if !self.types_compatible(&expected_elem_pty, &ety) {
                            self.acc.diagnostics.push(Diagnostic {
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
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                        self.check_expr_satisfies_type(
                            elem,
                            &expected_elem_pty,
                            env,
                            smt_int_vars,
                            smt_premises,
                            var_types,
                            &format!("variadic argument `{}` of `{}`", p.name, fname),
                            elem.span,
                        );
                    }
                }
            } else if !self.types_compatible(&expected_pty, &actual_ty) {
                self.acc.diagnostics.push(Diagnostic {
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
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            } else {
                self.check_fn_arg_liskov_subsumption(
                    &a.value,
                    &expected_pty,
                    var_types,
                    &format!("argument `{}` of `{}`", p.name, fname),
                    a.value.span,
                );
            }
            if p.is_inout {
                if let ExprKind::Ident(v) = &a.value.kind {
                    if !inout_vars_seen.insert(v.clone()) {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0501".into(),
                            message: format!(
                                "MVS exclusivity violation: variable `{}` passed to multiple `inout` parameters of `{}`",
                                v, fname
                            ),
                            span: a.value.span,
                            notes: vec!["Taut forbids overlapping mutable aliases".into()],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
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
                    var_types,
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
                            self.acc.diagnostics.push(Diagnostic {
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
                                counterexample: BTreeMap::new(), counterexample_kind: None,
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
                        ) || self.defs.bitfields.contains_key(&name)
                );
                if access_paths_overlap(ip, rp) && (!is_scalar || (ip.len() == 1 && rp.len() == 1 && ip[0] == rp[0])) {
                    self.acc.diagnostics.push(Diagnostic {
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
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
            }
        }
        self.check_nested_inout_exclusivity(fname, None, args);
        let req_arg_map: BTreeMap<String, Expr> = param_arg_map
            .iter()
            .map(|(k, v)| (k.clone(), self.replace_call_ret_syms(v)))
            .collect();
        let f_decl_key = (fdecl.span.file_id, fdecl.span.start, fdecl.span.end);
        let is_layer3_fn = super::purity_ghost::is_erased_layer3_proof_fn(fdecl)
            || self.defs.erased_layer3_proof_spans.contains(&f_decl_key);
        for req in &fdecl.requires {
            if is_layer3_fn && Self::has_unsafe_peano_quantifier(req) {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0752".into(),
                    message: format!(
                        "cannot bridge Layer-3 Peano theorem `{}` containing signed/bounded quantifier in `requires`",
                        fname
                    ),
                    span,
                    notes: vec![
                        "quantify over `Nat` or `UInt64` in Layer-3 `requires` so Peano and L1 domains match".into(),
                    ],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
                continue;
            }
            let norm_req = if is_layer3_fn {
                Self::normalize_peano_expr_for_l1(req)
            } else {
                req.clone()
            };
            let fdecl_nc = non_callable_idents_from_params(&fdecl.params);
            let caller_nc = non_callable_idents_from_type_map(var_types);
            let instantiated = substitute_expr_idents_with_non_callable_env(
                &norm_req,
                &req_arg_map,
                &fdecl_nc,
                &caller_nc,
            );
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
            var_types,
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
        self.check_nested_inout_exclusivity(label, None, args);
        if args.len() != expected_params.len() {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0202".into(),
                message: format!(
                    "function value `{}` expects {} argument(s), found {}",
                    label,
                    expected_params.len(),
                    args.len()
                ),
                span,
                notes: vec![],
                counterexample: BTreeMap::new(), counterexample_kind: None,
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
            self.apply_expected_type_to_dot_variants(
                &a.value,
                Some(ep),
                env,
                smt_int_vars,
                smt_premises,
                var_types,
            );
            let actual = self.infer_expr_type_expected(&a.value, Some(ep), var_types);
            if !self.is_reported_dot_variant_expr(&a.value) && !self.types_compatible(ep, &actual) {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0205".into(),
                    message: format!(
                        "type mismatch calling `{}`: expected `{}`, found `{}`",
                        label,
                        ep.display_name(),
                        actual.display_name()
                    ),
                    span: a.value.span,
                    notes: vec![],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            } else {
                self.check_expr_satisfies_type(
                    &a.value,
                    ep,
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
                    &format!("argument #{} of higher-order `{}`", idx + 1, label),
                    a.value.span,
                );
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_variant_ctor_args(
        &mut self,
        label: &str,
        vi: &VariantInfo,
        args: &[CallArg],
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        var_types: &BTreeMap<String, TypeExpr>,
        span: Span,
    ) {
        let short_v = label.rsplit('.').next().unwrap_or(label);
        let ed_vd = self.defs.enums.get(&vi.enum_name).and_then(|ed| {
            ed.variants
                .iter()
                .find(|v| v.name == short_v)
                .map(|vd| (ed.clone(), vd.clone()))
        });
        if let Some((ref ed, ref vd)) = ed_vd
            && vd.is_named_fields()
            && !vd.fields.is_empty()
        {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0204".into(),
                message: format!(
                    "enum variant `{}.{}` has named fields; construct it with `{} {{ ... }}`",
                    strip_pkg_prefix(&ed.name),
                    vd.name,
                    label
                ),
                span,
                notes: vec![],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
            return;
        }
        if args.len() != vi.payload_tys.len() {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0202".into(),
                message: format!(
                    "variant `{}` expects {} argument(s), found {}",
                    label,
                    vi.payload_tys.len(),
                    args.len()
                ),
                span,
                notes: vec![],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }
        let mut esubst = BTreeMap::new();
        if let Some(ed) = self.defs.enums.get(&vi.enum_name).cloned() {
            if !ed.type_params.is_empty() {
                for (pty, a) in vi.payload_tys.iter().zip(args.iter()) {
                    let aty = self.infer_expr_type(&a.value, var_types);
                    self.unify_type_pattern(pty, &aty, &ed.type_params, &mut esubst);
                }
                for (tp, ta) in &esubst {
                    if ta.display_name() != "Any" && !self.fn_state.cur_type_params.contains(&ta.display_name()) {
                        if let Some(bounds) = ed.type_param_bounds.get(tp) {
                            for b in bounds {
                                if !self.type_implements(ta, b) {
                                    self.acc.diagnostics.push(Diagnostic {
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
                                        counterexample: BTreeMap::new(), counterexample_kind: None,
                                    });
                                }
                            }
                        }
                    }
                }
            }
        }
        let mut field_exprs: Vec<(String, TypeExpr, Expr)> = Vec::new();
        for (idx, (pty, a)) in vi.payload_tys.iter().zip(args.iter()).enumerate() {
            let expected = if esubst.is_empty() {
                pty.clone()
            } else {
                subst_type_expr(pty, &esubst)
            };
            self.apply_expected_type_to_dot_variants(
                &a.value,
                Some(&expected),
                env,
                smt_int_vars,
                smt_premises,
                var_types,
            );
            let actual_ty = self.infer_enum_payload_arg_type(&a.value, &expected, var_types);
            if !self.is_reported_dot_variant_expr(&a.value)
                && !self.types_compatible(&expected, &actual_ty)
            {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0205".into(),
                    message: format!(
                        "variant `{}` payload expects `{}`, found `{}`",
                        label,
                        expected.display_name(),
                        actual_ty.display_name()
                    ),
                    span: a.value.span,
                    notes: vec![],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
            self.check_expr_satisfies_type(
                &a.value,
                &expected,
                env,
                smt_int_vars,
                smt_premises,
                var_types,
                &format!("variant `{}` payload #{}", label, idx + 1),
                a.value.span,
            );
            if let Some((_, ref vd)) = ed_vd
                && let Some(fd) = vd.fields.get(idx)
            {
                field_exprs.push((fd.name.clone(), expected, a.value.clone()));
            }
        }
        if let Some((ed, vd)) = ed_vd
            && field_exprs.len() == vd.fields.len()
        {
            self.check_variant_where_obligation(
                &ed,
                &vd,
                &field_exprs,
                env,
                smt_int_vars,
                smt_premises,
                var_types,
                span,
            );
        }
    }

}
