use super::*;

impl CheckerCtx {
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_expr_call_field(
        &mut self,
        expr: &Expr,
        callee: &Expr,
        target: &Expr,
        field: &str,
        args: &[CallArg],
        cur_fn: &FnDecl,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
        mutable_vars: &BTreeSet<String>,
        active_mutate: &Option<String>,
        saw_return: &mut bool,
        lambdas_checked: &mut bool,
    ) {
                let is_enum_ctor = matches!(&target.kind, ExprKind::Ident(ename)
                    if self.defs.enum_variants.contains_key(&format!("{}.{}", ename, field)));
                if is_enum_ctor {
                    if let ExprKind::Ident(ename) = &target.kind {
                        if let Some(vi) =
                            self.defs.enum_variants.get(&format!("{}.{}", ename, field)).cloned()
                        {
                            self.check_variant_ctor_args(
                                &format!("{}.{}", ename, field),
                                &vi,
                                args,
                                env,
                                smt_int_vars,
                                smt_premises,
                                var_types,
                                expr.span,
                            );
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
                            if let Some((ta, distinct_ty, base_ty)) =
                                self.resolve_distinct_ctor_target(target, field, var_types)
                            {
                                self.check_distinct_ctor_call(
                                    &ta,
                                    &distinct_ty,
                                    &base_ty,
                                    field,
                                    args,
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                    var_types,
                                    expr.span,
                                );
                                *lambdas_checked = true;
                            } else if !raw_cands.is_empty() {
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
                                                if ta.display_name() != "Any" && !self.fn_state.cur_type_params.contains(&ta.display_name()) {
                                                    if let Some(bounds) = mdecl.type_param_bounds.get(tp) {
                                                        for b in bounds {
                                                            if !self.type_implements(ta, b) {
                                                                self.acc.diagnostics.push(Diagnostic {
                                                                    code: "E0505".into(),
                                                                    message: format!(
                                                                        "type `{}` does not satisfy trait bound `{}` for type parameter `{}` of `{}.{}`",
                                                                        ta.display_name(),
                                                                        b,
                                                                        tp,
                                                                        tname,
                                                                        field
                                                                    ),
                                                                    span: expr.span,
                                                                    notes: vec![format!("add `impl {} for {} {{ ... }}`", b, ta.display_name())],
                                                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                                                });
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                        let (inst, extra_targs) = self.instantiate_assoc_method_from_args_with_targs(&inst0, args, var_types);
                                        let mut all_targs = type_args.clone();
                                        all_targs.extend(extra_targs);
                                        self.fn_state.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                        self.record_hir_method_call(
                                            expr,
                                            inst_ty.clone(),
                                            field,
                                            false,
                                            &inst,
                                            all_targs,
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
                                        *lambdas_checked = true;
                                    }
                                    Err(diag) => {
                                        self.acc.diagnostics.push(diag);
                                        *lambdas_checked = true;
                                    }
                                }
                            } else if (field == "empty"
                                && args.is_empty()
                                && matches!(
                                    tname.as_str(),
                                    "GhostSeq" | "GhostMap" | "GhostSet" | "GhostMultiset"
                                ))
                                || (args.len() == 1
                                    && matches!(
                                        (tname.as_str(), field),
                                        ("Option", "Some") | ("Result", "Ok" | "Err")
                                    ))
                            {
                                *lambdas_checked = true;
                            } else {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0207".into(),
                                    message: format!(
                                        "unknown associated method `{}` on type `{}`",
                                        field, tname
                                    ),
                                    span: expr.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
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
                        if (field == "empty"
                            && args.is_empty()
                            && matches!(
                                tname.as_str(),
                                "GhostSeq" | "GhostMap" | "GhostSet" | "GhostMultiset"
                            ))
                            || (args.len() == 1
                                && matches!(
                                    (tname.as_str(), field),
                                    ("Option", "Some") | ("Result", "Ok" | "Err")
                                ))
                        {
                            *lambdas_checked = true;
                        // `@distinct` boundary constructor `Type.from(x)` / `Type.new(x)` (`D-54`)
                        } else if let Some((ta, distinct_ty, base_ty)) =
                            self.resolve_distinct_ctor_target(target, field, var_types)
                        {
                            self.check_distinct_ctor_call(
                                &ta,
                                &distinct_ty,
                                &base_ty,
                                field,
                                args,
                                env,
                                smt_int_vars,
                                smt_premises,
                                var_types,
                                expr.span,
                            );
                            *lambdas_checked = true;
                        // Bitfield `from_raw(val)` constructor
                        } else if field == "from_raw" && self.defs.bitfields.contains_key(tname) {
                            if args.len() != 1 {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0202".into(),
                                    message: format!(
                                        "`{}.from_raw` expects 1 argument, found {}",
                                        tname,
                                        args.len()
                                    ),
                                    span: expr.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                });
                            }
                            *lambdas_checked = true;
                        } else if let Some(res) = self.resolve_assoc_method_overload(tname, field, &[], args, var_types, expr.span) {
                            match res {
                                Ok(mdecl) => {
                                    let (inst, inferred_targs) = self.instantiate_assoc_method_from_args_with_targs(&mdecl, args, var_types);
                                    self.fn_state.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                    self.record_hir_method_call(
                                        expr,
                                        named_ty(tname),
                                        field,
                                        false,
                                        &inst,
                                        inferred_targs,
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
                                Err(diag) => self.acc.diagnostics.push(diag),
                            }
                            *lambdas_checked = true;
                        } else {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0207".into(),
                                message: format!(
                                    "unknown associated method `{}` on type `{}`",
                                    field, tname
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                    } else if !var_types.contains_key(tname)
                        && self
                            .defs.file_visibility
                            .get(if target.span.file_id != 0 {
                                target.span.file_id as usize
                            } else {
                                self.fn_state.cur_file_id as usize
                            })
                            .is_some_and(|v| v.imported_namespaces.contains_key(tname))
                    {
                        let use_fid = if target.span.file_id != 0 {
                            target.span.file_id
                        } else {
                            self.fn_state.cur_file_id
                        };
                        let imp_path = self.defs.file_visibility[use_fid as usize]
                            .imported_namespaces
                            .get(tname)
                            .map(|(_, p)| p.clone())
                            .unwrap_or_default();
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0106".into(),
                            message: format!(
                                "item `{}` not found in module `{}` (`{}`)",
                                field, tname, imp_path
                            ),
                            span: expr.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                        *lambdas_checked = true;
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
                            && matches!(self.resolve_base_type(&recv_ty), TypeExpr::Named { ref name, .. } if self.defs.bitfields.contains_key(name))
                        {
                            self.check_bitfield_raw_arity(args, expr.span);
                            *lambdas_checked = true;
                        } else if field == "raw"
                            && let Some((ta, _)) = self.distinct_type_info(&recv_ty)
                        {
                            if !args.is_empty() {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0202".into(),
                                    message: format!(
                                        "`{}.raw()` expects 0 arguments",
                                        recv_ty.display_name()
                                    ),
                                    span: expr.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                });
                            } else {
                                self.check_distinct_raw_gate_policy(&ta, &recv_ty, cur_fn, expr.span);
                                if expr.id.is_valid() {
                                    self.acc.hir.distinct_raw_nodes.insert(expr.id);
                                }
                            }
                            *lambdas_checked = true;
                        } else if let Some(res) = self.resolve_method_overload(&recv_ty, field, &[], args, var_types, expr.span) {
                            match res {
                                Ok(mdecl) => {
                                    let (inst, inferred_targs) = self.instantiate_method_from_args_with_targs(&mdecl, true, args, var_types);
                                    self.fn_state.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                    self.record_hir_method_call(
                                        expr,
                                        recv_ty.clone(),
                                        field,
                                        true,
                                        &inst,
                                        inferred_targs,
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
                                    if field == "tag"
                                        && args.is_empty()
                                        && matches!(self.resolve_base_type(&recv_ty), TypeExpr::Named { ref name, .. } if self.defs.enums.get(name).is_some_and(|e| taut_syntax::layout::explicit_int_repr_attr(&e.attrs).is_some() && e.variants.iter().all(|v| v.fields.is_empty())))
                                    {
                                        if let Some(sym) = self
                                            .fn_state
                                            .cur_call_ret_syms
                                            .get(&(expr.span.start, expr.span.end))
                                            .cloned()
                                        {
                                            if let Some(src_path) = expr_simple_path(target) {
                                                env.diffs.insert((sym.clone(), src_path.clone()), 0);
                                                env.diffs.insert((src_path.clone(), sym.clone()), 0);
                                                env.add_linear_var_eq(&sym, &src_path);
                                            }
                                            smt_int_vars.insert(sym.clone());
                                            smt_premises.push((
                                                Self::make_bind_eq(sym, expr.clone(), expr.span),
                                                BTreeMap::new(),
                                            ));
                                        }
                                    }
                                }
                                Err(diag) => self.acc.diagnostics.push(diag),
                            }
                            *lambdas_checked = true;
                        } else {
                            let raw_fty = self.infer_expr_type(callee, var_types);
                            if let TypeExpr::Fn { params, ret, contract, .. } = self.resolve_base_type(&raw_fty) {
                                if callee.id.is_valid() {
                                    self.fn_state.cur_expr_types.insert(callee.id, raw_fty.clone());
                                    self.acc.hir.record_expr_type(callee.id, &raw_fty);
                                }
                                self.check_indirect_fn_call_with_contract(
                                    &format!("{}.{}", recv_ty.display_name(), field),
                                    &params,
                                    ret.as_deref(),
                                    contract.as_deref(),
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
                                *lambdas_checked = true;
                            } else if let Some(res) = self.resolve_method_overload(&raw_fty, "call", &[], args, var_types, expr.span) {
                                match res {
                                    Ok(cm) => {
                                        let (inst, inferred_targs) = self.instantiate_method_from_args_with_targs(&cm, true, args, var_types);
                                        self.fn_state.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                        self.record_hir_method_call(
                                            expr,
                                            raw_fty.clone(),
                                            "call",
                                            true,
                                            &inst,
                                            inferred_targs,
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
                                    Err(diag) => self.acc.diagnostics.push(diag),
                                }
                                *lambdas_checked = true;
                            } else if self.builtin_structural_method_ret(&recv_ty, field, args.len()).is_some()
                                || (field == "into" && args.is_empty() && self.has_any_from_impl_for_src(&recv_ty))
                            {
                                if matches!(field, "eq" | "cmp")
                                    && args.len() == 1
                                    && self.distinct_type_info(&recv_ty).is_some()
                                {
                                    let arg_ty = self.infer_expr_type(&args[0].value, var_types);
                                    if !self.types_compatible(&recv_ty, &arg_ty) {
                                        self.acc.diagnostics.push(Diagnostic {
                                            code: "E0205".into(),
                                            message: format!(
                                                "`{}.{}` expects `{}`, found `{}`",
                                                recv_ty.display_name(),
                                                field,
                                                recv_ty.display_name(),
                                                arg_ty.display_name()
                                            ),
                                            span: args[0].value.span,
                                            notes: vec![],
                                            counterexample: BTreeMap::new(), counterexample_kind: None,
                                        });
                                    }
                                }
                                *lambdas_checked = true;
                            } else if recv_ty.display_name() != "Any" {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0207".into(),
                                    message: format!(
                                        "unknown method `{}` on type `{}`",
                                        field,
                                        recv_ty.display_name()
                                    ),
                                    span: expr.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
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
                    if field == "raw"
                        && matches!(self.resolve_base_type(&recv_ty), TypeExpr::Named { ref name, .. } if self.defs.bitfields.contains_key(name))
                    {
                        self.check_bitfield_raw_arity(args, expr.span);
                        *lambdas_checked = true;
                    } else if field == "raw"
                        && let Some((ta, _)) = self.distinct_type_info(&recv_ty)
                    {
                        if !args.is_empty() {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0202".into(),
                                message: format!(
                                    "`{}.raw()` expects 0 arguments",
                                    recv_ty.display_name()
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        } else {
                            self.check_distinct_raw_gate_policy(&ta, &recv_ty, cur_fn, expr.span);
                            if expr.id.is_valid() {
                                self.acc.hir.distinct_raw_nodes.insert(expr.id);
                            }
                        }
                        *lambdas_checked = true;
                    } else if let Some(res) = self.resolve_method_overload(&recv_ty, field, &[], args, var_types, expr.span) {
                        match res {
                            Ok(mdecl) => {
                                let (inst, inferred_targs) = self.instantiate_method_from_args_with_targs(&mdecl, true, args, var_types);
                                self.fn_state.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                self.record_hir_method_call(
                                    expr,
                                    recv_ty.clone(),
                                    field,
                                    true,
                                    &inst,
                                    inferred_targs,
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
                                if field == "tag"
                                    && args.is_empty()
                                    && matches!(self.resolve_base_type(&recv_ty), TypeExpr::Named { ref name, .. } if self.defs.enums.get(name).is_some_and(|e| taut_syntax::layout::explicit_int_repr_attr(&e.attrs).is_some() && e.variants.iter().all(|v| v.fields.is_empty())))
                                {
                                    if let Some(sym) = self
                                        .fn_state
                                        .cur_call_ret_syms
                                        .get(&(expr.span.start, expr.span.end))
                                        .cloned()
                                    {
                                        if let Some(src_path) = expr_simple_path(target) {
                                            env.diffs.insert((sym.clone(), src_path.clone()), 0);
                                            env.diffs.insert((src_path.clone(), sym.clone()), 0);
                                            env.add_linear_var_eq(&sym, &src_path);
                                        }
                                        smt_int_vars.insert(sym.clone());
                                        smt_premises.push((
                                            Self::make_bind_eq(sym, expr.clone(), expr.span),
                                            BTreeMap::new(),
                                        ));
                                    }
                                }
                            }
                            Err(diag) => self.acc.diagnostics.push(diag),
                        }
                        *lambdas_checked = true;
                    } else {
                        let raw_fty = self.infer_expr_type(callee, var_types);
                        if let TypeExpr::Fn { params, ret, contract, .. } = self.resolve_base_type(&raw_fty) {
                            if callee.id.is_valid() {
                                self.fn_state.cur_expr_types.insert(callee.id, raw_fty.clone());
                                self.acc.hir.record_expr_type(callee.id, &raw_fty);
                            }
                            self.check_indirect_fn_call_with_contract(
                                &format!("{}.{}", recv_ty.display_name(), field),
                                &params,
                                ret.as_deref(),
                                contract.as_deref(),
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
                            *lambdas_checked = true;
                        } else if let Some(res) = self.resolve_method_overload(&raw_fty, "call", &[], args, var_types, expr.span) {
                            match res {
                                Ok(cm) => {
                                    let (inst, inferred_targs) = self.instantiate_method_from_args_with_targs(&cm, true, args, var_types);
                                    self.fn_state.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                    self.record_hir_method_call(
                                        expr,
                                        raw_fty.clone(),
                                        "call",
                                        true,
                                        &inst,
                                        inferred_targs,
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
                                Err(diag) => self.acc.diagnostics.push(diag),
                            }
                            *lambdas_checked = true;
                        } else if self.builtin_structural_method_ret(&recv_ty, field, args.len()).is_some()
                            || (field == "into" && args.is_empty() && self.has_any_from_impl_for_src(&recv_ty))
                        {
                            *lambdas_checked = true;
                        } else if recv_ty.display_name() != "Any" {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0207".into(),
                                message: format!(
                                    "unknown method `{}` on type `{}`",
                                    field,
                                    recv_ty.display_name()
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                    }
                }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_expr_call_generic_inst(
        &mut self,
        expr: &Expr,
        inner: &Expr,
        type_args: &Vec<TypeExpr>,
        args: &[CallArg],
        cur_fn: &FnDecl,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
        mutable_vars: &BTreeSet<String>,
        active_mutate: &Option<String>,
        saw_return: &mut bool,
        lambdas_checked: &mut bool,
    ) {
                if let ExprKind::Ident(fname) = &inner.kind {
                    if matches!(
                        fname.as_str(),
                        "size_of" | "align_of" | "offset_of" | "type_name" | "size_of_c" | "align_of_c" | "offset_of_c"
                    ) && !self.defs.fn_overloads.contains_key(fname.as_str())
                    {
                        self.maybe_warn_legacy_type_info(fname, expr.span, cur_fn);
                    }
                    if fname == "offset_of" && ((type_args.len() == 2 && args.is_empty()) || (type_args.len() == 1 && args.len() == 1)) {
                        let tname = type_args[0].display_name();
                        let field_opt = if type_args.len() == 2 && args.is_empty() {
                            Some(type_args[1].display_name())
                        } else if let ExprKind::Str(s) = &args[0].value.kind {
                            Some(s.clone())
                        } else {
                            None
                        };
                        match field_opt {
                            Some(field_name) => {
                                if self.defs.layout.offset_of(&tname, &field_name).is_none() {
                                    self.acc.diagnostics.push(Diagnostic {
                                        code: "E0206".into(),
                                        message: format!(
                                            "unknown field `{}` on type `{}` in `offset_of`",
                                            field_name, tname
                                        ),
                                        span: expr.span,
                                        notes: vec![],
                                        counterexample: BTreeMap::new(), counterexample_kind: None,
                                    });
                                }
                            }
                            None => {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: "`offset_of` expects `offset_of[TypeName, field]()` or `offset_of[TypeName](\"field\")`".into(),
                                    span: expr.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                });
                            }
                        }
                        *lambdas_checked = true;
                    } else if fname == "refine_cast" && args.len() == 1 {
                        let dst_ty = type_args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                        match self.eval_refinement_cast(
                            &args[0].value,
                            &dst_ty,
                            env,
                            smt_int_vars,
                            smt_premises,
                            var_types,
                        ) {
                            CastVerdict::Infallible => {
                                let src_ty = self.infer_expr_type(&args[0].value, var_types);
                                let ty_dep = self.type_depends_on_active_tparam(&src_ty)
                                    || self.type_depends_on_active_tparam(&dst_ty);
                                self.record_infallible_cast(expr.id, ty_dep);
                                if expr.id.is_valid() {
                                    self.acc.refine_cast_types.insert(expr.id, dst_ty.clone());
                                }
                                self.push_proof(
                                    ObligationKind::Safety,
                                    ObligationCategory::Cast,
                                    ProofTier::L0Fast,
                                    expr.span,
                                    format!(
                                        "refine_cast[{}] proved infallible (direct `{}`)",
                                        dst_ty.display_name(),
                                        dst_ty.display_name()
                                    ),
                                );
                            }
                            CastVerdict::Fallible => {
                                if expr.id.is_valid() {
                                    self.acc.refine_cast_types.insert(
                                        expr.id,
                                        generic_ty("Result", vec![dst_ty, named_ty("Text")]),
                                    );
                                }
                            }
                            CastVerdict::Disjoint(reason) => {
                                if expr.id.is_valid() {
                                    self.acc.refine_cast_types.insert(
                                        expr.id,
                                        generic_ty("Result", vec![dst_ty.clone(), named_ty("Text")]),
                                    );
                                }
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0416".into(),
                                    message: format!(
                                        "impossible `refine_cast[{}]`: source and target refinements are provably disjoint",
                                        dst_ty.display_name()
                                    ),
                                    span: expr.span,
                                    notes: vec![reason],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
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
                                                self.acc.diagnostics.push(Diagnostic {
                                                    code: "E0505".into(),
                                                    message: format!(
                                                        "type `{}` does not satisfy trait bound `{}` for type parameter `{}` of `{}`",
                                                        ta.display_name(),
                                                        b,
                                                        tp,
                                                        fname
                                                    ),
                                                    span: expr.span,
                                                    notes: vec![format!("add `impl {} for {} {{ ... }}`", b, ta.display_name())],
                                                    counterexample: BTreeMap::new(), counterexample_kind: None,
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
                                self.fn_state.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst_fn.clone());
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
                            Err(diag) => self.acc.diagnostics.push(diag),
                        }
                        *lambdas_checked = true;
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
                                    let (inst, extra_targs) = self.instantiate_assoc_method_from_args_with_targs(&inst0, args, var_types);
                                    let mut all_targs = type_args.clone();
                                    all_targs.extend(extra_targs);
                                    self.fn_state.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                    self.record_hir_method_call(
                                        expr,
                                        inst_ty.clone(),
                                        "new",
                                        false,
                                        &inst,
                                        all_targs,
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
                                Err(diag) => self.acc.diagnostics.push(diag),
                            }
                            *lambdas_checked = true;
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
                                                        self.acc.diagnostics.push(Diagnostic {
                                                            code: "E0505".into(),
                                                            message: format!(
                                                                "type `{}` does not satisfy trait bound `{}` for type parameter `{}` of `{}.{}`",
                                                                ta.display_name(),
                                                                b,
                                                                tp,
                                                                tname,
                                                                field
                                                            ),
                                                            span: expr.span,
                                                            notes: vec![format!("add `impl {} for {} {{ ... }}`", b, ta.display_name())],
                                                            counterexample: BTreeMap::new(), counterexample_kind: None,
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
                                        let (inst, extra_targs) = self.instantiate_assoc_method_from_args_with_targs(&pre, args, var_types);
                                        let mut all_targs = type_args.clone();
                                        all_targs.extend(extra_targs);
                                        self.fn_state.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                        self.record_hir_method_call(
                                            expr,
                                            named_ty(tname),
                                            field,
                                            false,
                                            &inst,
                                            all_targs,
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
                                    Err(diag) => self.acc.diagnostics.push(diag),
                                }
                                *lambdas_checked = true;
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
                                                    self.acc.diagnostics.push(Diagnostic {
                                                        code: "E0505".into(),
                                                        message: format!(
                                                            "type `{}` does not satisfy trait bound `{}` for type parameter `{}` of `{}.{}`",
                                                            ta.display_name(),
                                                            b,
                                                            tp,
                                                            recv_ty.display_name(),
                                                            field
                                                        ),
                                                        span: expr.span,
                                                        notes: vec![format!("add `impl {} for {} {{ ... }}`", b, ta.display_name())],
                                                        counterexample: BTreeMap::new(), counterexample_kind: None,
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
                                    let (inst, extra_targs) = self.instantiate_method_from_args_with_targs(&pre, true, args, var_types);
                                    let mut all_targs = type_args.clone();
                                    all_targs.extend(extra_targs);
                                    self.fn_state.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                    self.record_hir_method_call(
                                        expr,
                                        recv_ty.clone(),
                                        field,
                                        true,
                                        &inst,
                                        all_targs,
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
                                    if field == "tag"
                                        && args.is_empty()
                                        && matches!(self.resolve_base_type(&recv_ty), TypeExpr::Named { ref name, .. } if self.defs.enums.get(name).is_some_and(|e| taut_syntax::layout::explicit_int_repr_attr(&e.attrs).is_some() && e.variants.iter().all(|v| v.fields.is_empty())))
                                    {
                                        if let Some(sym) = self
                                            .fn_state
                                            .cur_call_ret_syms
                                            .get(&(expr.span.start, expr.span.end))
                                            .cloned()
                                        {
                                            if let Some(src_path) = expr_simple_path(target) {
                                                env.diffs.insert((sym.clone(), src_path.clone()), 0);
                                                env.diffs.insert((src_path.clone(), sym.clone()), 0);
                                                env.add_linear_var_eq(&sym, &src_path);
                                            }
                                            smt_int_vars.insert(sym.clone());
                                            smt_premises.push((
                                                Self::make_bind_eq(sym, expr.clone(), expr.span),
                                                BTreeMap::new(),
                                            ));
                                        }
                                    }
                                }
                                Err(diag) => self.acc.diagnostics.push(diag),
                            }
                            *lambdas_checked = true;
                        } else if self.builtin_structural_method_ret(&recv_ty, field, args.len()).is_some()
                            || (field == "into" && args.is_empty() && self.has_any_from_impl_for_src(&recv_ty))
                        {
                            *lambdas_checked = true;
                        } else if recv_ty.display_name() != "Any" {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0207".into(),
                                message: format!(
                                    "unknown method `{}` on type `{}`",
                                    field,
                                    recv_ty.display_name()
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                    }
                }
    }
}
