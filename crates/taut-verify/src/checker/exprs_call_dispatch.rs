use super::*;

impl CheckerCtx {
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_expr_call(
        &mut self,
        expr: &Expr,
        callee: &Expr,
        args: &[CallArg],
        cur_fn: &FnDecl,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
        mutable_vars: &BTreeSet<String>,
        active_mutate: &Option<String>,
        saw_return: &mut bool,
    ) {
        // Handle verification-only `reveal(fn_name)` before generic argument checking so the
        // target function identifier is validated against known functions and revealed in SMT scope.
        if let ExprKind::Ident(fname) = &callee.kind {
            if fname == "reveal" {
                self.check_reveal_call(args, env, expr.span);
                return;
            }
        }
        // Check non-lambda arguments upfront; lambda arguments are checked with bidirectional expected fn types!
        // Skip arg 0 for type/function-name reflection builtins (`size_of`, `align_of`, `offset_of`, `c_fn_ptr`)
        // whose first argument is a TypeName or function identifier rather than a value expression.
        let skip_special_arg0 = matches!(
            &callee.kind,
            ExprKind::Ident(fname)
                if matches!(fname.as_str(), "size_of" | "align_of" | "offset_of" | "c_fn_ptr")
        );
        for (arg_idx, a) in args.iter().enumerate() {
            if arg_idx == 0 && skip_special_arg0 {
                continue;
            }
            if !matches!(a.value.kind, ExprKind::Lambda { .. }) {
                self.check_expr(
                    &a.value,
                    cur_fn,
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
                    mutable_vars,
                    active_mutate,
                    saw_return,
                );
            }
        }
        let mut lambdas_checked = false;
        match &callee.kind {
            ExprKind::Field { target, field }
                if field == "parse"
                    && matches!(&target.kind, ExprKind::Ident(rname) if self.records.contains_key(rname) && self.resolve_assoc_method_sig(rname, "parse").is_none()) =>
            {
                if let ExprKind::Ident(rname) = &target.kind {
                    if let Some(rec) = self.records.get(rname) {
                        if args.len() != rec.fields.len() {
                            self.diagnostics.push(Diagnostic {
                                code: "E0202".into(),
                                message: format!(
                                    "`{}.parse` expects {} argument(s), found {}",
                                    rname,
                                    rec.fields.len(),
                                    args.len()
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                }
            }
            ExprKind::Field { target, field } => {
                let is_enum_ctor = matches!(&target.kind, ExprKind::Ident(ename)
                    if self.enum_variants.contains_key(&format!("{}.{}", ename, field)));
                if is_enum_ctor {
                    if let ExprKind::Ident(ename) = &target.kind {
                        if let Some(vi) =
                            self.enum_variants.get(&format!("{}.{}", ename, field)).cloned()
                        {
                            self.check_variant_ctor_args(&format!("{}.{}", ename, field), &vi, args, var_types, expr.span);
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
                                lambdas_checked = true;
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
                                                if ta.display_name() != "Any" && !self.cur_type_params.contains(&ta.display_name()) {
                                                    if let Some(bounds) = mdecl.type_param_bounds.get(tp) {
                                                        for b in bounds {
                                                            if !self.type_implements(ta, b) {
                                                                self.diagnostics.push(Diagnostic {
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
                                                                    counterexample: BTreeMap::new(),
                                                                });
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                        let inst = self.instantiate_assoc_method_from_args(&inst0, args, var_types);
                                        self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                        self.record_hir_method_call(
                                            expr,
                                            inst_ty.clone(),
                                            field,
                                            false,
                                            &inst,
                                            type_args.clone(),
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
                                        lambdas_checked = true;
                                    }
                                    Err(diag) => {
                                        self.diagnostics.push(diag);
                                        lambdas_checked = true;
                                    }
                                }
                            } else if field == "empty"
                                && args.is_empty()
                                && matches!(
                                    tname.as_str(),
                                    "GhostSeq" | "GhostMap" | "GhostSet" | "GhostMultiset"
                                )
                            {
                                lambdas_checked = true;
                            } else {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0207".into(),
                                    message: format!(
                                        "unknown associated method `{}` on type `{}`",
                                        field, tname
                                    ),
                                    span: expr.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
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
                        if field == "empty"
                            && args.is_empty()
                            && matches!(
                                tname.as_str(),
                                "GhostSeq" | "GhostMap" | "GhostSet" | "GhostMultiset"
                            )
                        {
                            lambdas_checked = true;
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
                            lambdas_checked = true;
                        // Bitfield `from_raw(val)` constructor
                        } else if field == "from_raw" && self.bitfields.contains_key(tname) {
                            if args.len() != 1 {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0202".into(),
                                    message: format!(
                                        "`{}.from_raw` expects 1 argument, found {}",
                                        tname,
                                        args.len()
                                    ),
                                    span: expr.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                            lambdas_checked = true;
                        } else if let Some(res) = self.resolve_assoc_method_overload(tname, field, &[], args, var_types, expr.span) {
                            match res {
                                Ok(mdecl) => {
                                    let inst = self.instantiate_assoc_method_from_args(&mdecl, args, var_types);
                                    self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                    self.record_hir_method_call(
                                        expr,
                                        named_ty(tname),
                                        field,
                                        false,
                                        &inst,
                                        Vec::new(),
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
                                Err(diag) => self.diagnostics.push(diag),
                            }
                            lambdas_checked = true;
                        } else {
                            self.diagnostics.push(Diagnostic {
                                code: "E0207".into(),
                                message: format!(
                                    "unknown associated method `{}` on type `{}`",
                                    field, tname
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    } else if !var_types.contains_key(tname)
                        && self
                            .file_visibility
                            .get(if target.span.file_id != 0 {
                                target.span.file_id as usize
                            } else {
                                self.cur_file_id as usize
                            })
                            .is_some_and(|v| v.imported_namespaces.contains_key(tname))
                    {
                        let use_fid = if target.span.file_id != 0 {
                            target.span.file_id
                        } else {
                            self.cur_file_id
                        };
                        let imp_path = self.file_visibility[use_fid as usize]
                            .imported_namespaces
                            .get(tname)
                            .map(|(_, p)| p.clone())
                            .unwrap_or_default();
                        self.diagnostics.push(Diagnostic {
                            code: "E0106".into(),
                            message: format!(
                                "item `{}` not found in module `{}` (`{}`)",
                                field, tname, imp_path
                            ),
                            span: expr.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(),
                        });
                        lambdas_checked = true;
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
                            && matches!(self.resolve_base_type(&recv_ty), TypeExpr::Named { ref name, .. } if self.bitfields.contains_key(name))
                        {
                            self.check_bitfield_raw_arity(args, expr.span);
                            lambdas_checked = true;
                        } else if field == "raw" && self.distinct_type_info(&recv_ty).is_some() {
                            if !args.is_empty() {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0202".into(),
                                    message: format!(
                                        "`{}.raw()` expects 0 arguments",
                                        recv_ty.display_name()
                                    ),
                                    span: expr.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            } else if expr.id.is_valid() {
                                self.hir.distinct_raw_nodes.insert(expr.id);
                            }
                            lambdas_checked = true;
                        } else if let Some(res) = self.resolve_method_overload(&recv_ty, field, &[], args, var_types, expr.span) {
                            match res {
                                Ok(mdecl) => {
                                    let inst = self.instantiate_method_from_args(&mdecl, true, args, var_types);
                                    self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                    self.record_hir_method_call(
                                        expr,
                                        recv_ty.clone(),
                                        field,
                                        true,
                                        &inst,
                                        Vec::new(),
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
                                }
                                Err(diag) => self.diagnostics.push(diag),
                            }
                            lambdas_checked = true;
                        } else {
                            let raw_fty = self.infer_expr_type(callee, var_types);
                            if let TypeExpr::Fn { params, .. } = self.resolve_base_type(&raw_fty) {
                                self.check_indirect_fn_call(
                                    &format!("{}.{}", recv_ty.display_name(), field),
                                    &params,
                                    args,
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                    var_types,
                                    expr.span,
                                );
                                lambdas_checked = true;
                            } else if let Some(res) = self.resolve_method_overload(&raw_fty, "call", &[], args, var_types, expr.span) {
                                match res {
                                    Ok(cm) => {
                                        let inst = self.instantiate_method_from_args(&cm, true, args, var_types);
                                        self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                        self.record_hir_method_call(
                                            expr,
                                            raw_fty.clone(),
                                            "call",
                                            true,
                                            &inst,
                                            Vec::new(),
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
                                    Err(diag) => self.diagnostics.push(diag),
                                }
                                lambdas_checked = true;
                            } else if self.builtin_structural_method_ret(&recv_ty, field, args.len()).is_some()
                                || (field == "into" && args.is_empty() && self.has_any_from_impl_for_src(&recv_ty))
                            {
                                if field == "eq"
                                    && args.len() == 1
                                    && self.distinct_type_info(&recv_ty).is_some()
                                {
                                    let arg_ty = self.infer_expr_type(&args[0].value, var_types);
                                    if !self.types_compatible(&recv_ty, &arg_ty) {
                                        self.diagnostics.push(Diagnostic {
                                            code: "E0205".into(),
                                            message: format!(
                                                "`{}.eq` expects `{}`, found `{}`",
                                                recv_ty.display_name(),
                                                recv_ty.display_name(),
                                                arg_ty.display_name()
                                            ),
                                            span: args[0].value.span,
                                            notes: vec![],
                                            counterexample: BTreeMap::new(),
                                        });
                                    }
                                }
                                lambdas_checked = true;
                            } else if recv_ty.display_name() != "Any" {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0207".into(),
                                    message: format!(
                                        "unknown method `{}` on type `{}`",
                                        field,
                                        recv_ty.display_name()
                                    ),
                                    span: expr.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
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
                        && matches!(self.resolve_base_type(&recv_ty), TypeExpr::Named { ref name, .. } if self.bitfields.contains_key(name))
                    {
                        self.check_bitfield_raw_arity(args, expr.span);
                        lambdas_checked = true;
                    } else if field == "raw" && self.distinct_type_info(&recv_ty).is_some() {
                        if !args.is_empty() {
                            self.diagnostics.push(Diagnostic {
                                code: "E0202".into(),
                                message: format!(
                                    "`{}.raw()` expects 0 arguments",
                                    recv_ty.display_name()
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        } else if expr.id.is_valid() {
                            self.hir.distinct_raw_nodes.insert(expr.id);
                        }
                        lambdas_checked = true;
                    } else if let Some(res) = self.resolve_method_overload(&recv_ty, field, &[], args, var_types, expr.span) {
                        match res {
                            Ok(mdecl) => {
                                let inst = self.instantiate_method_from_args(&mdecl, true, args, var_types);
                                self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                self.record_hir_method_call(
                                    expr,
                                    recv_ty.clone(),
                                    field,
                                    true,
                                    &inst,
                                    Vec::new(),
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
                            }
                            Err(diag) => self.diagnostics.push(diag),
                        }
                        lambdas_checked = true;
                    } else {
                        let raw_fty = self.infer_expr_type(callee, var_types);
                        if let TypeExpr::Fn { params, .. } = self.resolve_base_type(&raw_fty) {
                            self.check_indirect_fn_call(
                                &format!("{}.{}", recv_ty.display_name(), field),
                                &params,
                                args,
                                env,
                                smt_int_vars,
                                smt_premises,
                                var_types,
                                expr.span,
                            );
                            lambdas_checked = true;
                        } else if let Some(res) = self.resolve_method_overload(&raw_fty, "call", &[], args, var_types, expr.span) {
                            match res {
                                Ok(cm) => {
                                    let inst = self.instantiate_method_from_args(&cm, true, args, var_types);
                                    self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                    self.record_hir_method_call(
                                        expr,
                                        raw_fty.clone(),
                                        "call",
                                        true,
                                        &inst,
                                        Vec::new(),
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
                                Err(diag) => self.diagnostics.push(diag),
                            }
                            lambdas_checked = true;
                        } else if self.builtin_structural_method_ret(&recv_ty, field, args.len()).is_some()
                            || (field == "into" && args.is_empty() && self.has_any_from_impl_for_src(&recv_ty))
                        {
                            lambdas_checked = true;
                        } else if recv_ty.display_name() != "Any" {
                            self.diagnostics.push(Diagnostic {
                                code: "E0207".into(),
                                message: format!(
                                    "unknown method `{}` on type `{}`",
                                    field,
                                    recv_ty.display_name()
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                }
            }
            ExprKind::GenericInst { expr: inner, type_args } => {
                if let ExprKind::Ident(fname) = &inner.kind {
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
                                if self.layout.offset_of(&tname, &field_name).is_none() {
                                    self.diagnostics.push(Diagnostic {
                                        code: "E0206".into(),
                                        message: format!(
                                            "unknown field `{}` on type `{}` in `offset_of`",
                                            field_name, tname
                                        ),
                                        span: expr.span,
                                        notes: vec![],
                                        counterexample: BTreeMap::new(),
                                    });
                                }
                            }
                            None => {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: "`offset_of` expects `offset_of[TypeName, field]()` or `offset_of[TypeName](\"field\")`".into(),
                                    span: expr.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        }
                        lambdas_checked = true;
                    } else if fname == "refine_cast" && args.len() == 1 {
                        let dst_ty = type_args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                        match self.eval_refinement_cast(
                            &args[0].value,
                            &dst_ty,
                            env,
                            smt_int_vars,
                            smt_premises,
                        ) {
                            CastVerdict::Infallible => {
                                let src_ty = self.infer_expr_type(&args[0].value, var_types);
                                let ty_dep = self.type_depends_on_active_tparam(&src_ty)
                                    || self.type_depends_on_active_tparam(&dst_ty);
                                self.record_infallible_cast(expr.id, ty_dep);
                                if expr.id.is_valid() {
                                    self.refine_cast_types.insert(expr.id, dst_ty.clone());
                                }
                                self.proofs.push(ProofRecord {
                                    obligation: format!(
                                        "refine_cast[{}] proved infallible (direct `{}`)",
                                        dst_ty.display_name(),
                                        dst_ty.display_name()
                                    ),
                                    tier: ProofTier::L0Fast,
                                    span: expr.span,
                                });
                            }
                            CastVerdict::Fallible => {
                                if expr.id.is_valid() {
                                    self.refine_cast_types.insert(
                                        expr.id,
                                        generic_ty("Result", vec![dst_ty, named_ty("Text")]),
                                    );
                                }
                            }
                            CastVerdict::Disjoint(reason) => {
                                if expr.id.is_valid() {
                                    self.refine_cast_types.insert(
                                        expr.id,
                                        generic_ty("Result", vec![dst_ty.clone(), named_ty("Text")]),
                                    );
                                }
                                self.diagnostics.push(Diagnostic {
                                    code: "E0416".into(),
                                    message: format!(
                                        "impossible `refine_cast[{}]`: source and target refinements are provably disjoint",
                                        dst_ty.display_name()
                                    ),
                                    span: expr.span,
                                    notes: vec![reason],
                                    counterexample: BTreeMap::new(),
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
                                                self.diagnostics.push(Diagnostic {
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
                                self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst_fn.clone());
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
                            Err(diag) => self.diagnostics.push(diag),
                        }
                        lambdas_checked = true;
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
                                    let inst = self.instantiate_assoc_method_from_args(&inst0, args, var_types);
                                    self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                    self.record_hir_method_call(
                                        expr,
                                        inst_ty.clone(),
                                        "new",
                                        false,
                                        &inst,
                                        type_args.clone(),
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
                                Err(diag) => self.diagnostics.push(diag),
                            }
                            lambdas_checked = true;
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
                                                        self.diagnostics.push(Diagnostic {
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
                                                            counterexample: BTreeMap::new(),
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
                                        let inst = self.instantiate_assoc_method_from_args(&pre, args, var_types);
                                        self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                        self.record_hir_method_call(
                                            expr,
                                            named_ty(tname),
                                            field,
                                            false,
                                            &inst,
                                            type_args.clone(),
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
                                    Err(diag) => self.diagnostics.push(diag),
                                }
                                lambdas_checked = true;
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
                                                    self.diagnostics.push(Diagnostic {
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
                                                        counterexample: BTreeMap::new(),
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
                                    let inst = self.instantiate_method_from_args(&pre, true, args, var_types);
                                    self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                    self.record_hir_method_call(
                                        expr,
                                        recv_ty.clone(),
                                        field,
                                        true,
                                        &inst,
                                        type_args.clone(),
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
                                }
                                Err(diag) => self.diagnostics.push(diag),
                            }
                            lambdas_checked = true;
                        } else if self.builtin_structural_method_ret(&recv_ty, field, args.len()).is_some()
                            || (field == "into" && args.is_empty() && self.has_any_from_impl_for_src(&recv_ty))
                        {
                            lambdas_checked = true;
                        } else if recv_ty.display_name() != "Any" {
                            self.diagnostics.push(Diagnostic {
                                code: "E0207".into(),
                                message: format!(
                                    "unknown method `{}` on type `{}`",
                                    field,
                                    recv_ty.display_name()
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                }
            }
            ExprKind::Ident(fname) => {
                if let Some(vty) = var_types.get(fname).cloned() {
                    if let TypeExpr::Fn { params, effects, .. } = self.resolve_base_type(&vty) {
                        if cur_fn.is_pure && !effects.is_empty() {
                            self.diagnostics.push(Diagnostic {
                                code: "E0601".into(),
                                message: format!(
                                    "pure function `{}` cannot invoke effectful function value `{}` (effects: {})",
                                    cur_fn.name,
                                    fname,
                                    effects.join(", ")
                                ),
                                span: expr.span,
                                notes: vec!["remove `pure` or accept an effect-free function parameter".into()],
                                counterexample: BTreeMap::new(),
                            });
                        }
                        self.check_indirect_fn_call(
                            fname,
                            &params,
                            args,
                            env,
                            smt_int_vars,
                            smt_premises,
                            var_types,
                            expr.span,
                        );
                        lambdas_checked = true;
                    } else if let Some(res) = self.resolve_method_overload(&vty, "call", &[], args, var_types, expr.span) {
                        match res {
                            Ok(cm) => {
                                let inst = self.instantiate_method_from_args(&cm, true, args, var_types);
                                self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                self.record_hir_method_call(
                                    expr,
                                    vty.clone(),
                                    "call",
                                    true,
                                    &inst,
                                    Vec::new(),
                                    cm.span,
                                );
                                self.check_method_call_contract(
                                    &format!("{}.call", vty.display_name()),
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
                            Err(diag) => self.diagnostics.push(diag),
                        }
                        lambdas_checked = true;
                    } else if let Some(res) = self.resolve_fn_overload(fname, &[], args, var_types, callee.span, expr.span) {
                        match res {
                            Ok(fdecl) => {
                                self.cur_resolved_calls.insert((expr.span.start, expr.span.end), fdecl.clone());
                                self.record_hir_direct_fn_call(expr, &fdecl, args, var_types);
                                self.check_direct_fn_call(
                                    fname,
                                    &fdecl,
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
                            Err(diag) => self.diagnostics.push(diag),
                        }
                        lambdas_checked = true;
                    } else {
                        self.diagnostics.push(Diagnostic {
                            code: "E0201".into(),
                            message: format!(
                                "`{}` of type `{}` is not callable",
                                fname,
                                vty.display_name()
                            ),
                            span: expr.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(),
                        });
                    }
                } else if let Some(res) = self.resolve_fn_overload(fname, &[], args, var_types, callee.span, expr.span) {
                    let is_overloaded = self.fn_overloads.get(fname).is_some_and(|v| v.len() > 1);
                    match res {
                        Ok(fdecl) => {
                            self.cur_resolved_calls.insert((expr.span.start, expr.span.end), fdecl.clone());
                            self.record_hir_direct_fn_call(expr, &fdecl, args, var_types);
                            if is_overloaded {
                                if fdecl.is_async && !cur_fn.is_async {
                                    self.diagnostics.push(Diagnostic {
                                        code: "E0601".into(),
                                        message: format!(
                                            "async effect violation: `{}` is `async` and cannot be called directly from sync fn `{}`",
                                            fname, cur_fn.name
                                        ),
                                        span: expr.span,
                                        notes: vec![format!("use `await {}(...)` inside an `async fn` or `block_on({}(...))`", fname, fname)],
                                        counterexample: BTreeMap::new(),
                                    });
                                }
                                if cur_fn.is_pure {
                                    let eff_params = fdecl.effect_params();
                                    let decl_effs = fdecl.declared_effects();
                                    let is_effect_poly_pure = !eff_params.is_empty()
                                        && decl_effs.iter().all(|e| e == "pure" || eff_params.contains(e));
                                    let has_impure_decl = decl_effs
                                        .iter()
                                        .any(|e| matches!(e.as_str(), "io" | "net" | "db" | "async"));
                                    if has_impure_decl || (!fdecl.is_pure && !is_effect_poly_pure) {
                                        self.diagnostics.push(Diagnostic {
                                            code: "E0610".into(),
                                            message: format!(
                                                "purity violation: `pure fn {}` cannot call non-pure function `{}`",
                                                cur_fn.name, fname
                                            ),
                                            span: expr.span,
                                            notes: vec![],
                                            counterexample: BTreeMap::new(),
                                        });
                                    }
                                }
                                if cur_fn.attrs.iter().any(|a| a.name == "mem.no_heap")
                                    && !fdecl.attrs.iter().any(|a| a.name == "mem.no_heap")
                                {
                                    self.diagnostics.push(Diagnostic {
                                        code: "E0701".into(),
                                        message: format!(
                                            "`@mem.no_heap` contract violated in `{}`: callee `{}` is not annotated `@mem.no_heap`",
                                            cur_fn.name, fname
                                        ),
                                        span: expr.span,
                                        notes: vec![format!("annotate `{}` with `@mem.no_heap` to call it from a no-alloc hot path", fname)],
                                        counterexample: BTreeMap::new(),
                                    });
                                }
                            }
                            if fdecl.is_unsafe && !self.in_unsafe {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0800".into(),
                                    message: format!(
                                        "calling `unsafe fn {}` requires an `unsafe` block or `unsafe fn`",
                                        fname
                                    ),
                                    span: expr.span,
                                    notes: vec!["wrap the call in `unsafe { ... }`".into()],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                            if !self.same_package(self.cur_file_id, fdecl.span.file_id)
                                && !fdecl.is_pub
                                && !(fdecl.is_pub_pkg
                                    && self.same_pkg_root(self.cur_file_id, fdecl.span.file_id))
                                && !fdecl.name.starts_with("__")
                            {
                                let (msg, note) = if fdecl.is_pub_pkg {
                                    (
                                        format!(
                                            "package-private (`pub(pkg)`) function `{}` cannot be accessed outside its package root",
                                            fname
                                        ),
                                        format!("mark `pub fn {}` to export it outside its package", fname),
                                    )
                                } else {
                                    (
                                        format!(
                                            "private function `{}` cannot be accessed outside its defining package",
                                            fname
                                        ),
                                        format!("mark `pub fn {}` to export it", fname),
                                    )
                                };
                                self.diagnostics.push(Diagnostic {
                                    code: "E0105".into(),
                                    message: msg,
                                    span: expr.span,
                                    notes: vec![note],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                            if self.cur_file_id != 0
                                && !self.test_file_ids.contains(&self.cur_file_id)
                                && self.test_file_ids.contains(&fdecl.span.file_id)
                            {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0107".into(),
                                    message: format!(
                                        "production code cannot depend on test-only function `{}`",
                                        fname
                                    ),
                                    span: expr.span,
                                    notes: vec!["move shared helpers out of `*_test.taut` into a production file".into()],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                            // MVS Send thread-safety boundary check on `thread_start` / `sched.spawn` / `spawn_async_int`
                            let base_fn = strip_pkg_prefix(fname);
                            let is_concurrent_spawn_fn = matches!(
                                base_fn,
                                "thread_start" | "spawn_async_int"
                            ) || (base_fn == "spawn"
                                && fdecl.params.first().is_some_and(|p| {
                                    matches!(self.resolve_base_type(&p.ty), TypeExpr::Fn { .. })
                                }));
                            if is_concurrent_spawn_fn {
                                if let Some(arg0) = args.first() {
                                    self.check_spawn_closure_send(&arg0.value, base_fn, var_types);
                                }
                            }
                            let is_ffi_scoped_slice_fn = matches!(
                                base_fn,
                                "with_bytes_slice"
                                    | "with_text_cstr"
                                    | "with_list_i32_slice"
                                    | "with_list_u32_slice"
                                    | "with_list_f32_slice"
                                    | "with_list_i64_slice"
                                    | "with_list_u64_slice"
                                    | "with_list_f64_slice"
                                    | "with_list_int_slice"
                                    | "with_list_raw_slice"
                            ) && self
                                .source_files
                                .get(fdecl.span.file_id as usize)
                                .is_some_and(|p| {
                                    p.ends_with("std/ffi/ffi.taut")
                                        || p.ends_with("std\\ffi\\ffi.taut")
                                });
                            if is_ffi_scoped_slice_fn && args.len() >= 2 {
                                let call_ret_ty = self.infer_expr_type(expr, var_types);
                                self.check_ffi_slice_no_ptr_escape(
                                    base_fn,
                                    &args[1].value,
                                    &call_ret_ty,
                                    var_types,
                                    expr.span,
                                );
                            }
                            self.check_direct_fn_call(
                                fname,
                                &fdecl,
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
                        Err(diag) => self.diagnostics.push(diag),
                    }
                    lambdas_checked = true;
                } else if let Some(ef) = self.extern_fns.get(fname).cloned() {
                    if !self.in_unsafe {
                        self.diagnostics.push(Diagnostic {
                            code: "E0800".into(),
                            message: format!(
                                "calling `extern \"{}\"` function `{}` requires an `unsafe` block",
                                ef.abi, fname
                            ),
                            span: expr.span,
                            notes: vec!["wrap C FFI calls in `unsafe { ... }`".into()],
                            counterexample: BTreeMap::new(),
                        });
                    }
                    let arity_ok = if ef.is_variadic {
                        args.len() >= ef.params.len()
                    } else {
                        args.len() == ef.params.len()
                    };
                    if !arity_ok {
                        self.diagnostics.push(Diagnostic {
                            code: "E0202".into(),
                            message: format!(
                                "extern function `{}` expects {} argument(s), found {}",
                                fname,
                                ef.params.len(),
                                args.len()
                            ),
                            span: expr.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(),
                        });
                    }
                    for (p, a) in ef.params.iter().zip(args.iter()) {
                        let actual = self.infer_expr_type_expected(&a.value, Some(&p.ty), var_types);
                        if !self.types_compatible(&p.ty, &actual) {
                            self.diagnostics.push(Diagnostic {
                                code: "E0205".into(),
                                message: format!(
                                    "extern `{}` argument `{}` expects `{}`, found `{}`",
                                    fname,
                                    p.name,
                                    p.ty.display_name(),
                                    actual.display_name()
                                ),
                                span: a.value.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                    lambdas_checked = true;
                } else if let Some(vi) = self.enum_variants.get(fname).cloned() {
                    self.check_variant_ctor_args(fname, &vi, args, var_types, expr.span);
                    for a in args {
                        self.check_unsealed_record_escape(
                            &a.value,
                            active_mutate,
                            var_types,
                            env,
                            smt_int_vars,
                            smt_premises,
                            &format!("enum constructor `{}` argument", fname),
                            a.value.span,
                        );
                    }
                } else if let Some(b) = lookup_builtin(fname) {
                    for a in args {
                        if fname != "mutex_set" && fname != "mutex_new" {
                            self.check_unsealed_record_escape(
                                &a.value,
                                active_mutate,
                                var_types,
                                env,
                                smt_int_vars,
                                smt_premises,
                                &format!("builtin `{}` argument", fname),
                                a.value.span,
                            );
                        }
                    }
                    if is_firewalled_std_intrinsic(fname)
                        && self.cur_file_enforces_intrinsic_firewall(expr.span)
                    {
                        self.diagnostics.push(Diagnostic {
                            code: "E0217".into(),
                            message: format!(
                                "low-level stdlib intrinsic `{}` cannot be called directly outside `std/`",
                                fname
                            ),
                            span: expr.span,
                            notes: vec![std_intrinsic_replacement_hint(fname).into()],
                            counterexample: BTreeMap::new(),
                        });
                    }
                    if fname == "thread_spawn" || fname == "task_spawn" {
                        if let Some(arg0) = args.first() {
                            self.check_spawn_closure_send(&arg0.value, fname, var_types);
                        }
                    }
                    if fname == "push" && args.len() == 2 {
                        let lty = self.infer_expr_type(&args[0].value, var_types);
                        if let TypeExpr::Named { name, args: la, .. } = self.resolve_base_type(&lty) {
                            if name == "List" && la.len() == 1 {
                                self.check_expr_satisfies_type(
                                    &args[1].value,
                                    &la[0],
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                    &format!("element pushed to `{}`", lty.display_name()),
                                    args[1].value.span,
                                );
                            }
                        }
                    } else if (fname == "chan_send" || fname == "chan_try_send") && args.len() == 2 {
                        let cty = self.infer_expr_type(&args[0].value, var_types);
                        if let TypeExpr::Named { name, args: ca, .. } = self.resolve_base_type(&cty) {
                            if name == "Channel" && ca.len() == 1 {
                                self.check_channel_send_type(&ca[0], fname, args[1].value.span);
                                self.check_expr_satisfies_type(
                                    &args[1].value,
                                    &ca[0],
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                    &format!("value sent on `{}`", cty.display_name()),
                                    args[1].value.span,
                                );
                            }
                        } else {
                            let vty = self.infer_expr_type(&args[1].value, var_types);
                            self.check_channel_send_type(&vty, fname, args[1].value.span);
                        }
                    } else if fname == "mutex_set" && args.len() == 2 {
                        let mty = self.infer_expr_type(&args[0].value, var_types);
                        if let TypeExpr::Named { name, args: ma, .. } = self.resolve_base_type(&mty) {
                            if name == "Mutex" {
                                if let Some(inner_ty) = ma.first() {
                                    self.verify_mutex_value_invariants(
                                        inner_ty,
                                        &args[1].value,
                                        true,
                                        env,
                                        smt_int_vars,
                                        smt_premises,
                                        "mutex_set",
                                        args[1].value.span,
                                    );
                                }
                            }
                        }
                    } else if fname == "mutex_new" && args.len() == 1 {
                        let vty = self.infer_expr_type(&args[0].value, var_types);
                        self.verify_mutex_value_invariants(
                            &vty,
                            &args[0].value,
                            true,
                            env,
                            smt_int_vars,
                            smt_premises,
                            "mutex_new",
                            args[0].value.span,
                        );
                    }
                    if is_unsafe_builtin(fname) && !self.in_unsafe {
                        self.diagnostics.push(Diagnostic {
                            code: "E0800".into(),
                            message: format!(
                                "calling unsafe memory/pointer builtin `{}` requires an `unsafe` block",
                                fname
                            ),
                            span: expr.span,
                            notes: vec!["wrap raw pointer/memory calls in `unsafe { ... }`".into()],
                            counterexample: BTreeMap::new(),
                        });
                    }
                    if fname == "c_fn_ptr" && args.len() == 1 {
                        match &args[0].value.kind {
                            ExprKind::Ident(target_fn) => {
                                if let Some(fdecl) = self.all_fns.get(target_fn) {
                                    if !fdecl.type_params.is_empty()
                                        || fdecl.is_async
                                        || fdecl.params.iter().any(|p| p.is_inout)
                                    {
                                        self.diagnostics.push(Diagnostic {
                                            code: "E0801".into(),
                                            message: format!(
                                                "`c_fn_ptr({})` requires a concrete synchronous function without `inout` parameters",
                                                target_fn
                                            ),
                                            span: args[0].value.span,
                                            notes: vec![],
                                            counterexample: BTreeMap::new(),
                                        });
                                    }
                                } else {
                                    self.diagnostics.push(Diagnostic {
                                        code: "E0801".into(),
                                        message: format!(
                                            "`c_fn_ptr` target `{}` is not a top-level function",
                                            target_fn
                                        ),
                                        span: args[0].value.span,
                                        notes: vec!["pass the name of a top-level `fn` (capturing closures cannot be converted to C function pointers)".into()],
                                        counterexample: BTreeMap::new(),
                                    });
                                }
                            }
                            _ => {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0801".into(),
                                    message: "`c_fn_ptr` expects a top-level function identifier".into(),
                                    span: args[0].value.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        }
                    }
                    self.check_runtime_primitive_call(
                        fname,
                        args,
                        cur_fn,
                        env,
                        smt_int_vars,
                        smt_premises,
                        var_types,
                        expr.span,
                    );
                    if fname == "offset_of" && args.len() == 2 {
                        match (&args[0].value.kind, &args[1].value.kind) {
                            (ExprKind::Ident(tname), ExprKind::Str(field_name)) => {
                                if self.layout.offset_of(tname, field_name).is_none() {
                                    self.diagnostics.push(Diagnostic {
                                        code: "E0206".into(),
                                        message: format!(
                                            "unknown field `{}` on type `{}` in `offset_of`",
                                            field_name, tname
                                        ),
                                        span: expr.span,
                                        notes: vec![],
                                        counterexample: BTreeMap::new(),
                                    });
                                }
                            }
                            _ => {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: "`offset_of` expects `(TypeName, \"field_name\")`".into(),
                                    span: expr.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        }
                    }
                    if fname == "push" && args.len() == 2 {
                        let list_ty = self.resolve_base_type(&self.infer_expr_type(&args[0].value, var_types));
                        if let TypeExpr::Named { name: ln, args: la, .. } = list_ty {
                            if ln == "List" && la.len() == 1 {
                                let item_ty = self.infer_expr_type(&args[1].value, var_types);
                                if let TypeExpr::Dyn { interface, .. } = &la[0] {
                                    if !self.type_implements(&item_ty, interface) {
                                        self.diagnostics.push(Diagnostic {
                                            code: "E0505".into(),
                                            message: format!(
                                                "cannot push `{}` into `List[dyn {}]`: `{}` does not implement `{}`",
                                                item_ty.display_name(),
                                                interface,
                                                item_ty.display_name(),
                                                interface
                                            ),
                                            span: args[1].value.span,
                                            notes: vec![format!("add `impl {} for {} {{ ... }}`", interface, item_ty.display_name())],
                                            counterexample: BTreeMap::new(),
                                        });
                                    }
                                }
                            }
                        }
                    }
                    if fname == "print" {
                        if args.is_empty() {
                            self.diagnostics.push(Diagnostic {
                                code: "E0202".into(),
                                message: "builtin `print` expects at least 1 argument, found 0".into(),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                        for a in args {
                            if let Some(ref k) = a.name {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0202".into(),
                                    message: format!("unknown named argument `{}` for builtin `print`", k),
                                    span: a.value.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                            let actual = self.infer_expr_type(&a.value, var_types);
                            let base = self.resolve_base_type(&actual);
                            let supported = match &base {
                                TypeExpr::Named { name, args: ta, .. } if ta.is_empty() => {
                                    name == "Any"
                                        || name == "Bool"
                                        || name == "Text"
                                        || ScalarKind::from_name(name).is_some()
                                        || self.cur_type_params.contains(name)
                                }
                                _ => false,
                            };
                            if !supported {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: format!(
                                        "builtin `print` expects `Int`, `Float`, `Bool`, or `Text`, found `{}`",
                                        actual.display_name()
                                    ),
                                    span: a.value.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        }
                    } else if fname == "c_call_ptr" || fname == "c_call_ptr_pair" {
                        self.check_c_call_ptr_call(fname, args, var_types, expr.span);
                    } else {
                        if args.len() != b.arity {
                            self.diagnostics.push(Diagnostic {
                                code: "E0202".into(),
                                message: format!(
                                    "builtin `{}` expects {} argument(s), found {}",
                                    fname,
                                    b.arity,
                                    args.len()
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                        for (pt, a) in b.param_types.iter().zip(args.iter()) {
                            let expected = named_ty(pt);
                            let actual =
                                self.infer_expr_type_expected(&a.value, Some(&expected), var_types);
                            if !self.types_compatible(&expected, &actual) {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: format!(
                                        "builtin `{}` argument expects `{}`, found `{}`",
                                        fname,
                                        pt,
                                        actual.display_name()
                                    ),
                                    span: a.value.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        }
                    }
                } else if self.is_known_type_name(fname) {
                    if let Some(def_fid) = self.lookup_type_def_file_id(fname) {
                        self.check_symbol_visible(fname, def_fid, callee.span);
                    }
                    if let Some(res) = self.resolve_assoc_method_overload(fname, "new", &[], args, var_types, expr.span) {
                        match res {
                            Ok(mdecl) => {
                                let inst = self.instantiate_assoc_method_from_args(&mdecl, args, var_types);
                                self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                self.record_hir_method_call(
                                    expr,
                                    named_ty(fname),
                                    "new",
                                    false,
                                    &inst,
                                    Vec::new(),
                                    mdecl.span,
                                );
                                self.check_method_call_contract(
                                    &format!("{}.new", fname),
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
                            Err(diag) => self.diagnostics.push(diag),
                        }
                        lambdas_checked = true;
                    } else {
                        self.diagnostics.push(Diagnostic {
                            code: "E0201".into(),
                            message: format!(
                                "type `{}` is not directly callable (no associated `new` method)",
                                fname
                            ),
                            span: expr.span,
                            notes: vec![format!("define `impl {} {{ pub fn new(...) {} }}` or use record literal `{} {{ ... }}`", fname, fname, fname)],
                            counterexample: BTreeMap::new(),
                        });
                    }
                } else if let Some(hidden_fid) = self
                    .fn_overloads
                    .get(fname)
                    .and_then(|cs| cs.iter().find(|c| c.is_pub).or_else(|| cs.first()))
                    .map(|c| c.span.file_id)
                {
                    self.check_symbol_visible(fname, hidden_fid, callee.span);
                } else {
                    self.diagnostics.push(Diagnostic {
                        code: "E0201".into(),
                        message: format!("call to undefined function `{}`", fname),
                        span: expr.span,
                        notes: vec![],
                        counterexample: BTreeMap::new(),
                    });
                }
            }
            ExprKind::Index { target, index }
                if matches!(&target.kind, ExprKind::Ident(fname) if !var_types.contains_key(fname) && self.all_fns.contains_key(fname)) =>
            {
                if let ExprKind::Ident(fname) = &target.kind {
                    if let Some(fdecl) = self.all_fns.get(fname).cloned() {
                        let const_int = match &index.kind {
                            ExprKind::Int(n) => Some(*n),
                            ExprKind::Unary { op: UnOp::Neg, expr: inner } => match &inner.kind {
                                ExprKind::Int(n) => Some(-*n),
                                _ => None,
                            },
                            _ => None,
                        };
                        if let (Some(n), Some(tp0)) = (const_int, fdecl.type_params.first()) {
                            let mut tsubst = BTreeMap::new();
                            tsubst.insert(tp0.clone(), named_ty(&n.to_string()));
                            if !fdecl.type_param_where.is_empty() {
                                self.check_type_param_where_clauses(
                                    fname,
                                    &fdecl.type_params,
                                    &fdecl.type_param_where,
                                    &tsubst,
                                    expr.span,
                                );
                            }
                        }
                    }
                }
            }
            _ => {
                self.check_expr(
                    callee,
                    cur_fn,
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
                    mutable_vars,
                    active_mutate,
                    saw_return,
                );
                let raw_cty = self.infer_expr_type(callee, var_types);
                if let TypeExpr::Fn { params, .. } = self.resolve_base_type(&raw_cty) {
                    self.check_indirect_fn_call(
                        "<fn>",
                        &params,
                        args,
                        env,
                        smt_int_vars,
                        smt_premises,
                        var_types,
                        expr.span,
                    );
                    lambdas_checked = true;
                } else if let Some(res) = self.resolve_method_overload(&raw_cty, "call", &[], args, var_types, expr.span) {
                    match res {
                        Ok(cm) => {
                            let inst = self.instantiate_method_from_args(&cm, true, args, var_types);
                            self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                            self.record_hir_method_call(
                                expr,
                                raw_cty.clone(),
                                "call",
                                true,
                                &inst,
                                Vec::new(),
                                cm.span,
                            );
                            self.check_method_call_contract(
                                &format!("{}.call", raw_cty.display_name()),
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
                        Err(diag) => self.diagnostics.push(diag),
                    }
                    lambdas_checked = true;
                }
            }
        }
        if !lambdas_checked {
            for a in args {
                if let ExprKind::Lambda { params, ret_ty, body } = &a.value.kind {
                    self.check_lambda(
                        params,
                        ret_ty.as_ref(),
                        body,
                        None,
                        var_types,
                        env,
                        smt_int_vars,
                        smt_premises,
                        a.value.span,
                    );
                }
            }
        }
    }


}
