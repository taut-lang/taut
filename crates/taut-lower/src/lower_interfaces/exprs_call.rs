use super::*;

impl LowerCtx {
    #[inline(never)]
    #[allow(clippy::borrowed_box, clippy::ptr_arg)]
    pub(super) fn lower_expr_call(
        &mut self,
        callee: &Box<Expr>,
        args: &Vec<CallArg>,
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        expected_ty: Option<&TypeExpr>,
        sp: Span,
        expr_id: NodeId,
    ) -> Expr {
        let kind = match &callee.kind {
                    // 1. Explicit generic call `decode[Order](raw)` or layout/ptr/chan intrinsics
                    ExprKind::GenericInst { expr: inner, type_args } => {
                        if let ExprKind::Ident(fname) = &inner.kind {
                            if fname == "refine_cast" && type_args.len() == 1 && args.len() == 1 {
                                let dst_ty = &type_args[0];
                                let src_ty = self.infer_expr_ty(&args[0].value, var_types);
                                let lv = self.lower_expr(&args[0].value, var_types, ret_ty, None);
                                if self.is_refinement_cast_infallible(&src_ty, dst_ty, expr_id) {
                                    if self.resolve_alias(&src_ty).display_name()
                                        != self.resolve_alias(dst_ty).display_name()
                                    {
                                        return self.wrap_synth_cast(lv, dst_ty.clone(), sp);
                                    }
                                    return lv;
                                }
                                return self.lower_fallible_refinement_check(
                                    lv, &src_ty, dst_ty, false, var_types, ret_ty, sp,
                                );
                            }
                            if fname == "size_of" && args.is_empty() {
                                let sz = type_args
                                    .first()
                                    .map(|t| self.layout.size_and_align(t).0 as i64)
                                    .unwrap_or(8);
                                return Expr {
                                    kind: ExprKind::Cast {
                                        expr: Box::new(Expr {
                                            kind: ExprKind::Int(sz),
                                            span: sp,
                                         id: Default::default() }),
                                        ty: named_ty("USize"),
                                        mode: taut_syntax::CastMode::Proved,
                                    },
                                    span: sp,
                                 id: Default::default() };
                            }
                            if fname == "align_of" && args.is_empty() {
                                let al = type_args
                                    .first()
                                    .map(|t| self.layout.size_and_align(t).1 as i64)
                                    .unwrap_or(8);
                                return Expr {
                                    kind: ExprKind::Cast {
                                        expr: Box::new(Expr {
                                            kind: ExprKind::Int(al),
                                            span: sp,
                                         id: Default::default() }),
                                        ty: named_ty("USize"),
                                        mode: taut_syntax::CastMode::Proved,
                                    },
                                    span: sp,
                                 id: Default::default() };
                            }
                            if fname == "offset_of"
                                && ((type_args.len() == 2 && args.is_empty())
                                    || (type_args.len() == 1 && args.len() == 1))
                            {
                                let tname = type_args[0].display_name();
                                let field_name = if type_args.len() == 2 && args.is_empty() {
                                    Some(type_args[1].display_name())
                                } else if let ExprKind::Str(s) = &args[0].value.kind {
                                    Some(s.clone())
                                } else {
                                    None
                                };
                                let off = field_name
                                    .and_then(|f| self.layout.offset_of(&tname, &f))
                                    .unwrap_or(0) as i64;
                                return Expr {
                                    kind: ExprKind::Cast {
                                        expr: Box::new(Expr {
                                            kind: ExprKind::Int(off),
                                            span: sp,
                                            id: Default::default(),
                                        }),
                                        ty: named_ty("USize"),
                                        mode: taut_syntax::CastMode::Proved,
                                    },
                                    span: sp,
                                    id: Default::default(),
                                };
                            }
                            if fname == "null_ptr" && args.is_empty() {
                                let target_ty = generic_ty(
                                    "MutPtr",
                                    vec![type_args.first().cloned().unwrap_or_else(|| named_ty("CVoid"))],
                                );
                                return Expr {
                                    kind: ExprKind::Cast {
                                        expr: Box::new(Expr {
                                            kind: ExprKind::Int(0),
                                            span: sp,
                                         id: Default::default() }),
                                        ty: target_ty,
                                        mode: taut_syntax::CastMode::Proved,
                                    },
                                    span: sp,
                                 id: Default::default() };
                            }
                            if fname == "chan_new" && args.is_empty() {
                                let is_rc = type_args
                                    .first()
                                    .is_some_and(|t| self.type_is_rc(t));
                                return Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Ident("chan_new".into()),
                                            span: callee.span,
                                         id: Default::default() }),
                                        args: vec![CallArg {
                                            name: None,
                                            value: Expr {
                                                kind: ExprKind::Int(if is_rc { 1 } else { 0 }),
                                                span: sp,
                                             id: Default::default() },
                                        }],
                                    },
                                    span: sp,
                                 id: Default::default() };
                            }
                            if fname == "chan_bounded" && args.len() == 1 {
                                let is_rc = type_args
                                    .first()
                                    .is_some_and(|t| self.type_is_rc(t));
                                let lcap = self.lower_expr(&args[0].value, var_types, ret_ty, None);
                                return Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Ident("chan_bounded".into()),
                                            span: callee.span,
                                         id: Default::default() }),
                                        args: vec![
                                            CallArg { name: None, value: lcap },
                                            CallArg {
                                                name: None,
                                                value: Expr {
                                                    kind: ExprKind::Int(if is_rc { 1 } else { 0 }),
                                                    span: sp,
                                                 id: Default::default() },
                                            },
                                        ],
                                    },
                                    span: sp,
                                 id: Default::default() };
                            }
                            let resolved_gen_fn = self
                                .resolve_hir_fn_target(expr_id, fname, type_args, args, var_types, inner.span)
                                .unwrap_or_else(|| fname.clone());
                            if self.generic_templates.contains_key(&resolved_gen_fn) {
                                return self.lower_resolved_method_call(
                                    expr_id,
                                    resolved_gen_fn,
                                    type_args,
                                    None,
                                    &[],
                                    None,
                                    args,
                                    var_types,
                                    ret_ty,
                                    expected_ty,
                                    callee.span,
                                    sp,
                                );
                            } else if !var_types.contains_key(fname) && self.is_known_type(fname) {
                                if let Some(mname) = self.resolve_hir_method_target(
                                    expr_id, fname, "new", false, type_args, args, var_types,
                                ) {
                                    return self.lower_resolved_method_call(
                                        expr_id,
                                        mname,
                                        type_args,
                                        None,
                                        &[],
                                        None,
                                        args,
                                        var_types,
                                        ret_ty,
                                        expected_ty,
                                        callee.span,
                                        sp,
                                    );
                                }
                            }
                        } else if let ExprKind::Field { target, field } = &inner.kind {
                            // 1a. Associated generic method `Type.method[T](args)`
                            if let ExprKind::Ident(tname) = &target.kind {
                                if !var_types.contains_key(tname) && self.is_known_type(tname) {
                                    if let Some(mname) = self.resolve_hir_method_target(
                                        expr_id, tname, field, false, type_args, args, var_types,
                                    ) {
                                        return self.lower_resolved_method_call(
                                            expr_id,
                                            mname,
                                            type_args,
                                            None,
                                            &[],
                                            None,
                                            args,
                                            var_types,
                                            ret_ty,
                                            expected_ty,
                                            callee.span,
                                            sp,
                                        );
                                    }
                                    if let Some(bi) = self.lower_builtin_assoc_method(
                                        expr_id, tname, field, type_args, args, var_types, ret_ty, expected_ty, callee.span, sp,
                                    ) {
                                        return bi;
                                    }
                                    if let Some(dc) = self.try_lower_distinct_ctor_call(
                                        tname, field, type_args, args, var_types, ret_ty, sp,
                                    ) {
                                        return dc;
                                    }
                                }
                            }
                            // 1b. Receiver generic method `ctx.json_body[T](args)`
                            let hir_recv_ty = expr_id
                                .is_valid()
                                .then(|| self.hir.method_calls.get(&expr_id))
                                .flatten()
                                .filter(|mc| mc.method_name == *field && mc.has_self)
                                .map(|mc| self.instantiate_hir_ty(&mc.receiver_ty))
                                .filter(|t| self.ty_is_hir_usable(t) && !self.ty_is_incomplete(t));
                            let pre_recv_ty = self.infer_pre_lower_ty(target, None, var_types);
                            let lowered_target = self.lower_expr(target, var_types, ret_ty, None);
                            let post_recv_ty = self.infer_expr_ty(&lowered_target, var_types);
                            let recv_ty = if let Some(pre) = pre_recv_ty.as_ref()
                                && self.distinct_type_name(pre).is_some()
                            {
                                pre.clone()
                            } else if let Some(ht) = hir_recv_ty {
                                ht
                            } else {
                                self.choose_more_specific_ty(pre_recv_ty, post_recv_ty)
                            };
                            let recv_base = self.resolve_alias(&recv_ty);
                            if let TypeExpr::Named { name, args: rargs, .. } = &recv_base {
                                let lookup_name = self.resolve_method_lookup_name(&recv_ty, name, field);
                                if let Some(mname) = self.resolve_hir_method_target(
                                    expr_id,
                                    &lookup_name,
                                    field,
                                    true,
                                    type_args,
                                    args,
                                    var_types,
                                ) {
                                    return self.lower_resolved_method_call(
                                        expr_id,
                                        mname,
                                        rargs,
                                        Some(&recv_base),
                                        type_args,
                                        Some(((**target).clone(), lowered_target)),
                                        args,
                                        var_types,
                                        ret_ty,
                                        expected_ty,
                                        callee.span,
                                        sp,
                                    );
                                }
                            }
                        }
                        let lowered_args: Vec<CallArg> = args
                            .iter()
                            .map(|a| CallArg {
                                name: a.name.clone(),
                                value: self.lower_expr(&a.value, var_types, ret_ty, None),
                            })
                            .collect();
                        ExprKind::Call {
                            callee: callee.clone(),
                            args: lowered_args,
                        }
                    }
                    // 2. Direct function call OR indirect closure variable call!
                    ExprKind::Ident(fname) => {
                        if fname == "__opt_chain_wrap" {
                            return self.lower_opt_chain_wrap(expr_id, args, var_types, ret_ty, sp);
                        }
                        if fname.starts_with('.') {
                            return self.lower_dot_variant_call(
                                expr_id,
                                fname,
                                args,
                                var_types,
                                ret_ty,
                                expected_ty,
                                sp,
                            );
                        }
                        if fname == "len"
                            && args.len() == 1
                            && !var_types.contains_key(fname)
                            && !self.fn_sigs.contains_key(fname)
                            && !self.generic_templates.contains_key(fname)
                            && !self.extern_fns.contains_key(fname)
                            && !self.enum_variants.contains_key(fname)
                            && let ExprKind::Ident(s) = &args[0].value.kind
                            && !var_types.contains_key(s)
                            && let Some(spec) = self.rodata_const_arrays.get(s)
                        {
                            return Expr {
                                kind: ExprKind::Int(spec.len as i64),
                                span: sp,
                                id: expr_id,
                            };
                        }
                        if fname == "c_fn_ptr" && args.len() == 1 {
                            if let ExprKind::Ident(target) = &args[0].value.kind {
                                self.c_callbacks.insert(target.clone());
                            }
                            return Expr {
                                kind: ExprKind::Call {
                                    callee: callee.clone(),
                                    args: args.clone(),
                                },
                                span: sp,
                             id: Default::default() };
                        }
                        if fname == "offset_of" && args.len() == 2 {
                            let off = if let (ExprKind::Ident(tname), ExprKind::Str(field_name)) =
                                (&args[0].value.kind, &args[1].value.kind)
                            {
                                self.layout.offset_of(tname, field_name).unwrap_or(0) as i64
                            } else {
                                0
                            };
                            return Expr {
                                kind: ExprKind::Cast {
                                    expr: Box::new(Expr {
                                        kind: ExprKind::Int(off),
                                        span: sp,
                                     id: Default::default() }),
                                    ty: named_ty("USize"),
                                    mode: taut_syntax::CastMode::Proved,
                                },
                                span: sp,
                             id: Default::default() };
                        }
                        if fname == "mutex_new" && args.len() == 1 {
                            let pre_vty = self.infer_pre_lower_ty(&args[0].value, None, var_types);
                            let lv = self.lower_expr(&args[0].value, var_types, ret_ty, None);
                            let vty = self.choose_more_specific_ty(
                                pre_vty,
                                self.infer_expr_ty(&lv, var_types),
                            );
                            let is_rc = if self.type_is_rc(&vty) { 1 } else { 0 };
                            return Expr {
                                kind: ExprKind::Call {
                                    callee: callee.clone(),
                                    args: vec![
                                        CallArg { name: None, value: lv },
                                        CallArg {
                                            name: None,
                                            value: Expr {
                                                kind: ExprKind::Int(is_rc),
                                                span: sp,
                                             id: Default::default() },
                                        },
                                    ],
                                },
                                span: sp,
                             id: Default::default() };
                        }
                        if fname == "chan_new" && args.is_empty() {
                            let hir_chan = expr_id
                                .is_valid()
                                .then(|| self.hir.expr_type(expr_id).map(|t| self.instantiate_hir_ty(t)))
                                .flatten();
                            let chan_ty = expected_ty
                                .map(|t| self.resolve_alias(t))
                                .or_else(|| hir_chan.map(|t| self.resolve_alias(&t)));
                            let is_rc = match chan_ty {
                                Some(TypeExpr::Named { name, args: ca, .. })
                                    if name == "Channel" && !ca.is_empty() =>
                                {
                                    if self.type_is_rc(&ca[0]) { 1 } else { 0 }
                                }
                                _ => 0,
                            };
                            return Expr {
                                kind: ExprKind::Call {
                                    callee: callee.clone(),
                                    args: vec![CallArg {
                                        name: None,
                                        value: Expr {
                                            kind: ExprKind::Int(is_rc),
                                            span: sp,
                                         id: Default::default() },
                                    }],
                                },
                                span: sp,
                             id: Default::default() };
                        }
                        if fname == "chan_bounded" && args.len() == 1 {
                            let hir_chan = expr_id
                                .is_valid()
                                .then(|| self.hir.expr_type(expr_id).map(|t| self.instantiate_hir_ty(t)))
                                .flatten();
                            let chan_ty = expected_ty
                                .map(|t| self.resolve_alias(t))
                                .or_else(|| hir_chan.map(|t| self.resolve_alias(&t)));
                            let is_rc = match chan_ty {
                                Some(TypeExpr::Named { name, args: ca, .. })
                                    if name == "Channel" && !ca.is_empty() =>
                                {
                                    if self.type_is_rc(&ca[0]) { 1 } else { 0 }
                                }
                                _ => 0,
                            };
                            let lcap = self.lower_expr(&args[0].value, var_types, ret_ty, None);
                            return Expr {
                                kind: ExprKind::Call {
                                    callee: callee.clone(),
                                    args: vec![
                                        CallArg { name: None, value: lcap },
                                        CallArg {
                                            name: None,
                                            value: Expr {
                                                kind: ExprKind::Int(is_rc),
                                                span: sp,
                                             id: Default::default() },
                                        },
                                    ],
                                },
                                span: sp,
                             id: Default::default() };
                        }
                        if fname == "ptr_add" && args.len() == 2 {
                            let lp = self.lower_expr(&args[0].value, var_types, ret_ty, None);
                            let ln = self.lower_expr(&args[1].value, var_types, ret_ty, None);
                            let elem_sz = match self.resolve_alias(&self.infer_expr_ty(&lp, var_types)) {
                                TypeExpr::Named { name, args: pa, .. }
                                    if (name == "Ptr" || name == "MutPtr") && !pa.is_empty() =>
                                {
                                    self.layout.size_and_align(&pa[0]).0.max(1) as i64
                                }
                                _ => 1,
                            };
                            return Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr {
                                        kind: ExprKind::Ident("__ptr_add".into()),
                                        span: callee.span,
                                     id: Default::default() }),
                                    args: vec![
                                        CallArg { name: None, value: lp },
                                        CallArg { name: None, value: ln },
                                        CallArg {
                                            name: None,
                                            value: Expr {
                                                kind: ExprKind::Int(elem_sz),
                                                span: sp,
                                             id: Default::default() },
                                        },
                                    ],
                                },
                                span: sp,
                             id: Default::default() };
                        }
                        // 2a. Local variable / parameter of type `fn(...)` -> `__call_closure(fname, args...)`
                        //     OR callable object defining `call(self, ...)` -> `Type__call(fname, args...)`
                        if let Some(vty) = var_types.get(fname).cloned() {
                            if let TypeExpr::Fn { params: fparams, .. } = self.resolve_alias(&vty) {
                                let mut empty_subst = BTreeMap::new();
                                let lowered_args = self.lower_args_two_pass(
                                    args,
                                    &fparams,
                                    &[],
                                    &mut empty_subst,
                                    var_types,
                                    ret_ty,
                                );
                                let mut call_args = Vec::with_capacity(1 + lowered_args.len());
                                call_args.push(CallArg {
                                    name: None,
                                    value: (**callee).clone(),
                                });
                                call_args.extend(lowered_args);
                                return Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Ident("__call_closure".into()),
                                            span: callee.span,
                                         id: Default::default() }),
                                        args: call_args,
                                    },
                                    span: sp,
                                 id: Default::default() };
                            }
                            let lowered_recv = self.lower_expr(callee, var_types, ret_ty, None);
                            if let Some(call_expr) = self.lower_callable_object_call(
                                expr_id,
                                callee,
                                lowered_recv,
                                &vty,
                                args,
                                var_types,
                                ret_ty,
                                expected_ty,
                                callee.span,
                                sp,
                            ) {
                                return call_expr;
                            }
                        }
                        // 2a2. Built-in variadic polymorphic `print(x, ...)` (only when no visible user/imported `print` exists)
                        if fname == "print"
                            && !args.is_empty()
                            && !self.has_visible_fn_overload("print", callee.span)
                            && !self.extern_fns.contains_key("print")
                            && !var_types.contains_key("print")
                        {
                            let mut print_calls: Vec<Expr> = Vec::with_capacity(args.len());
                            for (ai, arg) in args.iter().enumerate() {
                                let is_last = ai + 1 == args.len();
                                let lowered_arg = self.lower_expr(&arg.value, var_types, ret_ty, None);
                                let mut raw_ty = self.infer_expr_ty(&lowered_arg, var_types);
                                if raw_ty.display_name() == "Any" {
                                    raw_ty = self.infer_expr_ty(&arg.value, var_types);
                                }
                                let base_ty = self.resolve_alias(&raw_ty);
                                let (helper_name, final_arg) = match &base_ty {
                                    TypeExpr::Named { name, .. } => match name.as_str() {
                                        "Bool" => (if is_last { "__print_bool" } else { "__print_bool_part" }, lowered_arg),
                                        "Text" => (if is_last { "__print_text" } else { "__print_text_part" }, lowered_arg),
                                        "Float" | "Float64" => (if is_last { "__print_float" } else { "__print_float_part" }, lowered_arg),
                                        "Float32" | "Float16" | "BFloat16" => (
                                            if is_last { "__print_float" } else { "__print_float_part" },
                                            Expr {
                                                kind: ExprKind::Cast {
                                                    expr: Box::new(lowered_arg),
                                                    ty: named_ty("Float"),
                                                    mode: taut_syntax::CastMode::Proved,
                                                },
                                                span: sp,
                                             id: Default::default() },
                                        ),
                                        "Int" | "Int64" | "ISize" => (if is_last { "__print_int" } else { "__print_int_part" }, lowered_arg),
                                        s if ScalarKind::from_name(s).is_some_and(|k| k.is_int()) => (
                                            if is_last { "__print_int" } else { "__print_int_part" },
                                            self.wrap_synth_cast(lowered_arg, named_ty("Int"), sp),
                                        ),
                                        _ => (if is_last { "__print_int" } else { "__print_int_part" }, lowered_arg),
                                    },
                                    _ => (if is_last { "__print_int" } else { "__print_int_part" }, lowered_arg),
                                };
                                print_calls.push(Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Ident(helper_name.into()),
                                            span: callee.span,
                                         id: Default::default() }),
                                        args: vec![CallArg {
                                            name: None,
                                            value: final_arg,
                                        }],
                                    },
                                    span: sp,
                                 id: Default::default() });
                            }
                            if print_calls.len() == 1 {
                                return print_calls.pop().unwrap();
                            }
                            let tail = print_calls.pop().unwrap();
                            let stmts = print_calls
                                .into_iter()
                                .map(|e| Stmt::Expr {
                                    expr: e,
                                    is_discard: false,
                                    span: sp,
                                })
                                .collect();
                            return Expr {
                                kind: ExprKind::Block(Block {
                                    stmts,
                                    tail: Some(Box::new(tail)),
                                    span: sp,
                                }),
                                span: sp,
                             id: Default::default() };
                        }
                        let resolved_fn_name =
                            self.resolve_hir_fn_target(expr_id, fname, &[], args, var_types, callee.span);
                        let target_fn_name = resolved_fn_name.as_deref().unwrap_or(fname.as_str());
                        // 2b. Generic function call `apply(x, |v| v + 1)`
                        if self.generic_templates.contains_key(target_fn_name) {
                            return self.lower_resolved_method_call(
                                expr_id,
                                target_fn_name.to_string(),
                                &[],
                                None,
                                &[],
                                None,
                                args,
                                var_types,
                                ret_ty,
                                expected_ty,
                                callee.span,
                                sp,
                            );
                        }
                        // 2b2. Record constructor call `Type(args...)` -> `Type.new(args...)`
                        if !var_types.contains_key(fname)
                            && !self.fn_overloads.contains_key(fname)
                            && !self.fn_sigs.contains_key(fname)
                            && !self.extern_fns.contains_key(fname)
                            && !self.enum_variants.contains_key(fname)
                            && self.is_known_type(fname)
                        {
                            if let Some(mname) = self.resolve_hir_method_target(
                                expr_id, fname, "new", false, &[], args, var_types,
                            ) {
                                return self.lower_resolved_method_call(
                                    expr_id,
                                    mname,
                                    &[],
                                    None,
                                    &[],
                                    None,
                                    args,
                                    var_types,
                                    ret_ty,
                                    expected_ty,
                                    callee.span,
                                    sp,
                                );
                            }
                        }
                        // 2c. Concrete function / extern fn / builtin / enum variant call
                        let mut raw_sig_args: Option<Vec<Expr>> = None;
                        let mut lowered_args = if let Some(sig) = self.fn_sigs.get(target_fn_name).cloned() {
                            let mut empty_subst = BTreeMap::new();
                            let (largs, rargs) = self.lower_args_for_params_with_raw(
                                &sig.params,
                                args,
                                &[],
                                &mut empty_subst,
                                var_types,
                                ret_ty,
                                sp,
                            );
                            raw_sig_args = Some(rargs);
                            largs
                        } else {
                            let expected_ptys: Vec<TypeExpr> = if let Some(ef) = self.extern_fns.get(fname) {
                                ef.params.iter().map(|p| p.ty.clone()).collect()
                            } else if fname == "Some" && args.len() == 1 {
                                match expected_ty.map(|t| self.resolve_alias(t)) {
                                    Some(TypeExpr::Named { name, args: ea, .. })
                                        if name == "Option" && !ea.is_empty() =>
                                    {
                                        vec![ea[0].clone()]
                                    }
                                    _ => Vec::new(),
                                }
                            } else if (fname == "Ok" || fname == "Err") && args.len() == 1 {
                                match expected_ty.map(|t| self.resolve_alias(t)) {
                                    Some(TypeExpr::Named { name, args: ea, .. }) if name == "Result" => {
                                        let idx = if fname == "Ok" { 0 } else { 1 };
                                        ea.get(idx).cloned().into_iter().collect()
                                    }
                                    _ => Vec::new(),
                                }
                            } else if let Some((_, ptys)) = self.enum_variants.get(fname) {
                                ptys.clone()
                            } else if fname == "simd_f32x4_new" {
                                vec![named_ty("Float32"); 4]
                            } else if fname == "simd_f32x4_splat" || fname == "f32_to_text" {
                                vec![named_ty("Float32")]
                            } else {
                                Vec::new()
                            };
                            let mut empty_subst = BTreeMap::new();
                            self.lower_args_two_pass(
                                args,
                                &expected_ptys,
                                &[],
                                &mut empty_subst,
                                var_types,
                                ret_ty,
                            )
                        };
                        // Only project builtin `len(span)` -> `span.len` AFTER local callable
                        // dispatch, HIR function resolution, user fn/generic/extern/variant checks
                        // have all confirmed `len` is the unshadowed builtin intrinsic!
                        if fname == "len"
                            && lowered_args.len() == 1
                            && resolved_fn_name.is_none()
                            && !var_types.contains_key("len")
                            && !self.fn_sigs.contains_key("len")
                            && !self.fn_overloads.contains_key("len")
                            && !self.generic_templates.contains_key("len")
                            && !self.extern_fns.contains_key("len")
                            && !self.enum_variants.contains_key("len")
                        {
                            let arg_ty = self.infer_expr_ty(&lowered_args[0].value, var_types);
                            if let TypeExpr::Named { name, .. } = &arg_ty
                                && (name == "Span"
                                    || name == "MutSpan"
                                    || name.starts_with("Span__")
                                    || name.starts_with("MutSpan__"))
                                && self.is_intrinsic_span_record(name.as_str())
                            {
                                return Expr {
                                    kind: ExprKind::Field {
                                        target: Box::new(lowered_args[0].value.clone()),
                                        field: "len".into(),
                                    },
                                    span: sp,
                                    id: expr_id,
                                };
                            }
                        }
                        if fname == "push" && lowered_args.len() == 2 {
                            let lt = self.resolve_alias(&self.infer_expr_ty(&lowered_args[0].value, var_types));
                            if let TypeExpr::Named { name: ln, args: la, .. } = lt {
                                if ln == "List" && la.len() == 1 {
                                    let it = self.infer_expr_ty(&lowered_args[1].value, var_types);
                                    let val = lowered_args[1].value.clone();
                                    lowered_args[1].value = self.maybe_box_dyn(val, &la[0], &it);
                                }
                            }
                        }
                        if let Some(ref rargs) = raw_sig_args {
                            return self.finish_lowered_fn_call(
                                target_fn_name.to_string(),
                                rargs,
                                lowered_args,
                                callee.span,
                                sp,
                                var_types,
                                ret_ty,
                            );
                        }
                        self.box_call_args(target_fn_name, &mut lowered_args, var_types);
                        let final_callee = if target_fn_name != fname.as_str() {
                            Box::new(Expr {
                                kind: ExprKind::Ident(target_fn_name.to_string()),
                                span: callee.span,
                             id: Default::default() })
                        } else {
                            callee.clone()
                        };
                        ExprKind::Call {
                            callee: final_callee,
                            args: lowered_args,
                        }
                    }
                    // 3. Associated call `Type.method(args)` OR receiver method call `x.method(args)` OR callable field `x.cb(args)`!
                    ExprKind::Field { target, field } => {
                        // Preserve auto-derived `Record.parse(...)` (unless explicit `impl Record::parse` exists)
                        if field == "parse" {
                            if let ExprKind::Ident(rname) = &target.kind {
                                if self.records.contains_key(rname)
                                    && !self.has_concrete_method(rname, "parse")
                                {
                                    let lowered_args: Vec<CallArg> = args
                                        .iter()
                                        .map(|a| CallArg {
                                            name: a.name.clone(),
                                            value: self.lower_expr(&a.value, var_types, ret_ty, None),
                                        })
                                        .collect();
                                    return Expr {
                                        kind: ExprKind::Call {
                                            callee: callee.clone(),
                                            args: lowered_args,
                                        },
                                        span: sp,
                                     id: Default::default() };
                                }
                            }
                        }
                        if let ExprKind::GenericInst { expr: inner, type_args } = &target.kind {
                            if let ExprKind::Ident(tname) = &inner.kind {
                                if !var_types.contains_key(tname) && self.is_known_type(tname) {
                                    if let Some(mname) = self.resolve_hir_method_target(
                                        expr_id, tname, field, false, type_args, args, var_types,
                                    ) {
                                        return self.lower_resolved_method_call(
                                            expr_id,
                                            mname,
                                            type_args,
                                            None,
                                            &[],
                                            None,
                                            args,
                                            var_types,
                                            ret_ty,
                                            expected_ty,
                                            callee.span,
                                            sp,
                                        );
                                    }
                                    if let Some(bi) = self.lower_builtin_assoc_method(
                                        expr_id, tname, field, type_args, args, var_types, ret_ty, expected_ty, callee.span, sp,
                                    ) {
                                        return bi;
                                    }
                                    if let Some(dc) = self.try_lower_distinct_ctor_call(
                                        tname, field, type_args, args, var_types, ret_ty, sp,
                                    ) {
                                        return dc;
                                    }
                                }
                            }
                        }
                        if let ExprKind::Ident(ename) = &target.kind {
                            if field == "from_raw" && args.len() == 1 {
                                if let Some(bl) = self.bitfields.get(ename).cloned() {
                                    let lv = self.lower_expr(&args[0].value, var_types, ret_ty, None);
                                    return Expr {
                                        kind: ExprKind::Cast {
                                            expr: Box::new(lv),
                                            ty: named_ty(bl.backing.canonical_name()),
                                            mode: taut_syntax::CastMode::Proved,
                                        },
                                        span: sp,
                                     id: Default::default() };
                                }
                            }
                            if let Some((en, ptys)) =
                                self.enum_variants.get(&format!("{}.{}", ename, field)).cloned()
                            {
                                let mut subst = BTreeMap::new();
                                if let (Some(ge), Some(exp)) = (self.generic_enums.get(&en), expected_ty)
                                    && let TypeExpr::Named { args: ea, .. } = self.resolve_alias(exp)
                                {
                                    for (tp, ta) in ge.type_params.iter().zip(ea.iter()) {
                                        subst.insert(tp.clone(), ta.clone());
                                    }
                                }
                                let lowered_args: Vec<CallArg> = args
                                    .iter()
                                    .enumerate()
                                    .map(|(i, a)| {
                                        let pty = ptys.get(i).map(|t| {
                                            if subst.is_empty() {
                                                t.clone()
                                            } else {
                                                subst_type(t, &subst)
                                            }
                                        });
                                        CallArg {
                                            name: a.name.clone(),
                                            value: self.lower_expr(&a.value, var_types, ret_ty, pty.as_ref()),
                                        }
                                    })
                                    .collect();
                                return Expr {
                                    kind: ExprKind::Call {
                                        callee: callee.clone(),
                                        args: lowered_args,
                                    },
                                    span: sp,
                                 id: Default::default() };
                            }
                            if !var_types.contains_key(ename) && self.is_known_type(ename) {
                                if let Some(mname) = self.resolve_hir_method_target(
                                    expr_id, ename, field, false, &[], args, var_types,
                                ) {
                                    return self.lower_resolved_method_call(
                                        expr_id,
                                        mname,
                                        &[],
                                        None,
                                        &[],
                                        None,
                                        args,
                                        var_types,
                                        ret_ty,
                                        expected_ty,
                                        callee.span,
                                        sp,
                                    );
                                }
                                if let Some(bi) = self.lower_builtin_assoc_method(
                                    expr_id, ename, field, &[], args, var_types, ret_ty, expected_ty, callee.span, sp,
                                ) {
                                    return bi;
                                }
                                if let Some(dc) = self.try_lower_distinct_ctor_call(
                                    ename, field, &[], args, var_types, ret_ty, sp,
                                ) {
                                    return dc;
                                }
                            }
                        }

                        if let ExprKind::Ident(s) = &target.kind
                            && !var_types.contains_key(s)
                            && args.is_empty()
                            && matches!(field.as_str(), "len" | "is_empty")
                            && let Some(spec) = self.rodata_const_arrays.get(s)
                        {
                            return Expr {
                                kind: if field == "len" {
                                    ExprKind::Int(spec.len as i64)
                                } else {
                                    ExprKind::Bool(spec.len == 0)
                                },
                                span: sp,
                                id: expr_id,
                            };
                        }
                        if field == "raw"
                            && args.is_empty()
                            && let Some(raw_cast) =
                                self.try_lower_bitfield_raw_call(target, var_types, ret_ty, sp)
                        {
                            return raw_cast;
                        }
                        let hir_recv_ty = expr_id
                            .is_valid()
                            .then(|| self.hir.method_calls.get(&expr_id))
                            .flatten()
                            .filter(|mc| mc.method_name == *field && mc.has_self)
                            .map(|mc| self.instantiate_hir_ty(&mc.receiver_ty))
                            .filter(|t| self.ty_is_hir_usable(t) && !self.ty_is_incomplete(t));
                        let pre_recv_ty = self.infer_pre_lower_ty(target, None, var_types);
                        let lowered_target = self.lower_expr(target, var_types, ret_ty, None);
                        let post_recv_ty = self.infer_expr_ty(&lowered_target, var_types);
                        let recv_ty = if let Some(pre) = pre_recv_ty.as_ref()
                            && self.distinct_type_name(pre).is_some()
                        {
                            pre.clone()
                        } else if let Some(ht) = hir_recv_ty {
                            ht
                        } else {
                            self.choose_more_specific_ty(pre_recv_ty, post_recv_ty)
                        };
                        let recv_base = self.resolve_alias(&recv_ty);

                        if field == "raw" && args.is_empty() {
                            let distinct_orig = self.distinct_type_name(&recv_ty);
                            let is_hir_distinct_raw = expr_id.is_valid()
                                && self.hir.distinct_raw_nodes.contains(&expr_id)
                                && distinct_orig
                                    .as_deref()
                                    .is_none_or(|orig| !self.has_concrete_method(orig, "raw"));
                            let is_inferred_distinct_raw = distinct_orig
                                .as_deref()
                                .is_some_and(|orig| !self.has_concrete_method(orig, "raw"));
                            if is_hir_distinct_raw || is_inferred_distinct_raw {
                                return lowered_target;
                            }
                        }

                        match &recv_base {
                            TypeExpr::Dyn { interface, .. } => {
                                let param_tys = self
                                    .dyn_interfaces
                                    .get(interface)
                                    .and_then(|l| l.methods.iter().find(|m| m.name == *field))
                                    .map(|dm| dm.param_tys.clone())
                                    .unwrap_or_default();
                                let mut es = BTreeMap::new();
                                let mut lowered_args = self.lower_args_two_pass(
                                    args,
                                    &param_tys,
                                    &[],
                                    &mut es,
                                    var_types,
                                    ret_ty,
                                );
                                for (pty, a) in param_tys.iter().zip(lowered_args.iter_mut()) {
                                    let aty = self.infer_expr_ty(&a.value, var_types);
                                    let v = a.value.clone();
                                    a.value = self.maybe_box_dyn(v, pty, &aty);
                                }
                                ExprKind::Call {
                                    callee: Box::new(Expr {
                                        kind: ExprKind::Field {
                                            target: Box::new(lowered_target),
                                            field: field.clone(),
                                        },
                                        span: callee.span,
                                     id: Default::default() }),
                                    args: lowered_args,
                                }
                            }
                            TypeExpr::Array { len, .. } if args.is_empty() && matches!(field.as_str(), "len" | "is_empty") => {
                                let folded = if field == "len" {
                                    Expr {
                                        kind: ExprKind::Int(*len as i64),
                                        span: sp,
                                        id: Default::default(),
                                    }
                                } else {
                                    Expr {
                                        kind: ExprKind::Bool(*len == 0),
                                        span: sp,
                                        id: Default::default(),
                                    }
                                };
                                if matches!(lowered_target.kind, ExprKind::Ident(_) | ExprKind::Field { .. }) {
                                    return folded;
                                }
                                return Expr {
                                    kind: ExprKind::Block(Block {
                                        stmts: vec![Stmt::Expr {
                                            expr: lowered_target,
                                            is_discard: false,
                                            span: sp,
                                        }],
                                        tail: Some(Box::new(folded)),
                                        span: sp,
                                    }),
                                    span: sp,
                                    id: Default::default(),
                                };
                            }
                            TypeExpr::Named { name, args: rargs, .. } => {
                                if field == "raw" && args.is_empty() {
                                    if let Some(bl) = self.bitfields.get(name).cloned() {
                                        return Expr {
                                            kind: ExprKind::Cast {
                                                expr: Box::new(lowered_target),
                                                ty: named_ty(bl.backing.canonical_name()),
                                                mode: taut_syntax::CastMode::Proved,
                                            },
                                            span: sp,
                                         id: Default::default() };
                                    }
                                }
                                let lookup_name = self.resolve_method_lookup_name(&recv_ty, name, field);
                                let resolved_target = self.resolve_hir_method_target(
                                    expr_id,
                                    &lookup_name,
                                    field,
                                    true,
                                    &[],
                                    args,
                                    var_types,
                                );
                                // Only fold `Span[T].len()` / `MutSpan[T].len()` / `.is_empty()` into
                                // direct `len` field projection when no user-overridden custom body
                                // exists (i.e. builtin prelude Span OR verified standard field-reading
                                // body `self.len` / `self.len == 0`), preserving any side effects in
                                // receiver initializers and assigning `NodeId::DUMMY` to synthesized
                                // child expressions.
                                if matches!(name.as_str(), "Span" | "MutSpan")
                                    && args.is_empty()
                                    && matches!(field.as_str(), "len" | "is_empty")
                                    && self.is_intrinsic_span_len_method(resolved_target.as_deref(), field)
                                {
                                    // Discard non-`len` fields of a `Span { ... }` literal ONLY when
                                    // proven both side-effect-free AND non-trapping (never discard
                                    // checked numeric casts like `x as UInt8` which can trap!).
                                    let is_pure_non_trapping = |e: &Expr| -> bool {
                                        match &e.kind {
                                            ExprKind::Int(_)
                                            | ExprKind::Float(_)
                                            | ExprKind::Bool(_)
                                            | ExprKind::Str(_)
                                            | ExprKind::CStr(_)
                                            | ExprKind::ByteStr(_)
                                            | ExprKind::Ident(_) => true,
                                            ExprKind::Cast { expr: inner, ty, .. } => {
                                                matches!(inner.kind, ExprKind::Int(0))
                                                    && matches!(
                                                        ty,
                                                        TypeExpr::Named { name, .. }
                                                            if name == "Ptr" || name == "MutPtr"
                                                    )
                                            }
                                            _ => false,
                                        }
                                    };
                                    let child_id = if field == "len" { expr_id } else { NodeId::DUMMY };
                                    let len_expr = if let ExprKind::RecordLit { fields, .. } = &lowered_target.kind
                                        && fields.iter().all(|(k, v)| k == "len" || is_pure_non_trapping(v))
                                        && let Some((_, lv)) = fields.iter().find(|(k, _)| k == "len")
                                    {
                                        let mut out = lv.clone();
                                        out.id = child_id;
                                        out
                                    } else {
                                        Expr {
                                            kind: ExprKind::Field {
                                                target: Box::new(lowered_target),
                                                field: "len".into(),
                                            },
                                            span: sp,
                                            id: child_id,
                                        }
                                    };
                                    return if field == "len" {
                                        len_expr
                                    } else {
                                        Expr {
                                            kind: ExprKind::Binary {
                                                op: BinOp::Eq,
                                                left: Box::new(len_expr),
                                                right: Box::new(Expr {
                                                    kind: ExprKind::Int(0),
                                                    span: sp,
                                                    id: NodeId::DUMMY,
                                                }),
                                            },
                                            span: sp,
                                            id: expr_id,
                                        }
                                    };
                                }
                                // Non-escaping closure specialization for standard `Option`/`Result`/`List`
                                // combinators takes precedence even when `std.core` is imported so they
                                // always inline without heap `__make_closure` allocations across MIR/JIT/Kova/LLVM.
                                if matches!(
                                    (name.as_str(), field.as_str(), args.len()),
                                    ("Option", "map" | "and_then" | "filter" | "unwrap_or_else" | "or_else", 1)
                                        | ("Result", "map" | "map_err" | "and_then" | "unwrap_or_else" | "or_else", 1)
                                        | ("List", "map" | "filter" | "any" | "all", 1)
                                        | ("List", "fold", 2)
                                ) && let Some(comb_expr) = self.lower_combinator_method(
                                    &name,
                                    &rargs,
                                    field,
                                    lowered_target.clone(),
                                    args,
                                    var_types,
                                    ret_ty,
                                    expected_ty,
                                    sp,
                                ) {
                                    return comb_expr;
                                }
                                if let Some(mname) = resolved_target {
                                    return self.lower_resolved_method_call(
                                        expr_id,
                                        mname,
                                        rargs,
                                        Some(&recv_base),
                                        &[],
                                        Some(((**target).clone(), lowered_target)),
                                        args,
                                        var_types,
                                        ret_ty,
                                        expected_ty,
                                        callee.span,
                                        sp,
                                    );
                                } else if let Some(bi_expr) = self.lower_builtin_container_method(
                                    &name,
                                    &rargs,
                                    field,
                                    target,
                                    lowered_target.clone(),
                                    args,
                                    var_types,
                                    ret_ty,
                                    expected_ty,
                                    callee.span,
                                    sp,
                                ) {
                                    return bi_expr;
                                } else if (field == "display" || field == "to_s") && args.is_empty() {
                                    if let Some(disp) = self.build_structural_display(
                                        lowered_target.clone(),
                                        &recv_ty,
                                        var_types,
                                        sp,
                                    ) {
                                        return disp;
                                    }
                                    let field_expr = Expr {
                                        kind: ExprKind::Field {
                                            target: Box::new(lowered_target),
                                            field: field.clone(),
                                        },
                                        span: callee.span,
                                     id: Default::default() };
                                    ExprKind::Call {
                                        callee: Box::new(field_expr),
                                        args: Vec::new(),
                                    }
                                } else if field == "hash" && args.is_empty() {
                                    if let Some(h) = self.build_structural_hash(
                                        lowered_target.clone(),
                                        &recv_ty,
                                        var_types,
                                        sp,
                                    ) {
                                        return h;
                                    }
                                    let field_expr = Expr {
                                        kind: ExprKind::Field {
                                            target: Box::new(lowered_target),
                                            field: field.clone(),
                                        },
                                        span: callee.span,
                                     id: Default::default() };
                                    ExprKind::Call {
                                        callee: Box::new(field_expr),
                                        args: Vec::new(),
                                    }
                                } else if field == "eq" && args.len() == 1 {
                                    let arg0 = self.lower_expr(&args[0].value, var_types, ret_ty, None);
                                    return self.lower_elem_eq(lowered_target, arg0, &recv_ty, var_types, sp);
                                } else if field == "cmp" && args.len() == 1 {
                                    let arg0 = self.lower_expr(&args[0].value, var_types, ret_ty, None);
                                    if let Some(cmp_e) = self.build_structural_cmp(
                                        lowered_target.clone(),
                                        arg0.clone(),
                                        &recv_ty,
                                        sp,
                                    ) {
                                        return cmp_e;
                                    }
                                    let field_expr = Expr {
                                        kind: ExprKind::Field {
                                            target: Box::new(lowered_target),
                                            field: field.clone(),
                                        },
                                        span: callee.span,
                                        id: Default::default(),
                                    };
                                    ExprKind::Call {
                                        callee: Box::new(field_expr),
                                        args: vec![CallArg { name: None, value: arg0 }],
                                    }
                                } else if field == "into" && args.is_empty() {
                                    let from_fn_opt = expected_ty
                                        .filter(|e| e.display_name() != "Any")
                                        .and_then(|exp| self.lookup_from_impl_fn(exp, &recv_ty))
                                        .or_else(|| {
                                            self.unique_from_impl_target(&recv_ty).map(|(_, f)| f)
                                        });
                                    if let Some(from_fn) = from_fn_opt {
                                        return Expr {
                                            kind: ExprKind::Call {
                                                callee: Box::new(Expr {
                                                    kind: ExprKind::Ident(from_fn),
                                                    span: callee.span,
                                                 id: Default::default() }),
                                                args: vec![CallArg {
                                                    name: None,
                                                    value: lowered_target,
                                                }],
                                            },
                                            span: sp,
                                         id: Default::default() };
                                    }
                                    return lowered_target;
                                } else {
                                    // Callable record field `obj.callback(args)` -> `__call_closure(obj.callback, args...)`
                                    // OR callable record-object field `self.head(args)` -> `LinearLayer__call(self.head, args...)`
                                    let field_expr = Expr {
                                        kind: ExprKind::Field {
                                            target: Box::new(lowered_target),
                                            field: field.clone(),
                                        },
                                        span: callee.span,
                                        id: Default::default(),
                                    };
                                    return self.lower_indirect_or_callable_expr(
                                        expr_id,
                                        callee,
                                        field_expr,
                                        args,
                                        var_types,
                                        ret_ty,
                                        expected_ty,
                                        callee.span,
                                        sp,
                                    );
                                }
                            }
                            TypeExpr::Tuple(_, _) => {
                                if (field == "display" || field == "to_s") && args.is_empty() {
                                    if let Some(disp) = self.build_structural_display(
                                        lowered_target.clone(),
                                        &recv_ty,
                                        var_types,
                                        sp,
                                    ) {
                                        return disp;
                                    }
                                } else if field == "hash" && args.is_empty() {
                                    if let Some(h) = self.build_structural_hash(
                                        lowered_target.clone(),
                                        &recv_ty,
                                        var_types,
                                        sp,
                                    ) {
                                        return h;
                                    }
                                } else if field == "eq" && args.len() == 1 {
                                    let arg0 = self.lower_expr(&args[0].value, var_types, ret_ty, None);
                                    if let Some(eq_e) = self.build_structural_eq(
                                        lowered_target.clone(),
                                        arg0,
                                        &recv_ty,
                                        var_types,
                                        sp,
                                    ) {
                                        return eq_e;
                                    }
                                }
                                let lowered_args: Vec<CallArg> = args
                                    .iter()
                                    .map(|a| CallArg {
                                        name: a.name.clone(),
                                        value: self.lower_expr(&a.value, var_types, ret_ty, None),
                                    })
                                    .collect();
                                ExprKind::Call {
                                    callee: Box::new(Expr {
                                        kind: ExprKind::Field {
                                            target: Box::new(lowered_target),
                                            field: field.clone(),
                                        },
                                        span: callee.span,
                                     id: Default::default() }),
                                    args: lowered_args,
                                }
                            }
                            _ => {
                                let lowered_args: Vec<CallArg> = args
                                    .iter()
                                    .map(|a| CallArg {
                                        name: a.name.clone(),
                                        value: self.lower_expr(&a.value, var_types, ret_ty, None),
                                    })
                                    .collect();
                                ExprKind::Call {
                                    callee: Box::new(Expr {
                                        kind: ExprKind::Field {
                                            target: Box::new(lowered_target),
                                            field: field.clone(),
                                        },
                                        span: callee.span,
                                     id: Default::default() }),
                                    args: lowered_args,
                                }
                            }
                        }
                    }
                    // 4. Arbitrary expression callee (e.g. `(make_adder(10))(5)` or `fns[0](5)` or `layers[0](x)`)
                    _ => {
                        let lc = self.lower_expr(callee, var_types, ret_ty, None);
                        return self.lower_indirect_or_callable_expr(
                            expr_id,
                            callee,
                            lc,
                            args,
                            var_types,
                            ret_ty,
                            expected_ty,
                            callee.span,
                            sp,
                        );
                    }
                };
        let out_id = if matches!(&kind, ExprKind::Call { .. }) {
            expr_id
        } else {
            NodeId::DUMMY
        };
        Expr { kind, span: sp, id: out_id }
    }

    #[allow(clippy::too_many_arguments)]
    fn try_lower_distinct_ctor_call(
        &mut self,
        tname: &str,
        field: &str,
        type_args: &[TypeExpr],
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        sp: Span,
    ) -> Option<Expr> {
        if (field == "from" || field == "new")
            && args.len() == 1
            && let Some(ta) = self.type_aliases.get(tname).cloned()
            && ta.is_distinct
        {
            let base_ty = if type_args.is_empty() {
                self.resolve_alias(&ta.base)
            } else {
                self.resolve_alias(&instantiate_alias_base(&ta, type_args))
            };
            let lv = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&base_ty));
            return Some(self.maybe_cast_distinct_literal(lv, &base_ty, sp));
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_indirect_or_callable_expr(
        &mut self,
        expr_id: NodeId,
        raw_callee: &Expr,
        lowered_callee: Expr,
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        expected_ty: Option<&TypeExpr>,
        callee_span: Span,
        sp: Span,
    ) -> Expr {
        let cty = self.infer_expr_ty(&lowered_callee, var_types);
        if let TypeExpr::Fn { params: fparams, .. } = self.resolve_alias(&cty) {
            let mut es = BTreeMap::new();
            let lowered_args =
                self.lower_args_two_pass(args, &fparams, &[], &mut es, var_types, ret_ty);
            let mut call_args = Vec::with_capacity(1 + lowered_args.len());
            call_args.push(CallArg {
                name: None,
                value: lowered_callee,
            });
            call_args.extend(lowered_args);
            return Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Ident("__call_closure".into()),
                        span: callee_span,
                        id: Default::default(),
                    }),
                    args: call_args,
                },
                span: sp,
                id: Default::default(),
            };
        }
        if let Some(call_expr) = self.lower_callable_object_call(
            expr_id,
            raw_callee,
            lowered_callee.clone(),
            &cty,
            args,
            var_types,
            ret_ty,
            expected_ty,
            callee_span,
            sp,
        ) {
            return call_expr;
        }
        let lowered_args: Vec<CallArg> = args
            .iter()
            .map(|a| CallArg {
                name: a.name.clone(),
                value: self.lower_expr(&a.value, var_types, ret_ty, None),
            })
            .collect();
        Expr {
            kind: ExprKind::Call {
                callee: Box::new(lowered_callee),
                args: lowered_args,
            },
            span: sp,
            id: expr_id,
        }
    }

    #[inline(never)]
    fn try_lower_bitfield_raw_call(
        &mut self,
        target: &Expr,
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        sp: Span,
    ) -> Option<Expr> {
        let pre_ty = self.resolve_alias(&self.infer_expr_ty(target, var_types));
        if let TypeExpr::Named { name: bname, .. } = &pre_ty
            && let Some(bl) = self.bitfields.get(bname).cloned()
        {
            let lowered_target = self.lower_expr(target, var_types, ret_ty, None);
            return Some(Expr {
                kind: ExprKind::Cast {
                    expr: Box::new(lowered_target),
                    ty: named_ty(bl.backing.canonical_name()),
                    mode: taut_syntax::CastMode::Proved,
                },
                span: sp,
                id: Default::default(),
            });
        }
        None
    }

    /// Returns `true` iff `Span`/`MutSpan` `.len()` / `.is_empty()` has no custom behavior
    /// beyond reading `self.len` (either builtin prelude without `impl`, or a pure single-expr
    /// method body literally equal to `self.len` / `self.len == 0`).
    fn is_intrinsic_span_len_method(&self, resolved_target: Option<&str>, field: &str) -> bool {
        let Some(mname) = resolved_target else {
            return true;
        };
        let Some(fdecl) = self
            .fn_sigs
            .get(mname)
            .or_else(|| self.generic_templates.get(mname))
        else {
            return false;
        };
        if !fdecl.body.stmts.is_empty() || fdecl.params.len() != 1 {
            return false;
        }
        let self_name = fdecl.params[0].name.as_str();
        let is_self_len = |e: &Expr| -> bool {
            matches!(
                &e.kind,
                ExprKind::Field { target, field: f }
                    if f == "len" && matches!(&target.kind, ExprKind::Ident(s) if s == self_name)
            )
        };
        let Some(tail) = fdecl.body.tail.as_deref() else {
            return false;
        };
        match field {
            "len" => is_self_len(tail),
            "is_empty" => matches!(
                &tail.kind,
                ExprKind::Binary { op: BinOp::Eq, left, right }
                    if (is_self_len(left) && matches!(right.kind, ExprKind::Int(0)))
                        || (matches!(left.kind, ExprKind::Int(0)) && is_self_len(right))
            ),
            _ => false,
        }
    }

    fn is_intrinsic_span_record(&self, name: &str) -> bool {
        let base = name.split("__").next().unwrap_or(name);
        if let Some(rd) = self
            .records
            .get(name)
            .or_else(|| self.generic_records.get(base))
        {
            rd.fields.len() == 2
                && rd.fields.iter().any(|f| f.name == "ptr")
                && rd.fields.iter().any(|f| f.name == "len")
        } else {
            true
        }
    }
}
