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
        if self.check_comptime_type_offset_of_call(
            expr,
            callee,
            args,
            cur_fn,
            env,
            smt_int_vars,
            smt_premises,
            var_types,
            mutable_vars,
            active_mutate,
            saw_return,
        ) {
            return;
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
        if let ExprKind::Ident(fname) = &callee.kind {
            if fname == "__opt_chain_wrap" {
                self.check_opt_chain_wrap_call(expr, args, var_types);
                return;
            }
            if fname.starts_with('.') {
                self.record_pending_dot_variant(
                    expr.id,
                    expr.span,
                    fname,
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
                );
                return;
            }
        }
        let mut lambdas_checked = false;
        match &callee.kind {
            ExprKind::Field { target, field }
                if field == "parse"
                    && matches!(&target.kind, ExprKind::Ident(rname) if self.defs.records.contains_key(rname) && self.resolve_assoc_method_sig(rname, "parse").is_none()) =>
            {
                if let ExprKind::Ident(rname) = &target.kind {
                    if let Some(rec) = self.defs.records.get(rname) {
                        if args.len() != rec.fields.len() {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0202".into(),
                                message: format!(
                                    "`{}.parse` expects {} argument(s), found {}",
                                    rname,
                                    rec.fields.len(),
                                    args.len()
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                    }
                }
            }
            ExprKind::Field { target, field } => {
                self.check_expr_call_field(
                    expr,
                    callee,
                    target,
                    field,
                    args,
                    cur_fn,
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
                    mutable_vars,
                    active_mutate,
                    saw_return,
                    &mut lambdas_checked,
                );
            }
            ExprKind::GenericInst { expr: inner, type_args } => {
                self.check_expr_call_generic_inst(
                    expr,
                    inner,
                    type_args,
                    args,
                    cur_fn,
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
                    mutable_vars,
                    active_mutate,
                    saw_return,
                    &mut lambdas_checked,
                );
            }
            ExprKind::Ident(fname) => {
                if let Some(vty) = var_types.get(fname).cloned() {
                    if let TypeExpr::Fn { params, ret, effects, contract, .. } = self.resolve_base_type(&vty) {
                        if cur_fn.is_pure && !effects.is_empty() {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0601".into(),
                                message: format!(
                                    "pure function `{}` cannot invoke effectful function value `{}` (effects: {})",
                                    cur_fn.name,
                                    fname,
                                    effects.join(", ")
                                ),
                                span: expr.span,
                                notes: vec!["remove `pure` or accept an effect-free function parameter".into()],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                        self.check_indirect_fn_call_with_contract(
                            fname,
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
                        lambdas_checked = true;
                    } else if let Some(res) = self.resolve_method_overload(&vty, "call", &[], args, var_types, expr.span) {
                        match res {
                            Ok(cm) => {
                                let (inst, inferred_targs) = self.instantiate_method_from_args_with_targs(&cm, true, args, var_types);
                                self.fn_state.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                self.record_hir_method_call(
                                    expr,
                                    vty.clone(),
                                    "call",
                                    true,
                                    &inst,
                                    inferred_targs,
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
                            Err(diag) => self.acc.diagnostics.push(diag),
                        }
                        lambdas_checked = true;
                    } else if let Some(res) = self.resolve_fn_overload(fname, &[], args, var_types, callee.span, expr.span) {
                        match res {
                            Ok(fdecl) => {
                                self.fn_state.cur_resolved_calls.insert((expr.span.start, expr.span.end), fdecl.clone());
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
                            Err(diag) => self.acc.diagnostics.push(diag),
                        }
                        lambdas_checked = true;
                    } else {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0201".into(),
                            message: format!(
                                "`{}` of type `{}` is not callable",
                                fname,
                                vty.display_name()
                            ),
                            span: expr.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                } else if let Some(res) = self.resolve_fn_overload(fname, &[], args, var_types, callee.span, expr.span) {
                    let is_overloaded = self.defs.fn_overloads.get(fname).is_some_and(|v| v.len() > 1);
                    match res {
                        Ok(fdecl) => {
                            self.fn_state.cur_resolved_calls.insert((expr.span.start, expr.span.end), fdecl.clone());
                            self.record_hir_direct_fn_call(expr, &fdecl, args, var_types);
                            if is_overloaded {
                                if fdecl.is_async && !cur_fn.is_async {
                                    self.acc.diagnostics.push(Diagnostic {
                                        code: "E0601".into(),
                                        message: format!(
                                            "async effect violation: `{}` is `async` and cannot be called directly from sync fn `{}`",
                                            fname, cur_fn.name
                                        ),
                                        span: expr.span,
                                        notes: vec![format!("use `await {}(...)` inside an `async fn` or `block_on({}(...))`", fname, fname)],
                                        counterexample: BTreeMap::new(), counterexample_kind: None,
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
                                        self.acc.diagnostics.push(Diagnostic {
                                            code: "E0610".into(),
                                            message: format!(
                                                "purity violation: `pure fn {}` cannot call non-pure function `{}`",
                                                cur_fn.name, fname
                                            ),
                                            span: expr.span,
                                            notes: vec![],
                                            counterexample: BTreeMap::new(), counterexample_kind: None,
                                        });
                                    }
                                }
                                if cur_fn.attrs.iter().any(|a| a.name == "mem.no_heap")
                                    && !fdecl.attrs.iter().any(|a| a.name == "mem.no_heap")
                                {
                                    self.acc.diagnostics.push(Diagnostic {
                                        code: "E0701".into(),
                                        message: format!(
                                            "`@mem.no_heap` contract violated in `{}`: callee `{}` is not annotated `@mem.no_heap`",
                                            cur_fn.name, fname
                                        ),
                                        span: expr.span,
                                        notes: vec![format!("annotate `{}` with `@mem.no_heap` to call it from a no-alloc hot path", fname)],
                                        counterexample: BTreeMap::new(), counterexample_kind: None,
                                    });
                                }
                            }
                            if fdecl.is_unsafe && !self.fn_state.in_unsafe {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0800".into(),
                                    message: format!(
                                        "calling `unsafe fn {}` requires an `unsafe` block or `unsafe fn`",
                                        fname
                                    ),
                                    span: expr.span,
                                    notes: vec!["wrap the call in `unsafe { ... }`".into()],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                });
                            }
                            if !self.same_package(self.fn_state.cur_file_id, fdecl.span.file_id)
                                && !fdecl.is_pub
                                && !(fdecl.is_pub_pkg
                                    && self.same_pkg_root(self.fn_state.cur_file_id, fdecl.span.file_id))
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
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0105".into(),
                                    message: msg,
                                    span: expr.span,
                                    notes: vec![note],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                });
                            }
                            if self.fn_state.cur_file_id != 0
                                && !self.defs.test_file_ids.contains(&self.fn_state.cur_file_id)
                                && self.defs.test_file_ids.contains(&fdecl.span.file_id)
                            {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0107".into(),
                                    message: format!(
                                        "production code cannot depend on test-only function `{}`",
                                        fname
                                    ),
                                    span: expr.span,
                                    notes: vec!["move shared helpers out of `*_test.taut` into a production file".into()],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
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
                                .defs.source_files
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
                        Err(diag) => self.acc.diagnostics.push(diag),
                    }
                    lambdas_checked = true;
                } else if let Some(ef) = self.defs.extern_fns.get(fname).cloned() {
                    self.record_abstract_call(
                        expr.span,
                        None,
                        AbstractCalleeInfo {
                            callee_name: fname.clone(),
                            reason: AbstractCalleeReason::Extern,
                            is_inout: false,
                        },
                    );
                    if !self.fn_state.in_unsafe {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0800".into(),
                            message: format!(
                                "calling `extern \"{}\"` function `{}` requires an `unsafe` block",
                                ef.abi, fname
                            ),
                            span: expr.span,
                            notes: vec!["wrap C FFI calls in `unsafe { ... }`".into()],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                    let arity_ok = if ef.is_variadic {
                        args.len() >= ef.params.len()
                    } else {
                        args.len() == ef.params.len()
                    };
                    if !arity_ok {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0202".into(),
                            message: format!(
                                "extern function `{}` expects {} argument(s), found {}",
                                fname,
                                ef.params.len(),
                                args.len()
                            ),
                            span: expr.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                    for (p, a) in ef.params.iter().zip(args.iter()) {
                        self.apply_expected_type_to_dot_variants(
                            &a.value,
                            Some(&p.ty),
                            env,
                            smt_int_vars,
                            smt_premises,
                            var_types,
                        );
                        let actual = self.infer_expr_type_expected(&a.value, Some(&p.ty), var_types);
                        if !self.is_reported_dot_variant_expr(&a.value)
                            && !self.types_compatible(&p.ty, &actual)
                        {
                            self.acc.diagnostics.push(Diagnostic {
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
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                    }
                    lambdas_checked = true;
                } else if let Some(vi) = match self.resolve_enum_variant(fname, None, expr.span) {
                    ResolvedVariant::Found(v) => Some(v.clone()),
                    ResolvedVariant::Ambiguous(cands) => {
                        let matching: Vec<&VariantInfo> = cands
                            .into_iter()
                            .filter(|c| c.payload_tys.len() == args.len())
                            .collect();
                        if matching.len() == 1 {
                            Some(matching[0].clone())
                        } else {
                            None
                        }
                    }
                    ResolvedVariant::NotFound => None,
                } {
                    self.check_variant_ctor_args(
                        fname,
                        &vi,
                        args,
                        env,
                        smt_int_vars,
                        smt_premises,
                        var_types,
                        expr.span,
                    );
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
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0217".into(),
                            message: format!(
                                "low-level stdlib intrinsic `{}` cannot be called directly outside `std/`",
                                fname
                            ),
                            span: expr.span,
                            notes: vec![std_intrinsic_replacement_hint(fname).into()],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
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
                                self.apply_expected_type_to_dot_variants(
                                    &args[1].value,
                                    Some(&la[0]),
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                    var_types,
                                );
                                self.check_expr_satisfies_type(
                                    &args[1].value,
                                    &la[0],
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                    var_types,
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
                                    var_types,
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
                                        var_types,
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
                            var_types,
                            "mutex_new",
                            args[0].value.span,
                        );
                    }
                    if is_unsafe_builtin(fname) && !self.fn_state.in_unsafe {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0800".into(),
                            message: format!(
                                "calling unsafe memory/pointer builtin `{}` requires an `unsafe` block",
                                fname
                            ),
                            span: expr.span,
                            notes: vec!["wrap raw pointer/memory calls in `unsafe { ... }`".into()],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                    if fname == "c_fn_ptr" && args.len() == 1 {
                        match &args[0].value.kind {
                            ExprKind::Ident(target_fn) => {
                                if let Some(fdecl) = self.defs.all_fns.get(target_fn) {
                                    if !fdecl.type_params.is_empty()
                                        || fdecl.is_async
                                        || fdecl.params.iter().any(|p| p.is_inout)
                                    {
                                        self.acc.diagnostics.push(Diagnostic {
                                            code: "E0801".into(),
                                            message: format!(
                                                "`c_fn_ptr({})` requires a concrete synchronous function without `inout` parameters",
                                                target_fn
                                            ),
                                            span: args[0].value.span,
                                            notes: vec![],
                                            counterexample: BTreeMap::new(), counterexample_kind: None,
                                        });
                                    }
                                } else {
                                    self.acc.diagnostics.push(Diagnostic {
                                        code: "E0801".into(),
                                        message: format!(
                                            "`c_fn_ptr` target `{}` is not a top-level function",
                                            target_fn
                                        ),
                                        span: args[0].value.span,
                                        notes: vec!["pass the name of a top-level `fn` (capturing closures cannot be converted to C function pointers)".into()],
                                        counterexample: BTreeMap::new(), counterexample_kind: None,
                                    });
                                }
                            }
                            _ => {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0801".into(),
                                    message: "`c_fn_ptr` expects a top-level function identifier".into(),
                                    span: args[0].value.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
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
                    if matches!(
                        fname.as_str(),
                        "size_of" | "align_of" | "offset_of" | "type_name" | "size_of_c" | "align_of_c" | "offset_of_c"
                    ) && !self.defs.fn_overloads.contains_key(fname.as_str())
                    {
                        self.maybe_warn_legacy_type_info(fname, expr.span, cur_fn);
                    }
                    if fname == "offset_of" && args.len() == 2 {
                        match (&args[0].value.kind, &args[1].value.kind) {
                            (ExprKind::Ident(tname), ExprKind::Str(field_name)) => {
                                if self.defs.layout.offset_of(tname, field_name).is_none() {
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
                            _ => {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: "`offset_of` expects `(TypeName, \"field_name\")`".into(),
                                    span: expr.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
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
                                        self.acc.diagnostics.push(Diagnostic {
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
                                            counterexample: BTreeMap::new(), counterexample_kind: None,
                                        });
                                    } else {
                                        self.record_dyn_coercion_use(&la[0], &item_ty, args[1].value.span);
                                    }
                                }
                            }
                        }
                    }
                    self.check_nested_inout_exclusivity(fname, None, args);
                    if fname == "print" {
                        if args.is_empty() {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0202".into(),
                                message: "builtin `print` expects at least 1 argument, found 0".into(),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                        for a in args {
                            if let Some(ref k) = a.name {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0202".into(),
                                    message: format!("unknown named argument `{}` for builtin `print`", k),
                                    span: a.value.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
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
                                        || self.fn_state.cur_type_params.contains(name)
                                }
                                _ => false,
                            };
                            if !supported {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: format!(
                                        "builtin `print` expects `Int`, `Float`, `Bool`, or `Text`, found `{}`",
                                        actual.display_name()
                                    ),
                                    span: a.value.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                });
                            }
                        }
                    } else if fname == "c_call_ptr" || fname == "c_call_ptr_pair" {
                        self.check_c_call_ptr_call(fname, args, var_types, expr.span);
                    } else {
                        if args.len() != b.arity {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0202".into(),
                                message: format!(
                                    "builtin `{}` expects {} argument(s), found {}",
                                    fname,
                                    b.arity,
                                    args.len()
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                        for (pt, a) in b.param_types.iter().zip(args.iter()) {
                            let expected = named_ty(pt);
                            let actual =
                                self.infer_expr_type_expected(&a.value, Some(&expected), var_types);
                            if !self.types_compatible(&expected, &actual) {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: format!(
                                        "builtin `{}` argument expects `{}`, found `{}`",
                                        fname,
                                        pt,
                                        actual.display_name()
                                    ),
                                    span: a.value.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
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
                                let (inst, inferred_targs) = self.instantiate_assoc_method_from_args_with_targs(&mdecl, args, var_types);
                                self.fn_state.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                self.record_hir_method_call(
                                    expr,
                                    named_ty(fname),
                                    "new",
                                    false,
                                    &inst,
                                    inferred_targs,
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
                            Err(diag) => self.acc.diagnostics.push(diag),
                        }
                        lambdas_checked = true;
                    } else {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0201".into(),
                            message: format!(
                                "type `{}` is not directly callable (no associated `new` method)",
                                fname
                            ),
                            span: expr.span,
                            notes: vec![format!("define `impl {} {{ pub fn new(...) {} }}` or use record literal `{} {{ ... }}`", fname, fname, fname)],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                } else if let Some(hidden_fid) = self
                    .defs.fn_overloads
                    .get(fname)
                    .and_then(|cs| cs.iter().find(|c| c.is_pub).or_else(|| cs.first()))
                    .map(|c| c.span.file_id)
                {
                    self.check_symbol_visible(fname, hidden_fid, callee.span);
                } else {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0201".into(),
                        message: format!("call to undefined function `{}`", fname),
                        span: expr.span,
                        notes: vec![],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
            }
            ExprKind::Index { target, index }
                if matches!(&target.kind, ExprKind::Ident(fname) if !var_types.contains_key(fname) && self.defs.all_fns.contains_key(fname)) =>
            {
                if let ExprKind::Ident(fname) = &target.kind {
                    if let Some(fdecl) = self.defs.all_fns.get(fname).cloned() {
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
                if let TypeExpr::Fn { params, ret, contract, .. } = self.resolve_base_type(&raw_cty) {
                    self.check_indirect_fn_call_with_contract(
                        "<fn>",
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
                    lambdas_checked = true;
                } else if let Some(res) = self.resolve_method_overload(&raw_cty, "call", &[], args, var_types, expr.span) {
                    match res {
                        Ok(cm) => {
                            let (inst, inferred_targs) = self.instantiate_method_from_args_with_targs(&cm, true, args, var_types);
                            self.fn_state.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                            self.record_hir_method_call(
                                expr,
                                raw_cty.clone(),
                                "call",
                                true,
                                &inst,
                                inferred_targs,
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
                        Err(diag) => self.acc.diagnostics.push(diag),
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
