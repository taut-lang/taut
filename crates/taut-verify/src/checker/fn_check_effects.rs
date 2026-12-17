use super::*;

impl CheckerCtx {
    fn is_niche_some_call_arg(&self, call_expr: &Expr, arg_expr: &Expr) -> bool {
        if let Some(ty) = self
            .fn_state
            .cur_expr_types
            .get(&arg_expr.id)
            .or_else(|| self.acc.hir.expr_type(arg_expr.id))
            && self.defs.layout.niche_spec_for_type(ty).is_some()
        {
            return true;
        }
        self.fn_state
            .cur_expr_types
            .get(&call_expr.id)
            .or_else(|| self.acc.hir.expr_type(call_expr.id))
            .is_some_and(|ty| self.defs.layout.niche_option_spec(ty).is_some())
    }

    pub(super) fn check_block_effects(
        &mut self,
        blk: &Block,
        in_async: bool,
        in_pure: bool,
        no_heap: bool,
        fn_name: &str,
        inside_block_on: bool,
    ) {
        let saved_crit = self.fn_state.in_critical_section;
        let mut lock_depth = 0usize;
        for s in &blk.stmts {
            match s {
                Stmt::Let { ty, value, .. } => {
                    let is_stack_pod_array_lit = ty.as_ref().is_some_and(|t| {
                        matches!(
                            self.resolve_base_type(t),
                            TypeExpr::Array { ref elem, .. } if self.is_pod_stack_type(elem, 0)
                        )
                    }) && matches!(&value.kind, ExprKind::List(_));
                    if is_stack_pod_array_lit {
                        if let ExprKind::List(elems) = &value.kind {
                            for e in elems {
                                self.check_expr_effects(e, in_async, in_pure, no_heap, fn_name, inside_block_on);
                            }
                        }
                    } else {
                        self.check_expr_effects(value, in_async, in_pure, no_heap, fn_name, inside_block_on);
                    }
                }
                Stmt::LetTuple { value, .. } | Stmt::LetRecord { value, .. } => {
                    self.check_expr_effects(value, in_async, in_pure, no_heap, fn_name, inside_block_on);
                }
                Stmt::Assign { target, value, span, .. } => {
                    if !self.fn_state.active_phases.is_empty() {
                        if let Some(root) = expr_root_ident(target) {
                            if self.fn_state.active_phases.iter().any(|p| p == root) {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0862".into(),
                                    message: format!(
                                        "cannot reassign or structurally mutate pinned store `{}` inside `phase({})` block in `{}`",
                                        root, root, fn_name
                                    ),
                                    span: *span,
                                    notes: vec![
                                        "complete the `phase(...)` access block before reassigning or mutating the store handle".into(),
                                    ],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        }
                    }
                    self.check_expr_effects(value, in_async, in_pure, no_heap, fn_name, inside_block_on);
                }
                Stmt::Return { value: Some(e), .. } => {
                    self.check_expr_effects(e, in_async, in_pure, no_heap, fn_name, inside_block_on);
                }
                Stmt::Expr { expr: e, .. } => {
                    self.check_expr_effects(e, in_async, in_pure, no_heap, fn_name, inside_block_on);
                    if is_lock_acquire_expr(e) {
                        lock_depth += 1;
                        if self.fn_state.in_critical_section.is_none() {
                            self.fn_state.in_critical_section = Some("mutex lock");
                        }
                    } else if is_lock_release_expr(e) {
                        lock_depth = lock_depth.saturating_sub(1);
                        if lock_depth == 0 {
                            self.fn_state.in_critical_section = saved_crit;
                        }
                    }
                }
                Stmt::Assert { cond, .. } => {
                    self.check_expr_effects(cond, in_async, in_pure, no_heap, fn_name, inside_block_on);
                }
                Stmt::Phase { target, body, .. } => {
                    let prev = self.fn_state.in_critical_section;
                    self.fn_state.in_critical_section = Some("phase");
                    self.fn_state.active_phases.push(target.clone());
                    self.check_phase_escape(body, target, fn_name);
                    self.check_block_effects(body, in_async, in_pure, no_heap, fn_name, inside_block_on);
                    self.fn_state.active_phases.pop();
                    self.fn_state.in_critical_section = prev;
                }
                Stmt::Defer { body, .. } => {
                    self.check_block_effects(body, in_async, in_pure, no_heap, fn_name, inside_block_on);
                }
                Stmt::Ghost { .. } => {
                    // Ghost blocks are erased before codegen -> zero runtime effect or heap allocation!
                }
                Stmt::While { cond, body, .. } => {
                    self.check_expr_effects(cond, in_async, in_pure, no_heap, fn_name, inside_block_on);
                    self.check_block_effects(body, in_async, in_pure, no_heap, fn_name, inside_block_on);
                }
                Stmt::For { iter, body, .. } => {
                    self.check_expr_effects(iter, in_async, in_pure, no_heap, fn_name, inside_block_on);
                    self.check_block_effects(body, in_async, in_pure, no_heap, fn_name, inside_block_on);
                }
                _ => {}
            }
        }
        if let Some(t) = &blk.tail {
            self.check_expr_effects(t, in_async, in_pure, no_heap, fn_name, inside_block_on);
        }
        self.fn_state.in_critical_section = saved_crit;
    }

    pub(super) fn check_expr_effects(
        &mut self,
        expr: &Expr,
        in_async: bool,
        in_pure: bool,
        no_heap: bool,
        fn_name: &str,
        inside_block_on: bool,
    ) {
        match &expr.kind {
            ExprKind::Await(inner) => {
                if let Some(crit) = self.fn_state.in_critical_section {
                    let (code, msg, note) = if crit == "phase" {
                        (
                            "E0861",
                            format!(
                                "cannot suspend with `await` inside `phase(...)` short access block in `{}`",
                                fn_name
                            ),
                            "exit the `phase(...)` block before awaiting to preserve handle stability and prevent view invalidation",
                        )
                    } else {
                        (
                            "E0603",
                            format!(
                                "cannot suspend with `await` inside `{}` critical section in `{}`",
                                crit, fn_name
                            ),
                            "release locks or complete `mutate` before awaiting to prevent deadlocks and broken invariants",
                        )
                    };
                    self.acc.diagnostics.push(Diagnostic {
                        code: code.into(),
                        message: msg,
                        span: expr.span,
                        notes: vec![note.into()],
                        counterexample: BTreeMap::new(),
                    });
                }
                if in_pure {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0602".into(),
                        message: format!("pure function `{}` cannot use `await`", fn_name),
                        span: expr.span,
                        notes: vec!["remove `pure` or move suspension to an `async fn`".into()],
                        counterexample: BTreeMap::new(),
                    });
                } else if !in_async {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0601".into(),
                        message: format!(
                            "async effect violation: `await` used inside synchronous function `{}`",
                            fn_name
                        ),
                        span: expr.span,
                        notes: vec![
                            "mark the enclosing function `async fn` or drive futures via `block_on(...)`".into(),
                        ],
                        counterexample: BTreeMap::new(),
                    });
                }
                self.check_expr_effects(inner, in_async, in_pure, no_heap, fn_name, true);
            }
            ExprKind::RecordLit { name, fields, .. } => {
                let is_stack_pod_c_record = self.defs.bitfields.contains_key(name)
                    || self.defs.records.get(name).is_some_and(|rec| {
                        taut_syntax::is_c_layout_attrs(&rec.attrs)
                            && rec.fields.iter().all(|f| self.is_pod_stack_type(&f.ty, 0))
                    });
                if no_heap && !is_stack_pod_c_record {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0701".into(),
                        message: format!(
                            "`@mem.no_heap` contract violated in `{}`: record allocation `{}`",
                            fn_name, name
                        ),
                        span: expr.span,
                        notes: vec!["functions annotated `@mem.no_heap` must stay strictly stack/register-only".into()],
                        counterexample: BTreeMap::new(),
                    });
                }
                for (fname_field, v) in fields {
                    let is_pod_arr_field = is_stack_pod_c_record
                        && matches!(&v.kind, ExprKind::List(_))
                        && self.defs.records.get(name).is_some_and(|rec| {
                            rec.fields.iter().any(|f| {
                                f.name == *fname_field
                                    && matches!(
                                        self.resolve_base_type(&f.ty),
                                        TypeExpr::Array { ref elem, .. } if self.is_pod_stack_type(elem, 0)
                                    )
                            })
                        });
                    if is_pod_arr_field {
                        if let ExprKind::List(elems) = &v.kind {
                            for e in elems {
                                self.check_expr_effects(e, in_async, in_pure, no_heap, fn_name, inside_block_on);
                            }
                        }
                    } else {
                        self.check_expr_effects(v, in_async, in_pure, no_heap, fn_name, inside_block_on);
                    }
                }
            }
            ExprKind::ArrayRepeat { value, .. } => {
                // Scalar/POD `[T; N]` repeat literals live on the stack (zero heap alloc);
                // recursively checking `value` still catches heap element allocations like `["hi"; 4]`.
                self.check_expr_effects(value, in_async, in_pure, no_heap, fn_name, inside_block_on);
            }
            ExprKind::List(elems) => {
                if no_heap {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0701".into(),
                        message: format!(
                            "`@mem.no_heap` contract violated in `{}`: heap list allocation",
                            fn_name
                        ),
                        span: expr.span,
                        notes: vec!["avoid dynamic `List` literals inside `@mem.no_heap` functions".into()],
                        counterexample: BTreeMap::new(),
                    });
                }
                for e in elems {
                    self.check_expr_effects(e, in_async, in_pure, no_heap, fn_name, inside_block_on);
                }
            }
            ExprKind::Str(_) => {
                if no_heap {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0701".into(),
                        message: format!(
                            "`@mem.no_heap` contract violated in `{}`: heap Text allocation",
                            fn_name
                        ),
                        span: expr.span,
                        notes: vec!["avoid dynamic `Text` allocations inside `@mem.no_heap` functions".into()],
                        counterexample: BTreeMap::new(),
                    });
                }
            }
            ExprKind::Call { callee, args } => {
                let is_block_on = matches!(&callee.kind, ExprKind::Ident(s) if s == "block_on" || s == "async_task");
                if let ExprKind::Ident(fname) = &callee.kind {
                    let is_overloaded_user_fn = self.defs.fn_overloads.get(fname).is_some_and(|v| v.len() > 1);
                    if !is_overloaded_user_fn {
                        if self.defs.async_fns.contains(fname) && !in_async && !inside_block_on {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0601".into(),
                                message: format!(
                                    "async effect violation: `{}` is `async` and cannot be called directly from sync fn `{}`",
                                    fname, fn_name
                                ),
                                span: expr.span,
                                notes: vec![format!("use `await {}(...)` inside an `async fn` or `block_on({}(...))`", fname, fname)],
                                counterexample: BTreeMap::new(),
                            });
                        }
                        // Purity enforcement: `pure fn` cannot call impure user functions or impure OS syscalls!
                        if in_pure {
                            if let Some(target_fn) = self.defs.all_fns.get(fname) {
                                let eff_params = target_fn.effect_params();
                                let decl_effs = target_fn.declared_effects();
                                let is_effect_poly_pure = !eff_params.is_empty()
                                    && decl_effs
                                        .iter()
                                        .all(|e| e == "pure" || eff_params.contains(e));
                                let has_impure_decl = decl_effs
                                    .iter()
                                    .any(|e| matches!(e.as_str(), "io" | "net" | "db" | "async"));
                                if has_impure_decl || (!target_fn.is_pure && !is_effect_poly_pure) {
                                    self.acc.diagnostics.push(Diagnostic {
                                        code: "E0610".into(),
                                        message: format!(
                                            "purity violation: `pure fn {}` cannot call non-pure function `{}`",
                                            fn_name, fname
                                        ),
                                        span: expr.span,
                                        notes: vec![format!("mark `{}` as `pure fn`, make it effect-polymorphic `[effect E] / E`, or remove `pure` from `{}`", fname, fn_name)],
                                        counterexample: BTreeMap::new(),
                                    });
                                }
                            } else if let Some(b) = lookup_builtin(fname) {
                                if !b.is_pure {
                                    self.acc.diagnostics.push(Diagnostic {
                                        code: "E0610".into(),
                                        message: format!(
                                            "purity violation: `pure fn {}` cannot call impure builtin/syscall `{}`",
                                            fn_name, fname
                                        ),
                                        span: expr.span,
                                        notes: vec!["remove `pure` or move I/O effects out of pure functions".into()],
                                        counterexample: BTreeMap::new(),
                                    });
                                }
                            }
                        }
                        // Fine-grained `io[Cap]` capability enforcement (`E0860`, docs/05 §2.1 & ADR-0001 D04)
                        if let Some(allowed_caps) = self.fn_state.cur_io_caps.clone() {
                            self.check_call_io_caps(fname, args, &allowed_caps, fn_name, expr.span);
                        }
                        // Phase structural mutation guard (`E0862`) for `store_remove`/`store_clear`/`store_compact`
                        if !self.fn_state.active_phases.is_empty()
                            && matches!(
                                fname.as_str(),
                                "store_remove" | "store_clear" | "store_compact"
                            )
                        {
                            if let Some(first_arg) = args.first() {
                                if let Some(root) = expr_root_ident(&first_arg.value) {
                                    if self.fn_state.active_phases.iter().any(|p| p == root) {
                                        self.acc.diagnostics.push(Diagnostic {
                                            code: "E0862".into(),
                                            message: format!(
                                                "cannot call structural mutation `{}` on pinned store `{}` inside `phase({})` block in `{}`",
                                                fname, root, root, fn_name
                                            ),
                                            span: expr.span,
                                            notes: vec![
                                                "defer store removal/clearing until after the `phase(...)` block exits".into(),
                                            ],
                                            counterexample: BTreeMap::new(),
                                        });
                                    }
                                }
                            }
                        }
                        // `@mem.no_heap` enforcement on calls!
                        if no_heap {
                            if self.defs.all_fns.contains_key(fname) {
                                if !self.defs.no_heap_fns.contains(fname) {
                                    self.acc.diagnostics.push(Diagnostic {
                                        code: "E0701".into(),
                                        message: format!(
                                            "`@mem.no_heap` contract violated in `{}`: callee `{}` is not annotated `@mem.no_heap`",
                                            fn_name, fname
                                        ),
                                        span: expr.span,
                                        notes: vec![format!("annotate `{}` with `@mem.no_heap` to call it from a no-alloc hot path", fname)],
                                        counterexample: BTreeMap::new(),
                                    });
                                }
                            } else if let Some(b) = lookup_builtin(fname) {
                                // `@layout.niche` makes `Option[T]` a pure zero-heap scalar!
                                let is_niche_some = fname == "Some"
                                    && args.len() == 1
                                    && self.is_niche_some_call_arg(expr, &args[0].value);
                                if b.allocates && !is_niche_some {
                                    self.acc.diagnostics.push(Diagnostic {
                                        code: "E0701".into(),
                                        message: format!(
                                            "`@mem.no_heap` contract violated in `{}`: `{}(...)` allocates on the heap",
                                            fn_name, fname
                                        ),
                                        span: expr.span,
                                        notes: vec![],
                                        counterexample: BTreeMap::new(),
                                    });
                                }
                            } else if self.defs.enum_variants.contains_key(fname) {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0701".into(),
                                    message: format!(
                                        "`@mem.no_heap` contract violated in `{}`: enum allocation `{}(...)`",
                                        fn_name, fname
                                    ),
                                    span: expr.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        }
                    }
                }
                if let ExprKind::Field { target: recv, field } = &callee.kind {
                    if !self.fn_state.active_phases.is_empty()
                        && matches!(
                            field.as_str(),
                            "remove" | "clear" | "compact" | "swap_remove" | "truncate" | "drain"
                        )
                    {
                        if let Some(root) = expr_root_ident(recv) {
                            if self.fn_state.active_phases.iter().any(|p| p == root) {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0862".into(),
                                    message: format!(
                                        "cannot call structural mutation `{}.{}(...)` inside `phase({})` block in `{}`",
                                        root, field, root, fn_name
                                    ),
                                    span: expr.span,
                                    notes: vec![
                                        "structural removal/compaction is forbidden during an active `phase(...)` access window; perform it after exiting the block".into(),
                                    ],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        }
                    }
                    if let Some(allowed_caps) = self.fn_state.cur_io_caps.clone() {
                        if let Some(req_cap) = builtin_required_io_cap(field) {
                            if !allowed_caps.contains(req_cap) {
                                let allowed_str = format_io_caps(&allowed_caps);
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0860".into(),
                                    message: format!(
                                        "capability violation in `{}`: method `.{}()` requires `io[{}]`, but function declares `{}`",
                                        fn_name, field, req_cap, allowed_str
                                    ),
                                    span: expr.span,
                                    notes: vec![format!("add `{}` to the function's `/ io[...]` capability list", req_cap)],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        }
                    }
                    if no_heap
                        && field == "Some"
                        && args.len() == 1
                        && matches!(&recv.kind, ExprKind::Ident(n) if n == "Option")
                        && !self.is_niche_some_call_arg(expr, &args[0].value)
                    {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0701".into(),
                            message: format!(
                                "`@mem.no_heap` contract violated in `{}`: `Option.Some(...)` allocates on the heap",
                                fn_name
                            ),
                            span: expr.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(),
                        });
                    }
                    if no_heap && field == "parse" {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0701".into(),
                            message: format!(
                                "`@mem.no_heap` contract violated in `{}`: `.parse(...)` allocates a Result/Record",
                                fn_name
                            ),
                            span: expr.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(),
                        });
                    }
                }
                let skip_const_str_arg = matches!(
                    &callee.kind,
                    ExprKind::Ident(n) if n == "raw_asm" || n == "offset_of" || n == "text_cstr_ptr"
                );
                for a in args {
                    if skip_const_str_arg && matches!(a.value.kind, ExprKind::Str(_)) {
                        continue;
                    }
                    self.check_expr_effects(
                        &a.value,
                        in_async,
                        in_pure,
                        no_heap,
                        fn_name,
                        inside_block_on || is_block_on,
                    );
                }
            }
            ExprKind::Binary { op, left, right } => {
                if no_heap && matches!(op, BinOp::Concat) {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0701".into(),
                        message: format!(
                            "`@mem.no_heap` contract violated in `{}`: string concatenation `++` allocates on the heap",
                            fn_name
                        ),
                        span: expr.span,
                        notes: vec![],
                        counterexample: BTreeMap::new(),
                    });
                }
                self.check_expr_effects(left, in_async, in_pure, no_heap, fn_name, inside_block_on);
                self.check_expr_effects(right, in_async, in_pure, no_heap, fn_name, inside_block_on);
            }
            ExprKind::Unary { expr: inner, .. } => {
                self.check_expr_effects(inner, in_async, in_pure, no_heap, fn_name, inside_block_on);
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                self.check_expr_effects(cond, in_async, in_pure, no_heap, fn_name, inside_block_on);
                self.check_block_effects(then_block, in_async, in_pure, no_heap, fn_name, inside_block_on);
                if let Some(eb) = else_branch {
                    self.check_expr_effects(eb, in_async, in_pure, no_heap, fn_name, inside_block_on);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.check_expr_effects(scrutinee, in_async, in_pure, no_heap, fn_name, inside_block_on);
                for a in arms {
                    self.check_expr_effects(&a.body, in_async, in_pure, no_heap, fn_name, inside_block_on);
                }
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
                self.check_block_effects(b, in_async, in_pure, no_heap, fn_name, inside_block_on);
            }
            ExprKind::Index { target, index } => {
                self.check_expr_effects(target, in_async, in_pure, no_heap, fn_name, inside_block_on);
                self.check_expr_effects(index, in_async, in_pure, no_heap, fn_name, inside_block_on);
            }
            ExprKind::Field { target, .. } | ExprKind::Cast { expr: target, .. } | ExprKind::TryCast { expr: target, .. } => {
                self.check_expr_effects(target, in_async, in_pure, no_heap, fn_name, inside_block_on);
            }
            ExprKind::Tuple(elems) => {
                if no_heap {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0701".into(),
                        message: format!(
                            "`@mem.no_heap` contract violated in `{}`: heap tuple allocation",
                            fn_name
                        ),
                        span: expr.span,
                        notes: vec!["avoid tuple allocations inside `@mem.no_heap` functions".into()],
                        counterexample: BTreeMap::new(),
                    });
                }
                for e in elems {
                    self.check_expr_effects(e, in_async, in_pure, no_heap, fn_name, inside_block_on);
                }
            }
            ExprKind::TupleIndex { target, .. } | ExprKind::Try(target) => {
                self.check_expr_effects(target, in_async, in_pure, no_heap, fn_name, inside_block_on);
            }
            ExprKind::Range { start, end } => {
                self.check_expr_effects(start, in_async, in_pure, no_heap, fn_name, inside_block_on);
                self.check_expr_effects(end, in_async, in_pure, no_heap, fn_name, inside_block_on);
            }
            ExprKind::Lambda { body, .. } => {
                if no_heap {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0701".into(),
                        message: format!(
                            "`@mem.no_heap` contract violated in `{}`: closure allocation",
                            fn_name
                        ),
                        span: expr.span,
                        notes: vec!["avoid closures inside `@mem.no_heap` functions".into()],
                        counterexample: BTreeMap::new(),
                    });
                }
                self.check_expr_effects(body, false, in_pure, no_heap, fn_name, false);
            }
            _ => {}
        }
    }

}
