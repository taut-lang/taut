use super::*;

impl CheckerCtx {
    pub(super) fn check_block_effects(
        &mut self,
        blk: &Block,
        in_async: bool,
        in_pure: bool,
        no_heap: bool,
        fn_name: &str,
        inside_block_on: bool,
    ) {
        let saved_crit = self.in_critical_section;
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
                Stmt::LetTuple { value, .. } => {
                    self.check_expr_effects(value, in_async, in_pure, no_heap, fn_name, inside_block_on);
                }
                Stmt::Assign { target, value, span, .. } => {
                    if !self.active_phases.is_empty() {
                        if let Some(root) = expr_root_ident(target) {
                            if self.active_phases.iter().any(|p| p == root) {
                                self.diagnostics.push(Diagnostic {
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
                        if self.in_critical_section.is_none() {
                            self.in_critical_section = Some("mutex lock");
                        }
                    } else if is_lock_release_expr(e) {
                        lock_depth = lock_depth.saturating_sub(1);
                        if lock_depth == 0 {
                            self.in_critical_section = saved_crit;
                        }
                    }
                }
                Stmt::Assert { cond, .. } => {
                    self.check_expr_effects(cond, in_async, in_pure, no_heap, fn_name, inside_block_on);
                }
                Stmt::Mutate { body, .. } => {
                    let prev = self.in_critical_section;
                    self.in_critical_section = Some("mutate");
                    self.check_block_effects(body, in_async, in_pure, no_heap, fn_name, inside_block_on);
                    self.in_critical_section = prev;
                }
                Stmt::Phase { target, body, .. } => {
                    let prev = self.in_critical_section;
                    self.in_critical_section = Some("phase");
                    self.active_phases.push(target.clone());
                    self.check_phase_escape(body, target, fn_name);
                    self.check_block_effects(body, in_async, in_pure, no_heap, fn_name, inside_block_on);
                    self.active_phases.pop();
                    self.in_critical_section = prev;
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
        self.in_critical_section = saved_crit;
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
                if let Some(crit) = self.in_critical_section {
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
                    self.diagnostics.push(Diagnostic {
                        code: code.into(),
                        message: msg,
                        span: expr.span,
                        notes: vec![note.into()],
                        counterexample: BTreeMap::new(),
                    });
                }
                if in_pure {
                    self.diagnostics.push(Diagnostic {
                        code: "E0602".into(),
                        message: format!("pure function `{}` cannot use `await`", fn_name),
                        span: expr.span,
                        notes: vec!["remove `pure` or move suspension to an `async fn`".into()],
                        counterexample: BTreeMap::new(),
                    });
                } else if !in_async {
                    self.diagnostics.push(Diagnostic {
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
                let is_stack_pod_c_record = self.bitfields.contains_key(name)
                    || self.records.get(name).is_some_and(|rec| {
                        taut_syntax::is_c_layout_attrs(&rec.attrs)
                            && rec.fields.iter().all(|f| self.is_pod_stack_type(&f.ty, 0))
                    });
                if no_heap && !is_stack_pod_c_record {
                    self.diagnostics.push(Diagnostic {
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
                        && self.records.get(name).is_some_and(|rec| {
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
                    self.diagnostics.push(Diagnostic {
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
                    self.diagnostics.push(Diagnostic {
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
                    let is_overloaded_user_fn = self.fn_overloads.get(fname).is_some_and(|v| v.len() > 1);
                    if !is_overloaded_user_fn {
                        if self.async_fns.contains(fname) && !in_async && !inside_block_on {
                            self.diagnostics.push(Diagnostic {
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
                            if let Some(target_fn) = self.all_fns.get(fname) {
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
                                    self.diagnostics.push(Diagnostic {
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
                                    self.diagnostics.push(Diagnostic {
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
                        if let Some(allowed_caps) = self.cur_io_caps.clone() {
                            self.check_call_io_caps(fname, args, &allowed_caps, fn_name, expr.span);
                        }
                        // Phase structural mutation guard (`E0862`) for `store_remove`/`store_clear`/`store_compact`
                        if !self.active_phases.is_empty()
                            && matches!(
                                fname.as_str(),
                                "store_remove" | "store_clear" | "store_compact"
                            )
                        {
                            if let Some(first_arg) = args.first() {
                                if let Some(root) = expr_root_ident(&first_arg.value) {
                                    if self.active_phases.iter().any(|p| p == root) {
                                        self.diagnostics.push(Diagnostic {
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
                            if self.all_fns.contains_key(fname) {
                                if !self.no_heap_fns.contains(fname) {
                                    self.diagnostics.push(Diagnostic {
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
                                if b.allocates {
                                    self.diagnostics.push(Diagnostic {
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
                            } else if self.enum_variants.contains_key(fname) {
                                self.diagnostics.push(Diagnostic {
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
                    if !self.active_phases.is_empty()
                        && matches!(
                            field.as_str(),
                            "remove" | "clear" | "compact" | "swap_remove" | "truncate" | "drain"
                        )
                    {
                        if let Some(root) = expr_root_ident(recv) {
                            if self.active_phases.iter().any(|p| p == root) {
                                self.diagnostics.push(Diagnostic {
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
                    if let Some(allowed_caps) = self.cur_io_caps.clone() {
                        if let Some(req_cap) = builtin_required_io_cap(field) {
                            if !allowed_caps.contains(req_cap) {
                                let allowed_str = format_io_caps(&allowed_caps);
                                self.diagnostics.push(Diagnostic {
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
                    if no_heap && field == "parse" {
                        self.diagnostics.push(Diagnostic {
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
                    self.diagnostics.push(Diagnostic {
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
                    self.diagnostics.push(Diagnostic {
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
                    self.diagnostics.push(Diagnostic {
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

    pub(super) fn push_elem_bounds_quantifier(
        var_name: &str,
        eabs: AbsInt,
        span: Span,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        if var_name.contains('.') {
            return;
        }
        let has_lo = eabs.interval.min > i64::MIN as i128 && eabs.interval.min <= i64::MAX as i128;
        let has_hi = eabs.interval.max < i64::MAX as i128 && eabs.interval.max >= i64::MIN as i128;
        if !has_lo && !has_hi {
            return;
        }
        let idx_expr = Expr {
            kind: ExprKind::Index {
                target: Box::new(Expr {
                    kind: ExprKind::Ident(var_name.to_string()),
                    span,
                 id: Default::default() }),
                index: Box::new(Expr {
                    kind: ExprKind::Ident("__q_elem_i".into()),
                    span,
                 id: Default::default() }),
            },
            span,
         id: Default::default() };
        let lo_cond = if has_lo {
            Some(Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Le,
                    left: Box::new(Expr {
                        kind: ExprKind::Int(eabs.interval.min as i64),
                        span,
                     id: Default::default() }),
                    right: Box::new(idx_expr.clone()),
                },
                span,
             id: Default::default() })
        } else {
            None
        };
        let hi_cond = if has_hi {
            Some(Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Le,
                    left: Box::new(idx_expr),
                    right: Box::new(Expr {
                        kind: ExprKind::Int(eabs.interval.max as i64),
                        span,
                     id: Default::default() }),
                },
                span,
             id: Default::default() })
        } else {
            None
        };
        let body = match (lo_cond, hi_cond) {
            (Some(a), Some(b)) => Expr {
                kind: ExprKind::Binary {
                    op: BinOp::And,
                    left: Box::new(a),
                    right: Box::new(b),
                },
                span,
             id: Default::default() },
            (Some(a), None) => a,
            (None, Some(b)) => b,
            (None, None) => return,
        };
        let q = Expr {
            kind: ExprKind::Quantifier {
                is_forall: true,
                var: "__q_elem_i".into(),
                var_ty: None,
                triggers: Vec::new(),
                lo: Box::new(Expr { kind: ExprKind::Int(0), span , id: Default::default() }),
                hi: Box::new(Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr { kind: ExprKind::Ident("len".into()), span , id: Default::default() }),
                        args: vec![CallArg {
                            name: None,
                            value: Expr {
                                kind: ExprKind::Ident(var_name.to_string()),
                                span,
                             id: Default::default() },
                        }],
                    },
                    span,
                 id: Default::default() }),
                body: Box::new(body),
            },
            span,
         id: Default::default() };
        smt_premises.push((q, BTreeMap::new()));
    }

    pub(super) fn new_smt_query(&self) -> SmtQuery {
        SmtQuery::new(Arc::clone(&self.smt_pure_fns))
            .with_type_aliases(Arc::clone(&self.type_aliases))
            .with_pure_fn_overloads(Arc::clone(&self.smt_pure_overloads))
            .with_precomputed_sorts(
                Arc::clone(&self.smt_float_fns),
                Arc::clone(&self.smt_fn_param_sorts),
            )
            .with_revealed_fns(self.cur_revealed_fns.clone())
            .with_adt_registry(Arc::clone(&self.adt_registry))
            .with_const_ints(Arc::clone(&self.smt_const_ints))
            .with_bitfields(Arc::clone(&self.smt_bitfields))
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_assert_by_proof(
        &mut self,
        cond: &Expr,
        pblk: &Block,
        span: Span,
        cur_fn: &FnDecl,
        env: &mut L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
        mutable_vars: &BTreeSet<String>,
        active_mutate: &mut Option<String>,
    ) {
        let prev_ghost = self.in_ghost;
        let diag_before = self.diagnostics.len();
        let prev_revealed = self.cur_revealed_fns.clone();
        let prev_gv = self.cur_ghost_view_sorts.clone();
        let prev_ghost_locals = self.cur_ghost_local_vars.clone();
        self.in_ghost = true;
        let mut p_env = env.clone();
        let mut p_int_vars = smt_int_vars.clone();
        let mut p_premises = smt_premises.clone();
        let mut p_types = var_types.clone();
        let mut p_mut = BTreeSet::new();
        let mut p_sr = false;
        let _ = self.check_block(
            pblk,
            cur_fn,
            &mut p_env,
            &mut p_int_vars,
            &mut p_premises,
            &mut p_types,
            &mut p_mut,
            active_mutate,
            &mut p_sr,
        );
        self.check_expr(
            cond,
            cur_fn,
            &mut p_env,
            &mut p_int_vars,
            &mut p_premises,
            &p_types,
            mutable_vars,
            active_mutate,
            &mut p_sr,
        );
        self.check_predicate_obligation(
            cond,
            None,
            &p_env,
            &p_int_vars,
            &p_premises,
            &format!("scoped `assert ... by` proof in `{}`", cur_fn.name),
            "E0434",
            "E0434",
            span,
        );
        self.in_ghost = prev_ghost;
        self.cur_revealed_fns = prev_revealed;
        self.cur_ghost_view_sorts = prev_gv;
        self.cur_ghost_local_vars = prev_ghost_locals;
        if self.diagnostics.len() == diag_before {
            env.assume_expr(cond, None);
            env.assume_float_expr(cond, None);
            smt_premises.push((cond.clone(), BTreeMap::new()));
        }
    }

    /// Scoped forward proof block (`assert { stmts...; P }`, Milestone M1):
    /// Executes local setup statements, intermediate `assert`s, and `reveal(...)` inside an
    /// isolated ghost scope, verifies the trailing boolean expression `tail_p` (`E0434`),
    /// discards all inner locals/reveals, and exports ONLY the conclusion `tail_p` (with pure
    /// block-local `let` bindings inlined) into the outer environment.
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_assert_scoped_block(
        &mut self,
        blk: &Block,
        tail_p: &Expr,
        span: Span,
        cur_fn: &FnDecl,
        env: &mut L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
        mutable_vars: &BTreeSet<String>,
        active_mutate: &mut Option<String>,
    ) {
        let prev_ghost = self.in_ghost;
        let diag_before = self.diagnostics.len();
        let prev_revealed = self.cur_revealed_fns.clone();
        let prev_gv = self.cur_ghost_view_sorts.clone();
        let prev_ghost_locals = self.cur_ghost_local_vars.clone();
        self.in_ghost = true;
        let mut p_env = env.clone();
        let mut p_int_vars = smt_int_vars.clone();
        let mut p_premises = smt_premises.clone();
        let mut p_types = var_types.clone();
        let mut p_mut = BTreeSet::new();
        let mut p_sr = false;
        let stmts_only = Block {
            stmts: blk.stmts.clone(),
            tail: None,
            span: blk.span,
        };
        let _ = self.check_block(
            &stmts_only,
            cur_fn,
            &mut p_env,
            &mut p_int_vars,
            &mut p_premises,
            &mut p_types,
            &mut p_mut,
            active_mutate,
            &mut p_sr,
        );
        self.check_expr(
            tail_p,
            cur_fn,
            &mut p_env,
            &mut p_int_vars,
            &mut p_premises,
            &p_types,
            mutable_vars,
            active_mutate,
            &mut p_sr,
        );
        self.check_predicate_obligation(
            tail_p,
            None,
            &p_env,
            &p_int_vars,
            &p_premises,
            &format!("scoped `assert {{ ... }}` proof in `{}`", cur_fn.name),
            "E0434",
            "E0434",
            span,
        );
        // Inline immutable block-local `let` aliases into `tail_p` so the exported conclusion
        // contains only outer-scope variables.
        let mut local_subst: BTreeMap<String, Expr> = BTreeMap::new();
        let mut mutated_locals: BTreeSet<String> = BTreeSet::new();
        for s in &blk.stmts {
            if let Stmt::Let {
                name,
                value,
                is_mut,
                ..
            } = s
            {
                if *is_mut {
                    mutated_locals.insert(name.clone());
                } else {
                    let inlined_val = substitute_expr_idents(value, &local_subst);
                    local_subst.insert(name.clone(), inlined_val);
                }
            }
        }
        let exported = substitute_expr_idents(tail_p, &local_subst);
        let mut exp_refs = BTreeSet::new();
        collect_expr_var_refs(&exported, &BTreeMap::new(), &mut exp_refs);
        let safe_to_export = exp_refs
            .iter()
            .all(|v| !mutated_locals.contains(v) && !local_subst.contains_key(v));
        self.in_ghost = prev_ghost;
        self.cur_revealed_fns = prev_revealed;
        self.cur_ghost_view_sorts = prev_gv;
        self.cur_ghost_local_vars = prev_ghost_locals;
        if safe_to_export && self.diagnostics.len() == diag_before {
            env.assume_expr(&exported, None);
            env.assume_float_expr(&exported, None);
            smt_premises.push((exported, BTreeMap::new()));
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_ensures_with_auto_induction(
        &mut self,
        f_canon: &FnDecl,
        ens: &Expr,
        tail_expr: Option<&Expr>,
        alpha_body: &Block,
        has_induct_attr: bool,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        var_types: &BTreeMap<String, TypeExpr>,
        pre_body_env: &L0Env,
        pre_body_smt_vars: &BTreeSet<String>,
        pre_body_premises: &[(Expr, BTreeMap<String, String>)],
        pre_body_var_types: &BTreeMap<String, TypeExpr>,
        pre_body_mut_vars: &BTreeSet<String>,
        pre_body_adt_vars: &BTreeMap<String, String>,
    ) {
        if has_induct_attr
            && self.try_prove_ensures_by_induction(f_canon, ens, tail_expr, smt_int_vars, smt_premises)
        {
            return;
        }
        let diag_before = self.diagnostics.len();
        self.check_ensures(f_canon, ens, tail_expr, env, smt_int_vars, smt_premises, var_types);
        if self.diagnostics.len() > diag_before {
            // 1. Path-sensitive per-branch `ensures` verification (handles recursive `if`/`match`
            // functions & lemmas, structural ADT induction like `rev(rev xs) == xs` / Hutton's Razor,
            // and `if`/`else` contradiction branches with zero new annotations!).
            let has_branching_body = matches!(
                alpha_body.tail.as_deref().map(|e| &e.kind),
                Some(ExprKind::If { .. } | ExprKind::Match { .. })
            ) || matches!(
                alpha_body.stmts.last(),
                Some(Stmt::Expr { expr, .. })
                    if matches!(&expr.kind, ExprKind::If { .. } | ExprKind::Match { .. })
            );
            let has_exhaust_err = self.diagnostics[..diag_before]
                .iter()
                .any(|d| d.code == "E0305" || d.code == "E0306");
            if has_branching_body && !has_exhaust_err {
                let prev_adt = self.cur_adt_vars.clone();
                let prev_sub = self.cur_adt_subterms.clone();
                self.cur_adt_vars = pre_body_adt_vars.clone();
                self.cur_adt_subterms.clear();
                let ok_branch = self.try_prove_ensures_per_branch_block(
                    f_canon,
                    ens,
                    alpha_body,
                    pre_body_env,
                    pre_body_smt_vars,
                    pre_body_premises,
                    pre_body_var_types,
                    pre_body_mut_vars,
                );
                self.cur_adt_vars = prev_adt;
                self.cur_adt_subterms = prev_sub;
                if ok_branch {
                    self.diagnostics.truncate(diag_before);
                    self.proofs.push(ProofRecord {
                        obligation: format!("path-sensitive branch induction for ensures on `{}`", f_canon.name),
                        tier: ProofTier::L1Smt,
                        span: ens.span,
                    });
                    return;
                }
            }
            // 2. Automatic Nat base+step induction fallback (Milestone M1): when direct L0/Z3 fails
            // on an `ensures` referencing a structurally well-founded recursive pure function (or
            // when `f_canon` itself is well-founded recursive), try base+step induction across all
            // non-negative integer parameters with zero `@verify.induct` annotation required!
            if !has_induct_attr {
                let mut rec_calls = Vec::new();
                collect_expr_fn_calls_for_induct(ens, &mut rec_calls);
                if let Some(te) = tail_expr {
                    collect_expr_fn_calls_for_induct(te, &mut rec_calls);
                }
                let has_wf_rec = is_well_founded_nat_rec_fn(f_canon)
                    || rec_calls.iter().any(|(fname, _)| {
                        self.smt_pure_fns
                            .get(fname)
                            .is_some_and(|rf| is_well_founded_nat_rec_fn(rf))
                    });
                if has_wf_rec
                    && self.try_prove_ensures_by_induction(
                        f_canon,
                        ens,
                        tail_expr,
                        smt_int_vars,
                        smt_premises,
                    )
                {
                    self.diagnostics.truncate(diag_before);
                }
            }
        }
    }

    /// Sound path-sensitive per-branch `ensures` verification over top-level `if` / exhaustive `match`
    /// bodies: verifies `ens` independently on EVERY reachable branch with branch conditions, ADT
    /// constructor equalities (`xs == Cons(h, t)`), and termination-guarded recursive IHs!
    #[allow(clippy::too_many_arguments)]
    pub(super) fn try_prove_ensures_per_branch_block(
        &mut self,
        f_canon: &FnDecl,
        ens: &Expr,
        blk: &Block,
        base_env: &L0Env,
        base_smt_vars: &BTreeSet<String>,
        base_premises: &[(Expr, BTreeMap<String, String>)],
        base_var_types: &BTreeMap<String, TypeExpr>,
        base_mut_vars: &BTreeSet<String>,
    ) -> bool {
        let diag_save = self.diagnostics.len();
        let proofs_save = self.proofs.len();
        let mut env = base_env.clone();
        let mut smt_vars = base_smt_vars.clone();
        let mut premises = base_premises.to_vec();
        let mut var_types = base_var_types.clone();
        let mut mut_vars = base_mut_vars.clone();
        let mut active_mut = None;
        let mut saw_ret = false;

        // Split off trailing branching expression (either `blk.tail` or final `Stmt::Expr(If|Match)`)
        let (prefix_stmts, branch_expr_opt, leaf_tail_opt): (&[Stmt], Option<&Expr>, Option<&Expr>) =
            if let Some(te) = blk.tail.as_deref() {
                if matches!(&te.kind, ExprKind::If { .. } | ExprKind::Match { .. } | ExprKind::Block(_)) {
                    (&blk.stmts[..], Some(te), None)
                } else {
                    (&blk.stmts[..], None, Some(te))
                }
            } else if let Some((Stmt::Expr { expr, .. }, rest)) = blk.stmts.split_last() {
                if matches!(&expr.kind, ExprKind::If { .. } | ExprKind::Match { .. } | ExprKind::Block(_)) {
                    (rest, Some(expr), None)
                } else {
                    (&blk.stmts[..], None, None)
                }
            } else {
                (&blk.stmts[..], None, None)
            };

        if !prefix_stmts.is_empty() {
            let prefix_blk = Block {
                stmts: prefix_stmts.to_vec(),
                tail: None,
                span: blk.span,
            };
            let _ = self.check_block(
                &prefix_blk,
                f_canon,
                &mut env,
                &mut smt_vars,
                &mut premises,
                &mut var_types,
                &mut mut_vars,
                &mut active_mut,
                &mut saw_ret,
            );
            if self.diagnostics.len() > diag_save {
                self.diagnostics.truncate(diag_save);
                self.proofs.truncate(proofs_save);
                return false;
            }
            if saw_ret {
                return true;
            }
        }

        if let Some(bexpr) = branch_expr_opt {
            let ok = self.try_prove_ensures_per_branch_expr(
                f_canon,
                ens,
                bexpr,
                &env,
                &smt_vars,
                &premises,
                &var_types,
                &mut_vars,
            );
            if !ok {
                self.diagnostics.truncate(diag_save);
                self.proofs.truncate(proofs_save);
            }
            return ok;
        }

        // Leaf: check leaf tail expression (if any), then verify `ens` in this branch!
        let mut eff_tail_owned: Option<Expr> = None;
        if let Some(te) = leaf_tail_opt {
            self.check_expr(
                te,
                f_canon,
                &mut env,
                &mut smt_vars,
                &mut premises,
                &var_types,
                &mut_vars,
                &mut active_mut,
                &mut saw_ret,
            );
            if self.diagnostics.len() > diag_save {
                self.diagnostics.truncate(diag_save);
                self.proofs.truncate(proofs_save);
                return false;
            }
            if saw_ret {
                return true;
            }
            // Replace verified recursive calls inside `te` with their `__call_ret_*` symbols so
            // Z3 binds `result` directly to the inductive hypothesis return value!
            eff_tail_owned = Some(self.subst_rec_calls_with_ret_syms(te, &f_canon.name));
        }
        let d_before_ens = self.diagnostics.len();
        self.check_ensures(
            f_canon,
            ens,
            eff_tail_owned.as_ref(),
            &env,
            &smt_vars,
            &premises,
            &var_types,
        );
        if self.diagnostics.len() > d_before_ens {
            self.diagnostics.truncate(diag_save);
            self.proofs.truncate(proofs_save);
            return false;
        }
        true
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn try_prove_ensures_per_branch_expr(
        &mut self,
        f_canon: &FnDecl,
        ens: &Expr,
        expr: &Expr,
        base_env: &L0Env,
        base_smt_vars: &BTreeSet<String>,
        base_premises: &[(Expr, BTreeMap<String, String>)],
        base_var_types: &BTreeMap<String, TypeExpr>,
        base_mut_vars: &BTreeSet<String>,
    ) -> bool {
        match &expr.kind {
            ExprKind::Block(blk) => self.try_prove_ensures_per_branch_block(
                f_canon,
                ens,
                blk,
                base_env,
                base_smt_vars,
                base_premises,
                base_var_types,
                base_mut_vars,
            ),
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                // Branch 1: `cond` holds
                let mut then_env = base_env.clone();
                then_env.assume_expr(cond, None);
                then_env.assume_float_expr(cond, None);
                let mut then_premises = base_premises.to_vec();
                then_premises.push(((**cond).clone(), BTreeMap::new()));
                let ok_then = self.try_prove_ensures_per_branch_block(
                    f_canon,
                    ens,
                    then_block,
                    &then_env,
                    base_smt_vars,
                    &then_premises,
                    base_var_types,
                    base_mut_vars,
                );
                if !ok_then {
                    return false;
                }
                // Branch 2: `!cond` holds
                let neg_cond = Expr {
                    kind: ExprKind::Unary {
                        op: UnOp::Not,
                        expr: cond.clone(),
                    },
                    span: cond.span,
                    id: Default::default(),
                };
                let mut else_env = base_env.clone();
                else_env.assume_expr(&neg_cond, None);
                else_env.assume_float_expr(&neg_cond, None);
                let mut else_premises = base_premises.to_vec();
                else_premises.push((neg_cond, BTreeMap::new()));
                if let Some(eb) = else_branch {
                    self.try_prove_ensures_per_branch_expr(
                        f_canon,
                        ens,
                        eb,
                        &else_env,
                        base_smt_vars,
                        &else_premises,
                        base_var_types,
                        base_mut_vars,
                    )
                } else {
                    let empty_blk = Block {
                        stmts: vec![],
                        tail: None,
                        span: expr.span,
                    };
                    self.try_prove_ensures_per_branch_block(
                        f_canon,
                        ens,
                        &empty_blk,
                        &else_env,
                        base_smt_vars,
                        &else_premises,
                        base_var_types,
                        base_mut_vars,
                    )
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                if arms.is_empty() {
                    return false;
                }
                let st = self.infer_expr_type(scrutinee, base_var_types);
                for arm in arms {
                    if arm.guard.is_some() {
                        return false;
                    }
                    let mut arm_vars = base_var_types.clone();
                    self.bind_match_arm_types(&st, arm, &mut arm_vars);
                    let mut arm_env = base_env.clone();
                    let mut arm_smt_vars = base_smt_vars.clone();
                    let mut arm_premises = base_premises.to_vec();
                    let mut bound_names = BTreeSet::new();
                    for p in &arm.patterns {
                        collect_pattern_bindings(p, &mut bound_names);
                    }
                    let prev_adt = self.cur_adt_vars.clone();
                    let prev_sub = self.cur_adt_subterms.clone();
                    for bname in &bound_names {
                        if let Some(bty) = arm_vars.get(bname).cloned() {
                            self.assume_type_facts(
                                bname,
                                &bty,
                                &mut arm_env,
                                &mut arm_smt_vars,
                                &mut arm_premises,
                            );
                        }
                    }
                    self.assume_adt_match_arm_facts(
                        scrutinee,
                        &st,
                        arm,
                        &mut arm_smt_vars,
                        &mut arm_premises,
                    );
                    let ok_arm = self.try_prove_ensures_per_branch_expr(
                        f_canon,
                        ens,
                        &arm.body,
                        &arm_env,
                        &arm_smt_vars,
                        &arm_premises,
                        &arm_vars,
                        base_mut_vars,
                    );
                    self.cur_adt_vars = prev_adt;
                    self.cur_adt_subterms = prev_sub;
                    if !ok_arm {
                        return false;
                    }
                }
                true
            }
            _ => {
                let single_blk = Block {
                    stmts: vec![],
                    tail: Some(Box::new(expr.clone())),
                    span: expr.span,
                };
                self.try_prove_ensures_per_branch_block(
                    f_canon,
                    ens,
                    &single_blk,
                    base_env,
                    base_smt_vars,
                    base_premises,
                    base_var_types,
                    base_mut_vars,
                )
            }
        }
    }

    pub(super) fn subst_rec_calls_with_ret_syms(&self, expr: &Expr, rec_fn_name: &str) -> Expr {
        if let ExprKind::Call { callee, .. } = &expr.kind {
            if matches!(&callee.kind, ExprKind::Ident(n) if n == rec_fn_name) {
                if let Some(sym) = self.cur_call_ret_syms.get(&(expr.span.start, expr.span.end)) {
                    return Expr {
                        kind: ExprKind::Ident(sym.clone()),
                        span: expr.span,
                        id: expr.id,
                    };
                }
            }
        }
        let kind = match &expr.kind {
            ExprKind::Binary { op, left, right } => ExprKind::Binary {
                op: *op,
                left: Box::new(self.subst_rec_calls_with_ret_syms(left, rec_fn_name)),
                right: Box::new(self.subst_rec_calls_with_ret_syms(right, rec_fn_name)),
            },
            ExprKind::Unary { op, expr: inner } => ExprKind::Unary {
                op: *op,
                expr: Box::new(self.subst_rec_calls_with_ret_syms(inner, rec_fn_name)),
            },
            ExprKind::Call { callee, args } => ExprKind::Call {
                callee: callee.clone(),
                args: args
                    .iter()
                    .map(|a| CallArg {
                        name: a.name.clone(),
                        value: self.subst_rec_calls_with_ret_syms(&a.value, rec_fn_name),
                    })
                    .collect(),
            },
            other => other.clone(),
        };
        Expr {
            kind,
            span: expr.span,
            id: expr.id,
        }
    }

    /// Records ADT constructor equality (`scrutinee == Ctor(f0, ...)`) and strict structural
    /// subterm relationships (`f_i -> scrutinee`) for a single `match` arm over a user-defined ADT.
    pub(super) fn assume_adt_match_arm_facts(
        &mut self,
        scrutinee: &Expr,
        scrutinee_ty: &TypeExpr,
        arm: &MatchArm,
        arm_smt_vars: &mut BTreeSet<String>,
        arm_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        if arm.patterns.len() != 1 {
            return;
        }
        let Some(ename) = self
            .adt_registry
            .adt_name_for_type(scrutinee_ty, &self.type_aliases)
        else {
            return;
        };
        let sc_ident = match &scrutinee.kind {
            ExprKind::Ident(v) => Some(v.clone()),
            _ => None,
        };
        let pat = &arm.patterns[0];
        let (vname, sub_pats): (String, Vec<Option<String>>) = match pat {
            Pattern::Ident(v, _) => {
                if self.adt_registry.lookup_qualified(&ename, v).is_some() {
                    (v.clone(), vec![])
                } else {
                    return;
                }
            }
            Pattern::Variant { name, binding, .. } => {
                let short = name.rsplit('.').next().unwrap_or(name).to_string();
                let b = match binding {
                    Some(x) if x != "_" => vec![Some(x.clone())],
                    Some(_) => vec![None],
                    None => vec![],
                };
                (short, b)
            }
            Pattern::VariantMulti { name, patterns, .. } => {
                let short = name.rsplit('.').next().unwrap_or(name).to_string();
                let mut bs = Vec::with_capacity(patterns.len());
                for sp in patterns {
                    match sp {
                        Pattern::Ident(x, _) if x != "_" => bs.push(Some(x.clone())),
                        Pattern::Wildcard(_) | Pattern::Ident(_, _) => bs.push(None),
                        _ => return,
                    }
                }
                (short, bs)
            }
            _ => return,
        };
        let Some(vi) = self.adt_registry.lookup_qualified(&ename, &vname).cloned() else {
            return;
        };
        if sub_pats.len() != vi.field_sorts.len() {
            return;
        }
        let mut arg_exprs: Vec<CallArg> = Vec::with_capacity(sub_pats.len());
        for (idx, bopt) in sub_pats.iter().enumerate() {
            let sym = match bopt {
                Some(b) => b.clone(),
                None => self.fresh_internal_name(&format!("__adt_w_{}", idx)),
            };
            if let Some(ref field_en) = vi.field_enum_refs[idx] {
                self.cur_adt_vars.insert(sym.clone(), field_en.clone());
                if field_en == &ename {
                    if let Some(ref parent_var) = sc_ident {
                        self.cur_adt_subterms.insert(sym.clone(), parent_var.clone());
                    }
                }
            } else if vi.field_sorts[idx] == "Bool" {
                self.cur_bool_vars.insert(sym.clone());
            } else {
                arm_smt_vars.insert(sym.clone());
            }
            arg_exprs.push(CallArg {
                name: None,
                value: Expr {
                    kind: ExprKind::Ident(sym),
                    span: arm.span,
                    id: Default::default(),
                },
            });
        }
        let ctor_expr = if arg_exprs.is_empty() {
            Expr {
                kind: ExprKind::Field {
                    target: Box::new(Expr {
                        kind: ExprKind::Ident(ename.clone()),
                        span: arm.span,
                        id: Default::default(),
                    }),
                    field: vname.clone(),
                },
                span: arm.span,
                id: Default::default(),
            }
        } else {
            Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Field {
                            target: Box::new(Expr {
                                kind: ExprKind::Ident(ename.clone()),
                                span: arm.span,
                                id: Default::default(),
                            }),
                            field: vname.clone(),
                        },
                        span: arm.span,
                        id: Default::default(),
                    }),
                    args: arg_exprs,
                },
                span: arm.span,
                id: Default::default(),
            }
        };
        let eq_prem = Expr {
            kind: ExprKind::Binary {
                op: BinOp::Eq,
                left: Box::new(scrutinee.clone()),
                right: Box::new(ctor_expr),
            },
            span: arm.span,
            id: Default::default(),
        };
        arm_premises.push((eq_prem, BTreeMap::new()));
    }

    /// Automatic mathematical induction prover for `@verify.induct` lemmas/functions:
    /// Tries EVERY non-negative integer parameter `n` (`n >= 0`) by checking:
    ///   1. Base case: `requires[n := 0] => ens[n := 0]`
    ///   2. Inductive step: `requires && n > 0 && ens[n := n - 1, result := f(params[n := n - 1])] => ens`
    /// Strictly Fail-Closed: returns `true` ONLY when BOTH base case and inductive step return `SmtOutcome::Proved`.
    pub(super) fn try_prove_ensures_by_induction(
        &mut self,
        f: &FnDecl,
        ens: &Expr,
        tail_expr: Option<&Expr>,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
    ) -> bool {
        let int_params: Vec<_> = f
            .params
            .iter()
            .filter(|p| self.is_int_type_name(&self.resolve_base_type(&p.ty).display_name()))
            .collect();
        if int_params.is_empty() {
            return false;
        }

        // Collect well-founded recursive pure functions referenced in `ens` / `tail_expr`
        // so base & inductive step queries share ONE exact uninterpreted symbol per recursive fn
        // paired with its sound one-step defining unfolding equation (avoiding k=4 fuel mismatch).
        let mut rec_calls: Vec<(String, Vec<Expr>)> = Vec::new();
        collect_expr_fn_calls_for_induct(ens, &mut rec_calls);
        if let Some(te) = tail_expr {
            collect_expr_fn_calls_for_induct(te, &mut rec_calls);
        }
        let mut wf_rec_fns: BTreeSet<String> = BTreeSet::new();
        let mut wf_unfoldings: Vec<(String, Vec<Expr>)> = Vec::new();
        for (fname, args) in rec_calls {
            let Some(rf) = self.smt_pure_fns.get(&fname) else {
                continue;
            };
            let is_opaque = rf.attrs.iter().any(|a| {
                let n = a.name.as_str();
                n == "verify.opaque" || n == "opaque" || n.ends_with(".opaque")
            }) && !self.cur_revealed_fns.contains(&rf.name);
            if is_opaque {
                continue;
            }
            if is_well_founded_nat_rec_fn(rf) {
                wf_rec_fns.insert(fname.clone());
                wf_unfoldings.push((fname, args));
            }
        }
        let self_is_wf_val = f.ret_ty.is_some()
            && self.smt_pure_fns.contains_key(&f.name)
            && is_well_founded_nat_rec_fn(f);
        if self_is_wf_val {
            wf_rec_fns.insert(f.name.clone());
        }

        for ind_param in int_params {
            let n_name = &ind_param.name;
            let n_ge_0 = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Ge,
                    left: Box::new(Expr {
                        kind: ExprKind::Ident(n_name.clone()),
                        span: f.span,
                        id: Default::default(),
                    }),
                    right: Box::new(Expr {
                        kind: ExprKind::Int(0),
                        span: f.span,
                        id: Default::default(),
                    }),
                },
                span: f.span,
                id: Default::default(),
            };
            let mut q_wf = self.new_smt_query();
            self.declare_query_vars(&mut q_wf, smt_int_vars);
            for (p, s) in smt_premises {
                let _ = q_wf.add_premise_expr(p, s);
            }
            if q_wf.set_goal_expr(&n_ge_0, &BTreeMap::new()).is_err()
                || !matches!(q_wf.solve(), SmtOutcome::Proved)
            {
                continue;
            }

            // 1. Base case (`n == 0`)
            let mut q_base = self.new_smt_query().with_uninterpreted_rec_fns(wf_rec_fns.clone());
            self.declare_query_vars(&mut q_base, smt_int_vars);
            if f.ret_ty.is_some() {
                q_base.declare_int("result".to_string());
            }
            for (p, s) in smt_premises {
                let _ = q_base.add_premise_expr(p, s);
            }
            q_base.premises.push(format!("(= {} 0)", crate::smt::smt_ident(n_name)));
            for (fname, args) in &wf_unfoldings {
                let _ = q_base.add_rec_fn_unfolding_premise(fname, args);
            }
            if let Some(te) = tail_expr {
                let _ = q_base.add_binding_eq("result", te, &BTreeMap::new());
            }
            if q_base.set_goal_expr(ens, &BTreeMap::new()).is_err()
                || !matches!(q_base.solve(), SmtOutcome::Proved)
            {
                continue;
            }

            // 2. Inductive step (`n > 0` and IH `ens[n := n - 1]` -> `ens`)
            let n_minus_1 = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Sub,
                    left: Box::new(Expr {
                        kind: ExprKind::Ident(n_name.clone()),
                        span: ens.span,
                        id: Default::default(),
                    }),
                    right: Box::new(Expr {
                        kind: ExprKind::Int(1),
                        span: ens.span,
                        id: Default::default(),
                    }),
                },
                span: ens.span,
                id: Default::default(),
            };
            let mut ih_map = BTreeMap::new();
            ih_map.insert(n_name.clone(), n_minus_1.clone());
            if self_is_wf_val {
                let rec_args: Vec<CallArg> = f
                    .params
                    .iter()
                    .map(|p| CallArg {
                        name: None,
                        value: if &p.name == n_name {
                            n_minus_1.clone()
                        } else {
                            Expr {
                                kind: ExprKind::Ident(p.name.clone()),
                                span: ens.span,
                                id: Default::default(),
                            }
                        },
                    })
                    .collect();
                ih_map.insert(
                    "result".to_string(),
                    Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident(f.name.clone()),
                                span: ens.span,
                                id: Default::default(),
                            }),
                            args: rec_args,
                        },
                        span: ens.span,
                        id: Default::default(),
                    },
                );
            }
            let ih_expr = substitute_expr_idents(ens, &ih_map);
            let mut q_step = self.new_smt_query().with_uninterpreted_rec_fns(wf_rec_fns.clone());
            self.declare_query_vars(&mut q_step, smt_int_vars);
            if f.ret_ty.is_some() {
                q_step.declare_int("result".to_string());
            }
            for (p, s) in smt_premises {
                let _ = q_step.add_premise_expr(p, s);
            }
            q_step.premises.push(format!("(> {} 0)", crate::smt::smt_ident(n_name)));
            if q_step.add_premise_expr(&ih_expr, &BTreeMap::new()).is_err() {
                continue;
            }
            for (fname, args) in &wf_unfoldings {
                let _ = q_step.add_rec_fn_unfolding_premise(fname, args);
            }
            if let Some(te) = tail_expr {
                let _ = q_step.add_binding_eq("result", te, &BTreeMap::new());
            }
            if q_step.set_goal_expr(ens, &BTreeMap::new()).is_err()
                || !matches!(q_step.solve(), SmtOutcome::Proved)
            {
                continue;
            }

            self.proofs.push(ProofRecord {
                obligation: format!(
                    "@verify.induct base+step induction on `{}` for ensures on `{}`",
                    n_name, f.name
                ),
                tier: ProofTier::L1Smt,
                span: ens.span,
            });
            return true;
        }
        false
    }

    pub(super) fn float_scalar_of_ty(&self, ty: &TypeExpr) -> Option<ScalarKind> {
        let base = self.resolve_base_type(ty);
        if let TypeExpr::Named { name, .. } = base {
            if let Some(sk) = ScalarKind::from_name(&name) {
                if sk.is_float() {
                    return Some(sk);
                }
            }
        }
        None
    }

    pub(super) fn assume_type_facts(
        &mut self,
        var_name: &str,
        ty: &TypeExpr,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        if let TypeExpr::Fn { ret: Some(r), .. } = ty {
            env.fn_var_ret_tys.insert(var_name.to_string(), (**r).clone());
            return;
        }
        if let TypeExpr::Array { elem, len, span } = ty {
            if var_name != "_" {
                let lk = format!("__len__{}", var_name.replace('.', "__"));
                let n = *len as i64;
                env.set_int(lk.clone(), AbsInt::exact(n as i128));
                smt_int_vars.insert(lk.clone());
                smt_premises.push((
                    Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(Expr { kind: ExprKind::Ident(lk), span: *span , id: Default::default() }),
                            right: Box::new(Expr { kind: ExprKind::Int(n), span: *span , id: Default::default() }),
                        },
                        span: *span,
                     id: Default::default() },
                    BTreeMap::new(),
                ));
            }
            if let Some(eabs) = self.compute_elem_abs_int(elem, env) {
                env.elem_ints.insert(var_name.to_string(), eabs);
                Self::push_elem_bounds_quantifier(var_name, eabs, *span, smt_premises);
            }
            return;
        }
        if let TypeExpr::Named { name, args, span, .. } = ty {
            if name == "Bool" && args.is_empty() {
                if var_name != "_" {
                    self.cur_bool_vars.insert(var_name.to_string());
                    // When cast to Int (`flag as Int`), a Bool is strictly in `{0, 1}` (bitmask `(0, 1)`).
                    env.set_bit_mask(var_name.to_string(), 0, 1);
                }
                return;
            }
            if args.is_empty() && self.adt_registry.enums.contains_key(name) {
                if var_name != "_" {
                    self.cur_adt_vars.insert(var_name.to_string(), name.clone());
                    // For unit enums with non-negative discriminants (e.g. `@ffi.repr(UInt8)` opcodes),
                    // seed exact discriminant known-bits `(must_ones, possible_ones)` so `pack_bits`
                    // & `(op as Int)` discharge in 100% L0Fast (`KernelRule::BvBoundsUnsat`).
                    if let Some(ed) = self.enums.get(name)
                        && !ed.variants.is_empty()
                        && taut_syntax::layout::explicit_int_repr_attr(&ed.attrs).is_some()
                        && ed.variants.iter().all(|v| v.fields.is_empty())
                    {
                        let mut next_d: i64 = 0;
                        let mut must: u64 = u64::MAX;
                        let mut poss: u64 = 0;
                        let mut all_nonneg = true;
                        for v in &ed.variants {
                            let d = v.discriminant.unwrap_or(next_d);
                            if d < 0 {
                                all_nonneg = false;
                                break;
                            }
                            let u = d as u64;
                            must &= u;
                            poss |= u;
                            next_d = d.saturating_add(1);
                        }
                        if all_nonneg && poss <= i64::MAX as u64 {
                            env.set_bit_mask(var_name.to_string(), must, poss);
                        }
                    }
                }
                return;
            }
            if let Some(gvs) = self.ghost_view_sort_of_ty(ty) {
                if var_name != "_" {
                    self.cur_ghost_view_sorts.insert(var_name.to_string(), gvs);
                }
                return;
            }
            if name == "List" && args.len() == 1 {
                if let Some(eabs) = self.compute_elem_abs_int(&args[0], env) {
                    env.elem_ints.insert(var_name.to_string(), eabs);
                    Self::push_elem_bounds_quantifier(var_name, eabs, *span, smt_premises);
                }
                return;
            }
            if let Some(sk) = ScalarKind::from_name(name) {
                if sk.is_int() {
                    if var_name != "_" {
                        smt_int_vars.insert(var_name.to_string());
                    }
                    if let (Some(lo), Some(hi)) = (sk.min_i128(), sk.max_i128()) {
                        if sk != ScalarKind::I64 {
                            env.set_int(
                                var_name,
                                AbsInt::top().refine_interval(Interval { min: lo, max: hi }),
                            );
                            if var_name != "_" {
                                if let Ok(lo64) = i64::try_from(lo) {
                                    smt_premises.push((
                                        Expr {
                                            kind: ExprKind::Binary {
                                                op: BinOp::Ge,
                                                left: Box::new(Expr { kind: ExprKind::Ident(var_name.to_string()), span: *span, id: Default::default() }),
                                                right: Box::new(Expr { kind: ExprKind::Int(lo64), span: *span, id: Default::default() }),
                                            },
                                            span: *span,
                                            id: Default::default(),
                                        },
                                        BTreeMap::new(),
                                    ));
                                }
                                if let Ok(hi64) = i64::try_from(hi) {
                                    smt_premises.push((
                                        Expr {
                                            kind: ExprKind::Binary {
                                                op: BinOp::Le,
                                                left: Box::new(Expr { kind: ExprKind::Ident(var_name.to_string()), span: *span, id: Default::default() }),
                                                right: Box::new(Expr { kind: ExprKind::Int(hi64), span: *span, id: Default::default() }),
                                            },
                                            span: *span,
                                            id: Default::default(),
                                        },
                                        BTreeMap::new(),
                                    ));
                                } else if sk == ScalarKind::U64 {
                                    self.cur_uint64_vars.insert(var_name.to_string());
                                    // Exact u64::MAX = 2 * i64::MAX + 1 = 18446744073709551615
                                    let max_u64_expr = Expr {
                                        kind: ExprKind::Binary {
                                            op: BinOp::Add,
                                            left: Box::new(Expr { kind: ExprKind::Int(i64::MAX), span: *span, id: Default::default() }),
                                            right: Box::new(Expr {
                                                kind: ExprKind::Binary {
                                                    op: BinOp::Add,
                                                    left: Box::new(Expr { kind: ExprKind::Int(i64::MAX), span: *span, id: Default::default() }),
                                                    right: Box::new(Expr { kind: ExprKind::Int(1), span: *span, id: Default::default() }),
                                                },
                                                span: *span,
                                                id: Default::default(),
                                            }),
                                        },
                                        span: *span,
                                        id: Default::default(),
                                    };
                                    smt_premises.push((
                                        Expr {
                                            kind: ExprKind::Binary {
                                                op: BinOp::Le,
                                                left: Box::new(Expr { kind: ExprKind::Ident(var_name.to_string()), span: *span, id: Default::default() }),
                                                right: Box::new(max_u64_expr),
                                            },
                                            span: *span,
                                            id: Default::default(),
                                        },
                                        BTreeMap::new(),
                                    ));
                                }
                            }
                        }
                    }
                } else if sk.is_float() {
                    if var_name != "_" {
                        env.float_precisions.insert(var_name.to_string(), sk);
                        let fsort = if sk == ScalarKind::F32 {
                            crate::smt::SmtSort::Float32
                        } else {
                            crate::smt::SmtSort::Float64
                        };
                        self.cur_float_sorts.insert(var_name.to_string(), fsort);
                    }
                }
            } else if let Some(alias) = self.type_aliases.get(name).cloned() {
                let ty_args: &[TypeExpr] = match ty {
                    TypeExpr::Named { args, .. } => args.as_slice(),
                    _ => &[],
                };
                let inst_base = instantiate_alias_base(&alias, ty_args);
                self.assume_type_facts(var_name, &inst_base, env, smt_int_vars, smt_premises);
                if let Some(pred) = instantiate_alias_predicate(&alias, ty_args) {
                    env.assume_expr(&pred, Some(var_name));
                    if self.is_float_ty(&inst_base) {
                        env.assume_float_expr(&pred, Some(var_name));
                    }
                    let mut subst = BTreeMap::new();
                    subst.insert("self".into(), var_name.to_string());
                    smt_premises.push((pred, subst));
                }
            } else if let Some(rec) = self.records.get(name).cloned() {
                let mut field_subst = BTreeMap::new();
                field_subst.insert("self".into(), var_name.to_string());
                for field in &rec.fields {
                    let fvar = format!("{}.{}", var_name, field.name);
                    field_subst.insert(field.name.clone(), fvar.clone());
                    self.assume_type_facts(&fvar, &field.ty, env, smt_int_vars, smt_premises);
                    if let Some(fpred) = &field.predicate {
                        let rewritten = substitute_field_idents(fpred, &rec.fields, var_name);
                        env.assume_expr(&rewritten, Some(&fvar));
                        let mut s = field_subst.clone();
                        s.insert("self".into(), fvar.clone());
                        smt_premises.push((fpred.clone(), s));
                    }
                }
                for wc in &rec.where_clauses {
                    let rewritten = substitute_field_idents(wc, &rec.fields, var_name);
                    env.assume_expr(&rewritten, Some(var_name));
                    smt_premises.push((rewritten, BTreeMap::new()));
                }
            } else if let Some(bf) = self.bitfields.get(name).cloned() {
                // Expose the packed bitfield value to L1 SMT (`QF_BV`) so `pte.raw()` and
                // `let pte = Bitfield { ... }` pack cleanly via shift/mask/OR (`DEF-66`).
                smt_int_vars.insert(var_name.to_string());
                if matches!(
                    self.resolve_base_type(&bf.backing_ty),
                    TypeExpr::Named { ref name, .. } if matches!(name.as_str(), "UInt64" | "USize" | "U64")
                ) {
                    self.cur_uint64_vars.insert(var_name.to_string());
                }
                for field in &bf.fields {
                    let fvar = format!("{}.{}", var_name, field.name);
                    let fty = field.ty.clone().unwrap_or_else(|| bf.backing_ty.clone());
                    self.assume_type_facts(&fvar, &fty, env, smt_int_vars, smt_premises);
                    if !self.is_bool_ty(&fty) {
                        let max_v = if field.bits >= 64 {
                            u64::MAX as i128
                        } else {
                            ((1u64 << field.bits) - 1) as i128
                        };
                        let cur = env.get_int(&fvar);
                        env.set_int(
                            fvar.clone(),
                            cur.refine_interval(Interval { min: 0, max: max_v }),
                        );
                        smt_int_vars.insert(fvar.clone());
                    }
                    if let Some(fpred) = &field.predicate {
                        env.assume_expr(fpred, Some(&fvar));
                        let mut s = BTreeMap::new();
                        s.insert("self".into(), fvar.clone());
                        s.insert(field.name.clone(), fvar.clone());
                        smt_premises.push((fpred.clone(), s));
                    }
                }
            }
        }
    }

}
