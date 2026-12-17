use super::*;
use taut_syntax::ast_visit::{AstVisitor, walk_expr, walk_stmt};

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
        EffectsVisitor {
            ctx: self,
            in_async,
            in_pure,
            no_heap,
            fn_name,
            inside_block_on,
        }
        .visit_block(blk);
    }
}

struct EffectsVisitor<'a> {
    ctx: &'a mut CheckerCtx,
    in_async: bool,
    in_pure: bool,
    no_heap: bool,
    fn_name: &'a str,
    inside_block_on: bool,
}

impl EffectsVisitor<'_> {
    fn diag(&mut self, code: &str, message: String, span: Span, note: Option<String>) {
        self.ctx.acc.diagnostics.push(Diagnostic {
            code: code.into(),
            message,
            span,
            notes: note.into_iter().collect(),
            counterexample: BTreeMap::new(), counterexample_kind: None,
        });
    }

    fn no_heap_err(&mut self, detail: impl std::fmt::Display, span: Span, note: Option<String>) {
        let msg = format!("`@mem.no_heap` contract violated in `{}`: {}", self.fn_name, detail);
        self.diag("E0701", msg, span, note);
    }

    fn active_pinned_root<'e>(&self, expr: &'e Expr) -> Option<&'e str> {
        if self.ctx.fn_state.active_phases.is_empty() {
            return None;
        }
        let root = expr_root_ident(expr)?;
        self.ctx.fn_state.active_phases.iter().any(|p| p == root).then_some(root)
    }

    fn visit_record_construct<'ast>(
        &mut self,
        name: &str,
        base: Option<&'ast Expr>,
        fields: &'ast [(String, Expr)],
        span: Span,
    ) {
        let is_stack_pod_c_record = self.ctx.defs.bitfields.contains_key(name)
            || self.ctx.defs.records.get(name).is_some_and(|rec| {
                taut_syntax::is_c_layout_attrs(&rec.attrs)
                    && rec.fields.iter().all(|f| self.ctx.is_pod_stack_type(&f.ty, 0))
            });
        if self.no_heap && !is_stack_pod_c_record {
            self.no_heap_err(
                format!("record allocation `{}`", name),
                span,
                Some("functions annotated `@mem.no_heap` must stay strictly stack/register-only".into()),
            );
        }
        if let Some(b) = base {
            self.visit_expr(b);
        }
        for (fname_field, v) in fields {
            let is_pod_arr_field = is_stack_pod_c_record
                && matches!(&v.kind, ExprKind::List(_))
                && self.ctx.defs.records.get(name).is_some_and(|rec| {
                    rec.fields.iter().any(|f| {
                        f.name == *fname_field
                            && matches!(
                                self.ctx.resolve_base_type(&f.ty),
                                TypeExpr::Array { ref elem, .. } if self.ctx.is_pod_stack_type(elem, 0)
                            )
                    })
                });
            if is_pod_arr_field {
                if let ExprKind::List(elems) = &v.kind {
                    for e in elems {
                        self.visit_expr(e);
                    }
                }
            } else {
                self.visit_expr(v);
            }
        }
    }

    fn check_ident_callee(&mut self, fname: &str, expr: &Expr, args: &[CallArg]) {
        if self.ctx.defs.fn_overloads.get(fname).is_some_and(|v| v.len() > 1) {
            return;
        }
        if self.ctx.defs.async_fns.contains(fname) && !self.in_async && !self.inside_block_on {
            self.diag(
                "E0601",
                format!("async effect violation: `{}` is `async` and cannot be called directly from sync fn `{}`", fname, self.fn_name),
                expr.span,
                Some(format!("use `{}(...).await` inside an `async fn` or `block_on({}(...))`", fname, fname)),
            );
        }
        if self.in_pure {
            if let Some(target_fn) = self.ctx.defs.all_fns.get(fname) {
                let eff_params = target_fn.effect_params();
                let decl_effs = target_fn.declared_effects();
                let is_effect_poly_pure = !eff_params.is_empty()
                    && decl_effs.iter().all(|e| e == "pure" || eff_params.contains(e));
                let has_impure_decl = decl_effs
                    .iter()
                    .any(|e| matches!(e.as_str(), "io" | "net" | "db" | "async"));
                if has_impure_decl || (!target_fn.is_pure && !is_effect_poly_pure) {
                    self.diag(
                        "E0610",
                        format!("purity violation: `pure fn {}` cannot call non-pure function `{}`", self.fn_name, fname),
                        expr.span,
                        Some(format!(
                            "mark `{}` as `pure fn`, make it effect-polymorphic `[effect E] / E`, or remove `pure` from `{}`",
                            fname, self.fn_name
                        )),
                    );
                }
            } else if lookup_builtin(fname).is_some_and(|b| !b.is_pure) {
                self.diag(
                    "E0610",
                    format!("purity violation: `pure fn {}` cannot call impure builtin/syscall `{}`", self.fn_name, fname),
                    expr.span,
                    Some("remove `pure` or move I/O effects out of pure functions".into()),
                );
            }
        }
        if let Some(allowed_caps) = self.ctx.fn_state.cur_io_caps.clone() {
            self.ctx
                .check_call_io_caps(fname, args, &allowed_caps, self.fn_name, expr.span);
        }
        if matches!(fname, "store_remove" | "store_clear" | "store_compact")
            && let Some(root) = args.first().and_then(|a| self.active_pinned_root(&a.value))
        {
            self.diag(
                "E0862",
                format!("cannot call structural mutation `{}` on pinned store `{}` inside `phase({})` block in `{}`", fname, root, root, self.fn_name),
                expr.span,
                Some("defer store removal/clearing until after the `phase(...)` block exits".into()),
            );
        }
        if self.no_heap {
            if self.ctx.defs.all_fns.contains_key(fname) {
                if !self.ctx.defs.no_heap_fns.contains(fname) {
                    self.no_heap_err(
                        format!("callee `{}` is not annotated `@mem.no_heap`", fname),
                        expr.span,
                        Some(format!("annotate `{}` with `@mem.no_heap` to call it from a no-alloc hot path", fname)),
                    );
                }
            } else if let Some(b) = lookup_builtin(fname) {
                let is_niche_some = fname == "Some"
                    && args.len() == 1
                    && self.ctx.is_niche_some_call_arg(expr, &args[0].value);
                if b.allocates && !is_niche_some {
                    self.no_heap_err(format!("`{}(...)` allocates on the heap", fname), expr.span, None);
                }
            } else if self.ctx.defs.enum_variants.contains_key(fname) {
                self.no_heap_err(format!("enum allocation `{}(...)`", fname), expr.span, None);
            }
        }
    }

    fn check_field_callee(&mut self, recv: &Expr, field: &str, expr: &Expr, args: &[CallArg]) {
        if matches!(field, "remove" | "clear" | "compact" | "swap_remove" | "truncate" | "drain")
            && let Some(root) = self.active_pinned_root(recv)
        {
            self.diag(
                "E0862",
                format!("cannot call structural mutation `{}.{}(...)` inside `phase({})` block in `{}`", root, field, root, self.fn_name),
                expr.span,
                Some("structural removal/compaction is forbidden during an active `phase(...)` access window; perform it after exiting the block".into()),
            );
        }
        if let Some(allowed_caps) = self.ctx.fn_state.cur_io_caps.clone()
            && let Some(req_cap) = builtin_required_io_cap(field)
            && !allowed_caps.contains(req_cap)
        {
            self.diag(
                "E0860",
                format!(
                    "capability violation in `{}`: method `.{}()` requires `io[{}]`, but function declares `{}`",
                    self.fn_name, field, req_cap, format_io_caps(&allowed_caps)
                ),
                expr.span,
                Some(format!("add `{}` to the function's `/ io[...]` capability list", req_cap)),
            );
        }
        if self.no_heap
            && field == "Some"
            && args.len() == 1
            && matches!(&recv.kind, ExprKind::Ident(n) if n == "Option")
            && !self.ctx.is_niche_some_call_arg(expr, &args[0].value)
        {
            self.no_heap_err("`Option.Some(...)` allocates on the heap", expr.span, None);
        }
        if self.no_heap && field == "parse" {
            self.no_heap_err("`.parse(...)` allocates a Result/Record", expr.span, None);
        }
    }
}

impl<'ast> AstVisitor<'ast> for EffectsVisitor<'_> {
    fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
    fn visit_pattern(&mut self, _pat: &'ast Pattern) {}

    fn visit_block(&mut self, blk: &'ast Block) {
        let saved_crit = self.ctx.fn_state.in_critical_section;
        let mut lock_depth = 0usize;
        for s in &blk.stmts {
            self.visit_stmt(s);
            if let Stmt::Expr { expr: e, .. } = s {
                if is_lock_acquire_expr(e) {
                    lock_depth += 1;
                    if self.ctx.fn_state.in_critical_section.is_none() {
                        self.ctx.fn_state.in_critical_section = Some("mutex lock");
                    }
                } else if is_lock_release_expr(e) {
                    lock_depth = lock_depth.saturating_sub(1);
                    if lock_depth == 0 {
                        self.ctx.fn_state.in_critical_section = saved_crit;
                    }
                }
            }
        }
        if let Some(t) = &blk.tail {
            self.visit_expr(t);
        }
        self.ctx.fn_state.in_critical_section = saved_crit;
    }

    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        match stmt {
            Stmt::Let { ty, value, .. } => {
                let is_stack_pod_array_lit = ty.as_ref().is_some_and(|t| {
                    matches!(
                        self.ctx.resolve_base_type(t),
                        TypeExpr::Array { ref elem, .. } if self.ctx.is_pod_stack_type(elem, 0)
                    )
                }) && matches!(&value.kind, ExprKind::List(_));
                if is_stack_pod_array_lit {
                    if let ExprKind::List(elems) = &value.kind {
                        for e in elems {
                            self.visit_expr(e);
                        }
                    }
                } else {
                    self.visit_expr(value);
                }
            }
            Stmt::Assign { target, span, .. } => {
                if let Some(root) = self.active_pinned_root(target) {
                    self.diag(
                        "E0862",
                        format!("cannot reassign or structurally mutate pinned store `{}` inside `phase({})` block in `{}`", root, root, self.fn_name),
                        *span,
                        Some("complete the `phase(...)` access block before reassigning or mutating the store handle".into()),
                    );
                }
                walk_stmt(self, stmt);
            }
            Stmt::Assert { cond, .. } => self.visit_expr(cond), // `proof` block is 0-byte erased
            Stmt::Phase { target, body, .. } => {
                let prev = self.ctx.fn_state.in_critical_section;
                self.ctx.fn_state.in_critical_section = Some("phase");
                self.ctx.fn_state.active_phases.push(target.clone());
                self.ctx.check_phase_escape(body, target, self.fn_name);
                self.visit_block(body);
                self.ctx.fn_state.active_phases.pop();
                self.ctx.fn_state.in_critical_section = prev;
            }
            Stmt::Ghost { .. } => {} // 0-byte erased before codegen
            Stmt::While { cond, body, .. } => {
                self.visit_expr(cond);
                self.visit_block(body);
            }
            Stmt::For { iter, step, body, .. } => {
                self.visit_expr(iter);
                if let Some(s) = step {
                    self.visit_expr(s);
                }
                self.visit_block(body);
            }
            _ => walk_stmt(self, stmt),
        }
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        match &expr.kind {
            ExprKind::Await(inner) => {
                if let Some(crit) = self.ctx.fn_state.in_critical_section {
                    let (code, msg, note) = if crit == "phase" {
                        (
                            "E0861",
                            format!("cannot suspend with `await` inside `phase(...)` short access block in `{}`", self.fn_name),
                            "exit the `phase(...)` block before awaiting to preserve handle stability and prevent view invalidation",
                        )
                    } else {
                        (
                            "E0603",
                            format!("cannot suspend with `await` inside `{}` critical section in `{}`", crit, self.fn_name),
                            "release locks or complete `mutate` before awaiting to prevent deadlocks and broken invariants",
                        )
                    };
                    self.diag(code, msg, expr.span, Some(note.into()));
                }
                if self.in_pure {
                    self.diag(
                        "E0602",
                        format!("pure function `{}` cannot use `await`", self.fn_name),
                        expr.span,
                        Some("remove `pure` or move suspension to an `async fn`".into()),
                    );
                } else if !self.in_async {
                    self.diag(
                        "E0601",
                        format!("async effect violation: `await` used inside synchronous function `{}`", self.fn_name),
                        expr.span,
                        Some("mark the enclosing function `async fn` or drive futures via `block_on(...)`".into()),
                    );
                }
                let prev = self.inside_block_on;
                self.inside_block_on = true;
                self.visit_expr(inner);
                self.inside_block_on = prev;
            }
            ExprKind::RecordLit { name, fields, .. } => {
                self.visit_record_construct(name, None, fields, expr.span);
            }
            ExprKind::RecordUpdate { name, base, fields, .. } => {
                self.visit_record_construct(name, Some(base), fields, expr.span);
            }
            ExprKind::List(_) => {
                if self.no_heap {
                    self.no_heap_err(
                        "heap list allocation",
                        expr.span,
                        Some("avoid dynamic `List` literals inside `@mem.no_heap` functions".into()),
                    );
                }
                walk_expr(self, expr);
            }
            ExprKind::Str(_) => {
                if self.no_heap {
                    self.no_heap_err(
                        "heap Text allocation",
                        expr.span,
                        Some("avoid dynamic `Text` allocations inside `@mem.no_heap` functions".into()),
                    );
                }
            }
            ExprKind::Call { callee, args } => {
                let base_callee = match &callee.kind {
                    ExprKind::GenericInst { expr: inner, .. } => inner.as_ref(),
                    _ => callee.as_ref(),
                };
                let is_block_on = matches!(
                    &base_callee.kind,
                    ExprKind::Ident(s) if s == "block_on" || s == "async_task"
                );
                if let ExprKind::Ident(fname) = &base_callee.kind {
                    self.check_ident_callee(fname, expr, args);
                }
                if let ExprKind::Field { target: recv, field } = &base_callee.kind {
                    self.check_field_callee(recv, field, expr, args);
                }
                self.visit_expr(callee);
                let skip_const_str_arg = matches!(
                    &base_callee.kind,
                    ExprKind::Ident(n) if n == "raw_asm" || n == "offset_of" || n == "text_cstr_ptr"
                ) || matches!(
                    &base_callee.kind,
                    ExprKind::Field { target, field }
                        if field == "offset_of"
                            && matches!(&target.kind, ExprKind::Field { field: tf, .. } if tf == "type")
                );
                let prev = self.inside_block_on;
                self.inside_block_on = prev || is_block_on;
                for a in args {
                    if skip_const_str_arg && matches!(a.value.kind, ExprKind::Str(_)) {
                        continue;
                    }
                    self.visit_expr(&a.value);
                }
                self.inside_block_on = prev;
            }
            ExprKind::Binary { op, .. } => {
                if self.no_heap && matches!(op, BinOp::Concat) {
                    self.no_heap_err("string concatenation `++` allocates on the heap", expr.span, None);
                }
                walk_expr(self, expr);
            }
            ExprKind::Tuple(_) => {
                if self.no_heap {
                    self.no_heap_err(
                        "heap tuple allocation",
                        expr.span,
                        Some("avoid tuple allocations inside `@mem.no_heap` functions".into()),
                    );
                }
                walk_expr(self, expr);
            }
            ExprKind::Lambda { body, .. } => {
                if self.no_heap {
                    self.no_heap_err(
                        "closure allocation",
                        expr.span,
                        Some("avoid closures inside `@mem.no_heap` functions".into()),
                    );
                }
                let (prev_async, prev_block_on) = (self.in_async, self.inside_block_on);
                self.in_async = false;
                self.inside_block_on = false;
                self.visit_expr(body);
                (self.in_async, self.inside_block_on) = (prev_async, prev_block_on);
            }
            ExprKind::Comptime(b) => {
                let prev = self.no_heap;
                self.no_heap = false;
                self.visit_block(b);
                self.no_heap = prev;
            }
            ExprKind::ComptimeIf { cond, then_block, else_branch } => {
                let prev = self.no_heap;
                self.no_heap = false;
                self.visit_expr(cond);
                self.no_heap = prev;
                self.visit_block(then_block);
                if let Some(eb) = else_branch {
                    self.visit_expr(eb);
                }
            }
            ExprKind::ComptimeFor { iter, body, .. } => {
                let prev = self.no_heap;
                self.no_heap = false;
                self.visit_expr(iter);
                self.no_heap = prev;
                self.visit_block(body);
            }
            ExprKind::QuoteExpr(_) | ExprKind::QuoteItems(_) | ExprKind::QuoteMatchArms(_) => {}
            _ => walk_expr(self, expr),
        }
    }
}
