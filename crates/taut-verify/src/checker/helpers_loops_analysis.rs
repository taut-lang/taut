use super::*;

impl CheckerCtx {
    /// Soundly preserves monotonic lower bounds `len(xs) >= l0` (`l0 >= 1`) across a `while` or
    /// `for` loop for any `List[T]` / `Bytes` variable whose only loop-body mutations are strictly
    /// non-shrinking (`xs.push(...)`, `xs.extend(...)`, `xs = push(xs, ...)`, `xs[i] = ...`).
    /// If `xs` can shrink (`pop`, `clear`, `remove`, `truncate`, arbitrary reassignment, or
    /// passing `xs` to an `inout` parameter), `xs` is skipped fail-closed.
    pub(super) fn synthesize_monotonic_list_len_invariants(
        &self,
        cond_opt: Option<&Expr>,
        body: &Block,
        mutated: &BTreeSet<String>,
        pre_env: &L0Env,
        var_types: &BTreeMap<String, TypeExpr>,
        sp: Span,
    ) -> Vec<Expr> {
        let mut out = Vec::new();
        let is_non_shrinking_method = |m: &str| -> bool {
            matches!(
                m,
                "len"
                    | "byte_len"
                    | "is_empty"
                    | "capacity"
                    | "get"
                    | "first"
                    | "last"
                    | "contains"
                    | "index_of"
                    | "push"
                    | "push_u8"
                    | "push_u16"
                    | "push_u16_le"
                    | "push_u16_be"
                    | "push_u32"
                    | "push_u32_le"
                    | "push_u32_be"
                    | "push_u64_le"
                    | "push_u64_be"
                    | "push_i32"
                    | "push_i64"
                    | "push_f32"
                    | "push_f64"
                    | "push_str"
                    | "push_bytes"
                    | "write_u16_le"
                    | "write_u16_be"
                    | "write_u32_le"
                    | "write_u32_be"
                    | "write_u64_le"
                    | "write_u64_be"
                    | "read_u16_le"
                    | "read_u16_be"
                    | "read_u32_le"
                    | "read_u32_be"
                    | "read_u64_le"
                    | "read_u64_be"
                    | "extend"
                    | "append"
                    | "reserve"
                    | "set"
            )
        };
        let is_self_push_rhs = |xs: &str, value: &Expr| -> bool {
            if let ExprKind::Call { callee, args } = &value.kind
                && let ExprKind::Ident(f) = &callee.kind
                && matches!(f.as_str(), "push" | "bytes_push" | "list_push" | "bytes_push_u8")
                && args.len() >= 2
                && matches!(&args[0].value.kind, ExprKind::Ident(s0) if s0 == xs)
            {
                return true;
            }
            false
        };

        struct ShrinkChecker<'a, F1, F2> {
            this: &'a CheckerCtx,
            xs: &'a str,
            is_non_shrinking_method: &'a F1,
            is_self_push_rhs: &'a F2,
            can_shrink: bool,
        }

        impl<'ast, F1: Fn(&str) -> bool, F2: Fn(&str, &Expr) -> bool> AstVisitor<'ast>
            for ShrinkChecker<'_, F1, F2>
        {
            fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
            fn visit_pattern(&mut self, _pat: &'ast Pattern) {}

            fn visit_expr(&mut self, e: &'ast Expr) {
                if self.can_shrink {
                    return;
                }
                if let ExprKind::Call { callee, args } = &e.kind {
                    // Method call `xs.method(args...)`: only allow known read-only / non-shrinking methods.
                    if let ExprKind::Field { target, field } = &callee.kind
                        && matches!(&target.kind, ExprKind::Ident(v) if v == self.xs)
                    {
                        if !(self.is_non_shrinking_method)(field) {
                            self.can_shrink = true;
                            return;
                        }
                        for a in args {
                            self.visit_expr(&a.value);
                        }
                        return;
                    }
                    // Free function call `f(..., xs, ...)`: MVS pass-by-value CANNOT mutate caller's `xs`,
                    // only `inout` parameters can! Conservatively reject if any overload of `f` marks that
                    // parameter `inout` (or if callee is dynamic/unknown and takes bare `xs`).
                    if let ExprKind::Ident(fname) = &callee.kind {
                        let known_safe_builtin = matches!(
                            fname.as_str(),
                            "len" | "push" | "bytes_push" | "list_push" | "bytes_push_u8" | "list_get" | "bytes_get"
                        );
                        for (arg_idx, a) in args.iter().enumerate() {
                            if matches!(&a.value.kind, ExprKind::Ident(v) if v == self.xs) {
                                if !known_safe_builtin {
                                    let may_be_inout = match self.this.defs.fn_overloads.get(fname) {
                                        Some(ov) => ov.iter().any(|f| {
                                            f.params.get(arg_idx).is_some_and(|p| p.is_inout)
                                        }),
                                        None => true,
                                    };
                                    if may_be_inout {
                                        self.can_shrink = true;
                                        return;
                                    }
                                }
                            } else {
                                self.visit_expr(&a.value);
                            }
                        }
                        return;
                    }
                    self.visit_expr(callee);
                    for a in args {
                        if matches!(&a.value.kind, ExprKind::Ident(v) if v == self.xs) {
                            self.can_shrink = true;
                            return;
                        }
                        self.visit_expr(&a.value);
                    }
                    return;
                }
                walk_expr(self, e);
            }

            fn visit_stmt(&mut self, s: &'ast Stmt) {
                if self.can_shrink {
                    return;
                }
                match s {
                    Stmt::Let { name, value, .. } => {
                        if name == self.xs {
                            self.can_shrink = true;
                            return;
                        }
                        self.visit_expr(value);
                    }
                    Stmt::LetTuple { names, value, .. } => {
                        if names.iter().any(|n| n == self.xs) {
                            self.can_shrink = true;
                            return;
                        }
                        self.visit_expr(value);
                    }
                    Stmt::LetRecord { fields, value, .. } => {
                        if fields.iter().any(|(_, b, _)| b == self.xs) {
                            self.can_shrink = true;
                            return;
                        }
                        self.visit_expr(value);
                    }
                    Stmt::Assign { target, op, value, .. } => {
                        if matches!(&target.kind, ExprKind::Ident(v) if v == self.xs) {
                            if *op != AssignOp::Set || !(self.is_self_push_rhs)(self.xs, value) {
                                self.can_shrink = true;
                                return;
                            }
                            if let ExprKind::Call { args, .. } = &value.kind {
                                for a in args.iter().skip(1) {
                                    self.visit_expr(&a.value);
                                }
                                return;
                            }
                            self.can_shrink = true;
                            return;
                        }
                        // In-place `xs[i] = v` preserves `len(xs)`!
                        walk_stmt(self, s);
                    }
                    Stmt::Phase { target, body, .. } => {
                        if target == self.xs {
                            self.can_shrink = true;
                            return;
                        }
                        self.visit_block(body);
                    }
                    Stmt::While { cond, body, .. } => {
                        self.visit_expr(cond);
                        self.visit_block(body);
                    }
                    Stmt::For { iter, step, body, .. } => {
                        self.visit_expr(iter);
                        if let Some(st) = step {
                            self.visit_expr(st);
                        }
                        self.visit_block(body);
                    }
                    Stmt::Assert { cond, .. } => self.visit_expr(cond),
                    Stmt::Ghost { .. } => {}
                    _ => walk_stmt(self, s),
                }
            }
        }

        for xs in mutated {
            let is_list_or_bytes = var_types.get(xs).is_some_and(|ty| {
                matches!(
                    self.resolve_base_type(ty),
                    TypeExpr::Named { name, .. } if name == "List" || name == "Bytes"
                )
            });
            if !is_list_or_bytes {
                continue;
            }
            let lk = format!("__len__{}", xs);
            let pre_lo = pre_env.get_int(&lk).interval.min;
            if pre_lo < 1 {
                continue;
            }
            let Ok(lo_i64) = i64::try_from(pre_lo) else {
                continue;
            };
            let mut checker = ShrinkChecker {
                this: self,
                xs,
                is_non_shrinking_method: &is_non_shrinking_method,
                is_self_push_rhs: &is_self_push_rhs,
                can_shrink: false,
            };
            if let Some(c) = cond_opt {
                checker.visit_expr(c);
            }
            if !checker.can_shrink {
                checker.visit_block(body);
            }
            if checker.can_shrink {
                continue;
            }
            let len_e = Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Ident("len".into()),
                        span: sp,
                        id: Default::default(),
                    }),
                    args: vec![CallArg {
                        name: None,
                        value: Expr {
                            kind: ExprKind::Ident(xs.clone()),
                            span: sp,
                            id: Default::default(),
                        },
                    }],
                },
                span: sp,
                id: Default::default(),
            };
            out.push(Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Ge,
                    left: Box::new(len_e),
                    right: Box::new(Expr {
                        kind: ExprKind::Int(lo_i64),
                        span: sp,
                        id: Default::default(),
                    }),
                },
                span: sp,
                id: Default::default(),
            });
        }
        out
    }

    /// Soundly builds `eff_end <= len(xs)` when a `for` loop upper bound `raw_end` is `len(xs)` or
    /// `xs.len()` and `xs` is a `List`/`Bytes` that cannot shrink inside `body`
    /// (e.g. `for i in 0..len(xs) { xs[i] = ... }`), enabling L0Fast bounds-check elision!
    pub(super) fn non_shrinking_for_len_upper_bound_expr(
        &self,
        raw_end: &Expr,
        eff_end: &Expr,
        body: &Block,
        var_types: &BTreeMap<String, TypeExpr>,
        sp: Span,
    ) -> Option<Expr> {
        let xs = match &raw_end.kind {
            ExprKind::Call { callee, args } => match &callee.kind {
                ExprKind::Ident(f) if (f == "len" || f == "bytes_len") && args.len() == 1 => {
                    match &args[0].value.kind {
                        ExprKind::Ident(s) => s.clone(),
                        _ => return None,
                    }
                }
                ExprKind::Field { target, field }
                    if matches!(field.as_str(), "len" | "byte_len") && args.is_empty() =>
                {
                    match &target.kind {
                        ExprKind::Ident(s) => s.clone(),
                        _ => return None,
                    }
                }
                _ => return None,
            },
            _ => return None,
        };
        let is_list_or_bytes = var_types.get(&xs).is_some_and(|ty| {
            matches!(
                self.resolve_base_type(ty),
                TypeExpr::Named { name, .. } if name == "List" || name == "Bytes"
            )
        });
        if !is_list_or_bytes {
            return None;
        }
        let mut fake_env = L0Env::default();
        fake_env.set_int(format!("__len__{}", xs), AbsInt::exact(1));
        let mut muts = BTreeSet::new();
        muts.insert(xs.clone());
        let invs = self.synthesize_monotonic_list_len_invariants(
            None,
            body,
            &muts,
            &fake_env,
            var_types,
            sp,
        );
        if invs.is_empty() {
            return None;
        }
        Some(Expr {
            kind: ExprKind::Binary {
                op: BinOp::Le,
                left: Box::new(eff_end.clone()),
                right: Box::new(Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr {
                            kind: ExprKind::Ident("len".into()),
                            span: sp,
                            id: Default::default(),
                        }),
                        args: vec![CallArg {
                            name: None,
                            value: Expr {
                                kind: ExprKind::Ident(xs),
                                span: sp,
                                id: Default::default(),
                            },
                        }],
                    },
                    span: sp,
                    id: Default::default(),
                }),
            },
            span: sp,
            id: Default::default(),
        })
    }

    /// Soundly synthesizes post-loop `len(xs) == l0 + end` (e.g., `len(xs) == n` for `var xs = []`)
    /// for canonical unit-step `for _ in 0..n { ...; xs.push(v) }` / `xs = push(xs, v)` loops
    /// when `n >= 0`, `body` has no early exit, and `xs` has a single unconditional push.
    pub(super) fn synthesize_for_range_push_postconditions(
        &self,
        body: &Block,
        end_expr: &Expr,
        pre_env: &L0Env,
        var_types: &BTreeMap<String, TypeExpr>,
        sp: Span,
    ) -> Vec<Expr> {
        let mut out = Vec::new();
        let end_abs = pre_env.eval_abs_int(end_expr, None);
        if end_abs.interval.min < 0 {
            return out;
        }
        // Synthesize `len(xs) == i` (or `l0 + i`) using a synthetic unit counter `__for_cnt`,
        // then substitute `__for_cnt` -> `end_expr`!
        let synth_iv = "__for_cnt";
        let mut tmp_env = pre_env.clone();
        tmp_env.set_int(synth_iv.to_string(), AbsInt::exact(0));
        // Build a lightweight synthetic body that appends `__for_cnt += 1` so we reuse
        // the exact same soundness checks (no early exits, single unconditional push, no aliasing).
        let mut aug_stmts = body.stmts.clone();
        aug_stmts.push(Stmt::Assign {
            id: Default::default(),
            target: Expr {
                kind: ExprKind::Ident(synth_iv.to_string()),
                span: sp,
                id: Default::default(),
            },
            op: AssignOp::AddSet,
            value: Expr {
                kind: ExprKind::Int(1),
                span: sp,
                id: Default::default(),
            },
            span: sp,
        });
        let aug_body = Block {
            stmts: aug_stmts,
            tail: body.tail.clone(),
            span: body.span,
        };
        let mut raw_invs = Vec::new();
        self.synthesize_push_length_invariants(&aug_body, synth_iv, &tmp_env, var_types, sp, &mut raw_invs);
        for inv in raw_invs {
            out.push(taut_syntax::subst_ident_with_expr(&inv, synth_iv, end_expr));
        }
        out
    }

    pub(super) fn count_var_assignments_in_block(&self, blk: &Block, var: &str) -> usize {
        let mut n = 0;
        for s in &blk.stmts {
            match s {
                Stmt::Assign { target, .. } => {
                    if matches!(&target.kind, ExprKind::Ident(v) if v == var) {
                        n += 1;
                    }
                }
                Stmt::While { body, .. }
                | Stmt::For { body, .. }
               
                | Stmt::Phase { body, .. }
                | Stmt::Defer { body, .. } => {
                    n += self.count_var_assignments_in_block(body, var);
                }
                Stmt::Expr { expr, .. } => {
                    if let ExprKind::If { then_block, else_branch, .. } = &expr.kind {
                        n += self.count_var_assignments_in_block(then_block, var);
                        if let Some(eb) = else_branch {
                            if let ExprKind::Block(b) = &eb.kind {
                                n += self.count_var_assignments_in_block(b, var);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        n
    }

    pub(super) fn analyze_loop_counter_updates(&self, blk: &Block, iv: &str) -> Option<(usize, i64)> {
        let mut count = 0usize;
        let mut max_step = 0i64;
        for s in &blk.stmts {
            match s {
                Stmt::Assign { target, op, value, .. } => {
                    if let ExprKind::Ident(v) = &target.kind {
                        if v == iv {
                            let step = match op {
                                AssignOp::AddSet => match &value.kind {
                                    ExprKind::Int(k) if *k >= 1 => Some(*k),
                                    _ => None,
                                },
                                AssignOp::Set => match &value.kind {
                                    ExprKind::Binary {
                                        op: BinOp::Add,
                                        left,
                                        right,
                                    } => match (&left.kind, &right.kind) {
                                        (ExprKind::Ident(a), ExprKind::Int(k))
                                            if a == iv && *k >= 1 =>
                                        {
                                            Some(*k)
                                        }
                                        (ExprKind::Int(k), ExprKind::Ident(a))
                                            if a == iv && *k >= 1 =>
                                        {
                                            Some(*k)
                                        }
                                        _ => None,
                                    },
                                    _ => None,
                                },
                                _ => None,
                            }?;
                            count += 1;
                            max_step = max_step.max(step);
                        }
                    }
                    if self.expr_mutates_via_inout(value, iv) {
                        return None;
                    }
                }
                Stmt::Phase { target, body, .. } => {
                    if target == iv {
                        return None;
                    }
                    let (c, m) = self.analyze_loop_counter_updates(body, iv)?;
                    count += c;
                    max_step = max_step.max(m);
                }
                Stmt::Let { value, .. }
                | Stmt::LetTuple { value, .. }
                | Stmt::LetRecord { value, .. }
                | Stmt::Expr { expr: value, .. }
                | Stmt::Assert { cond: value, .. }
                | Stmt::Return { value: Some(value), .. } => {
                    let (c, m) = self.analyze_loop_counter_updates_expr(value, iv)?;
                    count += c;
                    max_step = max_step.max(m);
                }
                Stmt::While { cond, body, .. } => {
                    if self.expr_mutates_via_inout(cond, iv) {
                        return None;
                    }
                    let (c, m) = self.analyze_loop_counter_updates(body, iv)?;
                    count += c;
                    max_step = max_step.max(m);
                }
                Stmt::For { iter, body, .. } => {
                    if self.expr_mutates_via_inout(iter, iv) {
                        return None;
                    }
                    let (c, m) = self.analyze_loop_counter_updates(body, iv)?;
                    count += c;
                    max_step = max_step.max(m);
                }
                Stmt::Defer { body, .. } => {
                    let (c, m) = self.analyze_loop_counter_updates(body, iv)?;
                    count += c;
                    max_step = max_step.max(m);
                }
                _ => {}
            }
        }
        if let Some(t) = &blk.tail {
            let (c, m) = self.analyze_loop_counter_updates_expr(t, iv)?;
            count += c;
            max_step = max_step.max(m);
        }
        Some((count, max_step))
    }

    pub(super) fn analyze_loop_counter_updates_expr(&self, expr: &Expr, iv: &str) -> Option<(usize, i64)> {
        if self.expr_mutates_via_inout(expr, iv) {
            return None;
        }
        match &expr.kind {
            ExprKind::If {
                then_block,
                else_branch,
                ..
            } => {
                let (ct, mt) = self.analyze_loop_counter_updates(then_block, iv)?;
                let (ce, me) = if let Some(eb) = else_branch {
                    self.analyze_loop_counter_updates_expr(eb, iv)?
                } else {
                    (0, 0)
                };
                // Sound upper bound: at most max(then, else) updates execute along any path.
                Some((ct.max(ce), mt.max(me)))
            }
            ExprKind::Match { arms, .. } => {
                let mut mc = 0usize;
                let mut ms = 0i64;
                for a in arms {
                    let (c, s) = self.analyze_loop_counter_updates_expr(&a.body, iv)?;
                    mc = mc.max(c);
                    ms = ms.max(s);
                }
                Some((mc, ms))
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => self.analyze_loop_counter_updates(b, iv),
            _ => Some((0, 0)),
        }
    }

    pub(super) fn expr_mutates_via_inout(&self, expr: &Expr, iv: &str) -> bool {
        struct InoutMutFinder<'a> {
            this: &'a CheckerCtx,
            iv: &'a str,
            found: bool,
        }
        impl<'ast> AstVisitor<'ast> for InoutMutFinder<'_> {
            fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
            fn visit_pattern(&mut self, _pat: &'ast Pattern) {}
            fn visit_expr(&mut self, e: &'ast Expr) {
                if self.found {
                    return;
                }
                if let ExprKind::Call { callee, args } = &e.kind
                    && let ExprKind::Ident(fnm) = &callee.kind
                    && let Some(fd) = self.this.defs.all_fns.get(fnm)
                {
                    for (i, a) in args.iter().enumerate() {
                        if fd.params.get(i).is_some_and(|p| p.is_inout)
                            && matches!(&a.value.kind, ExprKind::Ident(v) if v == self.iv)
                        {
                            self.found = true;
                            return;
                        }
                    }
                }
                walk_expr(self, e);
            }
        }
        let mut v = InoutMutFinder {
            this: self,
            iv,
            found: false,
        };
        v.visit_expr(expr);
        v.found
    }
}

pub(super) fn collect_lt_loop_bounds(expr: &Expr, out: &mut Vec<(String, Expr, Span)>) {
    match &expr.kind {
        ExprKind::Binary {
            op: BinOp::And,
            left,
            right,
        } => {
            collect_lt_loop_bounds(left, out);
            collect_lt_loop_bounds(right, out);
        }
        ExprKind::Binary {
            op: BinOp::Lt,
            left,
            right,
        } => {
            if let ExprKind::Ident(iv) = &left.kind {
                out.push((iv.clone(), (**right).clone(), expr.span));
            }
        }
        ExprKind::Binary {
            op: BinOp::Gt,
            left,
            right,
        } => {
            if let ExprKind::Ident(iv) = &right.kind {
                out.push((iv.clone(), (**left).clone(), expr.span));
            }
        }
        _ => {}
    }
}

/// Branch-sensitive L0 integer interval evaluator used by I4 interprocedural pure summary inference:
/// refines `if cond { t } else { e }` with branch-assumed environments so `clamp(x)` infers `[0, 100]`!
pub(super) fn eval_abs_int_branch_sensitive(env: &L0Env, expr: &Expr) -> AbsInt {
    match &expr.kind {
        ExprKind::If {
            cond,
            then_block,
            else_branch: Some(eb),
        } => {
            if then_block.stmts.is_empty() {
                if let Some(then_e) = &then_block.tail {
                    let mut then_env = env.clone();
                    then_env.assume_expr(cond, None);
                    let t_abs = eval_abs_int_branch_sensitive(&then_env, then_e);

                    let mut else_env = env.clone();
                    let neg_cond = Expr {
                        kind: ExprKind::Unary {
                            op: UnOp::Not,
                            expr: cond.clone(),
                        },
                        span: cond.span,
                     id: Default::default() };
                    else_env.assume_expr(&neg_cond, None);
                    let e_abs = eval_abs_int_branch_sensitive(&else_env, eb);
                    return t_abs.join(e_abs);
                }
            }
            env.eval_abs_int(expr, None)
        }
        ExprKind::Block(b) if b.stmts.is_empty() => {
            if let Some(t) = &b.tail {
                eval_abs_int_branch_sensitive(env, t)
            } else {
                AbsInt::unbounded()
            }
        }
        _ => env.eval_abs_int(expr, None),
    }
}

/// Removes `is_finite(...)` conjuncts from a float predicate once finiteness is already proved in L0,
/// so Z3's `Real` theory (where all reals are finite) can cleanly prove inequalities like `self > 0.0`.
pub(super) fn strip_is_finite_conjuncts(expr: &Expr) -> Option<Expr> {
    fn is_finite_call(e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Call { callee, args } => {
                (args.len() == 1 && matches!(&callee.kind, ExprKind::Ident(f) if f == "is_finite"))
                    || (args.is_empty()
                        && matches!(&callee.kind, ExprKind::Field { field, .. } if field == "is_finite"))
            }
            _ => false,
        }
    }
    match &expr.kind {
        _ if is_finite_call(expr) => Some(Expr { kind: ExprKind::Bool(true), span: expr.span , id: Default::default() }),
        ExprKind::Binary { op: BinOp::And, left, right } => {
            let l = strip_is_finite_conjuncts(left);
            let r = strip_is_finite_conjuncts(right);
            if is_finite_call(left) {
                return Some(r.unwrap_or_else(|| (**right).clone()));
            }
            if is_finite_call(right) {
                return Some(l.unwrap_or_else(|| (**left).clone()));
            }
            if l.is_some() || r.is_some() {
                Some(Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::And,
                        left: Box::new(l.unwrap_or_else(|| (**left).clone())),
                        right: Box::new(r.unwrap_or_else(|| (**right).clone())),
                    },
                    span: expr.span,
                 id: Default::default() })
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Inspects all mutations of `var_name` inside `blk`.
/// Sets `*found = Some(Some(mask_ident))` iff every assignment to `var_name` in `blk` has the
/// form `var_name = _ & mask_ident` (or `mask_ident & _`) with the same `mask_ident` and
/// `var_name` is never mutated via any other assignment or call.
pub(super) fn collect_masked_loop_var_updates(blk: &Block, var_name: &str, found: &mut Option<Option<String>>) {
    struct MaskedUpdateVisitor<'a> {
        var_name: &'a str,
        found: &'a mut Option<Option<String>>,
    }
    impl MaskedUpdateVisitor<'_> {
        fn invalidate(&mut self) {
            *self.found = Some(None);
        }
        fn record_mask(&mut self, mask: String) {
            match self.found {
                None => *self.found = Some(Some(mask)),
                Some(Some(prev)) if *prev == mask => {}
                _ => *self.found = Some(None),
            }
        }
    }
    impl<'ast> AstVisitor<'ast> for MaskedUpdateVisitor<'_> {
        fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
        fn visit_pattern(&mut self, _pat: &'ast Pattern) {}
        fn visit_expr(&mut self, e: &'ast Expr) {
            if matches!(self.found, Some(None)) {
                return;
            }
            if let ExprKind::Call { callee, args } = &e.kind {
                self.visit_expr(callee);
                for a in args {
                    if matches!(&a.value.kind, ExprKind::Ident(s) if s == self.var_name) {
                        self.invalidate();
                        return;
                    }
                    self.visit_expr(&a.value);
                }
                return;
            }
            walk_expr(self, e);
        }
        fn visit_stmt(&mut self, s: &'ast Stmt) {
            if matches!(self.found, Some(None)) {
                return;
            }
            match s {
                Stmt::Let { name, value, .. } => {
                    self.visit_expr(value);
                    if name == self.var_name {
                        self.invalidate();
                    }
                }
                Stmt::LetTuple { names, value, .. } => {
                    self.visit_expr(value);
                    if names.iter().any(|n| n == self.var_name) {
                        self.invalidate();
                    }
                }
                Stmt::LetRecord { fields, value, .. } => {
                    self.visit_expr(value);
                    if fields.iter().any(|(_, b, _)| b == self.var_name) {
                        self.invalidate();
                    }
                }
                Stmt::Assign { target, op, value, .. } => {
                    self.visit_expr(value);
                    if matches!(&target.kind, ExprKind::Ident(s) if s == self.var_name) {
                        if *op == AssignOp::Set {
                            if let ExprKind::Binary {
                                op: BinOp::BitAnd,
                                left,
                                right,
                            } = &value.kind
                            {
                                if let ExprKind::Ident(m) = &right.kind {
                                    self.record_mask(m.clone());
                                } else if let ExprKind::Ident(m) = &left.kind {
                                    self.record_mask(m.clone());
                                } else {
                                    self.invalidate();
                                }
                            } else {
                                self.invalidate();
                            }
                        } else if *op == AssignOp::BitAndSet {
                            if let ExprKind::Ident(m) = &value.kind {
                                self.record_mask(m.clone());
                            } else {
                                self.invalidate();
                            }
                        } else {
                            self.invalidate();
                        }
                    } else {
                        self.visit_expr(target);
                    }
                }
                Stmt::While { cond, body, .. } => {
                    self.visit_expr(cond);
                    self.visit_block(body);
                }
                Stmt::For { .. } => self.invalidate(),
                Stmt::Assert { cond, .. } => self.visit_expr(cond),
                Stmt::Break { .. } | Stmt::Continue { .. } => {}
                _ => walk_stmt(self, s),
            }
        }
    }
    MaskedUpdateVisitor { var_name, found }.visit_block(blk);
}

pub(super) fn assign_target_root_ident(expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::Ident(s) => Some(s.clone()),
        ExprKind::Field { target, .. }
        | ExprKind::TupleIndex { target, .. }
        | ExprKind::Index { target, .. } => assign_target_root_ident(target),
        _ => None,
    }
}

struct AssignedIdentsCollector<'a> {
    bound: BTreeSet<String>,
    out: &'a mut BTreeSet<String>,
}

impl<'ast> AstVisitor<'ast> for AssignedIdentsCollector<'_> {
    fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
    fn visit_pattern(&mut self, _pat: &'ast Pattern) {}

    fn visit_block(&mut self, blk: &'ast Block) {
        let saved = self.bound.clone();
        walk_block(self, blk);
        self.bound = saved;
    }

    fn visit_stmt(&mut self, s: &'ast Stmt) {
        match s {
            Stmt::Let { name, value, .. } => {
                self.visit_expr(value);
                self.bound.insert(name.clone());
            }
            Stmt::LetTuple { names, value, .. } => {
                self.visit_expr(value);
                self.bound.extend(names.iter().cloned());
            }
            Stmt::LetRecord { fields, value, .. } => {
                self.visit_expr(value);
                self.bound.extend(fields.iter().map(|(_, b, _)| b.clone()));
            }
            Stmt::Assign { target, .. } => {
                if let Some(root) = assign_target_root_ident(target)
                    && !self.bound.contains(&root)
                {
                    self.out.insert(root);
                }
                walk_stmt(self, s);
            }
            Stmt::For { binding, iter, step, body, .. } => {
                self.visit_expr(iter);
                if let Some(st) = step {
                    self.visit_expr(st);
                }
                let saved = self.bound.clone();
                match binding {
                    ForBinding::Ident(v) => {
                        self.bound.insert(v.clone());
                    }
                    ForBinding::Tuple(vs) => {
                        self.bound.extend(vs.iter().cloned());
                    }
                }
                self.visit_block(body);
                self.bound = saved;
            }
            Stmt::Phase { target, body, .. } => {
                if !self.bound.contains(target) {
                    self.out.insert(target.clone());
                }
                self.visit_block(body);
            }
            Stmt::While { cond, body, .. } => {
                self.visit_expr(cond);
                self.visit_block(body);
            }
            Stmt::Assert { cond, .. } => self.visit_expr(cond),
            _ => walk_stmt(self, s),
        }
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        if let ExprKind::Lambda { params, body, .. } = &expr.kind {
            let saved = self.bound.clone();
            self.bound.extend(params.iter().map(|p| p.name.clone()));
            self.visit_expr(body);
            self.bound = saved;
            return;
        }
        walk_expr(self, expr);
    }
}

pub(super) fn collect_assigned_idents_expr(expr: &Expr, bound: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    AssignedIdentsCollector {
        bound: bound.clone(),
        out,
    }
    .visit_expr(expr);
}

pub(super) fn collect_lambda_mutated_vars_block(blk: &Block, out: &mut BTreeSet<String>) {
    struct LambdaMutatedCollector<'a>(&'a mut BTreeSet<String>);
    impl<'ast> AstVisitor<'ast> for LambdaMutatedCollector<'_> {
        fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
        fn visit_pattern(&mut self, _pat: &'ast Pattern) {}
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if let ExprKind::Lambda { params, body, .. } = &expr.kind {
                let bound: BTreeSet<String> = params.iter().map(|p| p.name.clone()).collect();
                collect_assigned_idents_expr(body, &bound, self.0);
                return;
            }
            walk_expr(self, expr);
        }
    }
    LambdaMutatedCollector(out).visit_block(blk);
}
