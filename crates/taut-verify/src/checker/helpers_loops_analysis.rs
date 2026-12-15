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

        fn expr_can_shrink_list(
            this: &CheckerCtx,
            e: &Expr,
            xs: &str,
            is_non_shrinking_method: &impl Fn(&str) -> bool,
            is_self_push_rhs: &impl Fn(&str, &Expr) -> bool,
        ) -> bool {
            match &e.kind {
                ExprKind::Call { callee, args } => {
                    // Method call `xs.method(args...)`: only allow known read-only / non-shrinking methods.
                    if let ExprKind::Field { target, field } = &callee.kind
                        && matches!(&target.kind, ExprKind::Ident(v) if v == xs)
                    {
                        if !is_non_shrinking_method(field) {
                            return true;
                        }
                        return args.iter().any(|a| {
                            expr_can_shrink_list(
                                this,
                                &a.value,
                                xs,
                                is_non_shrinking_method,
                                is_self_push_rhs,
                            )
                        });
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
                            if matches!(&a.value.kind, ExprKind::Ident(v) if v == xs) {
                                if !known_safe_builtin {
                                    let may_be_inout = match this.defs.fn_overloads.get(fname) {
                                        Some(ov) => ov.iter().any(|f| {
                                            f.params.get(arg_idx).is_some_and(|p| p.is_inout)
                                        }),
                                        None => true,
                                    };
                                    if may_be_inout {
                                        return true;
                                    }
                                }
                            } else if expr_can_shrink_list(
                                this,
                                &a.value,
                                xs,
                                is_non_shrinking_method,
                                is_self_push_rhs,
                            ) {
                                return true;
                            }
                        }
                        return false;
                    }
                    expr_can_shrink_list(this, callee, xs, is_non_shrinking_method, is_self_push_rhs)
                        || args.iter().any(|a| {
                            matches!(&a.value.kind, ExprKind::Ident(v) if v == xs)
                                || expr_can_shrink_list(
                                    this,
                                    &a.value,
                                    xs,
                                    is_non_shrinking_method,
                                    is_self_push_rhs,
                                )
                        })
                }
                ExprKind::If {
                    cond,
                    then_block,
                    else_branch,
                } => {
                    expr_can_shrink_list(this, cond, xs, is_non_shrinking_method, is_self_push_rhs)
                        || block_can_shrink_list(
                            this,
                            then_block,
                            xs,
                            is_non_shrinking_method,
                            is_self_push_rhs,
                        )
                        || else_branch.as_deref().is_some_and(|eb| {
                            expr_can_shrink_list(
                                this,
                                eb,
                                xs,
                                is_non_shrinking_method,
                                is_self_push_rhs,
                            )
                        })
                }
                ExprKind::Match { scrutinee, arms } => {
                    expr_can_shrink_list(
                        this,
                        scrutinee,
                        xs,
                        is_non_shrinking_method,
                        is_self_push_rhs,
                    ) || arms.iter().any(|a| {
                        a.guard.as_ref().is_some_and(|g| {
                            expr_can_shrink_list(
                                this,
                                g,
                                xs,
                                is_non_shrinking_method,
                                is_self_push_rhs,
                            )
                        }) || expr_can_shrink_list(
                            this,
                            &a.body,
                            xs,
                            is_non_shrinking_method,
                            is_self_push_rhs,
                        )
                    })
                }
                ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
                    block_can_shrink_list(this, b, xs, is_non_shrinking_method, is_self_push_rhs)
                }
                ExprKind::Binary { left, right, .. }
                | ExprKind::Range {
                    start: left,
                    end: right,
                } => {
                    expr_can_shrink_list(this, left, xs, is_non_shrinking_method, is_self_push_rhs)
                        || expr_can_shrink_list(
                            this,
                            right,
                            xs,
                            is_non_shrinking_method,
                            is_self_push_rhs,
                        )
                }
                ExprKind::Unary { expr: inner, .. }
                | ExprKind::Cast { expr: inner, .. }
                | ExprKind::TryCast { expr: inner, .. }
                | ExprKind::Try(inner)
                | ExprKind::Await(inner)
                | ExprKind::ArrayRepeat { value: inner, .. }
                | ExprKind::GenericInst { expr: inner, .. }
                | ExprKind::Field { target: inner, .. }
                | ExprKind::TupleIndex { target: inner, .. } => expr_can_shrink_list(
                    this,
                    inner,
                    xs,
                    is_non_shrinking_method,
                    is_self_push_rhs,
                ),
                ExprKind::Index { target, index } => {
                    expr_can_shrink_list(this, target, xs, is_non_shrinking_method, is_self_push_rhs)
                        || expr_can_shrink_list(
                            this,
                            index,
                            xs,
                            is_non_shrinking_method,
                            is_self_push_rhs,
                        )
                }
                ExprKind::RecordLit { fields, .. } => fields.iter().any(|(_, v)| {
                    expr_can_shrink_list(this, v, xs, is_non_shrinking_method, is_self_push_rhs)
                }),
                ExprKind::RecordUpdate { base, fields, .. } => {
                    expr_can_shrink_list(this, base, xs, is_non_shrinking_method, is_self_push_rhs)
                        || fields.iter().any(|(_, v)| {
                            expr_can_shrink_list(
                                this,
                                v,
                                xs,
                                is_non_shrinking_method,
                                is_self_push_rhs,
                            )
                        })
                }
                ExprKind::List(es) | ExprKind::Tuple(es) => es.iter().any(|v| {
                    expr_can_shrink_list(this, v, xs, is_non_shrinking_method, is_self_push_rhs)
                }),
                ExprKind::Lambda { body, .. } => {
                    expr_can_shrink_list(this, body, xs, is_non_shrinking_method, is_self_push_rhs)
                }
                _ => false,
            }
        }

        fn stmt_can_shrink_list(
            this: &CheckerCtx,
            s: &Stmt,
            xs: &str,
            is_non_shrinking_method: &impl Fn(&str) -> bool,
            is_self_push_rhs: &impl Fn(&str, &Expr) -> bool,
        ) -> bool {
            match s {
                Stmt::Let { name, value, .. } => {
                    name == xs
                        || expr_can_shrink_list(
                            this,
                            value,
                            xs,
                            is_non_shrinking_method,
                            is_self_push_rhs,
                        )
                }
                Stmt::LetTuple { names, value, .. } => {
                    names.iter().any(|n| n == xs)
                        || expr_can_shrink_list(
                            this,
                            value,
                            xs,
                            is_non_shrinking_method,
                            is_self_push_rhs,
                        )
                }
                Stmt::LetRecord { fields, value, .. } => {
                    fields.iter().any(|(_, b, _)| b == xs)
                        || expr_can_shrink_list(
                            this,
                            value,
                            xs,
                            is_non_shrinking_method,
                            is_self_push_rhs,
                        )
                }
                Stmt::Assign {
                    target, op, value, ..
                } => {
                    if matches!(&target.kind, ExprKind::Ident(v) if v == xs) {
                        if *op != AssignOp::Set || !is_self_push_rhs(xs, value) {
                            return true;
                        }
                        if let ExprKind::Call { args, .. } = &value.kind {
                            return args.iter().skip(1).any(|a| {
                                expr_can_shrink_list(
                                    this,
                                    &a.value,
                                    xs,
                                    is_non_shrinking_method,
                                    is_self_push_rhs,
                                )
                            });
                        }
                        return true;
                    }
                    // In-place `xs[i] = v` preserves `len(xs)`!
                    expr_can_shrink_list(this, target, xs, is_non_shrinking_method, is_self_push_rhs)
                        || expr_can_shrink_list(
                            this,
                            value,
                            xs,
                            is_non_shrinking_method,
                            is_self_push_rhs,
                        )
                }
                Stmt::Expr { expr, .. } | Stmt::Assert { cond: expr, .. } => expr_can_shrink_list(
                    this,
                    expr,
                    xs,
                    is_non_shrinking_method,
                    is_self_push_rhs,
                ),
                Stmt::Return { value: Some(v), .. } => {
                    expr_can_shrink_list(this, v, xs, is_non_shrinking_method, is_self_push_rhs)
                }
                Stmt::While { cond, body, .. } => {
                    expr_can_shrink_list(this, cond, xs, is_non_shrinking_method, is_self_push_rhs)
                        || block_can_shrink_list(
                            this,
                            body,
                            xs,
                            is_non_shrinking_method,
                            is_self_push_rhs,
                        )
                }
                Stmt::For { iter, body, .. } => {
                    expr_can_shrink_list(this, iter, xs, is_non_shrinking_method, is_self_push_rhs)
                        || block_can_shrink_list(
                            this,
                            body,
                            xs,
                            is_non_shrinking_method,
                            is_self_push_rhs,
                        )
                }
                Stmt::Phase { target, body, .. } => {
                    target == xs
                        || block_can_shrink_list(
                            this,
                            body,
                            xs,
                            is_non_shrinking_method,
                            is_self_push_rhs,
                        )
                }
                Stmt::Defer { body, .. } => {
                    block_can_shrink_list(this, body, xs, is_non_shrinking_method, is_self_push_rhs)
                }
                _ => false,
            }
        }

        fn block_can_shrink_list(
            this: &CheckerCtx,
            blk: &Block,
            xs: &str,
            is_non_shrinking_method: &impl Fn(&str) -> bool,
            is_self_push_rhs: &impl Fn(&str, &Expr) -> bool,
        ) -> bool {
            blk.stmts.iter().any(|st| {
                stmt_can_shrink_list(this, st, xs, is_non_shrinking_method, is_self_push_rhs)
            }) || blk.tail.as_deref().is_some_and(|t| {
                expr_can_shrink_list(this, t, xs, is_non_shrinking_method, is_self_push_rhs)
            })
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
            if cond_opt.is_some_and(|c| {
                expr_can_shrink_list(self, c, xs, &is_non_shrinking_method, &is_self_push_rhs)
            }) {
                continue;
            }
            if block_can_shrink_list(self, body, xs, &is_non_shrinking_method, &is_self_push_rhs) {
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
        fn subst_ident(e: &Expr, name: &str, repl: &Expr) -> Expr {
            match &e.kind {
                ExprKind::Ident(id) if id == name => repl.clone(),
                ExprKind::Binary { op, left, right } => Expr {
                    kind: ExprKind::Binary {
                        op: *op,
                        left: Box::new(subst_ident(left, name, repl)),
                        right: Box::new(subst_ident(right, name, repl)),
                    },
                    span: e.span,
                    id: Default::default(),
                },
                _ => e.clone(),
            }
        }
        for inv in raw_invs {
            out.push(subst_ident(&inv, synth_iv, end_expr));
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
        match &expr.kind {
            ExprKind::Call { callee, args } => {
                if let ExprKind::Ident(fnm) = &callee.kind {
                    if let Some(fd) = self.defs.all_fns.get(fnm) {
                        for (i, a) in args.iter().enumerate() {
                            if fd.params.get(i).is_some_and(|p| p.is_inout)
                                && matches!(&a.value.kind, ExprKind::Ident(v) if v == iv)
                            {
                                return true;
                            }
                        }
                    }
                }
                self.expr_mutates_via_inout(callee, iv)
                    || args.iter().any(|a| self.expr_mutates_via_inout(&a.value, iv))
            }
            ExprKind::Binary { left, right, .. } => {
                self.expr_mutates_via_inout(left, iv) || self.expr_mutates_via_inout(right, iv)
            }
            ExprKind::Unary { expr: e, .. }
            | ExprKind::Try(e)
            | ExprKind::Await(e)
            | ExprKind::Cast { expr: e, .. }
            | ExprKind::TryCast { expr: e, .. }
            | ExprKind::Field { target: e, .. }
            | ExprKind::TupleIndex { target: e, .. } => self.expr_mutates_via_inout(e, iv),
            ExprKind::Index { target, index } => {
                self.expr_mutates_via_inout(target, iv) || self.expr_mutates_via_inout(index, iv)
            }
            ExprKind::List(es) | ExprKind::Tuple(es) => {
                es.iter().any(|e| self.expr_mutates_via_inout(e, iv))
            }
            ExprKind::RecordLit { fields, .. } => {
                fields.iter().any(|(_, e)| self.expr_mutates_via_inout(e, iv))
            }
            _ => false,
        }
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
        matches!(
            &e.kind,
            ExprKind::Call { callee, args }
                if args.len() == 1
                    && matches!(&callee.kind, ExprKind::Ident(f) if f == "is_finite")
        )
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
    fn invalidate(found: &mut Option<Option<String>>) {
        *found = Some(None);
    }
    fn record_mask(found: &mut Option<Option<String>>, mask: String) {
        match found {
            None => *found = Some(Some(mask)),
            Some(Some(prev)) if *prev == mask => {}
            _ => *found = Some(None),
        }
    }
    fn visit_expr(e: &Expr, var_name: &str, found: &mut Option<Option<String>>) {
        if matches!(found, Some(None)) {
            return;
        }
        match &e.kind {
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                visit_expr(cond, var_name, found);
                collect_masked_loop_var_updates(then_block, var_name, found);
                if let Some(eb) = else_branch {
                    visit_expr(eb, var_name, found);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                visit_expr(scrutinee, var_name, found);
                for a in arms {
                    if let Some(g) = &a.guard {
                        visit_expr(g, var_name, found);
                    }
                    visit_expr(&a.body, var_name, found);
                }
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
                collect_masked_loop_var_updates(b, var_name, found);
            }
            ExprKind::Call { callee, args } => {
                visit_expr(callee, var_name, found);
                for a in args {
                    if matches!(&a.value.kind, ExprKind::Ident(s) if s == var_name) {
                        invalidate(found);
                        return;
                    }
                    visit_expr(&a.value, var_name, found);
                }
            }
            ExprKind::Binary { left, right, .. }
            | ExprKind::Index {
                target: left,
                index: right,
            } => {
                visit_expr(left, var_name, found);
                visit_expr(right, var_name, found);
            }
            ExprKind::Unary { expr: inner, .. }
            | ExprKind::Field { target: inner, .. }
            | ExprKind::TupleIndex { target: inner, .. }
            | ExprKind::Cast { expr: inner, .. } => visit_expr(inner, var_name, found),
            ExprKind::List(es) | ExprKind::Tuple(es) => {
                for x in es {
                    visit_expr(x, var_name, found);
                }
            }
            ExprKind::RecordLit { fields, .. } => {
                for (_, x) in fields {
                    visit_expr(x, var_name, found);
                }
            }
            _ => {}
        }
    }
    for s in &blk.stmts {
        if matches!(found, Some(None)) {
            return;
        }
        match s {
            Stmt::Let { name, value, .. } => {
                visit_expr(value, var_name, found);
                if name == var_name {
                    invalidate(found);
                    return;
                }
            }
            Stmt::LetTuple { names, value, .. } => {
                visit_expr(value, var_name, found);
                if names.iter().any(|n| n == var_name) {
                    invalidate(found);
                    return;
                }
            }
            Stmt::LetRecord { fields, value, .. } => {
                visit_expr(value, var_name, found);
                if fields.iter().any(|(_, b, _)| b == var_name) {
                    invalidate(found);
                    return;
                }
            }
            Stmt::Assign {
                target, op, value, ..
            } => {
                visit_expr(value, var_name, found);
                if matches!(&target.kind, ExprKind::Ident(s) if s == var_name) {
                    if *op == AssignOp::Set {
                        if let ExprKind::Binary {
                            op: BinOp::BitAnd,
                            left,
                            right,
                        } = &value.kind
                        {
                            if let ExprKind::Ident(m) = &right.kind {
                                record_mask(found, m.clone());
                            } else if let ExprKind::Ident(m) = &left.kind {
                                record_mask(found, m.clone());
                            } else {
                                invalidate(found);
                            }
                        } else {
                            invalidate(found);
                        }
                    } else if *op == AssignOp::BitAndSet {
                        if let ExprKind::Ident(m) = &value.kind {
                            record_mask(found, m.clone());
                        } else {
                            invalidate(found);
                        }
                    } else {
                        invalidate(found);
                    }
                } else {
                    visit_expr(target, var_name, found);
                }
            }
            Stmt::While { cond, body, .. } => {
                visit_expr(cond, var_name, found);
                collect_masked_loop_var_updates(body, var_name, found);
            }
            Stmt::For { .. } => {
                invalidate(found);
                return;
            }
            Stmt::Phase { body, .. }
            | Stmt::Defer { body, .. }
            | Stmt::Ghost { body, .. } => {
                collect_masked_loop_var_updates(body, var_name, found);
            }
            Stmt::Return { value: Some(e), .. }
            | Stmt::Assert { cond: e, .. }
            | Stmt::Expr { expr: e, .. } => visit_expr(e, var_name, found),
            Stmt::Return { value: None, .. } | Stmt::Break { .. } | Stmt::Continue { .. } => {}
        }
    }
    if let Some(t) = &blk.tail {
        visit_expr(t, var_name, found);
    }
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

pub(super) fn collect_assigned_idents_block(blk: &Block, local_bound: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    let mut bound = local_bound.clone();
    for s in &blk.stmts {
        match s {
            Stmt::Let { name, value, .. } => {
                collect_assigned_idents_expr(value, &bound, out);
                bound.insert(name.clone());
            }
            Stmt::LetTuple { names, value, .. } => {
                collect_assigned_idents_expr(value, &bound, out);
                for n in names {
                    bound.insert(n.clone());
                }
            }
            Stmt::LetRecord { fields, value, .. } => {
                collect_assigned_idents_expr(value, &bound, out);
                for (_, b, _) in fields {
                    bound.insert(b.clone());
                }
            }
            Stmt::Assign { target, value, .. } => {
                if let Some(root) = assign_target_root_ident(target) {
                    if !bound.contains(&root) {
                        out.insert(root);
                    }
                }
                collect_assigned_idents_expr(target, &bound, out);
                collect_assigned_idents_expr(value, &bound, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_assigned_idents_expr(cond, &bound, out);
                collect_assigned_idents_block(body, &bound, out);
            }
            Stmt::For { binding, iter, body, .. } => {
                collect_assigned_idents_expr(iter, &bound, out);
                let mut fb = bound.clone();
                match binding {
                    ForBinding::Ident(v) => { fb.insert(v.clone()); }
                    ForBinding::Tuple(vs) => { for v in vs { fb.insert(v.clone()); } }
                }
                collect_assigned_idents_block(body, &fb, out);
            }
            Stmt::Phase { target, body, .. } => {
                if !bound.contains(target) {
                    out.insert(target.clone());
                }
                collect_assigned_idents_block(body, &bound, out);
            }
            Stmt::Defer { body, .. } | Stmt::Ghost { body, .. } => {
                collect_assigned_idents_block(body, &bound, out);
            }
            Stmt::Return { value: Some(e), .. }
            | Stmt::Assert { cond: e, .. }
            | Stmt::Expr { expr: e, .. } => collect_assigned_idents_expr(e, &bound, out),
            Stmt::Return { value: None, .. } | Stmt::Break { .. } | Stmt::Continue { .. } => {}
        }
    }
    if let Some(t) = &blk.tail {
        collect_assigned_idents_expr(t, &bound, out);
    }
}

pub(super) fn collect_assigned_idents_expr(expr: &Expr, bound: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    match &expr.kind {
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
            collect_assigned_idents_block(b, bound, out);
        }
        ExprKind::If { cond, then_block, else_branch } => {
            collect_assigned_idents_expr(cond, bound, out);
            collect_assigned_idents_block(then_block, bound, out);
            if let Some(eb) = else_branch {
                collect_assigned_idents_expr(eb, bound, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_assigned_idents_expr(scrutinee, bound, out);
            for a in arms {
                if let Some(g) = &a.guard {
                    collect_assigned_idents_expr(g, bound, out);
                }
                collect_assigned_idents_expr(&a.body, bound, out);
            }
        }
        ExprKind::Lambda { params, body, .. } => {
            let mut lb = bound.clone();
            for p in params {
                lb.insert(p.name.clone());
            }
            collect_assigned_idents_expr(body, &lb, out);
        }
        ExprKind::Binary { left, right, .. } | ExprKind::Range { start: left, end: right } => {
            collect_assigned_idents_expr(left, bound, out);
            collect_assigned_idents_expr(right, bound, out);
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Await(e)
        | ExprKind::Old(e)
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::GenericInst { expr: e, .. }
        | ExprKind::ArrayRepeat { value: e, .. } => collect_assigned_idents_expr(e, bound, out),
        ExprKind::Index { target, index } => {
            collect_assigned_idents_expr(target, bound, out);
            collect_assigned_idents_expr(index, bound, out);
        }
        ExprKind::Call { callee, args } => {
            collect_assigned_idents_expr(callee, bound, out);
            for a in args {
                collect_assigned_idents_expr(&a.value, bound, out);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                collect_assigned_idents_expr(v, bound, out);
            }
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => {
            for e in es {
                collect_assigned_idents_expr(e, bound, out);
            }
        }
        _ => {}
    }
}

pub(super) fn collect_lambda_mutated_vars_block(blk: &Block, out: &mut BTreeSet<String>) {
    for s in &blk.stmts {
        match s {
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::LetRecord { value, .. } => {
                collect_lambda_mutated_vars_expr(value, out);
            }
            Stmt::Assign { target, value, .. } => {
                collect_lambda_mutated_vars_expr(target, out);
                collect_lambda_mutated_vars_expr(value, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_lambda_mutated_vars_expr(cond, out);
                collect_lambda_mutated_vars_block(body, out);
            }
            Stmt::For { iter, body, .. } => {
                collect_lambda_mutated_vars_expr(iter, out);
                collect_lambda_mutated_vars_block(body, out);
            }
            Stmt::Phase { body, .. }
            | Stmt::Defer { body, .. }
            | Stmt::Ghost { body, .. } => {
                collect_lambda_mutated_vars_block(body, out);
            }
            Stmt::Return { value: Some(e), .. }
            | Stmt::Assert { cond: e, .. }
            | Stmt::Expr { expr: e, .. } => collect_lambda_mutated_vars_expr(e, out),
            _ => {}
        }
    }
    if let Some(t) = &blk.tail {
        collect_lambda_mutated_vars_expr(t, out);
    }
}

pub(super) fn collect_lambda_mutated_vars_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match &expr.kind {
        ExprKind::Lambda { params, body, .. } => {
            let bound: BTreeSet<String> = params.iter().map(|p| p.name.clone()).collect();
            collect_assigned_idents_expr(body, &bound, out);
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
            collect_lambda_mutated_vars_block(b, out);
        }
        ExprKind::If { cond, then_block, else_branch } => {
            collect_lambda_mutated_vars_expr(cond, out);
            collect_lambda_mutated_vars_block(then_block, out);
            if let Some(eb) = else_branch {
                collect_lambda_mutated_vars_expr(eb, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_lambda_mutated_vars_expr(scrutinee, out);
            for a in arms {
                if let Some(g) = &a.guard {
                    collect_lambda_mutated_vars_expr(g, out);
                }
                collect_lambda_mutated_vars_expr(&a.body, out);
            }
        }
        ExprKind::Binary { left, right, .. } | ExprKind::Range { start: left, end: right } => {
            collect_lambda_mutated_vars_expr(left, out);
            collect_lambda_mutated_vars_expr(right, out);
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Await(e)
        | ExprKind::Old(e)
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::GenericInst { expr: e, .. }
        | ExprKind::ArrayRepeat { value: e, .. } => collect_lambda_mutated_vars_expr(e, out),
        ExprKind::Index { target, index } => {
            collect_lambda_mutated_vars_expr(target, out);
            collect_lambda_mutated_vars_expr(index, out);
        }
        ExprKind::Call { callee, args } => {
            collect_lambda_mutated_vars_expr(callee, out);
            for a in args {
                collect_lambda_mutated_vars_expr(&a.value, out);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                collect_lambda_mutated_vars_expr(v, out);
            }
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => {
            for e in es {
                collect_lambda_mutated_vars_expr(e, out);
            }
        }
        _ => {}
    }
}
