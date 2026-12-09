use super::*;

impl CheckerCtx {
    /// Soundly synthesizes canonical counting loop invariants (`0 <= i`, `i <= bound`)
    /// for loops like `var i = 0; while i < bound { ...; i += 1 }` when `i` is only incremented
    /// once per iteration by `+ 1` and never mutated via `inout`.
    pub(super) fn synthesize_canonical_loop_invariants(
        &self,
        cond: &Expr,
        body: &Block,
        mutated: &BTreeSet<String>,
        pre_env: &L0Env,
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> Vec<Expr> {
        let mut out = Vec::new();
        let mut pairs: Vec<(String, Expr, Span)> = Vec::new();
        collect_lt_loop_bounds(cond, &mut pairs);
        for (iv, bound_expr, sp) in pairs {
            if !mutated.contains(&iv) {
                continue;
            }
            if mutated.iter().any(|m| expr_mentions_ident(&bound_expr, m)) {
                continue;
            }
            let Some((inc_count, max_step)) = self.analyze_loop_counter_updates(body, &iv) else {
                continue;
            };
            if inc_count == 0 {
                continue;
            }
            let iv_expr = Expr {
                kind: ExprKind::Ident(iv.clone()),
                span: sp,
             id: Default::default() };
            let init_abs = pre_env.eval_abs_int(&iv_expr, None);
            if init_abs.interval.min >= 0 && inc_count == 1 && max_step == 1 {
                out.push(Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Ge,
                        left: Box::new(iv_expr.clone()),
                        right: Box::new(Expr {
                            kind: ExprKind::Int(0),
                            span: sp,
                         id: Default::default() }),
                    },
                    span: sp,
                 id: Default::default() });
                let le_bound = Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Le,
                        left: Box::new(iv_expr.clone()),
                        right: Box::new(bound_expr),
                    },
                    span: sp,
                 id: Default::default() };
                if pre_env.check_predicate(&le_bound, None) == L0Result::Proved {
                    out.push(le_bound);
                }
                // H3 Auto-Invariant Synthesis for Accumulators:
                // For `var sum = s0; while i < bound { sum = sum + xs[i]; i += 1 }` where `xs` has
                // refined element bounds `[lo, hi]` (e.g. `List[Percentage]` -> `[0, 100]`), soundly
                // synthesize `s0 + lo * i <= sum` and `sum <= s0 + hi * i`!
                self.synthesize_accumulator_invariants(body, &iv, mutated, pre_env, sp, &mut out);
                // Sound Lockstep Push-Length Auto-Invariant:
                // For `var xs = []; var i = 0; while i < n { ...; xs = push(xs, v); i += 1 }` with no
                // early loop exit and a single unconditional `xs = push(xs, _)` per iteration, soundly
                // synthesize `len(xs) == i` (or `len(xs) == i + (l0 - i0)`), enabling full post-loop
                // bounds-check elimination on `xs[j]` for `j < n`!
                self.synthesize_push_length_invariants(body, &iv, pre_env, var_types, sp, &mut out);
            }
        }
        // Masked ring-buffer / hash-probe loop invariant synthesis:
        // If every mutation of `v` inside `body` has the form `v = _ & mask` (with `mask`
        // unmodified in `body` and `mask >= 0` on entry) and `0 <= v <= mask` already holds on
        // entry, then `0 <= v && v <= mask` is a sound inductive loop invariant!
        for v in mutated {
            let mut found_mask: Option<Option<String>> = None;
            collect_masked_loop_var_updates(body, v, &mut found_mask);
            let Some(Some(mask_var)) = found_mask else {
                continue;
            };
            if mutated.contains(&mask_var) || mask_var == *v {
                continue;
            }
            let sp = cond.span;
            let v_expr = Expr {
                kind: ExprKind::Ident(v.clone()),
                span: sp,
             id: Default::default() };
            let m_expr = Expr {
                kind: ExprKind::Ident(mask_var.clone()),
                span: sp,
             id: Default::default() };
            let m_ge0 = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Ge,
                    left: Box::new(m_expr.clone()),
                    right: Box::new(Expr { kind: ExprKind::Int(0), span: sp , id: Default::default() }),
                },
                span: sp,
             id: Default::default() };
            let v_ge0 = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Ge,
                    left: Box::new(v_expr.clone()),
                    right: Box::new(Expr { kind: ExprKind::Int(0), span: sp , id: Default::default() }),
                },
                span: sp,
             id: Default::default() };
            let v_le_m = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Le,
                    left: Box::new(v_expr),
                    right: Box::new(m_expr),
                },
                span: sp,
             id: Default::default() };
            if pre_env.check_predicate(&m_ge0, None) == L0Result::Proved
                && pre_env.check_predicate(&v_ge0, None) == L0Result::Proved
                && pre_env.check_predicate(&v_le_m, None) == L0Result::Proved
            {
                out.push(v_ge0);
                out.push(v_le_m);
            }
        }
        // Monotonic non-negative step loop invariant synthesis:
        // For any mutated variable `v` starting at `v >= lo >= 0` whose ONLY updates inside `body`
        // are `v += step` (or `v = v + step`) with loop-invariant non-negative `step >= 0` and no
        // `inout` escape, soundly synthesize `v >= lo` (e.g. `var p = 2; while p*p <= limit { ...; p += 1 }`
        // -> `p >= 2`, and `var m = p*p; while m <= limit { flags[m] = 0; m += p }` -> `m >= 0`)!
        self.synthesize_monotonic_step_invariants(body, mutated, pre_env, cond.span, &mut out);
        // Monotonic countdown loop invariant synthesis (zero-annotation reverse loops):
        // For any mutated variable `v` whose ONLY updates inside `body` are `v -= step` (or
        // `v = v - step`) with loop-invariant non-negative `step >= 0` and no `inout` escape,
        // soundly preserve every entry upper bound (`v <= hi`, `v < n`, `v < len(xs)`, `v <= len(xs)`).
        self.synthesize_monotonic_dec_invariants(body, mutated, pre_env, cond.span, &mut out);
        // Bounded CHC / Relational Conservation & Difference Loop Invariant Synthesis:
        // Automatically discovers pairwise conservation laws (`a + b == C`, `a + b == total`,
        // `a - b == C`) across straight-line and `if/else` loop bodies with zero annotations!
        self.synthesize_relational_conservation_invariants(body, mutated, pre_env, cond.span, &mut out);
        out
    }

    fn synthesize_monotonic_step_invariants(
        &self,
        body: &Block,
        mutated: &BTreeSet<String>,
        pre_env: &L0Env,
        sp: Span,
        out: &mut Vec<Expr>,
    ) {
        fn check_block_monotonic(
            blk: &Block,
            v: &str,
            mutated: &BTreeSet<String>,
            pre_env: &L0Env,
            saw_inc: &mut bool,
        ) -> bool {
            for s in &blk.stmts {
                match s {
                    Stmt::Assign { target, op, value, .. } => {
                        if let ExprKind::Ident(lhs) = &target.kind {
                            if lhs == v {
                                match op {
                                    AssignOp::AddSet => {
                                        if mutated.iter().any(|m| expr_mentions_ident(value, m)) {
                                            return false;
                                        }
                                        if pre_env.eval_abs_int(value, None).interval.min < 0 {
                                            return false;
                                        }
                                        *saw_inc = true;
                                    }
                                    AssignOp::Set => {
                                        if let ExprKind::Binary { op: BinOp::Add, left, right } = &value.kind {
                                            let step = if matches!(&left.kind, ExprKind::Ident(s) if s == v) {
                                                Some(right.as_ref())
                                            } else if matches!(&right.kind, ExprKind::Ident(s) if s == v) {
                                                Some(left.as_ref())
                                            } else {
                                                None
                                            };
                                            let Some(step_expr) = step else { return false };
                                            if mutated.iter().any(|m| expr_mentions_ident(step_expr, m)) {
                                                return false;
                                            }
                                            if pre_env.eval_abs_int(step_expr, None).interval.min < 0 {
                                                return false;
                                            }
                                            *saw_inc = true;
                                        } else {
                                            return false;
                                        }
                                    }
                                    _ => return false,
                                }
                            }
                        }
                        if !check_expr_no_escape_v(value, v, mutated, pre_env, saw_inc) {
                            return false;
                        }
                    }
                    Stmt::Let { value, .. } => {
                        if !check_expr_no_escape_v(value, v, mutated, pre_env, saw_inc) {
                            return false;
                        }
                    }
                    Stmt::Expr { expr, .. } => {
                        if !check_expr_no_escape_v(expr, v, mutated, pre_env, saw_inc) {
                            return false;
                        }
                    }
                    Stmt::While { cond, body: wb, .. } => {
                        if !check_expr_no_escape_v(cond, v, mutated, pre_env, saw_inc)
                            || !check_block_monotonic(wb, v, mutated, pre_env, saw_inc)
                        {
                            return false;
                        }
                    }
                    Stmt::For { iter, body: fb, .. } => {
                        if !check_expr_no_escape_v(iter, v, mutated, pre_env, saw_inc)
                            || !check_block_monotonic(fb, v, mutated, pre_env, saw_inc)
                        {
                            return false;
                        }
                    }
                    Stmt::Mutate { target, body: mb, .. } => {
                        if target == v || !check_block_monotonic(mb, v, mutated, pre_env, saw_inc) {
                            return false;
                        }
                    }
                    Stmt::Phase { body: pb, .. } => {
                        if !check_block_monotonic(pb, v, mutated, pre_env, saw_inc) {
                            return false;
                        }
                    }
                    Stmt::Return { value: Some(e), .. } => {
                        if !check_expr_no_escape_v(e, v, mutated, pre_env, saw_inc) {
                            return false;
                        }
                    }
                    _ => {}
                }
            }
            if let Some(tail) = &blk.tail {
                if !check_expr_no_escape_v(tail, v, mutated, pre_env, saw_inc) {
                    return false;
                }
            }
            true
        }

        fn check_expr_no_escape_v(
            e: &Expr,
            v: &str,
            mutated: &BTreeSet<String>,
            pre_env: &L0Env,
            saw_inc: &mut bool,
        ) -> bool {
            match &e.kind {
                ExprKind::If { cond, then_block, else_branch } => {
                    check_expr_no_escape_v(cond, v, mutated, pre_env, saw_inc)
                        && check_block_monotonic(then_block, v, mutated, pre_env, saw_inc)
                        && else_branch
                            .as_deref()
                            .is_none_or(|eb| check_expr_no_escape_v(eb, v, mutated, pre_env, saw_inc))
                }
                ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
                    check_block_monotonic(b, v, mutated, pre_env, saw_inc)
                }
                ExprKind::Match { scrutinee, arms } => {
                    check_expr_no_escape_v(scrutinee, v, mutated, pre_env, saw_inc)
                        && arms
                            .iter()
                            .all(|a| check_expr_no_escape_v(&a.body, v, mutated, pre_env, saw_inc))
                }
                ExprKind::Call { callee, args } => {
                    // Reject if `v` could be passed directly as an `inout` argument to a callee.
                    if args.iter().any(|a| matches!(&a.value.kind, ExprKind::Ident(s) if s == v)) {
                        // Safe for pure read-only builtins (`len`, `print`, etc.), conservative reject otherwise.
                        let safe_builtin = matches!(
                            &callee.kind,
                            ExprKind::Ident(fnm)
                                if matches!(fnm.as_str(), "len" | "print" | "wrapping_add" | "wrapping_sub" | "wrapping_mul")
                        );
                        if !safe_builtin {
                            return false;
                        }
                    }
                    check_expr_no_escape_v(callee, v, mutated, pre_env, saw_inc)
                        && args
                            .iter()
                            .all(|a| check_expr_no_escape_v(&a.value, v, mutated, pre_env, saw_inc))
                }
                _ => true,
            }
        }

        for v in mutated {
            if v.contains('.') || v.starts_with("__") {
                continue;
            }
            let v_expr = Expr {
                kind: ExprKind::Ident(v.clone()),
                span: sp,
             id: Default::default() };
            let init_min = pre_env.eval_abs_int(&v_expr, None).interval.min;
            if !(0..=(i64::MAX as i128)).contains(&init_min) {
                continue;
            }
            let mut saw_inc = false;
            if !check_block_monotonic(body, v, mutated, pre_env, &mut saw_inc) || !saw_inc {
                continue;
            }
            let lo = init_min as i64;
            let inv_ge = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Ge,
                    left: Box::new(v_expr),
                    right: Box::new(Expr { kind: ExprKind::Int(lo), span: sp , id: Default::default() }),
                },
                span: sp,
             id: Default::default() };
            out.push(inv_ge);
        }
    }

    fn synthesize_monotonic_dec_invariants(
        &self,
        body: &Block,
        mutated: &BTreeSet<String>,
        pre_env: &L0Env,
        sp: Span,
        out: &mut Vec<Expr>,
    ) {
        fn check_block_dec(
            blk: &Block,
            v: &str,
            mutated: &BTreeSet<String>,
            pre_env: &L0Env,
            saw_dec: &mut bool,
        ) -> bool {
            for s in &blk.stmts {
                match s {
                    Stmt::Assign { target, op, value, .. } => {
                        if let ExprKind::Ident(lhs) = &target.kind {
                            if lhs == v {
                                match op {
                                    AssignOp::SubSet => {
                                        if mutated.iter().any(|m| expr_mentions_ident(value, m)) {
                                            return false;
                                        }
                                        if pre_env.eval_abs_int(value, None).interval.min < 0 {
                                            return false;
                                        }
                                        *saw_dec = true;
                                    }
                                    AssignOp::Set => {
                                        if let ExprKind::Binary { op: BinOp::Sub, left, right } = &value.kind {
                                            if !matches!(&left.kind, ExprKind::Ident(s) if s == v) {
                                                return false;
                                            }
                                            if mutated.iter().any(|m| expr_mentions_ident(right, m)) {
                                                return false;
                                            }
                                            if pre_env.eval_abs_int(right, None).interval.min < 0 {
                                                return false;
                                            }
                                            *saw_dec = true;
                                        } else {
                                            return false;
                                        }
                                    }
                                    _ => return false,
                                }
                            }
                        }
                        if !check_expr_no_escape_dec(value, v, mutated, pre_env, saw_dec) {
                            return false;
                        }
                    }
                    Stmt::Let { value, .. } => {
                        if !check_expr_no_escape_dec(value, v, mutated, pre_env, saw_dec) {
                            return false;
                        }
                    }
                    Stmt::Expr { expr, .. } => {
                        if !check_expr_no_escape_dec(expr, v, mutated, pre_env, saw_dec) {
                            return false;
                        }
                    }
                    Stmt::While { cond, body: wb, .. } => {
                        if !check_expr_no_escape_dec(cond, v, mutated, pre_env, saw_dec)
                            || !check_block_dec(wb, v, mutated, pre_env, saw_dec)
                        {
                            return false;
                        }
                    }
                    Stmt::For { iter, body: fb, .. } => {
                        if !check_expr_no_escape_dec(iter, v, mutated, pre_env, saw_dec)
                            || !check_block_dec(fb, v, mutated, pre_env, saw_dec)
                        {
                            return false;
                        }
                    }
                    Stmt::Mutate { target, body: mb, .. } => {
                        if target == v || !check_block_dec(mb, v, mutated, pre_env, saw_dec) {
                            return false;
                        }
                    }
                    Stmt::Phase { body: pb, .. } => {
                        if !check_block_dec(pb, v, mutated, pre_env, saw_dec) {
                            return false;
                        }
                    }
                    Stmt::Return { value: Some(e), .. } => {
                        if !check_expr_no_escape_dec(e, v, mutated, pre_env, saw_dec) {
                            return false;
                        }
                    }
                    _ => {}
                }
            }
            if let Some(tail) = &blk.tail {
                if !check_expr_no_escape_dec(tail, v, mutated, pre_env, saw_dec) {
                    return false;
                }
            }
            true
        }

        fn check_expr_no_escape_dec(
            e: &Expr,
            v: &str,
            mutated: &BTreeSet<String>,
            pre_env: &L0Env,
            saw_dec: &mut bool,
        ) -> bool {
            match &e.kind {
                ExprKind::If { cond, then_block, else_branch } => {
                    check_expr_no_escape_dec(cond, v, mutated, pre_env, saw_dec)
                        && check_block_dec(then_block, v, mutated, pre_env, saw_dec)
                        && else_branch
                            .as_deref()
                            .is_none_or(|eb| check_expr_no_escape_dec(eb, v, mutated, pre_env, saw_dec))
                }
                ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
                    check_block_dec(b, v, mutated, pre_env, saw_dec)
                }
                ExprKind::Match { scrutinee, arms } => {
                    check_expr_no_escape_dec(scrutinee, v, mutated, pre_env, saw_dec)
                        && arms
                            .iter()
                            .all(|a| check_expr_no_escape_dec(&a.body, v, mutated, pre_env, saw_dec))
                }
                ExprKind::Call { callee, args } => {
                    if args.iter().any(|a| matches!(&a.value.kind, ExprKind::Ident(s) if s == v)) {
                        let safe_builtin = matches!(
                            &callee.kind,
                            ExprKind::Ident(fnm)
                                if matches!(fnm.as_str(), "len" | "print" | "wrapping_add" | "wrapping_sub" | "wrapping_mul")
                        );
                        if !safe_builtin {
                            return false;
                        }
                    }
                    check_expr_no_escape_dec(callee, v, mutated, pre_env, saw_dec)
                        && args
                            .iter()
                            .all(|a| check_expr_no_escape_dec(&a.value, v, mutated, pre_env, saw_dec))
                }
                _ => true,
            }
        }

        for v in mutated {
            if v.contains('.') || v.starts_with("__") {
                continue;
            }
            let mut saw_dec = false;
            if !check_block_dec(body, v, mutated, pre_env, &mut saw_dec) || !saw_dec {
                continue;
            }
            let v_expr = Expr {
                kind: ExprKind::Ident(v.clone()),
                span: sp,
             id: Default::default() };
            let init_max = pre_env.eval_abs_int(&v_expr, None).interval.max;
            if (i64::MIN as i128..=i64::MAX as i128).contains(&init_max) && init_max < i64::MAX as i128 {
                out.push(Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Le,
                        left: Box::new(v_expr.clone()),
                        right: Box::new(Expr { kind: ExprKind::Int(init_max as i64), span: sp , id: Default::default() }),
                    },
                    span: sp,
                 id: Default::default() });
            }
            for ((a, b), &d) in &pre_env.diffs {
                if a != v || d > 0 {
                    continue;
                }
                let upper_opt: Option<Expr> = if let Some(arr) = b.strip_prefix("__len__") {
                    if !arr.contains("__") && !mutated.contains(arr) {
                        Some(Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr { kind: ExprKind::Ident("len".into()), span: sp , id: Default::default() }),
                                args: vec![CallArg {
                                    name: None,
                                    value: Expr { kind: ExprKind::Ident(arr.to_string()), span: sp , id: Default::default() },
                                }],
                            },
                            span: sp,
                         id: Default::default() })
                    } else {
                        None
                    }
                } else if !b.starts_with("__") && !b.contains('.') && !mutated.contains(b) {
                    Some(Expr { kind: ExprKind::Ident(b.clone()), span: sp , id: Default::default() })
                } else {
                    None
                };
                if let Some(ub) = upper_opt {
                    let inv = if d == 0 {
                        Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Le,
                                left: Box::new(v_expr.clone()),
                                right: Box::new(ub),
                            },
                            span: sp,
                         id: Default::default() }
                    } else if d == -1 {
                        Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Lt,
                                left: Box::new(v_expr.clone()),
                                right: Box::new(ub),
                            },
                            span: sp,
                         id: Default::default() }
                    } else if d > -(1_000_000_i128) {
                        Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Le,
                                left: Box::new(v_expr.clone()),
                                right: Box::new(Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::Sub,
                                        left: Box::new(ub),
                                        right: Box::new(Expr { kind: ExprKind::Int((-d) as i64), span: sp , id: Default::default() }),
                                    },
                                    span: sp,
                                 id: Default::default() }),
                            },
                            span: sp,
                         id: Default::default() }
                    } else {
                        continue;
                    };
                    out.push(inv);
                }
            }
        }
    }

    /// Bounded CHC / Relational Conservation & Difference Loop Invariant Synthesis:
    /// Computes exact per-path symbolic affine deltas `(const_delta, sym_terms)` across all
    /// control-flow paths of `body` (straight-line and `if/else`, up to 8 paths, returning `None`
    /// on any unsupported/aliasing/loop/return statement for 100% soundness).
    ///
    /// Automatically discovers:
    /// - Sum conservation: `Δu + Δv == 0` on every path => preserves `u + v == C` / `u + v == w`
    ///   (e.g. inventory transfer `stock -= qty; reserved += qty`, two-pointer `lo += 1; hi -= 1`).
    /// - Difference conservation: `Δu - Δv == 0` on every path => preserves `u - v == C` / `u - v == w`
    ///   (e.g. lockstep counters `a += step; b += step`).
    fn synthesize_relational_conservation_invariants(
        &self,
        body: &Block,
        mutated: &BTreeSet<String>,
        pre_env: &L0Env,
        sp: Span,
        out: &mut Vec<Expr>,
    ) {
        #[derive(Clone, Default)]
        struct AffineDelta {
            c: i128,
            terms: BTreeMap<String, i128>,
        }
        impl AffineDelta {
            fn add_assign(&mut self, other: &Self, sign: i128) {
                self.c = self.c.saturating_add(other.c.saturating_mul(sign));
                for (k, &v) in &other.terms {
                    let e = self.terms.entry(k.clone()).or_insert(0);
                    *e = e.saturating_add(v.saturating_mul(sign));
                    if *e == 0 {
                        self.terms.remove(k);
                    }
                }
            }
            fn is_zero(&self) -> bool {
                self.c == 0 && self.terms.is_empty()
            }
        }

        fn parse_loop_invar_affine(
            e: &Expr,
            mutated: &BTreeSet<String>,
            sign: i128,
            out: &mut AffineDelta,
        ) -> bool {
            match &e.kind {
                ExprKind::Int(k) => {
                    out.c = out.c.saturating_add((*k as i128).saturating_mul(sign));
                    true
                }
                ExprKind::Ident(s) if !mutated.contains(s) => {
                    let entry = out.terms.entry(s.clone()).or_insert(0);
                    *entry = entry.saturating_add(sign);
                    if *entry == 0 {
                        out.terms.remove(s);
                    }
                    true
                }
                ExprKind::Unary { op: UnOp::Neg, expr: inner } => {
                    parse_loop_invar_affine(inner, mutated, -sign, out)
                }
                ExprKind::Binary { op: BinOp::Add, left, right } => {
                    parse_loop_invar_affine(left, mutated, sign, out)
                        && parse_loop_invar_affine(right, mutated, sign, out)
                }
                ExprKind::Binary { op: BinOp::Sub, left, right } => {
                    parse_loop_invar_affine(left, mutated, sign, out)
                        && parse_loop_invar_affine(right, mutated, -sign, out)
                }
                _ => false,
            }
        }

        type PathMap = BTreeMap<String, AffineDelta>;

        fn collect_paths(
            blk: &Block,
            mutated: &BTreeSet<String>,
            paths: &mut Vec<PathMap>,
            depth: usize,
        ) -> bool {
            if depth > 4 || paths.len() > 8 {
                return false;
            }
            for s in &blk.stmts {
                match s {
                    Stmt::Assign { target, op, value, .. } => {
                        let ExprKind::Ident(lhs) = &target.kind else {
                            // Ignore field/index assignments that don't touch scalar mutated vars
                            continue;
                        };
                        if !mutated.contains(lhs) {
                            continue;
                        }
                        let mut delta = AffineDelta::default();
                        let ok = match op {
                            AssignOp::AddSet => parse_loop_invar_affine(value, mutated, 1, &mut delta),
                            AssignOp::SubSet => parse_loop_invar_affine(value, mutated, -1, &mut delta),
                            AssignOp::Set => match &value.kind {
                                ExprKind::Binary { op: BinOp::Add, left, right } => {
                                    if matches!(&left.kind, ExprKind::Ident(s) if s == lhs) {
                                        parse_loop_invar_affine(right, mutated, 1, &mut delta)
                                    } else if matches!(&right.kind, ExprKind::Ident(s) if s == lhs) {
                                        parse_loop_invar_affine(left, mutated, 1, &mut delta)
                                    } else {
                                        false
                                    }
                                }
                                ExprKind::Binary { op: BinOp::Sub, left, right } => {
                                    if matches!(&left.kind, ExprKind::Ident(s) if s == lhs) {
                                        parse_loop_invar_affine(right, mutated, -1, &mut delta)
                                    } else {
                                        false
                                    }
                                }
                                _ => false,
                            },
                            _ => false,
                        };
                        if !ok {
                            return false;
                        }
                        for p in paths.iter_mut() {
                            p.entry(lhs.clone()).or_default().add_assign(&delta, 1);
                        }
                    }
                    Stmt::Expr { expr, .. } => {
                        if let ExprKind::If {
                            then_block,
                            else_branch,
                            ..
                        } = &expr.kind
                        {
                            let mut then_paths = paths.clone();
                            if !collect_paths(then_block, mutated, &mut then_paths, depth + 1) {
                                return false;
                            }
                            let mut else_paths = paths.clone();
                            if let Some(eb) = else_branch {
                                match &eb.kind {
                                    ExprKind::Block(eblk) => {
                                        if !collect_paths(eblk, mutated, &mut else_paths, depth + 1)
                                        {
                                            return false;
                                        }
                                    }
                                    _ => return false,
                                }
                            }
                            then_paths.extend(else_paths);
                            if then_paths.len() > 8 {
                                return false;
                            }
                            *paths = then_paths;
                        } else if matches!(
                            &expr.kind,
                            ExprKind::Call { .. } | ExprKind::Match { .. }
                        ) {
                            return false;
                        }
                    }
                    Stmt::Let { .. } | Stmt::Assert { .. } => {}
                    _ => return false,
                }
            }
            blk.tail.is_none()
        }

        let scalar_muts: Vec<&String> = mutated
            .iter()
            .filter(|v| !v.contains('.') && !v.starts_with("__"))
            .collect();
        if scalar_muts.len() < 2 {
            return;
        }
        let mut paths = vec![PathMap::new()];
        if !collect_paths(body, mutated, &mut paths, 0) || paths.is_empty() {
            return;
        }

        // Collect immutable scalar integer variables from `pre_env` to anchor `u + v == total`
        let immut_vars: Vec<String> = pre_env
            .ints
            .keys()
            .filter(|k| !mutated.contains(*k) && !k.contains('.') && !k.starts_with("__"))
            .cloned()
            .collect();

        for i in 0..scalar_muts.len() {
            for j in (i + 1)..scalar_muts.len() {
                let u = scalar_muts[i];
                let v = scalar_muts[j];
                let mut sum_conserved = true;
                let mut diff_conserved = true;
                let mut any_u_change = false;
                let mut any_v_change = false;
                for p in &paths {
                    let du = p.get(u).cloned().unwrap_or_default();
                    let dv = p.get(v).cloned().unwrap_or_default();
                    if !du.is_zero() {
                        any_u_change = true;
                    }
                    if !dv.is_zero() {
                        any_v_change = true;
                    }
                    let mut s = du.clone();
                    s.add_assign(&dv, 1);
                    if !s.is_zero() {
                        sum_conserved = false;
                    }
                    let mut d = du;
                    d.add_assign(&dv, -1);
                    if !d.is_zero() {
                        diff_conserved = false;
                    }
                }
                if !(any_u_change && any_v_change) {
                    continue;
                }
                let u_expr = Expr { kind: ExprKind::Ident(u.clone()), span: sp, id: Default::default() };
                let v_expr = Expr { kind: ExprKind::Ident(v.clone()), span: sp, id: Default::default() };
                for (is_sum, conserved) in [(true, sum_conserved), (false, diff_conserved)] {
                    if !conserved {
                        continue;
                    }
                    let comb = Expr {
                        kind: ExprKind::Binary {
                            op: if is_sum { BinOp::Add } else { BinOp::Sub },
                            left: Box::new(u_expr.clone()),
                            right: Box::new(v_expr.clone()),
                        },
                        span: sp,
                        id: Default::default(),
                    };
                    let iv = pre_env.eval_abs_int(&comb, None).interval;
                    if iv.min == iv.max && (i64::MIN as i128..=i64::MAX as i128).contains(&iv.min) {
                        out.push(Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Eq,
                                left: Box::new(comb.clone()),
                                right: Box::new(Expr {
                                    kind: ExprKind::Int(iv.min as i64),
                                    span: sp,
                                    id: Default::default(),
                                }),
                            },
                            span: sp,
                            id: Default::default(),
                        });
                    }
                    let u_iv = pre_env.eval_abs_int(&u_expr, None).interval;
                    let v_iv = pre_env.eval_abs_int(&v_expr, None).interval;
                    let diff_eq_const = |a: &str, b: &str, c: i128| -> bool {
                        pre_env
                            .diffs
                            .get(&(a.to_string(), b.to_string()))
                            .is_some_and(|&d1| d1 <= c)
                            && pre_env
                                .diffs
                                .get(&(b.to_string(), a.to_string()))
                                .is_some_and(|&d2| d2 <= -c)
                    };
                    for w in &immut_vars {
                        let proved_via_diffs = if is_sum {
                            (v_iv.min == v_iv.max && diff_eq_const(u, w, -v_iv.min))
                                || (u_iv.min == u_iv.max && diff_eq_const(v, w, -u_iv.min))
                        } else {
                            v_iv.min == v_iv.max && diff_eq_const(u, w, v_iv.min)
                        };
                        let w_eq = Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Eq,
                                left: Box::new(comb.clone()),
                                right: Box::new(Expr {
                                    kind: ExprKind::Ident(w.clone()),
                                    span: sp,
                                    id: Default::default(),
                                }),
                            },
                            span: sp,
                            id: Default::default(),
                        };
                        if proved_via_diffs || pre_env.check_predicate(&w_eq, None) == L0Result::Proved {
                            out.push(w_eq);
                        }
                    }
                }
            }
        }
    }

    /// For `v = a & m` (or `m & a`) where `m >= 0` is provable in L0, soundly records
    /// `0 <= v && v <= m` in both `L0Env` and linear `smt_premises`.
    pub(super) fn record_bitand_mask_bounds(
        &self,
        var_name: &str,
        rhs: &Expr,
        span: Span,
        env: &mut L0Env,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        let ExprKind::Binary {
            op: BinOp::BitAnd,
            left,
            right,
        } = &rhs.kind
        else {
            return;
        };
        let mut try_mask = |mask_expr: &Expr| -> bool {
            let m_ge0 = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Ge,
                    left: Box::new(mask_expr.clone()),
                    right: Box::new(Expr { kind: ExprKind::Int(0), span , id: Default::default() }),
                },
                span,
             id: Default::default() };
            let m_nonneg = env.eval_abs_int(mask_expr, None).interval.min >= 0
                || env.check_predicate(&m_ge0, None) == L0Result::Proved;
            if !m_nonneg {
                return false;
            }
            let v_expr = Expr {
                kind: ExprKind::Ident(var_name.to_string()),
                span,
             id: Default::default() };
            let v_ge0 = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Ge,
                    left: Box::new(v_expr.clone()),
                    right: Box::new(Expr { kind: ExprKind::Int(0), span , id: Default::default() }),
                },
                span,
             id: Default::default() };
            let v_le_m = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Le,
                    left: Box::new(v_expr),
                    right: Box::new(mask_expr.clone()),
                },
                span,
             id: Default::default() };
            env.assume_expr(&v_ge0, None);
            env.assume_expr(&v_le_m, None);
            smt_premises.push((v_ge0, BTreeMap::new()));
            if self.expr_smt_encodable(mask_expr) {
                smt_premises.push((v_le_m, BTreeMap::new()));
            }
            true
        };
        if !try_mask(right) {
            let _ = try_mask(left);
        }
    }

    fn synthesize_accumulator_invariants(
        &self,
        body: &Block,
        iv: &str,
        mutated: &BTreeSet<String>,
        pre_env: &L0Env,
        sp: Span,
        out: &mut Vec<Expr>,
    ) {
        let mut updates: BTreeMap<String, Vec<Expr>> = BTreeMap::new();
        for s in &body.stmts {
            if let Stmt::Assign { target, op, value, .. } = s {
                if let ExprKind::Ident(v) = &target.kind {
                    if v == iv {
                        continue;
                    }
                    let delta = match op {
                        AssignOp::AddSet => Some(value.clone()),
                        AssignOp::Set => match &value.kind {
                            ExprKind::Binary { op: BinOp::Add, left, right } => {
                                if matches!(&left.kind, ExprKind::Ident(a) if a == v) {
                                    Some((**right).clone())
                                } else if matches!(&right.kind, ExprKind::Ident(a) if a == v) {
                                    Some((**left).clone())
                                } else {
                                    None
                                }
                            }
                            _ => None,
                        },
                        _ => None,
                    };
                    if let Some(d) = delta {
                        updates.entry(v.clone()).or_default().push(d);
                    } else {
                        // Non-additive mutation disqualifies `v` as a simple accumulator
                        updates.insert(v.clone(), vec![]);
                    }
                }
            }
        }
        for (acc, deltas) in updates {
            if deltas.len() != 1 {
                continue;
            }
            // Ensure `acc` is not mutated elsewhere inside nested blocks/if/while
            if self.count_var_assignments_in_block(body, &acc) != 1 {
                continue;
            }
            let init_abs = pre_env.get_int(&acc);
            if init_abs.interval.min != init_abs.interval.max {
                continue;
            }
            let Ok(s0) = i64::try_from(init_abs.interval.min) else { continue };
            let delta = &deltas[0];
            // Determine sound per-iteration bounds `[lo, hi]` for `delta`
            let bounds: Option<(i64, i64)> = if let ExprKind::Index { target, index } = &delta.kind {
                if let ExprKind::Ident(arr) = &target.kind {
                    if !mutated.contains(arr) && matches!(&index.kind, ExprKind::Ident(idx) if idx == iv) {
                        pre_env.elem_ints.get(arr).and_then(|eabs| {
                            let lo = i64::try_from(eabs.interval.min).ok()?;
                            let hi = i64::try_from(eabs.interval.max).ok()?;
                            if lo > i64::MIN / 2 && hi < i64::MAX / 2 { Some((lo, hi)) } else { None }
                        })
                    } else {
                        None
                    }
                } else {
                    None
                }
            } else if !mutated.iter().any(|m| expr_mentions_ident(delta, m)) {
                let dabs = pre_env.eval_abs_int(delta, None);
                let lo = i64::try_from(dabs.interval.min).ok();
                let hi = i64::try_from(dabs.interval.max).ok();
                match (lo, hi) {
                    (Some(l), Some(h)) if l > i64::MIN / 2 && h < i64::MAX / 2 => Some((l, h)),
                    _ => None,
                }
            } else {
                None
            };
            let Some((lo, hi)) = bounds else { continue };
            let acc_e = Expr { kind: ExprKind::Ident(acc.clone()), span: sp , id: Default::default() };
            let iv_e = Expr { kind: ExprKind::Ident(iv.to_string()), span: sp , id: Default::default() };
            let make_lin = |base: i64, coeff: i64| -> Expr {
                let mul = if coeff == 0 {
                    Expr { kind: ExprKind::Int(0), span: sp , id: Default::default() }
                } else if coeff == 1 {
                    iv_e.clone()
                } else {
                    Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Mul,
                            left: Box::new(Expr { kind: ExprKind::Int(coeff), span: sp , id: Default::default() }),
                            right: Box::new(iv_e.clone()),
                        },
                        span: sp,
                     id: Default::default() }
                };
                if base == 0 {
                    mul
                } else if coeff == 0 {
                    Expr { kind: ExprKind::Int(base), span: sp , id: Default::default() }
                } else {
                    Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Add,
                            left: Box::new(Expr { kind: ExprKind::Int(base), span: sp , id: Default::default() }),
                            right: Box::new(mul),
                        },
                        span: sp,
                     id: Default::default() }
                }
            };
            out.push(Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Le,
                    left: Box::new(make_lin(s0, lo)),
                    right: Box::new(acc_e.clone()),
                },
                span: sp,
             id: Default::default() });
            out.push(Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Le,
                    left: Box::new(acc_e),
                    right: Box::new(make_lin(s0, hi)),
                },
                span: sp,
             id: Default::default() });
        }
    }

    fn synthesize_push_length_invariants(
        &self,
        body: &Block,
        iv: &str,
        pre_env: &L0Env,
        var_types: &BTreeMap<String, TypeExpr>,
        sp: Span,
        out: &mut Vec<Expr>,
    ) {
        fn block_has_early_exit(blk: &Block, in_inner_loop: bool) -> bool {
            for s in &blk.stmts {
                match s {
                    Stmt::Return { .. } => return true,
                    Stmt::Break { .. } | Stmt::Continue { .. } if !in_inner_loop => return true,
                    Stmt::While { cond, body, .. } => {
                        if expr_has_early_exit(cond, in_inner_loop)
                            || block_has_early_exit(body, true)
                        {
                            return true;
                        }
                    }
                    Stmt::For { iter, body, .. } => {
                        if expr_has_early_exit(iter, in_inner_loop)
                            || block_has_early_exit(body, true)
                        {
                            return true;
                        }
                    }
                    Stmt::Mutate { body, .. }
                    | Stmt::Phase { body, .. }
                    | Stmt::Defer { body, .. } => {
                        if block_has_early_exit(body, in_inner_loop) {
                            return true;
                        }
                    }
                    Stmt::Let { value, .. }
                    | Stmt::LetTuple { value, .. }
                    | Stmt::Assign { value, .. }
                    | Stmt::Expr { expr: value, .. }
                    | Stmt::Assert { cond: value, .. } => {
                        if expr_has_early_exit(value, in_inner_loop) {
                            return true;
                        }
                    }
                    _ => {}
                }
            }
            blk.tail
                .as_deref()
                .is_some_and(|t| expr_has_early_exit(t, in_inner_loop))
        }
        fn expr_has_early_exit(e: &Expr, in_inner_loop: bool) -> bool {
            match &e.kind {
                ExprKind::If {
                    cond,
                    then_block,
                    else_branch,
                } => {
                    expr_has_early_exit(cond, in_inner_loop)
                        || block_has_early_exit(then_block, in_inner_loop)
                        || else_branch
                            .as_deref()
                            .is_some_and(|eb| expr_has_early_exit(eb, in_inner_loop))
                }
                ExprKind::Match { scrutinee, arms } => {
                    expr_has_early_exit(scrutinee, in_inner_loop)
                        || arms
                            .iter()
                            .any(|a| expr_has_early_exit(&a.body, in_inner_loop))
                }
                ExprKind::Block(b) | ExprKind::Unsafe(b) => block_has_early_exit(b, in_inner_loop),
                ExprKind::Try(_) => true,
                _ => false,
            }
        }
        fn stmt_mutates_or_calls_list(s: &Stmt, xs: &str) -> bool {
            match s {
                Stmt::Let { name, value, .. } => name == xs || expr_mutates_or_calls_list(value, xs),
                Stmt::LetTuple { names, value, .. } => {
                    names.iter().any(|n| n == xs) || expr_mutates_or_calls_list(value, xs)
                }
                Stmt::Assign { target, value, .. } => {
                    matches!(&target.kind, ExprKind::Ident(v) if v == xs)
                        || expr_mutates_or_calls_list(target, xs)
                        || expr_mutates_or_calls_list(value, xs)
                }
                Stmt::Expr { expr, .. } | Stmt::Assert { cond: expr, .. } => {
                    expr_mutates_or_calls_list(expr, xs)
                }
                Stmt::Return { value: Some(v), .. } => expr_mutates_or_calls_list(v, xs),
                Stmt::While { cond, body, .. } => {
                    expr_mutates_or_calls_list(cond, xs)
                        || body.stmts.iter().any(|st| stmt_mutates_or_calls_list(st, xs))
                        || body
                            .tail
                            .as_deref()
                            .is_some_and(|t| expr_mutates_or_calls_list(t, xs))
                }
                Stmt::For { iter, body, .. } => {
                    expr_mutates_or_calls_list(iter, xs)
                        || body.stmts.iter().any(|st| stmt_mutates_or_calls_list(st, xs))
                        || body
                            .tail
                            .as_deref()
                            .is_some_and(|t| expr_mutates_or_calls_list(t, xs))
                }
                Stmt::Mutate { body, .. }
                | Stmt::Phase { body, .. }
                | Stmt::Defer { body, .. } => {
                    body.stmts.iter().any(|st| stmt_mutates_or_calls_list(st, xs))
                        || body
                            .tail
                            .as_deref()
                            .is_some_and(|t| expr_mutates_or_calls_list(t, xs))
                }
                _ => false,
            }
        }
        fn expr_mutates_or_calls_list(e: &Expr, xs: &str) -> bool {
            match &e.kind {
                ExprKind::Call { callee, args } => {
                    if matches!(&callee.kind, ExprKind::Ident(f) if f == "len")
                        && args.len() == 1
                        && matches!(&args[0].value.kind, ExprKind::Ident(v) if v == xs)
                    {
                        return false;
                    }
                    if args.is_empty()
                        && matches!(
                            &callee.kind,
                            ExprKind::Field { target, field }
                                if matches!(field.as_str(), "len" | "byte_len" | "is_empty")
                                    && matches!(&target.kind, ExprKind::Ident(v) if v == xs)
                        )
                    {
                        return false;
                    }
                    let receiver_is_xs = matches!(
                        &callee.kind,
                        ExprKind::Field { target, .. } if matches!(&target.kind, ExprKind::Ident(v) if v == xs)
                    );
                    receiver_is_xs
                        || expr_mutates_or_calls_list(callee, xs)
                        || args.iter().any(|a| {
                            matches!(&a.value.kind, ExprKind::Ident(v) if v == xs)
                                || expr_mutates_or_calls_list(&a.value, xs)
                        })
                }
                ExprKind::If {
                    cond,
                    then_block,
                    else_branch,
                } => {
                    expr_mutates_or_calls_list(cond, xs)
                        || then_block
                            .stmts
                            .iter()
                            .any(|st| stmt_mutates_or_calls_list(st, xs))
                        || then_block
                            .tail
                            .as_deref()
                            .is_some_and(|t| expr_mutates_or_calls_list(t, xs))
                        || else_branch
                            .as_deref()
                            .is_some_and(|eb| expr_mutates_or_calls_list(eb, xs))
                }
                ExprKind::Match { scrutinee, arms } => {
                    expr_mutates_or_calls_list(scrutinee, xs)
                        || arms
                            .iter()
                            .any(|a| expr_mutates_or_calls_list(&a.body, xs))
                }
                ExprKind::Block(b) | ExprKind::Unsafe(b) => {
                    b.stmts.iter().any(|st| stmt_mutates_or_calls_list(st, xs))
                        || b.tail
                            .as_deref()
                            .is_some_and(|t| expr_mutates_or_calls_list(t, xs))
                }
                ExprKind::Binary { left, right, .. } => {
                    expr_mutates_or_calls_list(left, xs) || expr_mutates_or_calls_list(right, xs)
                }
                ExprKind::Unary { expr: inner, .. }
                | ExprKind::Cast { expr: inner, .. }
                | ExprKind::Try(inner) => expr_mutates_or_calls_list(inner, xs),
                ExprKind::Index { target, index } => {
                    expr_mutates_or_calls_list(target, xs) || expr_mutates_or_calls_list(index, xs)
                }
                ExprKind::Field { target, .. } | ExprKind::TupleIndex { target, .. } => {
                    expr_mutates_or_calls_list(target, xs)
                }
                ExprKind::RecordLit { fields, .. } => {
                    fields.iter().any(|(_, v)| expr_mutates_or_calls_list(v, xs))
                }
                ExprKind::List(es) | ExprKind::Tuple(es) => {
                    es.iter().any(|v| expr_mutates_or_calls_list(v, xs))
                }
                _ => false,
            }
        }

        if block_has_early_exit(body, false) {
            return;
        }
        // Require `iv` to have an exact non-negative entry constant AND an unconditional top-level `+1` update.
        let iv_abs = pre_env.get_int(iv);
        if iv_abs.interval.min != iv_abs.interval.max || iv_abs.interval.min < 0 {
            return;
        }
        let Ok(i0) = i64::try_from(iv_abs.interval.min) else {
            return;
        };
        let has_top_level_iv_step = body.stmts.iter().any(|s| match s {
            Stmt::Assign { target, op, value, .. }
                if matches!(&target.kind, ExprKind::Ident(v) if v == iv) =>
            {
                match op {
                    AssignOp::AddSet => matches!(&value.kind, ExprKind::Int(1)),
                    AssignOp::Set => matches!(
                        &value.kind,
                        ExprKind::Binary { op: BinOp::Add, left, right }
                        if (matches!(&left.kind, ExprKind::Ident(a) if a == iv) && matches!(&right.kind, ExprKind::Int(1)))
                            || (matches!(&right.kind, ExprKind::Ident(a) if a == iv) && matches!(&left.kind, ExprKind::Int(1)))
                    ),
                    _ => false,
                }
            }
            _ => false,
        });
        if !has_top_level_iv_step {
            return;
        }

        let is_list_or_bytes_var = |xs: &str| -> bool {
            var_types.get(xs).is_some_and(|ty| {
                matches!(
                    self.resolve_base_type(ty),
                    TypeExpr::Named { name, .. } if name == "List" || name == "Bytes"
                )
            })
        };
        let mut push_sites: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        fn extract_push_target<'a, F: Fn(&str) -> bool>(
            s: &'a Stmt,
            is_list_or_bytes_var: &F,
        ) -> Option<(String, &'a Expr)> {
            match s {
                Stmt::Assign {
                    target,
                    op: AssignOp::Set,
                    value,
                    ..
                } => {
                    let ExprKind::Ident(xs) = &target.kind else {
                        return None;
                    };
                    if let ExprKind::Call { callee, args } = &value.kind
                        && matches!(&callee.kind, ExprKind::Ident(f) if f == "push")
                        && args.len() == 2
                        && matches!(&args[0].value.kind, ExprKind::Ident(s0) if s0 == xs)
                    {
                        return Some((xs.clone(), &args[1].value));
                    }
                    None
                }
                Stmt::Expr { expr, .. } => {
                    if let ExprKind::Call { callee, args } = &expr.kind
                        && args.len() == 1
                        && args[0].name.is_none()
                        && let ExprKind::Field { target, field } = &callee.kind
                        && field == "push"
                        && let ExprKind::Ident(xs) = &target.kind
                        && is_list_or_bytes_var(xs)
                    {
                        return Some((xs.clone(), &args[0].value));
                    }
                    None
                }
                _ => None,
            }
        }
        let tail_push: Option<(String, &Expr)> = body.tail.as_deref().and_then(|t| {
            if let ExprKind::Call { callee, args } = &t.kind
                && args.len() == 1
                && args[0].name.is_none()
                && let ExprKind::Field { target, field } = &callee.kind
                && field == "push"
                && let ExprKind::Ident(xs) = &target.kind
                && is_list_or_bytes_var(xs)
            {
                Some((xs.clone(), &args[0].value))
            } else {
                None
            }
        });
        for (idx, s) in body.stmts.iter().enumerate() {
            if let Some((xs, _)) = extract_push_target(s, &is_list_or_bytes_var) {
                if xs != iv {
                    push_sites.entry(xs).or_default().push(idx);
                }
            }
        }
        let tail_sentinel = body.stmts.len();
        if let Some((ref txs, _)) = tail_push {
            if txs != iv {
                push_sites.entry(txs.clone()).or_default().push(tail_sentinel);
            }
        }

        for (xs, sites) in push_sites {
            if sites.len() != 1 {
                continue;
            }
            let push_idx = sites[0];
            // Ensure NO other statement in `body` mutates or passes `xs` to any call, and the pushed
            // value itself doesn't mutate/call `xs`!
            let mut safe = true;
            for (idx, s) in body.stmts.iter().enumerate() {
                if idx == push_idx {
                    if let Some((_, pushed_val)) = extract_push_target(s, &is_list_or_bytes_var) {
                        if expr_mutates_or_calls_list(pushed_val, &xs) {
                            safe = false;
                            break;
                        }
                    }
                } else if stmt_mutates_or_calls_list(s, &xs) {
                    safe = false;
                    break;
                }
            }
            if !safe {
                continue;
            }
            if push_idx == tail_sentinel {
                if let Some((_, pushed_val)) = tail_push {
                    if expr_mutates_or_calls_list(pushed_val, &xs) {
                        continue;
                    }
                }
            } else if body
                .tail
                .as_deref()
                .is_some_and(|t| expr_mutates_or_calls_list(t, &xs))
            {
                continue;
            }
            let lk = format!("__len__{}", xs);
            let len_abs = pre_env.get_int(&lk);
            if len_abs.interval.min != len_abs.interval.max || len_abs.interval.min < 0 {
                continue;
            }
            let Ok(l0) = i64::try_from(len_abs.interval.min) else {
                continue;
            };
            let len_e = Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Ident("len".into()),
                        span: sp,
                     id: Default::default() }),
                    args: vec![CallArg {
                        name: None,
                        value: Expr {
                            kind: ExprKind::Ident(xs.clone()),
                            span: sp,
                         id: Default::default() },
                    }],
                },
                span: sp,
             id: Default::default() };
            let iv_e = Expr {
                kind: ExprKind::Ident(iv.to_string()),
                span: sp,
             id: Default::default() };
            let inv = if l0 == i0 {
                Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Eq,
                        left: Box::new(len_e),
                        right: Box::new(iv_e),
                    },
                    span: sp,
                 id: Default::default() }
            } else if let Some(diff) = l0.checked_sub(i0).filter(|&d| d > 0) {
                Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Eq,
                        left: Box::new(len_e),
                        right: Box::new(Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Add,
                                left: Box::new(iv_e),
                                right: Box::new(Expr {
                                    kind: ExprKind::Int(diff),
                                    span: sp,
                                 id: Default::default() }),
                            },
                            span: sp,
                         id: Default::default() }),
                    },
                    span: sp,
                 id: Default::default() }
            } else if let Some(diff) = i0.checked_sub(l0).filter(|&d| d > 0) {
                Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Eq,
                        left: Box::new(Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Add,
                                left: Box::new(len_e),
                                right: Box::new(Expr {
                                    kind: ExprKind::Int(diff),
                                    span: sp,
                                 id: Default::default() }),
                            },
                            span: sp,
                         id: Default::default() }),
                        right: Box::new(iv_e),
                    },
                    span: sp,
                 id: Default::default() }
            } else {
                continue;
            };
            out.push(inv);
        }
    }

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
                    | "push_u32"
                    | "push_i32"
                    | "push_i64"
                    | "push_f32"
                    | "push_f64"
                    | "push_str"
                    | "push_bytes"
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
                                    let may_be_inout = match this.fn_overloads.get(fname) {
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
                ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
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
                Stmt::Mutate { target, body, .. } | Stmt::Phase { target, body, .. } => {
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

    fn count_var_assignments_in_block(&self, blk: &Block, var: &str) -> usize {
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
                | Stmt::Mutate { body, .. }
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

    fn analyze_loop_counter_updates(&self, blk: &Block, iv: &str) -> Option<(usize, i64)> {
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
                Stmt::Mutate { target, body, .. } | Stmt::Phase { target, body, .. } => {
                    if target == iv {
                        return None;
                    }
                    let (c, m) = self.analyze_loop_counter_updates(body, iv)?;
                    count += c;
                    max_step = max_step.max(m);
                }
                Stmt::Let { value, .. }
                | Stmt::LetTuple { value, .. }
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

    fn analyze_loop_counter_updates_expr(&self, expr: &Expr, iv: &str) -> Option<(usize, i64)> {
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
            ExprKind::Block(b) | ExprKind::Unsafe(b) => self.analyze_loop_counter_updates(b, iv),
            _ => Some((0, 0)),
        }
    }

    fn expr_mutates_via_inout(&self, expr: &Expr, iv: &str) -> bool {
        match &expr.kind {
            ExprKind::Call { callee, args } => {
                if let ExprKind::Ident(fnm) = &callee.kind {
                    if let Some(fd) = self.all_fns.get(fnm) {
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
                AbsInt::top()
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
            ExprKind::Block(b) | ExprKind::Unsafe(b) => {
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
            Stmt::Mutate { body, .. }
            | Stmt::Phase { body, .. }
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
            Stmt::Mutate { target, body, .. } | Stmt::Phase { target, body, .. } => {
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
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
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
            Stmt::Let { value, .. } | Stmt::LetTuple { value, .. } => {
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
            Stmt::Mutate { body, .. }
            | Stmt::Phase { body, .. }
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
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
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
