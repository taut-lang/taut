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
        // Exact Finite-Orbit Geometric Progression Loop Invariant Synthesis:
        // For loops like `var cap = 16; while cap < min_cap && cap < 2^62 { cap = cap * 2 }`,
        // synthesizes the exact Z3-inductive finite orbit disjunction (`cap == 16 || ... || cap == 2^62`)
        // plus `[16, 2^62]` bounds, independently re-verified at base + inductive step by Z3!
        self.synthesize_finite_geometric_orbit_invariants(cond, body, mutated, pre_env, cond.span, &mut out);
        out
    }

    fn synthesize_finite_geometric_orbit_invariants(
        &self,
        cond: &Expr,
        body: &Block,
        mutated: &BTreeSet<String>,
        pre_env: &L0Env,
        sp: Span,
        out: &mut Vec<Expr>,
    ) {
        fn collect_const_upper_bounds(e: &Expr, out: &mut Vec<(String, i128, bool)>) {
            match &e.kind {
                ExprKind::Binary {
                    op: BinOp::And,
                    left,
                    right,
                } => {
                    collect_const_upper_bounds(left, out);
                    collect_const_upper_bounds(right, out);
                }
                ExprKind::Binary {
                    op: BinOp::Lt | BinOp::Le,
                    left,
                    right,
                } => {
                    let is_lt = matches!(&e.kind, ExprKind::Binary { op: BinOp::Lt, .. });
                    if let (ExprKind::Ident(v), ExprKind::Int(u)) = (&left.kind, &right.kind)
                        && *u > 0
                    {
                        out.push((v.clone(), *u as i128, is_lt));
                    }
                }
                ExprKind::Binary {
                    op: BinOp::Gt | BinOp::Ge,
                    left,
                    right,
                } => {
                    let is_lt = matches!(&e.kind, ExprKind::Binary { op: BinOp::Gt, .. });
                    if let (ExprKind::Int(u), ExprKind::Ident(v)) = (&left.kind, &right.kind)
                        && *u > 0
                    {
                        out.push((v.clone(), *u as i128, is_lt));
                    }
                }
                _ => {}
            }
        }

        fn analyze_pure_mul_const_updates(
            blk: &Block,
            var: &str,
            factor: &mut Option<i128>,
        ) -> bool {
            fn check_expr_no_escape(e: &Expr, var: &str) -> bool {
                match &e.kind {
                    ExprKind::Call { args, .. } => args.iter().all(|a| {
                        !matches!(&a.value.kind, ExprKind::Ident(n) if n == var)
                            && check_expr_no_escape(&a.value, var)
                    }),
                    ExprKind::Block(b) => b.stmts.iter().all(|s| check_stmt_no_mut(s, var))
                        && b.tail.as_deref().is_none_or(|t| check_expr_no_escape(t, var)),
                    ExprKind::If {
                        cond,
                        then_block,
                        else_branch,
                    } => {
                        check_expr_no_escape(cond, var)
                            && then_block.stmts.iter().all(|s| check_stmt_no_mut(s, var))
                            && then_block.tail.as_deref().is_none_or(|t| check_expr_no_escape(t, var))
                            && else_branch.as_deref().is_none_or(|eb| check_expr_no_escape(eb, var))
                    }
                    ExprKind::Binary { left, right, .. } => {
                        check_expr_no_escape(left, var) && check_expr_no_escape(right, var)
                    }
                    ExprKind::Unary { expr, .. } | ExprKind::Cast { expr, .. } => {
                        check_expr_no_escape(expr, var)
                    }
                    ExprKind::Ident(_) | ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Str(_) => {
                        true
                    }
                    _ => false,
                }
            }
            fn check_stmt_no_mut(s: &Stmt, var: &str) -> bool {
                match s {
                    Stmt::Assign { target, .. } => {
                        !matches!(&target.kind, ExprKind::Ident(n) if n == var)
                    }
                    Stmt::Expr { expr, .. } | Stmt::Let { value: expr, .. } => {
                        check_expr_no_escape(expr, var)
                    }
                    _ => false,
                }
            }
            for s in &blk.stmts {
                match s {
                    Stmt::Assign {
                        target,
                        op,
                        value,
                        ..
                    } if matches!(&target.kind, ExprKind::Ident(n) if n == var) => {
                        let k_opt = match op {
                            AssignOp::MulSet => match &value.kind {
                                ExprKind::Int(k) if *k >= 2 => Some(*k as i128),
                                _ => None,
                            },
                            AssignOp::Set => match &value.kind {
                                ExprKind::Binary {
                                    op: BinOp::Mul,
                                    left,
                                    right,
                                } => match (&left.kind, &right.kind) {
                                    (ExprKind::Ident(n), ExprKind::Int(k))
                                        if n == var && *k >= 2 =>
                                    {
                                        Some(*k as i128)
                                    }
                                    (ExprKind::Int(k), ExprKind::Ident(n))
                                        if n == var && *k >= 2 =>
                                    {
                                        Some(*k as i128)
                                    }
                                    _ => None,
                                },
                                _ => None,
                            },
                            _ => None,
                        };
                        let Some(k) = k_opt else {
                            return false;
                        };
                        if let Some(prev) = *factor {
                            if prev != k {
                                return false;
                            }
                        } else {
                            *factor = Some(k);
                        }
                    }
                    Stmt::Assign { value, .. } => {
                        if !check_expr_no_escape(value, var) {
                            return false;
                        }
                    }
                    Stmt::Let { value, .. } | Stmt::Expr { expr: value, .. } => {
                        if !check_expr_no_escape(value, var) {
                            return false;
                        }
                    }
                    _ => return false,
                }
            }
            blk.tail
                .as_deref()
                .is_none_or(|t| check_expr_no_escape(t, var))
        }

        let mut upper_bounds = Vec::new();
        collect_const_upper_bounds(cond, &mut upper_bounds);
        let mut seen_vars = BTreeSet::new();
        for (v, upper, is_lt) in upper_bounds {
            if !mutated.contains(&v) || !seen_vars.insert(v.clone()) {
                continue;
            }
            let init_abs = pre_env.get_int(&v);
            if init_abs.interval.min != init_abs.interval.max || init_abs.interval.min <= 0 {
                continue;
            }
            let v0 = init_abs.interval.min;
            if v0 > upper {
                continue;
            }
            let mut factor: Option<i128> = None;
            if !analyze_pure_mul_const_updates(body, &v, &mut factor) {
                continue;
            }
            let Some(k) = factor else {
                continue;
            };
            let mut orbit: Vec<i64> = Vec::new();
            let mut cur = v0;
            let mut valid = true;
            while orbit.len() < 64 {
                let Ok(cur64) = i64::try_from(cur) else {
                    valid = false;
                    break;
                };
                orbit.push(cur64);
                let in_loop = if is_lt { cur < upper } else { cur <= upper };
                if !in_loop {
                    break;
                }
                let Some(next) = cur.checked_mul(k) else {
                    valid = false;
                    break;
                };
                if next > i64::MAX as i128 {
                    valid = false;
                    break;
                }
                cur = next;
            }
            if !valid || orbit.len() < 2 || orbit.len() >= 64 {
                continue;
            }
            let min_v = orbit[0];
            let max_v = *orbit.last().unwrap();
            let v_expr = Expr {
                kind: ExprKind::Ident(v.clone()),
                span: sp,
                id: Default::default(),
            };
            // Build exact finite-orbit disjunction `v == v0 || v == v1 || ... || v == vm`
            let mut disj_opt: Option<Expr> = None;
            for val in &orbit {
                let eq = Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Eq,
                        left: Box::new(v_expr.clone()),
                        right: Box::new(Expr {
                            kind: ExprKind::Int(*val),
                            span: sp,
                            id: Default::default(),
                        }),
                    },
                    span: sp,
                    id: Default::default(),
                };
                disj_opt = Some(match disj_opt {
                    None => eq,
                    Some(prev) => Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Or,
                            left: Box::new(prev),
                            right: Box::new(eq),
                        },
                        span: sp,
                        id: Default::default(),
                    },
                });
            }
            if let Some(disj) = disj_opt {
                out.push(disj);
                out.push(Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Ge,
                        left: Box::new(v_expr.clone()),
                        right: Box::new(Expr {
                            kind: ExprKind::Int(min_v),
                            span: sp,
                            id: Default::default(),
                        }),
                    },
                    span: sp,
                    id: Default::default(),
                });
                out.push(Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Le,
                        left: Box::new(v_expr),
                        right: Box::new(Expr {
                            kind: ExprKind::Int(max_v),
                            span: sp,
                            id: Default::default(),
                        }),
                    },
                    span: sp,
                    id: Default::default(),
                });
            }
        }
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
                ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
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
                ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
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

    pub(super) fn synthesize_push_length_invariants(
        &self,
        body: &Block,
        iv: &str,
        pre_env: &L0Env,
        var_types: &BTreeMap<String, TypeExpr>,
        sp: Span,
        out: &mut Vec<Expr>,
    ) {
        struct EarlyExitFinder {
            in_inner_loop: bool,
            found: bool,
        }
        impl<'ast> AstVisitor<'ast> for EarlyExitFinder {
            fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
            fn visit_stmt(&mut self, stmt: &'ast Stmt) {
                if self.found {
                    return;
                }
                match stmt {
                    Stmt::Return { .. } => self.found = true,
                    Stmt::Break { .. } | Stmt::Continue { .. } if !self.in_inner_loop => {
                        self.found = true;
                    }
                    Stmt::While { cond, body, .. } => {
                        self.visit_expr(cond);
                        let prev = self.in_inner_loop;
                        self.in_inner_loop = true;
                        self.visit_block(body);
                        self.in_inner_loop = prev;
                    }
                    Stmt::For { iter, body, .. } => {
                        self.visit_expr(iter);
                        let prev = self.in_inner_loop;
                        self.in_inner_loop = true;
                        self.visit_block(body);
                        self.in_inner_loop = prev;
                    }
                    Stmt::Assign { value, .. } | Stmt::Assert { cond: value, .. } => {
                        self.visit_expr(value);
                    }
                    Stmt::Ghost { .. } | Stmt::Break { .. } | Stmt::Continue { .. } => {}
                    _ => walk_stmt(self, stmt),
                }
            }
            fn visit_expr(&mut self, expr: &'ast Expr) {
                if self.found {
                    return;
                }
                match &expr.kind {
                    ExprKind::Try(_) => self.found = true,
                    ExprKind::Match { scrutinee, arms } => {
                        self.visit_expr(scrutinee);
                        for a in arms {
                            self.visit_expr(&a.body);
                        }
                    }
                    ExprKind::If { .. }
                    | ExprKind::Block(_)
                    | ExprKind::Unsafe(_)
                    | ExprKind::Wrapping(_) => walk_expr(self, expr),
                    _ => {}
                }
            }
        }
        fn block_has_early_exit(blk: &Block, in_inner_loop: bool) -> bool {
            let mut f = EarlyExitFinder { in_inner_loop, found: false };
            f.visit_block(blk);
            f.found
        }
        struct ListMutOrCallFinder<'a> {
            xs: &'a str,
            found: bool,
        }
        impl<'ast> AstVisitor<'ast> for ListMutOrCallFinder<'_> {
            fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
            fn visit_stmt(&mut self, stmt: &'ast Stmt) {
                if self.found {
                    return;
                }
                match stmt {
                    Stmt::Let { name, value, .. } => {
                        if name == self.xs {
                            self.found = true;
                        } else {
                            self.visit_expr(value);
                        }
                    }
                    Stmt::LetTuple { names, value, .. } => {
                        if names.iter().any(|n| n == self.xs) {
                            self.found = true;
                        } else {
                            self.visit_expr(value);
                        }
                    }
                    Stmt::LetRecord { fields, value, .. } => {
                        if fields.iter().any(|(_, b, _)| b == self.xs) {
                            self.found = true;
                        } else {
                            self.visit_expr(value);
                        }
                    }
                    Stmt::Assign { target, value, .. } => {
                        if matches!(&target.kind, ExprKind::Ident(v) if v == self.xs) {
                            self.found = true;
                        } else {
                            self.visit_expr(target);
                            self.visit_expr(value);
                        }
                    }
                    Stmt::Assert { cond, .. } => self.visit_expr(cond),
                    Stmt::While { cond, body, .. } => {
                        self.visit_expr(cond);
                        self.visit_block(body);
                    }
                    Stmt::For { iter, body, .. } => {
                        self.visit_expr(iter);
                        self.visit_block(body);
                    }
                    Stmt::Ghost { .. } | Stmt::Break { .. } | Stmt::Continue { .. } => {}
                    _ => walk_stmt(self, stmt),
                }
            }
            fn visit_expr(&mut self, expr: &'ast Expr) {
                if self.found {
                    return;
                }
                match &expr.kind {
                    ExprKind::Call { callee, args } => {
                        if matches!(&callee.kind, ExprKind::Ident(f) if f == "len")
                            && args.len() == 1
                            && matches!(&args[0].value.kind, ExprKind::Ident(v) if v == self.xs)
                        {
                            return;
                        }
                        if args.is_empty()
                            && matches!(
                                &callee.kind,
                                ExprKind::Field { target, field }
                                    if matches!(field.as_str(), "len" | "byte_len" | "is_empty")
                                        && matches!(&target.kind, ExprKind::Ident(v) if v == self.xs)
                            )
                        {
                            return;
                        }
                        if matches!(
                            &callee.kind,
                            ExprKind::Field { target, .. }
                                if matches!(&target.kind, ExprKind::Ident(v) if v == self.xs)
                        ) || args.iter().any(|a| {
                            matches!(&a.value.kind, ExprKind::Ident(v) if v == self.xs)
                        }) {
                            self.found = true;
                            return;
                        }
                        walk_expr(self, expr);
                    }
                    ExprKind::Match { scrutinee, arms } => {
                        self.visit_expr(scrutinee);
                        for a in arms {
                            self.visit_expr(&a.body);
                        }
                    }
                    ExprKind::If { .. }
                    | ExprKind::Block(_)
                    | ExprKind::Unsafe(_)
                    | ExprKind::Wrapping(_)
                    | ExprKind::Binary { .. }
                    | ExprKind::Unary { .. }
                    | ExprKind::Cast { .. }
                    | ExprKind::Try(_)
                    | ExprKind::Index { .. }
                    | ExprKind::Field { .. }
                    | ExprKind::TupleIndex { .. }
                    | ExprKind::RecordLit { .. }
                    | ExprKind::List(_)
                    | ExprKind::Tuple(_) => walk_expr(self, expr),
                    _ => {}
                }
            }
        }
        fn stmt_mutates_or_calls_list(s: &Stmt, xs: &str) -> bool {
            let mut f = ListMutOrCallFinder { xs, found: false };
            f.visit_stmt(s);
            f.found
        }
        fn expr_mutates_or_calls_list(e: &Expr, xs: &str) -> bool {
            let mut f = ListMutOrCallFinder { xs, found: false };
            f.visit_expr(e);
            f.found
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

}
