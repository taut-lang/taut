use super::*;

impl CheckerCtx {
    /// Evaluates the L0 abstract integer interval of `expr`, combining direct `env.eval_abs_int`
    /// with any sound branch-joined interval recorded at `expr.id` during `check_expr` (`DEF-121`).
    /// Strictly fail-closed on `NodeId::DUMMY` and inside `wrapping { ... }` blocks.
    pub(super) fn eval_checked_expr_abs_int(&self, expr: &Expr, env: &L0Env) -> AbsInt {
        if expr.id.is_valid()
            && let Some(taut_syntax::ComptimeTypePropVal::Int(n)) =
                self.acc.hir.comptime_type_props.get(&expr.id)
        {
            return AbsInt::exact(*n as i128);
        }
        let mut direct = env.eval_abs_int(expr, None);
        if !self.fn_state.in_wrapping && !self.fn_state.cur_call_ret_syms.is_empty() {
            let eff = self.replace_call_ret_syms(expr);
            let call_abs = env.eval_abs_int(&eff, None);
            if !call_abs.interval.is_empty()
                && call_abs != AbsInt::top()
                && call_abs != AbsInt::unbounded()
            {
                direct = direct.meet_preserving_wide(call_abs);
            }
        }
        if !self.fn_state.in_wrapping
            && expr.id.is_valid()
            && let Some(&cached) = self.fn_state.expr_abs_ints.get(&expr.id)
        {
            return direct.meet_preserving_wide(cached);
        }
        direct
    }

    /// Records a sound checked interval for `id`, or removes any stale entry whenever the
    /// result is `None`, `Top`, empty, or computed inside `wrapping { ... }`.
    pub(super) fn record_expr_abs_int(&mut self, id: NodeId, val: Option<AbsInt>) {
        if !id.is_valid() {
            return;
        }
        if self.fn_state.in_wrapping {
            self.fn_state.expr_abs_ints.remove(&id);
            return;
        }
        match val {
            Some(abs)
                if abs != AbsInt::top()
                    && abs != AbsInt::unbounded()
                    && !abs.interval.is_empty() =>
            {
                self.fn_state.expr_abs_ints.insert(id, abs);
            }
            _ => {
                self.fn_state.expr_abs_ints.remove(&id);
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_expr(
        &mut self,
        expr: &Expr,
        cur_fn: &FnDecl,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
        mutable_vars: &BTreeSet<String>,
        active_mutate: &Option<String>,
        saw_return: &mut bool,
    ) {
        if crate::gpu_graph::has_kernel_attr(&cur_fn.attrs)
            || crate::gpu_graph::has_device_attr(&cur_fn.attrs)
        {
            match &expr.kind {
                ExprKind::Cast { ty, .. } | ExprKind::TryCast { ty, .. } =>
                    self.check_kernel_precision(cur_fn, ty, expr.span),
                ExprKind::Ident(name) if !var_types.contains_key(name) => {
                    let ty = self.infer_expr_type(expr, var_types);
                    self.check_kernel_precision(cur_fn, &ty, expr.span);
                }
                ExprKind::Call { .. } => {
                    let ty = self.infer_expr_type(expr, var_types);
                    self.check_kernel_precision(cur_fn, &ty, expr.span);
                }
                ExprKind::Binary { left, right, .. } => {
                    // A bare literal can take the other operand's narrow type. Two
                    // uncontextualized Float operands require binary64 arithmetic.
                    let lt = self.infer_expr_type(left, var_types);
                    let rt = self.infer_expr_type(right, var_types);
                    let lk = self.scalar_kind_of_ty(&lt);
                    let rk = self.scalar_kind_of_ty(&rt);
                    let narrow = |k: ScalarKind| k.is_float() && k != ScalarKind::F64;
                    if lk == Some(ScalarKind::F64) && !rk.is_some_and(narrow) {
                        self.check_kernel_precision(cur_fn, &lt, expr.span);
                    } else if rk == Some(ScalarKind::F64) && !lk.is_some_and(narrow) {
                        self.check_kernel_precision(cur_fn, &rt, expr.span);
                    }
                }
                _ => {}
            }
        }
        match &expr.kind {
            ExprKind::Call { callee, args } => {
                self.check_expr_call(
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
                );
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                self.check_expr_if(
                    expr.id,
                    cond,
                    then_block,
                    else_branch,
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
            ExprKind::Match { scrutinee, arms } => {
                self.check_expr_match(
                    expr,
                    scrutinee,
                    arms,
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
            ExprKind::MatchPred { scrutinee, patterns } => {
                self.check_expr_match_pred(
                    expr,
                    scrutinee,
                    patterns,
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
            ExprKind::Block(blk) => {
                let mut b_vars = var_types.clone();
                let mut b_mut = mutable_vars.clone();
                let mut m = active_mutate.clone();
                let pre_blk_kinds = self.snapshot_lexical_kind_maps();
                self.check_block(
                    blk,
                    cur_fn,
                    env,
                    smt_int_vars,
                    smt_premises,
                    &mut b_vars,
                    &mut b_mut,
                    &mut m,
                    saw_return,
                );
                self.restore_lexical_kind_maps(pre_blk_kinds, true);
                let blk_abs = if block_always_diverges(blk) {
                    None
                } else {
                    blk.tail
                        .as_deref()
                        .map(|t| self.eval_checked_expr_abs_int(t, env))
                };
                self.record_expr_abs_int(expr.id, blk_abs);
            }
            ExprKind::GenericInst { expr: inner, .. }
            | ExprKind::Await(inner)
            | ExprKind::Old(inner) => {
                self.check_expr(
                    inner,
                    cur_fn,
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
                    mutable_vars,
                    active_mutate,
                    saw_return,
                );
                if matches!(&expr.kind, ExprKind::Await(_)) {
                    self.check_await_unsealed_records(&cur_fn.name, env, smt_int_vars, smt_premises, expr.span);
                }
            }
            ExprKind::Unary { op, expr: inner } => {
                self.check_distinct_unary_op(*op, inner, var_types, expr.span);
                self.check_expr_unary(
                    expr,
                    *op,
                    inner,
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
            ExprKind::Ident(name) => {
                if name.starts_with('.') {
                    self.record_pending_dot_variant(
                        expr.id,
                        expr.span,
                        name,
                        env,
                        smt_int_vars,
                        smt_premises,
                        var_types,
                    );
                    return;
                }
                if !self.fn_state.cur_shadowed_consts.contains(name) {
                    if let Some((cdecl, _, _)) = self.defs.consts.get(name).cloned() {
                        let def_fid = cdecl.span.file_id;
                        self.check_symbol_visible(name, def_fid, expr.span);
                        self.check_mutable_static_access(name, &cdecl, cur_fn, false, expr.span);
                    }
                }
                if !var_types.contains_key(name) {
                    if let Some(cands) = self.defs.fn_overloads.get(name) {
                        let any_vis = cands
                            .iter()
                            .any(|c| self.is_symbol_visible_quiet(name, c.span.file_id, expr.span));
                        if !any_vis {
                            if let Some(pub_c) = cands.iter().find(|c| c.is_pub) {
                                let def_fid = pub_c.span.file_id;
                                self.check_symbol_visible(name, def_fid, expr.span);
                            }
                        }
                    }
                }
            }
            _ => {
                self.check_expr_other(
                    expr,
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
        if expr.id.is_valid() {
            let ty = self.infer_expr_type(expr, var_types);
            self.record_hir_expr_type(expr, &ty);
            // Memoize ONLY the pure `expected = None` inference result for compound expressions
            // without `Any` placeholders. Contextual expected-type updates (`record_hir_expr_type`)
            // MUST NEVER mutate `cur_expr_types`, otherwise later `expected = None` queries would
            // observe coerced types (e.g. compound untyped int LHS `(1 + 2) + i8`).
            if !matches!(
                expr.kind,
                ExprKind::Int(_)
                    | ExprKind::Float(_)
                    | ExprKind::Bool(_)
                    | ExprKind::Str(_)
                    | ExprKind::CStr(_)
                    | ExprKind::ByteStr(_)
                    | ExprKind::Ident(_)
            ) && !Self::is_dot_variant_expr(expr)
                && !ty_contains_any_placeholder(&ty)
            {
                self.fn_state.cur_expr_types.insert(expr.id, ty);
            }
        }
    }

    /// Records the authoritative resolved `TypeExpr` for `expr` into `VerifiedHir` (compact
    /// interned pool). Never mutates `cur_expr_types` (pure `expected = None` memo table).
    pub(super) fn record_hir_expr_type(&mut self, expr: &Expr, ty: &TypeExpr) {
        if expr.id.is_valid() {
            self.acc.hir.record_expr_type(expr.id, ty);
        }
    }

    /// Refines `VerifiedHir.expr_type(expr.id)` from a concrete contextual `expected` type when
    /// `inferred` still contains `Any` placeholders (e.g. `None`, `[]`, `Channel.bounded(64)`).
    /// Never overwrites concrete types with `dyn Trait` (needed by lowering for `__box_dyn`).
    pub(super) fn upgrade_hir_expr_type_from_expected(
        &mut self,
        expr: &Expr,
        inferred: &TypeExpr,
        expected: &TypeExpr,
    ) {
        let base_exp = self.resolve_base_type(expected);
        if matches!(base_exp, TypeExpr::Dyn { .. }) || ty_contains_any_placeholder(&base_exp) {
            return;
        }
        if ty_contains_any_placeholder(inferred) && self.types_compatible(expected, inferred) {
            self.record_hir_expr_type(expr, expected);
        }
        if let (ExprKind::Tuple(elems), TypeExpr::Tuple(exp_elems, _)) = (&expr.kind, &base_exp)
            && elems.len() == exp_elems.len()
        {
            for (elem, exp_elem) in elems.iter().zip(exp_elems.iter()) {
                if let Some(inf_elem) = self.acc.hir.expr_type(elem.id).cloned() {
                    self.upgrade_hir_expr_type_from_expected(elem, &inf_elem, exp_elem);
                }
            }
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn check_expr_unary(
        &mut self,
        expr: &Expr,
        op: UnOp,
        inner: &Expr,
        cur_fn: &FnDecl,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
        mutable_vars: &BTreeSet<String>,
        active_mutate: &Option<String>,
        saw_return: &mut bool,
    ) {
        self.check_expr(
            inner,
            cur_fn,
            env,
            smt_int_vars,
            smt_premises,
            var_types,
            mutable_vars,
            active_mutate,
            saw_return,
        );
        if op == UnOp::Neg {
            let raw_it = self.infer_expr_type(inner, var_types);
            if let Some(om) = self.resolve_op_method(&raw_it, "neg") {
                self.record_hir_op_call(expr, raw_it.clone(), "neg", &om, om.span);
                self.check_method_call_contract(
                    &format!("{}.neg", raw_it.display_name()),
                    &om,
                    Some(inner),
                    &[],
                    cur_fn,
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
                    mutable_vars,
                    active_mutate,
                    expr.span,
                );
            } else if self.is_int_ty(&raw_it) && !self.is_float_ty(&raw_it) {
                if self.fn_state.in_wrapping {
                    if expr.id.is_valid() {
                        self.acc.hir.wrapping_arith_nodes.insert(expr.id);
                    }
                } else {
                    let sk = self.scalar_kind_of_ty(&raw_it);
                    let ty_dep = self.type_depends_on_active_tparam(&raw_it);
                    self.check_signed_neg_overflow_safety(
                        expr.id,
                        inner,
                        sk,
                        ty_dep,
                        cur_fn,
                        env,
                        smt_int_vars,
                        smt_premises,
                        expr.span,
                    );
                }
            }
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn check_expr_other(
        &mut self,
        expr: &Expr,
        cur_fn: &FnDecl,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
        mutable_vars: &BTreeSet<String>,
        active_mutate: &Option<String>,
        saw_return: &mut bool,
    ) {
        match &expr.kind {
            ExprKind::Binary { op, left, right } => {
                self.check_expr(
                    left,
                    cur_fn,
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
                    mutable_vars,
                    active_mutate,
                    saw_return,
                );
                if matches!(op, BinOp::And | BinOp::Or | BinOp::Implies) {
                    let pre_r_prem_len = smt_premises.len();
                    let pre_r_call_rets: BTreeSet<String> =
                        self.fn_state.cur_call_ret_syms.values().cloned().collect();
                    let left_anf = self.replace_call_ret_syms(left);
                    let pre_env = Box::new(env.clone());
                    let mut r_env = Box::new(env.clone());
                    let mut r_smt_vars = smt_int_vars.clone();
                    let mut r_premises = smt_premises.clone();
                    let r_guard = if matches!(op, BinOp::And | BinOp::Implies) {
                        r_env.assume_expr(left, None);
                        r_env.assume_float_expr(left, None);
                        r_premises.push((left_anf.clone(), BTreeMap::new()));
                        left_anf
                    } else {
                        let neg_l = Expr {
                            kind: ExprKind::Unary {
                                op: UnOp::Not,
                                expr: Box::new(left_anf),
                            },
                            span: left.span,
                         id: Default::default() };
                        r_env.assume_expr(&neg_l, None);
                        r_env.assume_float_expr(&neg_l, None);
                        r_premises.push((neg_l.clone(), BTreeMap::new()));
                        neg_l
                    };
                    self.check_expr(
                        right,
                        cur_fn,
                        &mut r_env,
                        &mut r_smt_vars,
                        &mut r_premises,
                        var_types,
                        mutable_vars,
                        active_mutate,
                        saw_return,
                    );
                    let r_new_call_rets: BTreeSet<String> = self
                        .fn_state.cur_call_ret_syms
                        .values()
                        .filter(|v| !pre_r_call_rets.contains(*v))
                        .cloned()
                        .collect();
                    let mut r_mutated = BTreeSet::new();
                    self.collect_mutated_targets_in_expr(right, var_types, &mut r_mutated);
                    if !r_mutated.is_empty() {
                        self.merge_mutated_targets_after_branches(
                            &r_mutated,
                            &[*pre_env, *r_env],
                            None,
                            env,
                            smt_int_vars,
                            smt_premises,
                            var_types,
                        );
                    } else {
                        let mut left_mut = BTreeSet::new();
                        self.collect_mutated_targets_in_expr(left, var_types, &mut left_mut);
                        if left_mut.is_empty() && self.expr_smt_encodable(&r_guard) {
                            self.propagate_guarded_branch_call_rets(
                                &r_guard,
                                pre_r_prem_len,
                                &r_smt_vars,
                                &r_premises,
                                &r_new_call_rets,
                                smt_int_vars,
                                smt_premises,
                            );
                        }
                    }
                } else {
                    self.check_expr(
                        right,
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
                let raw_lt = self.infer_expr_type(left, var_types);
                let user_op_method = match op {
                    BinOp::Add => self.resolve_op_method(&raw_lt, "add"),
                    BinOp::Sub => self.resolve_op_method(&raw_lt, "sub"),
                    BinOp::Mul => self.resolve_op_method(&raw_lt, "mul"),
                    BinOp::Div => self.resolve_op_method(&raw_lt, "div"),
                    BinOp::Mod => self.resolve_op_method(&raw_lt, "rem"),
                    BinOp::MatMul => self.resolve_op_method(&raw_lt, "matmul"),
                    _ => None,
                };
                if let Some(ref om) = user_op_method {
                    self.record_hir_op_call(expr, raw_lt.clone(), &om.name, om, om.span);
                    let rhs_arg = CallArg {
                        name: None,
                        value: (**right).clone(),
                    };
                    self.check_method_call_contract(
                        &format!("{}.{}", raw_lt.display_name(), om.name),
                        om,
                        Some(left),
                        &[rhs_arg],
                        cur_fn,
                        env,
                        smt_int_vars,
                        smt_premises,
                        var_types,
                        mutable_vars,
                        active_mutate,
                        expr.span,
                    );
                } else if *op == BinOp::MatMul && raw_lt.display_name() != "Any" {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0205".into(),
                        message: format!(
                            "operator `@` is not defined for type `{}`",
                            raw_lt.display_name()
                        ),
                        span: expr.span,
                        notes: vec![format!(
                            "define `fn matmul(self, rhs ...) ...` in `impl {}`",
                            raw_lt.display_name()
                        )],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
                let mut lt = self.resolve_base_type(&raw_lt);
                let mut rt = self.resolve_base_type(&self.infer_expr_type(right, var_types));
                if matches!(op, BinOp::Eq | BinOp::Ne) {
                    let l_is_dot = Self::is_dot_variant_expr(left);
                    let r_is_dot = Self::is_dot_variant_expr(right);
                    if r_is_dot && !l_is_dot && lt.display_name() != "Any" {
                        self.apply_expected_type_to_dot_variants(
                            right,
                            Some(&raw_lt),
                            env,
                            smt_int_vars,
                            smt_premises,
                            var_types,
                        );
                        rt = self.resolve_base_type(&self.infer_expr_type_expected(
                            right,
                            Some(&raw_lt),
                            var_types,
                        ));
                    } else if l_is_dot && !r_is_dot && rt.display_name() != "Any" {
                        self.apply_expected_type_to_dot_variants(
                            left,
                            Some(&rt),
                            env,
                            smt_int_vars,
                            smt_premises,
                            var_types,
                        );
                        lt = self.resolve_base_type(&self.infer_expr_type_expected(
                            left,
                            Some(&rt),
                            var_types,
                        ));
                    }
                }
                if is_untyped_int_expr(left) && self.is_int_ty(&rt) {
                    lt = rt.clone();
                    if matches!(left.kind, ExprKind::Int(_)) {
                        self.record_hir_expr_type(left, &lt);
                    }
                } else if is_untyped_int_expr(right) && self.is_int_ty(&lt) {
                    rt = lt.clone();
                    self.record_hir_expr_type(right, &rt);
                } else if is_untyped_float_expr(left) && self.is_float_ty(&rt) {
                    lt = rt.clone();
                    if matches!(left.kind, ExprKind::Float(_)) {
                        self.record_hir_expr_type(left, &lt);
                    }
                } else if is_untyped_float_expr(right) && self.is_float_ty(&lt) {
                    rt = lt.clone();
                    self.record_hir_expr_type(right, &rt);
                }
                let l_float = self.is_float_ty(&lt);
                let r_float = self.is_float_ty(&rt);
                let l_int = self.is_int_ty(&lt);
                let r_int = self.is_int_ty(&rt);
                let l_sk = self.scalar_kind_of_ty(&lt);
                let r_sk = self.scalar_kind_of_ty(&rt);
                let l_simd = taut_syntax::layout::SimdKind::from_type_expr(&lt);
                let r_simd = taut_syntax::layout::SimdKind::from_type_expr(&rt);
                if self.check_distinct_binary_op(
                    *op,
                    left,
                    right,
                    &raw_lt,
                    &lt,
                    &rt,
                    user_op_method.is_some(),
                    cur_fn,
                    env,
                    smt_int_vars,
                    smt_premises,
                    expr,
                ) {
                    return;
                }
                if (l_simd.is_some() || r_simd.is_some())
                    && matches!(
                        op,
                        BinOp::Add
                            | BinOp::Sub
                            | BinOp::Mul
                            | BinOp::Div
                            | BinOp::Mod
                            | BinOp::BitAnd
                            | BinOp::BitOr
                            | BinOp::BitXor
                            | BinOp::Shl
                            | BinOp::Shr
                    )
                {
                    if l_simd != r_simd {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0205".into(),
                            message: format!(
                                "cannot mix `{}` and `{}` in SIMD expression",
                                lt.display_name(),
                                rt.display_name()
                            ),
                            span: expr.span,
                            notes: vec!["both operands must have the same SIMD vector type".into()],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    } else if let Some(sk) = l_simd {
                        if sk.binop_builtin(*op).is_none() && user_op_method.is_none() {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0205".into(),
                                message: format!(
                                    "operator `{:?}` is not supported on SIMD type `{}`",
                                    op,
                                    sk.canonical_name()
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                    }
                } else {
                match op {
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod => {
                        if matches!(op, BinOp::Mod) && (l_float || r_float) {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0205".into(),
                                message: format!(
                                    "modulo operator `%` is only supported on integer types, not `{}` and `{}`",
                                    lt.display_name(),
                                    rt.display_name()
                                ),
                                span: expr.span,
                                notes: vec![
                                    "floating-point `%` is not supported across backends; use integer `%` or compute `a - floor(a / b) * b`".into(),
                                ],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        } else if (l_float && r_int)
                            || (l_int && r_float)
                            || matches!((l_sk, r_sk), (Some(a), Some(b)) if a != b)
                        {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0205".into(),
                                message: format!(
                                    "cannot mix `{}` and `{}` in arithmetic expression",
                                    lt.display_name(),
                                    rt.display_name()
                                ),
                                span: expr.span,
                                notes: vec!["convert explicitly with a chained cast (e.g. `x.as(Int64)`)".into()],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        } else if l_int
                            && r_int
                            && matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul)
                        {
                            if self.fn_state.in_wrapping {
                                if expr.id.is_valid() {
                                    self.acc.hir.wrapping_arith_nodes.insert(expr.id);
                                }
                            } else {
                            let ty_dep = self.type_depends_on_active_tparam(&raw_lt)
                                || self.type_depends_on_active_tparam(&rt);
                            if prove_binop_no_overflow(*op, left, right, l_sk.or(r_sk), env) {
                                self.record_proved_no_overflow(expr.id, ty_dep);
                                if let Some(rule) = self.try_audit_overflow_farkas(
                                    *op,
                                    left,
                                    right,
                                    l_sk.or(r_sk),
                                    env,
                                ) {
                                    self.record_farkas_audit(
                                        format!("overflow-free `{:?}` (nsw)", op),
                                        rule,
                                    );
                                }
                                if let Some(sk) = l_sk.or(r_sk) {
                                    if sk != ScalarKind::I64 {
                                        if let Some(bv_rule) = self.try_audit_bv_bounds_kernel(
                                            *op,
                                            left,
                                            right,
                                            Some(sk),
                                            env,
                                        ) {
                                            self.record_farkas_audit(
                                                format!("BV no-wrap `{:?}` ({})", op, sk.canonical_name()),
                                                bv_rule,
                                            );
                                        }
                                    }
                                }
                            } else {
                                self.check_strict_binop_overflow(
                                    expr.id,
                                    *op,
                                    left,
                                    right,
                                    l_sk.or(r_sk),
                                    ty_dep,
                                    cur_fn,
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                    expr.span,
                                );
                            }
                            }
                        }
                    }
                    BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr => {
                        if l_float || r_float {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0205".into(),
                                message: "bitwise operators are not supported on `Float`".into(),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        } else if matches!(op, BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor)
                            && matches!((l_sk, r_sk), (Some(a), Some(b)) if a != b)
                        {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0205".into(),
                                message: format!(
                                    "cannot mix `{}` and `{}` in bitwise expression",
                                    lt.display_name(),
                                    rt.display_name()
                                ),
                                span: expr.span,
                                notes: vec!["convert explicitly with `as` cast".into()],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        } else if l_int && r_int {
                            if matches!(op, BinOp::Shl | BinOp::Shr) {
                                let ty_dep = self.type_depends_on_active_tparam(&raw_lt)
                                    || self.type_depends_on_active_tparam(&rt);
                                self.check_shift_count_safety(
                                    expr.id,
                                    *op,
                                    right,
                                    l_sk.or(r_sk),
                                    ty_dep,
                                    cur_fn,
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                    expr.span,
                                );
                            }
                            if matches!(op, BinOp::BitAnd | BinOp::BitOr | BinOp::Shl | BinOp::Shr) {
                                if let Some(bv_rule) = self.try_audit_bv_bounds_kernel(
                                    *op,
                                    left,
                                    right,
                                    l_sk.or(r_sk),
                                    env,
                                ) {
                                    self.record_farkas_audit(
                                        format!("BV bitwise bounds `{:?}`", op),
                                        bv_rule,
                                    );
                                }
                            }
                        }
                    }
                    BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        let l_text = matches!(&lt, TypeExpr::Named { name, .. } if name == "Text");
                        let r_text = matches!(&rt, TypeExpr::Named { name, .. } if name == "Text");
                        if (l_float && r_int)
                            || (l_int && r_float)
                            || matches!((l_sk, r_sk), (Some(a), Some(b)) if a != b)
                        {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0205".into(),
                                message: format!(
                                    "cannot compare `{}` and `{}`",
                                    lt.display_name(),
                                    rt.display_name()
                                ),
                                span: expr.span,
                                notes: vec!["convert explicitly with `as` cast".into()],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        } else if (l_text || r_text) && expr.id.is_valid() {
                            self.acc.hir.text_cmp_nodes.insert(expr.id);
                        } else if !l_int && !r_int && !l_float && !r_float && !l_text && !r_text {
                            if !self.types_compatible(&lt, &rt) {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: format!(
                                        "cannot compare `{}` and `{}`",
                                        lt.display_name(),
                                        rt.display_name()
                                    ),
                                    span: expr.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                });
                            } else if let Some(cmp_m) = self.resolve_op_method(&raw_lt, "cmp") {
                                self.record_hir_op_call(expr, raw_lt.clone(), "cmp", &cmp_m, cmp_m.span);
                            }
                        }
                    }
                    BinOp::Eq | BinOp::Ne => {
                        if self.is_reported_dot_variant_expr(left)
                            || self.is_reported_dot_variant_expr(right)
                        {
                        } else if !self.types_compatible(&lt, &rt) {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0205".into(),
                                message: format!(
                                    "cannot compare `{}` and `{}` for equality",
                                    lt.display_name(),
                                    rt.display_name()
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        } else {
                            let need_eq = match &lt {
                                TypeExpr::Named { name: ln, .. } => {
                                    let is_prim = ln == "Any"
                                        || ln == "Bool"
                                        || ln == "Text"
                                        || self.is_int_type_name(ln)
                                        || self.is_float_type_name(ln)
                                        || self.defs.enums.contains_key(ln);
                                    !is_prim
                                }
                                TypeExpr::Tuple(_, _) => true,
                                _ => false,
                            };
                            if need_eq
                                && !self.type_implements(&lt, "PartialEq")
                                && !self.type_implements(&lt, "Eq")
                            {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0505".into(),
                                    message: format!(
                                        "cannot compare `{}` with `==`/`!=`: type does not implement `PartialEq`",
                                        lt.display_name()
                                    ),
                                    span: expr.span,
                                    notes: vec![format!("add `@derive(PartialEq)` / `@derive(Eq)` or `impl PartialEq for {} {{ ... }}`", lt.display_name())],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                });
                            } else if let Some(eq_m) = self.resolve_op_method(&raw_lt, "eq") {
                                self.record_hir_op_call(expr, raw_lt.clone(), "eq", &eq_m, eq_m.span);
                            }
                        }
                    }
                    _ => {}
                }
                }
                if matches!(op, BinOp::Div | BinOp::Mod) && !l_float && !r_float && user_op_method.is_none() {
                    let denom = self.eval_checked_expr_abs_int(right, env);
                    if !denom.non_zero {
                        let ne_zero = Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Ne,
                                left: right.clone(),
                                right: Box::new(Expr {
                                    kind: ExprKind::Int(0),
                                    span: right.span,
                                 id: Default::default() }),
                            },
                            span: right.span,
                         id: Default::default() };
                        let mut smt_proved_nz = false;
                        if matches!(env.check_predicate(&ne_zero, None), L0Result::Proved) {
                            let ty_dep = self.type_depends_on_active_tparam(&raw_lt)
                                || self.type_depends_on_active_tparam(&rt);
                            self.record_proved_nonzero_div(expr.id, ty_dep);
                            if let Some(rule) = self.try_audit_nonzero_div_farkas(right, env) {
                                self.record_farkas_audit("division denominator != 0", rule);
                            }
                            self.push_proof(
                                ObligationKind::Safety,
                                ObligationCategory::DivZero,
                                ProofTier::L0Fast,
                                expr.span,
                                "division denominator != 0",
                            );
                            smt_proved_nz = true;
                        } else if !smt_premises.is_empty() {
                            let ne_res = self.replace_call_ret_syms(&ne_zero);
                            let mut q = self.new_smt_query();
                            self.declare_query_vars(&mut q, smt_int_vars);
                            for (p, s) in smt_premises.iter() {
                                let _ = q.add_premise_expr(p, s);
                            }
                            if q.is_expr_declared(&ne_res, &BTreeMap::new())
                                && q.set_goal_expr(&ne_res, &BTreeMap::new()).is_ok()
                                && matches!(q.solve(), SmtOutcome::Proved)
                            {
                                let ty_dep = self.type_depends_on_active_tparam(&raw_lt)
                                    || self.type_depends_on_active_tparam(&rt);
                                self.record_proved_nonzero_div(expr.id, ty_dep);
                                self.push_proof(
                                    ObligationKind::Safety,
                                    ObligationCategory::DivZero,
                                    ProofTier::L1Smt,
                                    expr.span,
                                    "division denominator != 0",
                                );
                                smt_proved_nz = true;
                            }
                        }
                        if !smt_proved_nz {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0430".into(),
                                message: "potential division/modulo by zero: denominator is not proved NonZero".into(),
                                span: expr.span,
                                notes: vec!["refine denominator with `where self != 0` or guard with `if denom != 0`".into()],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                    } else {
                        let ty_dep = self.type_depends_on_active_tparam(&raw_lt)
                            || self.type_depends_on_active_tparam(&rt);
                        self.record_proved_nonzero_div(expr.id, ty_dep);
                        if let Some(rule) = self.try_audit_nonzero_div_farkas(right, env) {
                            self.record_farkas_audit("division denominator != 0 (elided)", rule);
                        }
                        self.push_proof(
                            ObligationKind::Safety,
                            ObligationCategory::DivZero,
                            ProofTier::L0Fast,
                            expr.span,
                            "division denominator != 0 (elided)",
                        );
                    }
                    let ty_dep = self.type_depends_on_active_tparam(&raw_lt)
                        || self.type_depends_on_active_tparam(&rt);
                    self.check_signed_div_overflow_safety(
                        expr.id,
                        left,
                        right,
                        l_sk.or(r_sk),
                        ty_dep,
                        cur_fn,
                        env,
                        smt_int_vars,
                        smt_premises,
                        expr.span,
                    );
                }
            }
            ExprKind::Quantifier {
                var,
                var_ty,
                triggers,
                lo,
                hi,
                body,
                ..
            } => {
                if var_ty.is_none() {
                    self.check_expr(lo, cur_fn, env, smt_int_vars, smt_premises, var_types, mutable_vars, active_mutate, saw_return);
                    self.check_expr(hi, cur_fn, env, smt_int_vars, smt_premises, var_types, mutable_vars, active_mutate, saw_return);
                }
                let q_ty = var_ty
                    .as_deref()
                    .cloned()
                    .unwrap_or_else(|| named_ty("Int"));
                let mut q_vars = var_types.clone();
                q_vars.insert(var.clone(), q_ty.clone());
                let mut q_env = Box::new(env.clone());
                q_env.remove_var_and_fields(var);
                let mut q_smt_vars = smt_int_vars.clone();
                let prev_gv = self.fn_state.cur_ghost_view_sorts.clone();
                let pre_q_kinds = self.snapshot_lexical_kind_maps();
                self.clear_var_and_field_kinds(var);
                if let Some(sk) = self.repr_scalar_kind_of_ty(&q_ty).filter(|sk| sk.is_int()) {
                    q_env.int_kinds.insert(var.clone(), sk);
                    self.fn_state.cur_int_var_kinds.insert(var.clone(), sk);
                } else if let Some(esk) = self.container_elem_scalar_kind(&q_ty) {
                    self.fn_state.cur_elem_int_kinds.insert(var.clone(), esk);
                }
                if let Some(gvs) = self.ghost_view_sort_of_ty(&q_ty) {
                    self.fn_state.cur_ghost_view_sorts.insert(var.clone(), gvs);
                } else {
                    q_smt_vars.insert(var.clone());
                }
                let mut q_premises = smt_premises.clone();
                for t in triggers {
                    self.check_expr(t, cur_fn, &mut q_env, &mut q_smt_vars, &mut q_premises, &q_vars, mutable_vars, active_mutate, saw_return);
                }
                self.check_expr(body, cur_fn, &mut q_env, &mut q_smt_vars, &mut q_premises, &q_vars, mutable_vars, active_mutate, saw_return);
                self.fn_state.cur_ghost_view_sorts = prev_gv;
                self.restore_lexical_kind_maps(pre_q_kinds, false);
            }
            ExprKind::Try(inner) => {
                self.check_expr(
                    inner,
                    cur_fn,
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
                    mutable_vars,
                    active_mutate,
                    saw_return,
                );
                let inner_ty = self.resolve_base_type(&self.infer_expr_type(inner, var_types));
                let fn_ret = cur_fn.ret_ty.as_ref().map(|t| self.resolve_base_type(t));
                // DEF-233: Sound early-exit check on `?` when enclosing fn has variant-conditional
                // `ensures match result { Ok(_) => ..., Err(_) => Q }`, PLUS unwrap `Ok`/`Some`
                // payload postconditions from `inner` into `cur_try_unwrapped_preds`!
                let (ok_tag_opt, early_tag_opt) = match &inner_ty {
                    TypeExpr::Named { name, .. } if name == "Result" => (Some("Ok"), Some("Err")),
                    TypeExpr::Named { name, .. } if name == "Option" => (Some("Some"), Some("None")),
                    _ => (None, None),
                };
                if !self.fn_state.cur_fn_handled_by_lean
                    && let Some(early_tag) = early_tag_opt
                {
                    for ens in &cur_fn.ensures {
                        if let Some(var_arms) = Self::extract_result_match_ensures(ens, "result")
                            && let Some((_, binder_opt, arm_body)) = var_arms
                                .iter()
                                .find(|(t, _, _)| t == early_tag || t == "_")
                            && !matches!(&arm_body.kind, ExprKind::Bool(true))
                        {
                            if binder_opt.is_some() {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "V1005".into(),
                                    message: format!(
                                        "unproved `ensures` `{}` arm across `?` early return in `{}` (Fail-Closed)",
                                        early_tag, cur_fn.name
                                    ),
                                    span: expr.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                    counterexample_kind: None,
                                });
                            } else {
                                self.check_predicate_obligation(
                                    arm_body,
                                    None,
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                    &format!("ensures `{}` arm across `?` in `{}`", early_tag, cur_fn.name),
                                    "V1004",
                                    "V1005",
                                    expr.span,
                                );
                            }
                        }
                    }
                }
                if let Some(ok_tag) = ok_tag_opt {
                    let src_key = self
                        .fn_state
                        .cur_call_ret_syms
                        .get(&(inner.span.start, inner.span.end))
                        .cloned()
                        .or_else(|| match &inner.kind {
                            ExprKind::Ident(nm) => Some(nm.clone()),
                            _ => None,
                        });
                    if let Some(sk) = src_key
                        && let Some(var_arms) = self.fn_state.cur_variant_ensures.get(&sk).cloned()
                    {
                        let matched: Vec<(Option<String>, Expr)> = var_arms
                            .into_iter()
                            .filter(|(t, _, _)| t == ok_tag)
                            .map(|(_, b, p)| (b, p))
                            .collect();
                        if !matched.is_empty() {
                            let try_sym = self.fresh_internal_name("__try_ret");
                            self.fn_state
                                .cur_call_ret_syms
                                .insert((expr.span.start, expr.span.end), try_sym.clone());
                            self.fn_state
                                .cur_try_unwrapped_preds
                                .insert(try_sym, matched);
                        }
                    }
                }
                match &inner_ty {
                    TypeExpr::Named { name, args, .. } if name == "Result" => match &fn_ret {
                        Some(TypeExpr::Named { name: rn, args: rargs, .. }) if rn == "Result" => {
                            if args.len() >= 2
                                && rargs.len() >= 2
                                && !self.types_compatible(&rargs[1], &args[1])
                            {
                                if let Some((from_fn, resolved_sym)) =
                                    self.lookup_from_impl_decl(&rargs[1], &args[1])
                                {
                                    if expr.id.is_valid() {
                                        self.acc.hir.try_error_conversions.insert(
                                            expr.id,
                                            ResolvedConversion {
                                                node_id: expr.id,
                                                span: expr.span,
                                                src_ty: args[1].clone(),
                                                dst_ty: rargs[1].clone(),
                                                trait_name: "From".into(),
                                                method_name: "from".into(),
                                                resolved_sym,
                                                method_def_span: Some(from_fn.span),
                                            },
                                        );
                                    }
                                    // If `inner` is directly `Err(payload)`, check `E2.from(payload)`
                                    // with the concrete payload; otherwise verify symbolically over `E1`.
                                    let concrete_err_arg = match &inner.kind {
                                        ExprKind::Call { callee, args: cargs }
                                            if matches!(&callee.kind, ExprKind::Ident(c) if c == "Err")
                                                && cargs.len() == 1 =>
                                        {
                                            Some(&cargs[0].value)
                                        }
                                        _ => None,
                                    };
                                    let conv_label = format!(
                                        "{}.from",
                                        rargs[1].display_name()
                                    );
                                    self.check_conversion_fn_contract(
                                        &from_fn,
                                        &conv_label,
                                        concrete_err_arg,
                                        &args[1],
                                        cur_fn,
                                        env,
                                        smt_int_vars,
                                        smt_premises,
                                        var_types,
                                        expr.span,
                                    );
                                } else {
                                    let mut notes = vec![format!(
                                        "implement `impl From[{}] for {}` to enable single-hop `?` error promotion",
                                        args[1].display_name(),
                                        rargs[1].display_name()
                                    )];
                                    if let Some(mid) = self.find_two_hop_from_chain(&rargs[1], &args[1]) {
                                        notes.push(format!(
                                            "`?` performs strictly single-hop `From` conversion and will not chain `{} -> {} -> {}` automatically",
                                            args[1].display_name(),
                                            mid,
                                            rargs[1].display_name()
                                        ));
                                    }
                                    self.acc.diagnostics.push(Diagnostic {
                                        code: "E0205".into(),
                                        message: format!(
                                            "`?` error type mismatch in `{}`: cannot convert error `{}` to `{}` (missing `impl From[{}] for {}`)",
                                            cur_fn.name,
                                            args[1].display_name(),
                                            rargs[1].display_name(),
                                            args[1].display_name(),
                                            rargs[1].display_name()
                                        ),
                                        span: expr.span,
                                        notes,
                                        counterexample: BTreeMap::new(), counterexample_kind: None,
                                    });
                                }
                            }
                        }
                        Some(TypeExpr::Named { name: rn, .. }) if rn == "Any" => {}
                        _ => {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0208".into(),
                                message: format!(
                                    "operator `?` on `Result` can only be used in a function returning `Result`, but `{}` returns `{}`",
                                    cur_fn.name,
                                    cur_fn
                                        .ret_ty
                                        .as_ref()
                                        .map(|t| t.display_name())
                                        .unwrap_or_else(|| "()".into())
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                    },
                    TypeExpr::Named { name, .. } if name == "Option" => match &fn_ret {
                        Some(TypeExpr::Named { name: rn, .. }) if rn == "Option" || rn == "Any" => {}
                        _ => {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0208".into(),
                                message: format!(
                                    "operator `?` on `Option` can only be used in a function returning `Option`, but `{}` returns `{}`",
                                    cur_fn.name,
                                    cur_fn
                                        .ret_ty
                                        .as_ref()
                                        .map(|t| t.display_name())
                                        .unwrap_or_else(|| "()".into())
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                    },
                    TypeExpr::Named { name, .. } if name == "Any" => {}
                    other => {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0208".into(),
                            message: format!(
                                "operator `?` requires `Result` or `Option`, found `{}`",
                                other.display_name()
                            ),
                            span: expr.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                }
            }
            ExprKind::TupleIndex { target, index } => {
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
                let raw_tty = self.infer_expr_type(target, var_types);
                self.record_semantic_expr_end_type(target.span, &raw_tty);
                let tty = self.resolve_base_type(&raw_tty);
                match tty {
                    TypeExpr::Tuple(elems, _) => {
                        if *index >= elems.len() {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0206".into(),
                                message: format!(
                                    "tuple index `.{}` out of bounds for {}-tuple",
                                    index,
                                    elems.len()
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                    }
                    TypeExpr::Named { ref name, .. } if name == "Any" => {}
                    other => {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0206".into(),
                            message: format!(
                                "cannot use tuple index `.{}` on non-tuple type `{}`",
                                index,
                                other.display_name()
                            ),
                            span: expr.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                }
            }
            ExprKind::Range { start, end } => {
                self.check_expr(
                    start,
                    cur_fn,
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
                    mutable_vars,
                    active_mutate,
                    saw_return,
                );
                self.check_expr(
                    end,
                    cur_fn,
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
                    mutable_vars,
                    active_mutate,
                    saw_return,
                );
                let st = self.infer_expr_type(start, var_types);
                let et = self.infer_expr_type(end, var_types);
                if !self.types_compatible(&named_ty("Int"), &st) {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0205".into(),
                        message: format!(
                            "range start expects `Int`, found `{}`",
                            st.display_name()
                        ),
                        span: start.span,
                        notes: vec![],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
                if !self.types_compatible(&named_ty("Int"), &et) {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0205".into(),
                        message: format!(
                            "range end expects `Int`, found `{}`",
                            et.display_name()
                        ),
                        span: end.span,
                        notes: vec![],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
            }
            ExprKind::Lambda { params, ret_ty, body } => {
                self.check_lambda(
                    params,
                    ret_ty.as_ref(),
                    body,
                    None,
                    var_types,
                    env,
                    smt_int_vars,
                    smt_premises,
                    expr.span,
                );
            }
            ExprKind::List(elems) | ExprKind::Tuple(elems) => {
                for e in elems {
                    self.check_expr(
                        e,
                        cur_fn,
                        env,
                        smt_int_vars,
                        smt_premises,
                        var_types,
                        mutable_vars,
                        active_mutate,
                        saw_return,
                    );
                    self.check_unsealed_record_escape(
                        e,
                        active_mutate,
                        var_types,
                        env,
                        smt_int_vars,
                        smt_premises,
                        "list/tuple literal element",
                        e.span,
                    );
                }
            }
            ExprKind::ArrayRepeat { value, .. } => {
                self.check_expr(
                    value,
                    cur_fn,
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
                    mutable_vars,
                    active_mutate,
                    saw_return,
                );
                self.check_unsealed_record_escape(
                    value,
                    active_mutate,
                    var_types,
                    env,
                    smt_int_vars,
                    smt_premises,
                    "array repeat element",
                    value.span,
                );
            }
            ExprKind::Cast { expr: inner, ty, mode } => {
                self.check_expr_cast(
                    expr, inner, ty, mode, cur_fn, env, smt_int_vars, smt_premises,
                    var_types, mutable_vars, active_mutate, saw_return,
                );
            }
            ExprKind::TryCast { expr: inner, ty } => {
                self.check_expr_try_cast(
                    expr, inner, ty, cur_fn, env, smt_int_vars, smt_premises,
                    var_types, mutable_vars, active_mutate, saw_return,
                );
            }
            ExprKind::Unsafe(blk) => {
                let prev = self.fn_state.in_unsafe;
                self.fn_state.in_unsafe = true;
                let mut u_vars = var_types.clone();
                let mut u_mut = mutable_vars.clone();
                let mut m = active_mutate.clone();
                let pre_unsafe_kinds = self.snapshot_lexical_kind_maps();
                let _ = self.check_block(
                    blk,
                    cur_fn,
                    env,
                    smt_int_vars,
                    smt_premises,
                    &mut u_vars,
                    &mut u_mut,
                    &mut m,
                    saw_return,
                );
                self.restore_lexical_kind_maps(pre_unsafe_kinds, true);
                self.fn_state.in_unsafe = prev;
            }
            ExprKind::Wrapping(blk) => {
                self.check_wrapping_block(
                    blk,
                    cur_fn,
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
                    mutable_vars,
                    active_mutate,
                    saw_return,
                );
                self.record_expr_abs_int(expr.id, None);
            }
            ExprKind::Index { target, index } => {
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
                self.check_expr(
                    index,
                    cur_fn,
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
                    mutable_vars,
                    active_mutate,
                    saw_return,
                );
                if let Some(tp) = extract_access_path(target) {
                    let mut nested_muts = Vec::new();
                    let empty_shadowed = BTreeSet::new();
                    self.collect_nested_inout_mutations_expr(index, &empty_shadowed, &mut nested_muts);
                    for (mp, mspan, mdesc) in nested_muts {
                        if access_paths_overlap(&tp, &mp) {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0820".into(),
                                message: format!(
                                    "Law of Exclusivity violation in index expression: index mutates `{}` via {} while `{}` is borrowed",
                                    mp.join("."),
                                    mdesc,
                                    tp.join(".")
                                ),
                                span: mspan,
                                notes: vec![
                                    "evaluate the mutating index expression into a separate `let` binding before indexing".into(),
                                ],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                    }
                }
                let raw_tty = self.infer_expr_type(target, var_types);
                self.record_semantic_expr_end_type(target.span, &raw_tty);
                let tty = self.resolve_base_type(&raw_tty);
                self.check_builtin_sequence_index_not_distinct(target, &raw_tty, &tty, index, var_types);
                // Record authoritative Typed HIR resolution for `Index` read/slice (shared by lower, MIR, LLVM, JIT & LSP).
                let resolved_idx = self.resolve_index_hir_op(expr, index, &raw_tty, &tty);
                if let IndexTargetKind::UserImpl { ref key_ty, .. } = resolved_idx.kind {
                    let raw_idx_ty = self.infer_expr_type(index, var_types);
                    let int_lit_ok = matches!(&index.kind, ExprKind::Int(_))
                        && self.distinct_type_info(key_ty).is_none()
                        && self.is_int_ty(key_ty);
                    if !int_lit_ok && !self.types_compatible(key_ty, &raw_idx_ty) {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0205".into(),
                            message: format!(
                                "index type mismatch on `{}`: expected `{}`, found `{}`",
                                raw_tty.display_name(),
                                key_ty.display_name(),
                                raw_idx_ty.display_name()
                            ),
                            span: index.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                }
                self.record_semantic_expr_end_type(expr.span, &resolved_idx.output_ty);
                if expr.id.is_valid() {
                    self.acc.hir.index_ops.insert(expr.id, resolved_idx);
                }
                if matches!(&index.kind, ExprKind::Range { .. }) {
                    // Range slicing (`s[a..b]`, `b[a..b]`, `xs[a..b]`) clamps safely at runtime.
                } else if let TypeExpr::Array { len, .. } = tty {
                    let idx_abs = env.eval_abs_int(index, None);
                    if idx_abs.interval.max < 0 || idx_abs.interval.min >= len as i128 {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0410".into(),
                            message: format!(
                                "fixed array index out of bounds for length {}",
                                len
                            ),
                            span: index.span,
                            notes: vec![format!("index interval [{}, {}] outside 0..{}", idx_abs.interval.min, idx_abs.interval.max, len)],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    } else if idx_abs.interval.min >= 0 && idx_abs.interval.max < len as i128 {
                        self.record_proved_safe_index(expr.id);
                        if idx_abs.interval.max <= i64::MAX as i128 && (len as i128) <= i64::MAX as i128 {
                            let lo = idx_abs.interval.min.min(i64::MAX as i128) as i64;
                            let hi = idx_abs.interval.max as i64;
                            let n = len as i64;
                            let ok_lo = taut_prove::proof_kernel::verify_kernel_rule(
                                &taut_prove::proof_kernel::KernelRule::FarkasUnsat {
                                    constraints: vec![
                                        taut_prove::proof_kernel::FarkasLinearLe { terms: vec![("idx".into(), -1)], rhs: -lo },
                                        taut_prove::proof_kernel::FarkasLinearLe { terms: vec![("idx".into(), 1)], rhs: -1 },
                                    ],
                                    multipliers: vec![1, 1],
                                },
                                None,
                            )
                            .is_ok();
                            let upper_rule = taut_prove::proof_kernel::KernelRule::FarkasUnsat {
                                constraints: vec![
                                    taut_prove::proof_kernel::FarkasLinearLe { terms: vec![("idx".into(), 1)], rhs: hi },
                                    taut_prove::proof_kernel::FarkasLinearLe { terms: vec![("idx".into(), -1)], rhs: -n },
                                ],
                                multipliers: vec![1, 1],
                            };
                            let ok_hi = taut_prove::proof_kernel::verify_kernel_rule(&upper_rule, None).is_ok();
                            if ok_lo && ok_hi {
                                self.record_farkas_audit(
                                    format!("array index in bounds 0..{} (elided)", len),
                                    upper_rule,
                                );
                            }
                        }
                        self.push_proof(
                            ObligationKind::Safety,
                            ObligationCategory::Bounds,
                            ProofTier::L0Fast,
                            index.span,
                            format!("array index in bounds 0..{} (elided)", len),
                        );
                    } else if expr_simple_path(target).is_some() {
                        let is_checkfree = cur_fn.attrs.iter().any(|a| a.name == "verify.checkfree");
                        match self.try_prove_list_index_l0_or_build_l1(
                            target,
                            index,
                            env,
                            smt_int_vars,
                            smt_premises,
                            !is_checkfree,
                        ) {
                            Ok(Some(tier)) => {
                                self.record_proved_safe_index(expr.id);
                                self.push_proof(
                                    ObligationKind::Safety,
                                    ObligationCategory::Bounds,
                                    tier,
                                    index.span,
                                    format!("array index in bounds 0..{} (elided)", len),
                                );
                            }
                            Ok(None) => {}
                            Err((base_q, goal_smt, q_prems)) => {
                                let ob = Self::make_pending_l1_safe_index(
                                    expr.id,
                                    false,
                                    None,
                                    base_q,
                                    goal_smt,
                                    q_prems,
                                    format!("array index in bounds 0..{} (elided)", len),
                                    index.span,
                                );
                                self.queue_or_solve_l1_safety(ob);
                            }
                        }
                    }
                } else if matches!(&target.kind, ExprKind::ByteStr(_))
                    || matches!(&tty, TypeExpr::Named { name, .. } if name == "Span" || name == "MutSpan")
                {
                    let is_checkfree = cur_fn.attrs.iter().any(|a| a.name == "verify.checkfree");
                    self.check_span_or_bytestr_index_bounds(
                        expr,
                        target,
                        index,
                        env,
                        smt_int_vars,
                        smt_premises,
                        is_checkfree,
                    );
                } else if matches!(&tty, TypeExpr::Named { name, .. } if name == "List" || name == "Bytes") {
                    if let Some(lpath) = expr_simple_path(target) {
                        let is_checkfree = cur_fn.attrs.iter().any(|a| a.name == "verify.checkfree");
                        let ob_text = format!(
                            "list index `{}[...]` proved in bounds `0 <= idx < len({})` (bounds-check elided)",
                            lpath, lpath
                        );
                        match self.try_prove_list_index_l0_or_build_l1(
                            target,
                            index,
                            env,
                            smt_int_vars,
                            smt_premises,
                            !is_checkfree,
                        ) {
                            Ok(Some(tier)) => {
                                self.record_proved_safe_index(expr.id);
                                if let Some(rule) =
                                    self.try_audit_list_bounds_farkas(&lpath, index, env)
                                {
                                    self.record_farkas_audit(ob_text.clone(), rule);
                                }
                                self.push_proof(
                                    ObligationKind::Safety,
                                    ObligationCategory::Bounds,
                                    tier,
                                    index.span,
                                    ob_text,
                                );
                            }
                            Ok(None) => {
                                self.check_list_index_guaranteed_oob(
                                    target,
                                    &lpath,
                                    index,
                                    cur_fn,
                                    env,
                                );
                            }
                            Err((mut base_q, goal_smt, q_prems)) => {
                                let oob_diag = self.check_list_index_oob_diag(
                                    target,
                                    &lpath,
                                    index,
                                    cur_fn,
                                    env,
                                );
                                if oob_diag.is_some() {
                                    base_q.opt_only_prescreen = false;
                                }
                                let ob = Self::make_pending_l1_safe_index(
                                    expr.id,
                                    false,
                                    oob_diag,
                                    base_q,
                                    goal_smt,
                                    q_prems,
                                    ob_text,
                                    index.span,
                                );
                                self.queue_or_solve_l1_safety(ob);
                            }
                        }
                    }
                }
            }
            ExprKind::Field { target, field } => {
                if self.check_comptime_type_field(
                    expr,
                    target,
                    field,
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
                if let ExprKind::Ident(ename) = &target.kind {
                    if !var_types.contains_key(ename) {
                        if self.defs.enum_variants.contains_key(&format!("{}.{}", ename, field)) {
                            if let Some(ed) = self.defs.enums.get(ename) {
                                self.check_symbol_visible(ename, ed.span.file_id, target.span);
                            }
                            return;
                        }
                        if self.defs.enums.contains_key(ename) {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0206".into(),
                                message: format!("unknown variant `{}` on enum `{}`", field, ename),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                            return;
                        }
                        let use_fid = if target.span.file_id != 0 {
                            target.span.file_id
                        } else {
                            self.fn_state.cur_file_id
                        };
                        if let Some(imp_path) = self
                            .defs.file_visibility
                            .get(use_fid as usize)
                            .and_then(|v| v.imported_namespaces.get(ename))
                            .map(|(_, p)| p.clone())
                        {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0106".into(),
                                message: format!(
                                    "item `{}` not found in module `{}` (`{}`)",
                                    field, ename, imp_path
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                            return;
                        }
                    }
                }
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
                let raw_tty = self.infer_expr_type(target, var_types);
                self.record_semantic_expr_end_type(target.span, &raw_tty);
                if field.is_empty() {
                    return;
                }
                let tty = self.resolve_base_type(&raw_tty);
                if let TypeExpr::Named { name: rname, args: ref rargs, .. } = tty {
                    if let Some(rec) = self.defs.records.get(&rname).cloned() {
                        if let Some(fdecl) = rec.fields.iter().find(|f| f.name == *field) {
                            self.check_record_field_visible(&rec, fdecl, expr.span);
                            // Auto-project `record where` & field invariants on sealed record field reads
                            // (never project onto unsealed mid-mutation records per `D-65`!).
                            let target_path = taut_prove::l0::expr_var_name(target, None);
                            let root_var = expr_root_ident(target);
                            let is_unsealed = root_var.is_some_and(|rv| {
                                self.fn_state.cur_unsealed_records.contains_key(rv)
                                    || active_mutate.as_deref() == Some(rv)
                            }) || target_path.as_deref().is_some_and(|tp| {
                                self.fn_state.cur_unsealed_records.contains_key(tp)
                                    || active_mutate.as_deref() == Some(tp)
                            });
                            if !is_unsealed {
                                let has_invariants = !rec.where_clauses.is_empty()
                                    || fdecl.predicate.is_some()
                                    || rec.fields.iter().any(|fl| fl.predicate.is_some())
                                    || self.defs.type_aliases.contains_key(&fdecl.ty.display_name());
                                if let Some(tpath) = target_path {
                                    if has_invariants {
                                        self.project_sealed_record_where(
                                            &rec,
                                            rargs,
                                            &tpath,
                                            env,
                                            smt_int_vars,
                                            smt_premises,
                                        );
                                    }
                                } else if has_invariants && expr.id.is_valid() {
                                    // Non-path receiver (e.g. `xs[i].denom` or `make_box().val`):
                                    // project record invariants into a temporary L0Env to cache the
                                    // field's sound interval at `expr.id`.
                                    let mut tmp_env = L0Env {
                                        pure_fns: env.pure_fns.clone(),
                                        pure_fn_overloads: env.pure_fn_overloads.clone(),
                                        type_aliases: env.type_aliases.clone(),
                                        overridden_distinct_ctors: env.overridden_distinct_ctors.clone(),
                                        rec_cycle_fns: env.rec_cycle_fns.clone(),
                                        ..Default::default()
                                    };
                                    let mut tmp_vars = BTreeSet::new();
                                    let mut tmp_prems = Vec::new();
                                    self.project_sealed_record_where(
                                        &rec,
                                        rargs,
                                        "__tmp_rec",
                                        &mut tmp_env,
                                        &mut tmp_vars,
                                        &mut tmp_prems,
                                    );
                                    let fk = format!("__tmp_rec.{}", field);
                                    let abs = tmp_env.get_int(&fk);
                                    if abs != AbsInt::unbounded() && abs != AbsInt::top() {
                                        self.record_expr_abs_int(expr.id, Some(abs));
                                    }
                                }
                            }
                        } else {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0206".into(),
                                message: format!("unknown field `{}` on record `{}`", field, rname),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                    } else if let Some(bf) = self.defs.bitfields.get(&rname) {
                        if !bf.fields.iter().any(|f| f.name == *field) {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0206".into(),
                                message: format!("unknown field `{}` on bitfield `{}`", field, rname),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                    } else if let Some(u) = self.defs.unions.get(&rname) {
                        if !u.fields.iter().any(|f| f.name == *field) {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0206".into(),
                                message: format!("unknown field `{}` on union `{}`", field, rname),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        } else if !self.fn_state.in_unsafe {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0800".into(),
                                message: format!(
                                    "reading field `{}` of untagged union `{}` requires an `unsafe` block",
                                    field, rname
                                ),
                                span: expr.span,
                                notes: vec!["wrap union field access in `unsafe { ... }`".into()],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                    } else if rname != "Any" && !self.fn_state.cur_type_params.contains(&rname) {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0206".into(),
                            message: format!("unknown field `{}` on type `{}`", field, rname),
                            span: expr.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                }
            }
            ExprKind::RecordLit { name, fields, .. } => {
                if let Some(rec) = self.defs.records.get(name) {
                    let def_fid = rec.span.file_id;
                    self.check_symbol_visible(name, def_fid, expr.span);
                }
                for (fname_lit, val) in fields {
                    self.check_expr(
                        val,
                        cur_fn,
                        env,
                        smt_int_vars,
                        smt_premises,
                        var_types,
                        mutable_vars,
                        active_mutate,
                        saw_return,
                    );
                    self.check_unsealed_record_escape(
                        val,
                        active_mutate,
                        var_types,
                        env,
                        smt_int_vars,
                        smt_premises,
                        &format!("record `{}.{}` field initializer", name, fname_lit),
                        val.span,
                    );
                }
                if name.starts_with('.') {
                    self.record_pending_dot_variant(
                        expr.id,
                        expr.span,
                        name,
                        env,
                        smt_int_vars,
                        smt_premises,
                        var_types,
                    );
                    return;
                }
                if let Some((ed, vd, eargs)) =
                    self.resolve_enum_variant_for_lit(name, None, expr.span)
                {
                    self.check_variant_record_lit(
                        &ed,
                        &vd,
                        &eargs,
                        fields,
                        env,
                        smt_int_vars,
                        smt_premises,
                        var_types,
                        expr.span,
                    );
                    return;
                }
                self.check_record_lit_expr(
                    name,
                    fields,
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
                    expr.span,
                );
            }
            _ => {}
        }
    }
}

fn ty_contains_any_placeholder(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { name, args, .. } => {
            (name == "Any" && args.is_empty()) || args.iter().any(ty_contains_any_placeholder)
        }
        TypeExpr::Dyn { args, .. } => args.iter().any(ty_contains_any_placeholder),
        TypeExpr::Tuple(es, _) => es.iter().any(ty_contains_any_placeholder),
        TypeExpr::Fn { params, ret, .. } => {
            params.iter().any(ty_contains_any_placeholder)
                || ret.as_deref().is_some_and(ty_contains_any_placeholder)
        }
        TypeExpr::Array { elem, .. } => ty_contains_any_placeholder(elem),
    }
}
