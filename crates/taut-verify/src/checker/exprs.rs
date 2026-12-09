use super::*;

pub(super) fn scalar_int_bounds_and_bits(sk: Option<ScalarKind>) -> (i128, i128, i128, bool) {
    match sk {
        Some(ScalarKind::I8) => (i8::MIN as i128, i8::MAX as i128, 8, false),
        Some(ScalarKind::I16) => (i16::MIN as i128, i16::MAX as i128, 16, false),
        Some(ScalarKind::I32) => (i32::MIN as i128, i32::MAX as i128, 32, false),
        Some(ScalarKind::U8) => (0, u8::MAX as i128, 8, true),
        Some(ScalarKind::U16) => (0, u16::MAX as i128, 16, true),
        Some(ScalarKind::U32) => (0, u32::MAX as i128, 32, true),
        Some(ScalarKind::U64) => (0, u64::MAX as i128, 64, true),
        _ => (i64::MIN as i128, i64::MAX as i128, 64, false),
    }
}

fn binop_sym(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Mod => "%",
        BinOp::Shl => "<<",
        BinOp::Shr => ">>",
        _ => "op",
    }
}

fn fmt_smt_i128(v: i128) -> String {
    if v < 0 {
        format!("(- {})", v.unsigned_abs())
    } else {
        v.to_string()
    }
}

impl CheckerCtx {
    pub(super) fn smt_proves_int_bounds(
        &self,
        expr: &Expr,
        lo: i128,
        hi: i128,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
    ) -> bool {
        let mut q = self.new_smt_query();
        self.declare_query_vars(&mut q, smt_int_vars);
        for v in smt_int_vars {
            if let Some(ai) = env.ints.get(v) {
                if ai.interval.min > i128::MIN / 4 {
                    q.premises.push(format!("(>= {} {})", v, fmt_smt_i128(ai.interval.min)));
                }
                if ai.interval.max < i128::MAX / 4 {
                    q.premises.push(format!("(<= {} {})", v, fmt_smt_i128(ai.interval.max)));
                }
            }
        }
        for (p, s) in smt_premises {
            let _ = q.add_premise_expr(p, s);
        }
        let Ok(enc) = q.encode_expr(expr, &BTreeMap::new()) else {
            return false;
        };
        q.goal = format!(
            "(and (>= {} {}) (<= {} {}))",
            enc,
            fmt_smt_i128(lo),
            enc,
            fmt_smt_i128(hi)
        );
        matches!(q.solve(), SmtOutcome::Proved)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_shift_count_safety(
        &mut self,
        node_id: NodeId,
        op: BinOp,
        right: &Expr,
        sk: Option<ScalarKind>,
        ty_dep: bool,
        cur_fn: &FnDecl,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        span: Span,
    ) {
        if cur_fn.is_ghost || self.in_ghost {
            return;
        }
        let (_, _, bits, _) = scalar_int_bounds_and_bits(sk);
        let r_iv = env.eval_abs_int(right, None).interval;
        if r_iv.max < 0 || r_iv.min >= bits {
            self.diagnostics.push(Diagnostic {
                code: "E0412".into(),
                message: format!(
                    "shift count out of range in `{}` for {}-bit integer (must satisfy `0 <= shift < {}`)",
                    binop_sym(op),
                    bits,
                    bits
                ),
                span,
                notes: vec![format!(
                    "mask or refine the shift amount to `0 <= shift < {}` to prevent undefined behavior",
                    bits
                )],
                counterexample: BTreeMap::new(),
            });
            return;
        }
        let ge0 = Expr {
            kind: ExprKind::Binary {
                op: BinOp::Ge,
                left: Box::new(right.clone()),
                right: Box::new(Expr {
                    kind: ExprKind::Int(0),
                    span: right.span,
                    id: Default::default(),
                }),
            },
            span: right.span,
            id: Default::default(),
        };
        let ltw = Expr {
            kind: ExprKind::Binary {
                op: BinOp::Lt,
                left: Box::new(right.clone()),
                right: Box::new(Expr {
                    kind: ExprKind::Int(bits as i64),
                    span: right.span,
                    id: Default::default(),
                }),
            },
            span: right.span,
            id: Default::default(),
        };
        let l0_ok = (r_iv.min >= 0 && r_iv.max < bits)
            || (matches!(env.check_predicate(&ge0, None), L0Result::Proved)
                && matches!(env.check_predicate(&ltw, None), L0Result::Proved));
        if l0_ok {
            self.record_proved_no_overflow(node_id, ty_dep);
            return;
        }
        if self.strict_overflow {
            if self.smt_proves_int_bounds(right, 0, bits - 1, env, smt_int_vars, smt_premises) {
                self.record_proved_no_overflow(node_id, ty_dep);
                self.proofs.push(ProofRecord {
                    obligation: format!("shift count in 0..{} for `{}`", bits, binop_sym(op)),
                    tier: ProofTier::L1Smt,
                    span,
                });
            } else {
                self.diagnostics.push(Diagnostic {
                    code: "E0412".into(),
                    message: format!(
                        "potential out-of-range shift count in `{}` for {}-bit integer (not proved `0 <= shift < {}`)",
                        binop_sym(op),
                        bits,
                        bits
                    ),
                    span,
                    notes: vec![format!(
                        "refine shift amount with `where self >= 0 && self < {}` or guard before shifting",
                        bits
                    )],
                    counterexample: BTreeMap::new(),
                });
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_signed_div_overflow_safety(
        &mut self,
        node_id: NodeId,
        left: &Expr,
        right: &Expr,
        sk: Option<ScalarKind>,
        ty_dep: bool,
        cur_fn: &FnDecl,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        span: Span,
    ) {
        if cur_fn.is_ghost || self.in_ghost {
            return;
        }
        let (ty_min, _, bits, is_unsigned) = scalar_int_bounds_and_bits(sk);
        if is_unsigned {
            self.record_proved_no_overflow(node_id, ty_dep);
            return;
        }
        let l_iv = env.eval_abs_int(left, None).interval;
        let r_iv = env.eval_abs_int(right, None).interval;
        if l_iv.min == ty_min && l_iv.max == ty_min && r_iv.min == -1 && r_iv.max == -1 {
            self.diagnostics.push(Diagnostic {
                code: "E0412".into(),
                message: format!(
                    "signed {}-bit division/modulo overflow (`{} / -1`)",
                    bits, ty_min
                ),
                span,
                notes: vec![format!(
                    "guard against `lhs == {} && rhs == -1` to prevent signed division trap/UB",
                    ty_min
                )],
                counterexample: BTreeMap::new(),
            });
            return;
        }
        if l_iv.min > ty_min || r_iv.min >= 0 || r_iv.max < -1 {
            self.record_proved_no_overflow(node_id, ty_dep);
            return;
        }
        if self.strict_overflow {
            let mut q = self.new_smt_query();
            self.declare_query_vars(&mut q, smt_int_vars);
            for v in smt_int_vars {
                if let Some(ai) = env.ints.get(v) {
                    if ai.interval.min > i128::MIN / 4 {
                        q.premises.push(format!("(>= {} {})", v, fmt_smt_i128(ai.interval.min)));
                    }
                    if ai.interval.max < i128::MAX / 4 {
                        q.premises.push(format!("(<= {} {})", v, fmt_smt_i128(ai.interval.max)));
                    }
                }
            }
            for (p, s) in smt_premises {
                let _ = q.add_premise_expr(p, s);
            }
            let proved = match (
                q.encode_expr(left, &BTreeMap::new()),
                q.encode_expr(right, &BTreeMap::new()),
            ) {
                (Ok(le), Ok(re)) => {
                    q.goal = format!("(or (> {} {}) (not (= {} (- 1))))", le, fmt_smt_i128(ty_min), re);
                    matches!(q.solve(), SmtOutcome::Proved)
                }
                _ => false,
            };
            if proved {
                self.record_proved_no_overflow(node_id, ty_dep);
                self.proofs.push(ProofRecord {
                    obligation: "signed division/modulo != MIN / -1".into(),
                    tier: ProofTier::L1Smt,
                    span,
                });
            } else {
                self.diagnostics.push(Diagnostic {
                    code: "E0412".into(),
                    message: format!(
                        "potential signed {}-bit division/modulo overflow (`lhs == {} && rhs == -1` not excluded)",
                        bits, ty_min
                    ),
                    span,
                    notes: vec![format!(
                        "constrain dividend `> {}` or divisor `> 0` / `!= -1`",
                        ty_min
                    )],
                    counterexample: BTreeMap::new(),
                });
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_signed_neg_overflow_safety(
        &mut self,
        node_id: NodeId,
        inner: &Expr,
        sk: Option<ScalarKind>,
        ty_dep: bool,
        cur_fn: &FnDecl,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        span: Span,
    ) {
        if cur_fn.is_ghost || self.in_ghost {
            return;
        }
        // Negative literal `-9223372036854775808` is lexed as `Unary(Neg, Int(i64::MIN))`;
        // it represents the literal value `i64::MIN` itself, not a runtime negation of `i64::MIN`.
        if matches!(inner.kind, ExprKind::Int(n) if n == i64::MIN) {
            self.record_proved_no_overflow(node_id, ty_dep);
            return;
        }
        let (ty_min, ty_max, bits, is_unsigned) = scalar_int_bounds_and_bits(sk);
        let v_iv = env.eval_abs_int(inner, None).interval;
        if is_unsigned {
            if v_iv.min > 0 {
                self.diagnostics.push(Diagnostic {
                    code: "E0412".into(),
                    message: format!("unsigned {}-bit negation overflow (`-x` with `x > 0`)", bits),
                    span,
                    notes: vec!["unsigned integers cannot represent negative values; cast to a signed integer first".into()],
                    counterexample: BTreeMap::new(),
                });
                return;
            }
            if v_iv.min == 0 && v_iv.max == 0 {
                self.record_proved_no_overflow(node_id, ty_dep);
                return;
            }
            if self.strict_overflow {
                if self.smt_proves_int_bounds(inner, 0, 0, env, smt_int_vars, smt_premises) {
                    self.record_proved_no_overflow(node_id, ty_dep);
                    self.proofs.push(ProofRecord {
                        obligation: format!("unsigned {}-bit negation operand == 0", bits),
                        tier: ProofTier::L1Smt,
                        span,
                    });
                } else {
                    self.diagnostics.push(Diagnostic {
                        code: "E0412".into(),
                        message: format!(
                            "potential unsigned {}-bit negation overflow (operand not proved `== 0`)",
                            bits
                        ),
                        span,
                        notes: vec!["cast to a signed integer before negation".into()],
                        counterexample: BTreeMap::new(),
                    });
                }
            }
            return;
        }
        if v_iv.min == ty_min && v_iv.max == ty_min {
            self.diagnostics.push(Diagnostic {
                code: "E0412".into(),
                message: format!("signed {}-bit negation overflow (`-({})`)", bits, ty_min),
                span,
                notes: vec![format!("require operand `> {}` before unary negation", ty_min)],
                counterexample: BTreeMap::new(),
            });
            return;
        }
        if v_iv.min > ty_min {
            self.record_proved_no_overflow(node_id, ty_dep);
            return;
        }
        if self.strict_overflow {
            if self.smt_proves_int_bounds(inner, ty_min + 1, ty_max, env, smt_int_vars, smt_premises) {
                self.record_proved_no_overflow(node_id, ty_dep);
                self.proofs.push(ProofRecord {
                    obligation: format!("signed negation != {}", ty_min),
                    tier: ProofTier::L1Smt,
                    span,
                });
            } else {
                self.diagnostics.push(Diagnostic {
                    code: "E0412".into(),
                    message: format!(
                        "potential signed {}-bit negation overflow (operand not proved `> {}`)",
                        bits, ty_min
                    ),
                    span,
                    notes: vec![format!("refine operand with `where self > {}`", ty_min)],
                    counterexample: BTreeMap::new(),
                });
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_strict_binop_overflow(
        &mut self,
        node_id: NodeId,
        op: BinOp,
        left: &Expr,
        right: &Expr,
        sk: Option<ScalarKind>,
        ty_dep: bool,
        cur_fn: &FnDecl,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        span: Span,
    ) {
        if cur_fn.is_ghost || self.in_ghost {
            return;
        }
        let (ty_min, ty_max, bits, _) = scalar_int_bounds_and_bits(sk);
        let synth = Expr {
            kind: ExprKind::Binary {
                op,
                left: Box::new(left.clone()),
                right: Box::new(right.clone()),
            },
            span,
            id: Default::default(),
        };
        let res_iv = env.eval_abs_int(&synth, None).interval;
        if res_iv.min <= res_iv.max && (res_iv.min > ty_max || res_iv.max < ty_min) {
            self.diagnostics.push(Diagnostic {
                code: "E0412".into(),
                message: format!(
                    "guaranteed {}-bit integer overflow in `{}` (interval [{}..={}] outside `{}..={}`)",
                    bits,
                    binop_sym(op),
                    res_iv.min,
                    res_iv.max,
                    ty_min,
                    ty_max
                ),
                span,
                notes: vec![
                    "use wider integer types, tighten input bounds, or use `wrapping_add`/`wrapping_sub`/`wrapping_mul` for explicit modular arithmetic".into(),
                ],
                counterexample: BTreeMap::new(),
            });
            return;
        }
        if !self.strict_overflow {
            return;
        }
        if self.smt_proves_int_bounds(&synth, ty_min, ty_max, env, smt_int_vars, smt_premises) {
            self.record_proved_no_overflow(node_id, ty_dep);
            self.proofs.push(ProofRecord {
                obligation: format!("overflow-free `{}` within {}-bit bounds", binop_sym(op), bits),
                tier: ProofTier::L1Smt,
                span,
            });
        } else {
            self.diagnostics.push(Diagnostic {
                code: "E0412".into(),
                message: format!(
                    "potential {}-bit integer overflow in `{}` (not proved within `{}..={}`)",
                    bits,
                    binop_sym(op),
                    ty_min,
                    ty_max
                ),
                span,
                notes: vec![
                    "tighten refinement bounds (e.g. `where self >= ... && self <= ...`) or use `wrapping_add`/`wrapping_sub`/`wrapping_mul` for explicit modular arithmetic".into(),
                ],
                counterexample: BTreeMap::new(),
            });
        }
    }

    pub(super) fn record_hir_method_call(
        &mut self,
        expr: &Expr,
        receiver_ty: TypeExpr,
        method_name: &str,
        has_self: bool,
        inst: &FnDecl,
        type_args: Vec<TypeExpr>,
        def_span: Span,
    ) {
        if !expr.id.is_valid() {
            return;
        }
        let mut self_sub = BTreeMap::new();
        self_sub.insert("Self".to_string(), receiver_ty.clone());
        let ret_ty = inst
            .ret_ty
            .as_ref()
            .map(|rt| subst_type_expr(rt, &self_sub))
            .unwrap_or_else(|| named_ty("Unit"));
        self.hir.method_calls.insert(
            expr.id,
            ResolvedMethodCall {
                node_id: expr.id,
                span: expr.span,
                receiver_ty,
                method_name: method_name.to_string(),
                has_self,
                ret_ty,
                type_args,
                method_def_span: Some(def_span),
            },
        );
    }

    pub(super) fn record_hir_generic_call(
        &mut self,
        expr: &Expr,
        callee_name: &str,
        inst: &FnDecl,
        type_args: Vec<TypeExpr>,
        def_span: Span,
    ) {
        if !expr.id.is_valid() {
            return;
        }
        let ret_ty = inst.ret_ty.clone().unwrap_or_else(|| named_ty("Unit"));
        self.hir.generic_calls.insert(
            expr.id,
            ResolvedGenericCall {
                node_id: expr.id,
                span: expr.span,
                callee_name: callee_name.to_string(),
                type_args,
                ret_ty,
                callee_def_span: Some(def_span),
            },
        );
    }

    pub(super) fn record_hir_direct_fn_call(
        &mut self,
        expr: &Expr,
        fdecl: &FnDecl,
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
    ) {
        if !expr.id.is_valid() {
            return;
        }
        let inst = if fdecl.type_params.is_empty() {
            fdecl.clone()
        } else {
            self.instantiate_method_from_args(fdecl, false, args, var_types)
        };
        let mut type_args = Vec::new();
        if !fdecl.type_params.is_empty() {
            let mut subst = BTreeMap::new();
            let resolved_slots = resolve_call_args_best_effort(&fdecl.params, args);
            for (p, opt_ra) in fdecl.params.iter().zip(resolved_slots.iter()) {
                let Some(ra) = opt_ra else { continue; };
                if !matches!(ra.arg.value.kind, ExprKind::Lambda { .. }) {
                    let aty = self.infer_expr_type(&ra.arg.value, var_types);
                    self.unify_type_pattern(&p.ty, &aty, &fdecl.type_params, &mut subst);
                }
            }
            self.expand_assoc_projections(&mut subst);
            for tp in &fdecl.type_params {
                if let Some(ty) = subst.get(tp) {
                    type_args.push(ty.clone());
                }
            }
        }
        self.record_hir_generic_call(expr, &fdecl.name, &inst, type_args, fdecl.span);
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
                    let pre_env = env.clone();
                    let mut r_env = env.clone();
                    let mut r_smt_vars = smt_int_vars.clone();
                    let mut r_premises = smt_premises.clone();
                    if matches!(op, BinOp::And | BinOp::Implies) {
                        r_env.assume_expr(left, None);
                        r_env.assume_float_expr(left, None);
                        r_premises.push(((**left).clone(), BTreeMap::new()));
                    } else {
                        let neg_l = Expr {
                            kind: ExprKind::Unary {
                                op: UnOp::Not,
                                expr: left.clone(),
                            },
                            span: left.span,
                         id: Default::default() };
                        r_env.assume_expr(&neg_l, None);
                        r_env.assume_float_expr(&neg_l, None);
                        r_premises.push((neg_l, BTreeMap::new()));
                    }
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
                    let mut r_mutated = BTreeSet::new();
                    self.collect_mutated_targets_in_expr(right, var_types, &mut r_mutated);
                    if !r_mutated.is_empty() {
                        self.merge_mutated_targets_after_branches(
                            &r_mutated,
                            &[pre_env, r_env],
                            None,
                            env,
                            smt_int_vars,
                            smt_premises,
                            var_types,
                        );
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
                    BinOp::MatMul => self.resolve_op_method(&raw_lt, "matmul"),
                    _ => None,
                };
                if let Some(ref om) = user_op_method {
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
                    self.diagnostics.push(Diagnostic {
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
                        counterexample: BTreeMap::new(),
                    });
                }
                let mut lt = self.resolve_base_type(&raw_lt);
                let mut rt = self.resolve_base_type(&self.infer_expr_type(right, var_types));
                if is_untyped_int_expr(left) && self.is_int_ty(&rt) {
                    lt = rt.clone();
                } else if is_untyped_int_expr(right) && self.is_int_ty(&lt) {
                    rt = lt.clone();
                } else if is_untyped_float_expr(left) && self.is_float_ty(&rt) {
                    lt = rt.clone();
                } else if is_untyped_float_expr(right) && self.is_float_ty(&lt) {
                    rt = lt.clone();
                }
                let l_float = self.is_float_ty(&lt);
                let r_float = self.is_float_ty(&rt);
                let l_int = self.is_int_ty(&lt);
                let r_int = self.is_int_ty(&rt);
                let l_sk = self.scalar_kind_of_ty(&lt);
                let r_sk = self.scalar_kind_of_ty(&rt);
                let l_simd = taut_syntax::layout::SimdKind::from_type_expr(&lt);
                let r_simd = taut_syntax::layout::SimdKind::from_type_expr(&rt);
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
                        self.diagnostics.push(Diagnostic {
                            code: "E0205".into(),
                            message: format!(
                                "cannot mix `{}` and `{}` in SIMD expression",
                                lt.display_name(),
                                rt.display_name()
                            ),
                            span: expr.span,
                            notes: vec!["both operands must have the same SIMD vector type".into()],
                            counterexample: BTreeMap::new(),
                        });
                    } else if let Some(sk) = l_simd {
                        if sk.binop_builtin(*op).is_none() && user_op_method.is_none() {
                            self.diagnostics.push(Diagnostic {
                                code: "E0205".into(),
                                message: format!(
                                    "operator `{:?}` is not supported on SIMD type `{}`",
                                    op,
                                    sk.canonical_name()
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                } else {
                match op {
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod => {
                        if (l_float && r_int)
                            || (l_int && r_float)
                            || matches!((l_sk, r_sk), (Some(a), Some(b)) if a != b)
                        {
                            self.diagnostics.push(Diagnostic {
                                code: "E0205".into(),
                                message: format!(
                                    "cannot mix `{}` and `{}` in arithmetic expression",
                                    lt.display_name(),
                                    rt.display_name()
                                ),
                                span: expr.span,
                                notes: vec!["convert explicitly with `as` cast (e.g. `x as Int64`)".into()],
                                counterexample: BTreeMap::new(),
                            });
                        } else if l_int
                            && r_int
                            && matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul)
                        {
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
                    BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr => {
                        if l_float || r_float {
                            self.diagnostics.push(Diagnostic {
                                code: "E0205".into(),
                                message: "bitwise operators are not supported on `Float`".into(),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        } else if matches!(op, BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor)
                            && matches!((l_sk, r_sk), (Some(a), Some(b)) if a != b)
                        {
                            self.diagnostics.push(Diagnostic {
                                code: "E0205".into(),
                                message: format!(
                                    "cannot mix `{}` and `{}` in bitwise expression",
                                    lt.display_name(),
                                    rt.display_name()
                                ),
                                span: expr.span,
                                notes: vec!["convert explicitly with `as` cast".into()],
                                counterexample: BTreeMap::new(),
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
                        if (l_float && r_int)
                            || (l_int && r_float)
                            || matches!((l_sk, r_sk), (Some(a), Some(b)) if a != b)
                        {
                            self.diagnostics.push(Diagnostic {
                                code: "E0205".into(),
                                message: format!(
                                    "cannot compare `{}` and `{}`",
                                    lt.display_name(),
                                    rt.display_name()
                                ),
                                span: expr.span,
                                notes: vec!["convert explicitly with `as` cast".into()],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                    BinOp::Eq | BinOp::Ne => {
                        if !self.types_compatible(&lt, &rt) {
                            self.diagnostics.push(Diagnostic {
                                code: "E0205".into(),
                                message: format!(
                                    "cannot compare `{}` and `{}` for equality",
                                    lt.display_name(),
                                    rt.display_name()
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        } else {
                            let need_eq = match &lt {
                                TypeExpr::Named { name: ln, .. } => {
                                    let is_prim = ln == "Any"
                                        || ln == "Bool"
                                        || ln == "Text"
                                        || self.is_int_type_name(ln)
                                        || self.is_float_type_name(ln)
                                        || self.enums.contains_key(ln);
                                    !is_prim
                                }
                                TypeExpr::Tuple(_, _) => true,
                                _ => false,
                            };
                            if need_eq && !self.type_implements(&lt, "Eq") {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0505".into(),
                                    message: format!(
                                        "cannot compare `{}` with `==`/`!=`: type does not implement `Eq`",
                                        lt.display_name()
                                    ),
                                    span: expr.span,
                                    notes: vec![format!("add `@derive(Eq)` or `impl Eq for {} {{ ... }}`", lt.display_name())],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        }
                    }
                    _ => {}
                }
                }
                if matches!(op, BinOp::Div | BinOp::Mod) && !l_float && !r_float && user_op_method.is_none() {
                    let denom = env.eval_abs_int(right, None);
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
                        if matches!(env.check_predicate(&ne_zero, None), L0Result::Proved) {
                            let ty_dep = self.type_depends_on_active_tparam(&raw_lt)
                                || self.type_depends_on_active_tparam(&rt);
                            self.record_proved_nonzero_div(expr.id, ty_dep);
                            if let Some(rule) = self.try_audit_nonzero_div_farkas(right, env) {
                                self.record_farkas_audit("division denominator != 0", rule);
                            }
                            self.proofs.push(ProofRecord {
                                obligation: "division denominator != 0".into(),
                                tier: ProofTier::L0Fast,
                                span: expr.span,
                            });
                        } else {
                            self.diagnostics.push(Diagnostic {
                                code: "E0430".into(),
                                message: "potential division/modulo by zero: denominator is not proved NonZero".into(),
                                span: expr.span,
                                notes: vec!["refine denominator with `where self != 0` or guard with `if denom != 0`".into()],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    } else {
                        let ty_dep = self.type_depends_on_active_tparam(&raw_lt)
                            || self.type_depends_on_active_tparam(&rt);
                        self.record_proved_nonzero_div(expr.id, ty_dep);
                        if let Some(rule) = self.try_audit_nonzero_div_farkas(right, env) {
                            self.record_farkas_audit("division denominator != 0 (elided)", rule);
                        }
                        self.proofs.push(ProofRecord {
                            obligation: "division denominator != 0 (elided)".into(),
                            tier: ProofTier::L0Fast,
                            span: expr.span,
                        });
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
                let mut q_env = env.clone();
                let mut q_smt_vars = smt_int_vars.clone();
                let prev_gv = self.cur_ghost_view_sorts.clone();
                if let Some(gvs) = self.ghost_view_sort_of_ty(&q_ty) {
                    self.cur_ghost_view_sorts.insert(var.clone(), gvs);
                } else {
                    q_smt_vars.insert(var.clone());
                }
                let mut q_premises = smt_premises.clone();
                for t in triggers {
                    self.check_expr(t, cur_fn, &mut q_env, &mut q_smt_vars, &mut q_premises, &q_vars, mutable_vars, active_mutate, saw_return);
                }
                self.check_expr(body, cur_fn, &mut q_env, &mut q_smt_vars, &mut q_premises, &q_vars, mutable_vars, active_mutate, saw_return);
                self.cur_ghost_view_sorts = prev_gv;
            }
            ExprKind::Unary { op, expr: inner } => {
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
                if *op == UnOp::Neg {
                    let raw_it = self.infer_expr_type(inner, var_types);
                    if let Some(om) = self.resolve_op_method(&raw_it, "neg") {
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
            ExprKind::Await(inner) | ExprKind::Old(inner) => {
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
                match &inner_ty {
                    TypeExpr::Named { name, args, .. } if name == "Result" => match &fn_ret {
                        Some(TypeExpr::Named { name: rn, args: rargs, .. }) if rn == "Result" => {
                            if args.len() >= 2
                                && rargs.len() >= 2
                                && !self.types_compatible(&rargs[1], &args[1])
                                && !self.has_from_impl(&rargs[1], &args[1])
                            {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: format!(
                                        "`?` error type mismatch in `{}`: function returns error `{}`, expression has error `{}`",
                                        cur_fn.name,
                                        rargs[1].display_name(),
                                        args[1].display_name()
                                    ),
                                    span: expr.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        }
                        Some(TypeExpr::Named { name: rn, .. }) if rn == "Any" => {}
                        _ => {
                            self.diagnostics.push(Diagnostic {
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
                                counterexample: BTreeMap::new(),
                            });
                        }
                    },
                    TypeExpr::Named { name, .. } if name == "Option" => match &fn_ret {
                        Some(TypeExpr::Named { name: rn, .. }) if rn == "Option" || rn == "Any" => {}
                        _ => {
                            self.diagnostics.push(Diagnostic {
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
                                counterexample: BTreeMap::new(),
                            });
                        }
                    },
                    TypeExpr::Named { name, .. } if name == "Any" => {}
                    other => {
                        self.diagnostics.push(Diagnostic {
                            code: "E0208".into(),
                            message: format!(
                                "operator `?` requires `Result` or `Option`, found `{}`",
                                other.display_name()
                            ),
                            span: expr.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(),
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
                            self.diagnostics.push(Diagnostic {
                                code: "E0206".into(),
                                message: format!(
                                    "tuple index `.{}` out of bounds for {}-tuple",
                                    index,
                                    elems.len()
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                    TypeExpr::Named { ref name, .. } if name == "Any" => {}
                    other => {
                        self.diagnostics.push(Diagnostic {
                            code: "E0206".into(),
                            message: format!(
                                "cannot use tuple index `.{}` on non-tuple type `{}`",
                                index,
                                other.display_name()
                            ),
                            span: expr.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(),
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
                    self.diagnostics.push(Diagnostic {
                        code: "E0205".into(),
                        message: format!(
                            "range start expects `Int`, found `{}`",
                            st.display_name()
                        ),
                        span: start.span,
                        notes: vec![],
                        counterexample: BTreeMap::new(),
                    });
                }
                if !self.types_compatible(&named_ty("Int"), &et) {
                    self.diagnostics.push(Diagnostic {
                        code: "E0205".into(),
                        message: format!(
                            "range end expects `Int`, found `{}`",
                            et.display_name()
                        ),
                        span: end.span,
                        notes: vec![],
                        counterexample: BTreeMap::new(),
                    });
                }
            }
            ExprKind::Lambda { params, ret_ty, body } => {
                self.check_lambda(params, ret_ty.as_ref(), body, None, var_types, expr.span);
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
            ExprKind::Cast { expr: inner, ty } => {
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
                let src_ty = self.resolve_base_type(&self.infer_expr_type(inner, var_types));
                let dst_ty = self.resolve_base_type(ty);
                let src_is_repr_int_enum = matches!(
                    &src_ty,
                    TypeExpr::Named { name, .. }
                        if self.enums.get(name).is_some_and(|e| {
                            taut_syntax::layout::explicit_int_repr_attr(&e.attrs).is_some()
                        })
                );
                let src_ok = self.scalar_kind_of_ty(&src_ty).is_some()
                    || src_is_repr_int_enum
                    || matches!(&src_ty, TypeExpr::Named { name, .. } if matches!(name.as_str(), "Bool" | "Ptr" | "MutPtr" | "CStr" | "Any") || self.bitfields.contains_key(name));
                let dst_ok = self.scalar_kind_of_ty(&dst_ty).is_some()
                    || matches!(&dst_ty, TypeExpr::Named { name, .. } if matches!(name.as_str(), "Bool" | "Ptr" | "MutPtr" | "CStr" | "Any") || self.bitfields.contains_key(name));
                if !src_ok || !dst_ok {
                    self.diagnostics.push(Diagnostic {
                        code: "E0205".into(),
                        message: format!(
                            "invalid cast from `{}` to `{}`",
                            src_ty.display_name(),
                            dst_ty.display_name()
                        ),
                        span: expr.span,
                        notes: vec!["`as` supports scalar, pointer, bool, refined alias, and bitfield casts".into()],
                        counterexample: BTreeMap::new(),
                    });
                } else if let TypeExpr::Named { name: dst_name, .. } = ty {
                    self.check_type_bounds(ty, expr.span);
                    // If target is a refined type alias (e.g. `Range2to6` or `NonNegative[Int]`), `x as T` MUST be proved statically!
                    if self.type_aliases.get(dst_name).and_then(|a| a.predicate.as_ref()).is_some() {
                        match self.eval_refinement_cast(inner, ty, env, smt_int_vars, smt_premises) {
                            CastVerdict::Infallible => {
                                let ty_dep = self.type_depends_on_active_tparam(&src_ty)
                                    || self.type_depends_on_active_tparam(ty);
                                self.record_infallible_cast(expr.id, ty_dep);
                                self.proofs.push(ProofRecord {
                                    obligation: format!("infallible refinement cast `as {}`", dst_name),
                                    tier: ProofTier::L0Fast,
                                    span: expr.span,
                                });
                            }
                            CastVerdict::Disjoint(reason) => {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0416".into(),
                                    message: format!(
                                        "impossible cast to `{}`: source and target refinements are provably disjoint",
                                        dst_name
                                    ),
                                    span: expr.span,
                                    notes: vec![reason],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                            CastVerdict::Fallible => {
                                self.check_expr_satisfies_type(
                                    inner,
                                    ty,
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                    &format!("cast `as {}` (use `as? {}` or `refine_cast[{}](...)` for fallible Result)", dst_name, dst_name, dst_name),
                                    expr.span,
                                );
                            }
                        }
                    } else if let Some(dst_sk) = ScalarKind::from_name(dst_name)
                        && dst_sk.is_int()
                        && dst_sk != ScalarKind::I64
                        && let Some(src_sk) = self.scalar_kind_of_ty(&src_ty)
                        && src_sk.is_int()
                        && let (Some(lo), Some(hi)) = (dst_sk.min_i128(), dst_sk.max_i128())
                    {
                        // Prove zero-truncation narrowing casts (e.g., `(0x8b000000 | (rm << 16) | (rn << 5) | rd) as UInt32`)
                        // in L0Fast and record `infallible_casts` + independent kernel witness!
                        let abs = env.eval_abs_int(inner, None);
                        if abs.interval.min >= lo && abs.interval.max <= hi {
                            let ty_dep = self.type_depends_on_active_tparam(&src_ty)
                                || self.type_depends_on_active_tparam(ty);
                            self.record_infallible_cast(expr.id, ty_dep);
                            if let (Ok(alo), Ok(ahi), Ok(rlo), Ok(rhi)) = (
                                i64::try_from(abs.interval.min),
                                i64::try_from(abs.interval.max),
                                i64::try_from(lo),
                                i64::try_from(hi),
                            ) {
                                let rule = taut_prove::proof_kernel::KernelRule::IntervalContains {
                                    lo: alo,
                                    hi: ahi,
                                    req_lo: Some(rlo),
                                    req_hi: Some(rhi),
                                };
                                if taut_prove::proof_kernel::verify_kernel_rule(&rule, None).is_ok() {
                                    self.record_farkas_audit(
                                        format!("infallible narrowing cast `as {}`", dst_name),
                                        rule,
                                    );
                                }
                            }
                        }
                    }
                }
            }
            ExprKind::TryCast { expr: inner, ty } => {
                self.check_type_bounds(ty, expr.span);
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
                match self.eval_refinement_cast(inner, ty, env, smt_int_vars, smt_premises) {
                    CastVerdict::Infallible => {
                        let inner_ty = self.infer_expr_type(inner, var_types);
                        let ty_dep = self.type_depends_on_active_tparam(&inner_ty)
                            || self.type_depends_on_active_tparam(ty);
                        self.record_infallible_cast(expr.id, ty_dep);
                        self.proofs.push(ProofRecord {
                            obligation: format!("`as? {}` proved infallible (check elided)", ty.display_name()),
                            tier: ProofTier::L0Fast,
                            span: expr.span,
                        });
                    }
                    CastVerdict::Disjoint(reason) => {
                        self.diagnostics.push(Diagnostic {
                            code: "E0416".into(),
                            message: format!(
                                "impossible fallible cast `as? {}`: source and target refinements are provably disjoint",
                                ty.display_name()
                            ),
                            span: expr.span,
                            notes: vec![reason],
                            counterexample: BTreeMap::new(),
                        });
                    }
                    CastVerdict::Fallible => {}
                }
            }
            ExprKind::Unsafe(blk) => {
                let prev = self.in_unsafe;
                self.in_unsafe = true;
                let mut u_vars = var_types.clone();
                let mut u_mut = mutable_vars.clone();
                let mut m = active_mutate.clone();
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
                self.in_unsafe = prev;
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
                let raw_tty = self.infer_expr_type(target, var_types);
                self.record_semantic_expr_end_type(target.span, &raw_tty);
                let tty = self.resolve_base_type(&raw_tty);
                // Record authoritative Typed HIR resolution for `Index` read/slice (shared by lower, MIR, LLVM, JIT & LSP).
                let resolved_idx = self.resolve_index_hir_op(expr, index, &raw_tty, &tty);
                self.record_semantic_expr_end_type(expr.span, &resolved_idx.output_ty);
                if expr.id.is_valid() {
                    self.hir.index_ops.insert(expr.id, resolved_idx);
                }
                if matches!(&index.kind, ExprKind::Range { .. }) {
                    // Range slicing (`s[a..b]`, `b[a..b]`, `xs[a..b]`) clamps safely at runtime.
                } else if let TypeExpr::Array { len, .. } = tty {
                    let idx_abs = env.eval_abs_int(index, None);
                    if idx_abs.interval.max < 0 || idx_abs.interval.min >= len as i128 {
                        self.diagnostics.push(Diagnostic {
                            code: "E0410".into(),
                            message: format!(
                                "fixed array index out of bounds for length {}",
                                len
                            ),
                            span: index.span,
                            notes: vec![format!("index interval [{}, {}] outside 0..{}", idx_abs.interval.min, idx_abs.interval.max, len)],
                            counterexample: BTreeMap::new(),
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
                        self.proofs.push(ProofRecord {
                            obligation: format!("array index in bounds 0..{} (elided)", len),
                            tier: ProofTier::L0Fast,
                            span: index.span,
                        });
                    }
                } else if matches!(&tty, TypeExpr::Named { name, .. } if name == "List" || name == "Bytes") {
                    if let Some(lpath) = expr_simple_path(target) {
                        if let Some(tier) = self.try_prove_list_index_in_bounds(
                            target,
                            index,
                            env,
                            smt_int_vars,
                            smt_premises,
                        ) {
                            self.record_proved_safe_index(expr.id);
                            let ob = format!(
                                "list index `{}[...]` proved in bounds `0 <= idx < len({})` (bounds-check elided)",
                                lpath, lpath
                            );
                            if let Some(rule) = self.try_audit_list_bounds_farkas(&lpath, index, env) {
                                self.record_farkas_audit(ob.clone(), rule);
                            }
                            self.proofs.push(ProofRecord {
                                obligation: ob,
                                tier,
                                span: index.span,
                            });
                        }
                    }
                }
            }
            ExprKind::Field { target, field } => {
                if let ExprKind::Ident(ename) = &target.kind {
                    if !var_types.contains_key(ename) {
                        if self.enum_variants.contains_key(&format!("{}.{}", ename, field)) {
                            if let Some(ed) = self.enums.get(ename) {
                                self.check_symbol_visible(ename, ed.span.file_id, target.span);
                            }
                            return;
                        }
                        if self.enums.contains_key(ename) {
                            self.diagnostics.push(Diagnostic {
                                code: "E0206".into(),
                                message: format!("unknown variant `{}` on enum `{}`", field, ename),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                            return;
                        }
                        let use_fid = if target.span.file_id != 0 {
                            target.span.file_id
                        } else {
                            self.cur_file_id
                        };
                        if let Some(imp_path) = self
                            .file_visibility
                            .get(use_fid as usize)
                            .and_then(|v| v.imported_namespaces.get(ename))
                            .map(|(_, p)| p.clone())
                        {
                            self.diagnostics.push(Diagnostic {
                                code: "E0106".into(),
                                message: format!(
                                    "item `{}` not found in module `{}` (`{}`)",
                                    field, ename, imp_path
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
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
                if let TypeExpr::Named { name: rname, .. } = tty {
                    if let Some(rec) = self.records.get(&rname) {
                        if !rec.fields.iter().any(|f| f.name == *field) {
                            self.diagnostics.push(Diagnostic {
                                code: "E0206".into(),
                                message: format!("unknown field `{}` on record `{}`", field, rname),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    } else if let Some(bf) = self.bitfields.get(&rname) {
                        if !bf.fields.iter().any(|f| f.name == *field) {
                            self.diagnostics.push(Diagnostic {
                                code: "E0206".into(),
                                message: format!("unknown field `{}` on bitfield `{}`", field, rname),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    } else if let Some(u) = self.unions.get(&rname) {
                        if !u.fields.iter().any(|f| f.name == *field) {
                            self.diagnostics.push(Diagnostic {
                                code: "E0206".into(),
                                message: format!("unknown field `{}` on union `{}`", field, rname),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        } else if !self.in_unsafe {
                            self.diagnostics.push(Diagnostic {
                                code: "E0800".into(),
                                message: format!(
                                    "reading field `{}` of untagged union `{}` requires an `unsafe` block",
                                    field, rname
                                ),
                                span: expr.span,
                                notes: vec!["wrap union field access in `unsafe { ... }`".into()],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    } else if rname != "Any" && !self.cur_type_params.contains(&rname) {
                        self.diagnostics.push(Diagnostic {
                            code: "E0206".into(),
                            message: format!("unknown field `{}` on type `{}`", field, rname),
                            span: expr.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(),
                        });
                    }
                }
            }
            ExprKind::RecordLit { name, fields, .. } => {
                if let Some(rec) = self.records.get(name) {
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
                if let Some(rec) = self.records.get(name).cloned() {
                    let mut rsubst = BTreeMap::new();
                    if !rec.type_params.is_empty() {
                        fn unify_lit(
                            pat: &TypeExpr,
                            actual: &TypeExpr,
                            tps: &[String],
                            subst: &mut BTreeMap<String, TypeExpr>,
                        ) {
                            match (pat, actual) {
                                (TypeExpr::Named { name, args, .. }, _)
                                    if args.is_empty() && tps.contains(name) =>
                                {
                                    if actual.display_name() != "Any" {
                                        subst.entry(name.clone()).or_insert_with(|| actual.clone());
                                    }
                                }
                                (
                                    TypeExpr::Named { name: pn, args: pa, .. },
                                    TypeExpr::Named { name: an, args: aa, .. },
                                ) if pn == an && pa.len() == aa.len() => {
                                    for (x, y) in pa.iter().zip(aa.iter()) {
                                        unify_lit(x, y, tps, subst);
                                    }
                                }
                                _ => {}
                            }
                        }
                        for (fname, fval) in fields {
                            if let Some(fdecl) = rec.fields.iter().find(|f| f.name == *fname) {
                                let aty = self.infer_expr_type(fval, var_types);
                                unify_lit(&fdecl.ty, &aty, &rec.type_params, &mut rsubst);
                            }
                        }
                        for (tp, def) in &rec.type_param_defaults {
                            rsubst.entry(tp.clone()).or_insert_with(|| def.clone());
                        }
                    }
                    // Check unknown & missing required fields + field type compatibility!
                    let provided_names: BTreeSet<&str> =
                        fields.iter().map(|(n, _)| n.as_str()).collect();
                    for (fname, fval) in fields {
                        if let Some(fdecl) = rec.fields.iter().find(|f| f.name == *fname) {
                            let expected_fty = if rsubst.is_empty() {
                                fdecl.ty.clone()
                            } else {
                                subst_type_expr(&fdecl.ty, &rsubst)
                            };
                            let actual_ty =
                                self.infer_expr_type_expected(fval, Some(&expected_fty), var_types);
                            if !self.types_compatible(&expected_fty, &actual_ty) {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: format!(
                                        "field `{}` of `{}` expects `{}`, found `{}`",
                                        fname,
                                        rec.name,
                                        expected_fty.display_name(),
                                        actual_ty.display_name()
                                    ),
                                    span: fval.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            } else if let Some(bw) = fdecl.bit_width {
                                if !self.is_bool_ty(&expected_fty) {
                                    let max_v = if bw >= 64 {
                                        u64::MAX as i128
                                    } else {
                                        ((1u64 << bw) - 1) as i128
                                    };
                                    let abs = env.eval_abs_int(fval, None);
                                    if abs.interval.max < 0 || abs.interval.min > max_v {
                                        self.diagnostics.push(Diagnostic {
                                            code: "E0410".into(),
                                            message: format!(
                                                "bitfield `{}.{}` ({}-bit) value out of range 0..={}",
                                                rec.name, fname, bw, max_v
                                            ),
                                            span: fval.span,
                                            notes: vec![],
                                            counterexample: BTreeMap::new(),
                                        });
                                    }
                                }
                            }
                        } else {
                            self.diagnostics.push(Diagnostic {
                                code: "E0204".into(),
                                message: format!(
                                    "unknown field `{}` in `{}` literal",
                                    fname, rec.name
                                ),
                                span: fval.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                    for fdecl in &rec.fields {
                        if fdecl.default.is_none() && !provided_names.contains(fdecl.name.as_str()) {
                            self.diagnostics.push(Diagnostic {
                                code: "E0204".into(),
                                message: format!(
                                    "missing required field `{}` in `{}` literal",
                                    fdecl.name, rec.name
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                    self.check_record_construction(
                        &rec,
                        fields,
                        env,
                        smt_int_vars,
                        smt_premises,
                        expr.span,
                    );
                } else if let Some(bf) = self.bitfields.get(name).cloned() {
                    self.check_bitfield_lit(
                        &bf,
                        fields,
                        env,
                        smt_int_vars,
                        smt_premises,
                        var_types,
                        expr.span,
                    );
                } else if let Some(u) = self.unions.get(name).cloned() {
                    if fields.len() != 1 {
                        self.diagnostics.push(Diagnostic {
                            code: "E0204".into(),
                            message: format!(
                                "union `{}` literal must initialize exactly 1 field, found {}",
                                u.name,
                                fields.len()
                            ),
                            span: expr.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(),
                        });
                    }
                    for (fname, fval) in fields {
                        if let Some(uf) = u.fields.iter().find(|f| f.name == *fname) {
                            let actual =
                                self.infer_expr_type_expected(fval, Some(&uf.ty), var_types);
                            if !self.types_compatible(&uf.ty, &actual) {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: format!(
                                        "union field `{}.{}` expects `{}`, found `{}`",
                                        u.name,
                                        fname,
                                        uf.ty.display_name(),
                                        actual.display_name()
                                    ),
                                    span: fval.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        } else {
                            self.diagnostics.push(Diagnostic {
                                code: "E0204".into(),
                                message: format!(
                                    "unknown field `{}` in union `{}` literal",
                                    fname, u.name
                                ),
                                span: fval.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                }
            }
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
            ExprKind::Block(blk) => {
                let mut b_vars = var_types.clone();
                let mut b_mut = mutable_vars.clone();
                let mut m = active_mutate.clone();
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
            }
            ExprKind::GenericInst { expr: inner, .. } => {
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
            }
            ExprKind::Ident(name) => {
                if !self.cur_shadowed_consts.contains(name) {
                    if let Some((cdecl, _, _)) = self.consts.get(name) {
                        let def_fid = cdecl.span.file_id;
                        self.check_symbol_visible(name, def_fid, expr.span);
                    }
                }
                if !var_types.contains_key(name) {
                    if let Some(cands) = self.fn_overloads.get(name) {
                        let any_vis = cands
                            .iter()
                            .any(|c| self.is_symbol_visible_quiet(name, c.span.file_id, expr.span));
                        if !any_vis {
                            if let Some(pub_c) = cands.iter().find(|c| c.is_pub) {
                                let def_fid = pub_c.span.file_id;
                                self.check_symbol_visible(name, def_fid, expr.span);
                            }
                        }
                    } else if !self.is_value_ident_defined(name, var_types) {
                        let disp = unshadow_semantic_name(name).unwrap_or_else(|| name.clone());
                        self.diagnostics.push(Diagnostic {
                            code: "E0201".into(),
                            message: format!(
                                "undefined variable `{}` in `{}`",
                                disp, cur_fn.name
                            ),
                            span: expr.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(),
                        });
                    }
                }
            }
            _ => {}
        }
    }

    pub(super) fn is_value_ident_defined(
        &self,
        name: &str,
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> bool {
        var_types.contains_key(name)
            || name == "None"
            || name == "_"
            || (!self.cur_shadowed_consts.contains(name) && self.consts.contains_key(name))
            || self.enum_variants.contains_key(name)
            || self.fn_overloads.contains_key(name)
            || self.all_fns.contains_key(name)
            || self.extern_fns.contains_key(name)
            || self.cur_type_params.contains(name)
            || taut_syntax::builtins::lookup_builtin_decl(name).is_some()
    }

    pub(super) fn check_spec_expr_idents_defined(
        &mut self,
        expr: &Expr,
        var_types: &BTreeMap<String, TypeExpr>,
        bound: &BTreeSet<String>,
        allow_result: bool,
        cur_fn_name: &str,
    ) {
        match &expr.kind {
            ExprKind::Ident(name) => {
                if bound.contains(name)
                    || (allow_result && name == "result")
                    || self.is_value_ident_defined(name, var_types)
                {
                    return;
                }
                let disp = unshadow_semantic_name(name).unwrap_or_else(|| name.clone());
                self.diagnostics.push(Diagnostic {
                    code: "E0201".into(),
                    message: format!(
                        "undefined variable `{}` in specification of `{}`",
                        disp, cur_fn_name
                    ),
                    span: expr.span,
                    notes: vec![],
                    counterexample: BTreeMap::new(),
                });
            }
            ExprKind::Binary { left, right, .. } => {
                self.check_spec_expr_idents_defined(left, var_types, bound, allow_result, cur_fn_name);
                self.check_spec_expr_idents_defined(right, var_types, bound, allow_result, cur_fn_name);
            }
            ExprKind::Unary { expr: inner, .. }
            | ExprKind::Await(inner)
            | ExprKind::Old(inner)
            | ExprKind::Try(inner)
            | ExprKind::Cast { expr: inner, .. }
            | ExprKind::TryCast { expr: inner, .. }
            | ExprKind::GenericInst { expr: inner, .. }
            | ExprKind::TupleIndex { target: inner, .. }
            | ExprKind::ArrayRepeat { value: inner, .. } => {
                self.check_spec_expr_idents_defined(inner, var_types, bound, allow_result, cur_fn_name);
            }
            ExprKind::Index { target, index } => {
                self.check_spec_expr_idents_defined(target, var_types, bound, allow_result, cur_fn_name);
                self.check_spec_expr_idents_defined(index, var_types, bound, allow_result, cur_fn_name);
            }
            ExprKind::Range { start, end } => {
                self.check_spec_expr_idents_defined(start, var_types, bound, allow_result, cur_fn_name);
                self.check_spec_expr_idents_defined(end, var_types, bound, allow_result, cur_fn_name);
            }
            ExprKind::Field { target, field } => {
                if let ExprKind::Ident(ename) = &target.kind {
                    if !var_types.contains_key(ename)
                        && !bound.contains(ename)
                        && (self.enum_variants.contains_key(&format!("{}.{}", ename, field))
                            || self.is_known_type_name(ename))
                    {
                        return;
                    }
                }
                self.check_spec_expr_idents_defined(target, var_types, bound, allow_result, cur_fn_name);
            }
            ExprKind::Call { callee, args } => {
                let skip_arg0 = matches!(
                    &callee.kind,
                    ExprKind::Ident(fname)
                        if matches!(fname.as_str(), "size_of" | "align_of" | "offset_of" | "reveal" | "c_fn_ptr")
                );
                if let ExprKind::Field { target, .. } = &callee.kind {
                    let is_static_recv = matches!(
                        &target.kind,
                        ExprKind::Ident(tname) if !var_types.contains_key(tname) && !bound.contains(tname) && self.is_known_type_name(tname)
                    ) || matches!(
                        &target.kind,
                        ExprKind::GenericInst { expr: inner, .. }
                            if matches!(&inner.kind, ExprKind::Ident(tname) if !var_types.contains_key(tname) && !bound.contains(tname) && self.is_known_type_name(tname))
                    );
                    if !is_static_recv {
                        self.check_spec_expr_idents_defined(target, var_types, bound, allow_result, cur_fn_name);
                    }
                }
                for (idx, a) in args.iter().enumerate() {
                    if idx == 0 && skip_arg0 {
                        continue;
                    }
                    self.check_spec_expr_idents_defined(&a.value, var_types, bound, allow_result, cur_fn_name);
                }
            }
            ExprKind::Quantifier { var, var_ty, triggers, lo, hi, body, .. } => {
                if var_ty.is_none() {
                    self.check_spec_expr_idents_defined(lo, var_types, bound, allow_result, cur_fn_name);
                    self.check_spec_expr_idents_defined(hi, var_types, bound, allow_result, cur_fn_name);
                }
                let mut inner_bound = bound.clone();
                inner_bound.insert(var.clone());
                for t in triggers {
                    self.check_spec_expr_idents_defined(t, var_types, &inner_bound, allow_result, cur_fn_name);
                }
                self.check_spec_expr_idents_defined(body, var_types, &inner_bound, allow_result, cur_fn_name);
            }
            ExprKind::If { cond, then_block, else_branch } => {
                self.check_spec_expr_idents_defined(cond, var_types, bound, allow_result, cur_fn_name);
                let mut tb = bound.clone();
                for st in &then_block.stmts {
                    if let Stmt::Let { name, value, .. } = st {
                        self.check_spec_expr_idents_defined(value, var_types, &tb, allow_result, cur_fn_name);
                        tb.insert(name.clone());
                    }
                }
                if let Some(t) = &then_block.tail {
                    self.check_spec_expr_idents_defined(t, var_types, &tb, allow_result, cur_fn_name);
                }
                if let Some(eb) = else_branch {
                    self.check_spec_expr_idents_defined(eb, var_types, bound, allow_result, cur_fn_name);
                }
            }
            ExprKind::Block(blk) | ExprKind::Unsafe(blk) | ExprKind::Comptime(blk) => {
                let mut bb = bound.clone();
                for st in &blk.stmts {
                    if let Stmt::Let { name, value, .. } = st {
                        self.check_spec_expr_idents_defined(value, var_types, &bb, allow_result, cur_fn_name);
                        bb.insert(name.clone());
                    }
                }
                if let Some(t) = &blk.tail {
                    self.check_spec_expr_idents_defined(t, var_types, &bb, allow_result, cur_fn_name);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.check_spec_expr_idents_defined(scrutinee, var_types, bound, allow_result, cur_fn_name);
                for arm in arms {
                    let mut ab = bound.clone();
                    for pat in &arm.patterns {
                        collect_pattern_bindings(pat, &mut ab);
                    }
                    if let Some(g) = &arm.guard {
                        self.check_spec_expr_idents_defined(g, var_types, &ab, allow_result, cur_fn_name);
                    }
                    self.check_spec_expr_idents_defined(&arm.body, var_types, &ab, allow_result, cur_fn_name);
                }
            }
            ExprKind::Lambda { params, body, .. } => {
                let mut lb = bound.clone();
                for p in params {
                    lb.insert(p.name.clone());
                }
                self.check_spec_expr_idents_defined(body, var_types, &lb, allow_result, cur_fn_name);
            }
            ExprKind::Tuple(xs) | ExprKind::List(xs) => {
                for e in xs {
                    self.check_spec_expr_idents_defined(e, var_types, bound, allow_result, cur_fn_name);
                }
            }
            ExprKind::RecordLit { fields, .. } => {
                for (_, e) in fields {
                    self.check_spec_expr_idents_defined(e, var_types, bound, allow_result, cur_fn_name);
                }
            }
            _ => {}
        }
    }

}
