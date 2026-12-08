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
                            if matches!(op, BinOp::BitAnd | BinOp::BitOr | BinOp::Shr) {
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
                let src_ok = self.scalar_kind_of_ty(&src_ty).is_some()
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
            ExprKind::Loop { label, invariants, body } => {
                if cur_fn.is_ghost || self.in_ghost {
                    self.diagnostics.push(Diagnostic {
                        code: "E0433".into(),
                        message: format!(
                            "unbounded `loop` is forbidden inside `ghost`/proof context in `{}` (total correctness required)",
                            cur_fn.name
                        ),
                        span: expr.span,
                        notes: vec![
                            "ghost lemmas are erased at runtime; unbounded loops can vacuously prove `false`".into(),
                            "use `while <cond> invariant ... decreases <measure> { ... }` instead".into(),
                        ],
                        counterexample: BTreeMap::new(),
                    });
                }
                for inv in invariants {
                    self.check_predicate_obligation(
                        inv,
                        None,
                        env,
                        smt_int_vars,
                        smt_premises,
                        &format!("loop invariant (base case) in `{}`", cur_fn.name),
                        "E0431",
                        "E0431",
                        inv.span,
                    );
                }
                let mut mutated = BTreeSet::new();
                self.collect_mutated_targets_in_block(body, var_types, &mut mutated);
                self.widen_mutated_targets(&mutated, env, smt_int_vars, smt_premises, var_types);
                let mut b_env = env.clone();
                let mut b_smt_vars = smt_int_vars.clone();
                let mut b_premises = smt_premises.clone();
                for inv in invariants {
                    b_env.assume_expr(inv, None);
                    if self.expr_smt_encodable(inv) {
                        b_premises.push((inv.clone(), BTreeMap::new()));
                    }
                }
                let mut b_vars = var_types.clone();
                let mut b_mut = mutable_vars.clone();
                let mut m = active_mutate.clone();
                let mut b_sr = false;
                self.loop_stack.push((label.clone(), true));
                if let Some(btail) = self.check_block(
                    body,
                    cur_fn,
                    &mut b_env,
                    &mut b_smt_vars,
                    &mut b_premises,
                    &mut b_vars,
                    &mut b_mut,
                    &mut m,
                    &mut b_sr,
                ) {
                    self.check_unused_must_use_expr(&btail, &cur_fn.name, &b_vars, btail.span);
                }
                self.loop_stack.pop();
                if !block_always_diverges(body) {
                    for inv in invariants {
                        self.check_predicate_obligation(
                            inv,
                            None,
                            &b_env,
                            &b_smt_vars,
                            &b_premises,
                            &format!("loop invariant (inductive step) in `{}`", cur_fn.name),
                            "E0432",
                            "E0432",
                            inv.span,
                        );
                    }
                }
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
                    }
                }
            }
            _ => {}
        }
    }

    #[inline(never)]
    pub(super) fn check_reveal_call(&mut self, args: &[CallArg], env: &mut L0Env, span: Span) {
        if args.len() != 1 {
            self.diagnostics.push(Diagnostic {
                code: "E0202".into(),
                message: format!("`reveal` expects 1 function identifier, found {}", args.len()),
                span,
                notes: vec!["usage: `reveal(my_opaque_fn)` inside a proof block".into()],
                counterexample: BTreeMap::new(),
            });
            return;
        }
        match &args[0].value.kind {
            ExprKind::Ident(target_fn) => {
                if self.all_fns.contains_key(target_fn) || self.pure_fns.contains_key(target_fn) {
                    self.cur_revealed_fns.insert(target_fn.clone());
                    env.revealed_fns.insert(target_fn.clone());
                    self.proofs.push(ProofRecord {
                        obligation: format!("reveal `{}` definition in proof scope", target_fn),
                        tier: ProofTier::L0Fast,
                        span,
                    });
                } else {
                    self.diagnostics.push(Diagnostic {
                        code: "E0201".into(),
                        message: format!("`reveal` target `{}` is not a known function", target_fn),
                        span: args[0].value.span,
                        notes: vec![],
                        counterexample: BTreeMap::new(),
                    });
                }
            }
            _ => {
                self.diagnostics.push(Diagnostic {
                    code: "E0205".into(),
                    message: "`reveal` expects a function identifier (e.g. `reveal(fee)`)".into(),
                    span: args[0].value.span,
                    notes: vec![],
                    counterexample: BTreeMap::new(),
                });
            }
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_expr_if(
        &mut self,
        cond: &Expr,
        then_block: &Block,
        else_branch: &Option<Box<Expr>>,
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
            cond,
            cur_fn,
            env,
            smt_int_vars,
            smt_premises,
            var_types,
            mutable_vars,
            active_mutate,
            saw_return,
        );
        let pre_env = Box::new(env.clone());
        let mut then_env = Box::new(env.clone());
        then_env.assume_expr(cond, None);
        then_env.assume_float_expr(cond, None);
        let mut then_smt_vars = smt_int_vars.clone();
        let mut then_premises = smt_premises.clone();
        then_premises.push((cond.clone(), BTreeMap::new()));
        let mut then_vars = var_types.clone();
        let mut then_mut = mutable_vars.clone();
        let mut m = active_mutate.clone();
        self.check_block(
            then_block,
            cur_fn,
            &mut then_env,
            &mut then_smt_vars,
            &mut then_premises,
            &mut then_vars,
            &mut then_mut,
            &mut m,
            saw_return,
        );
        let mut else_state: Option<(
            Box<L0Env>,
            BTreeSet<String>,
            Vec<(Expr, BTreeMap<String, String>)>,
        )> = None;
        if let Some(eb) = else_branch {
            let neg_cond = Expr {
                kind: ExprKind::Unary {
                    op: UnOp::Not,
                    expr: Box::new(cond.clone()),
                },
                span: cond.span,
                id: Default::default(),
            };
            let mut else_env = Box::new(env.clone());
            else_env.assume_expr(&neg_cond, None);
            else_env.assume_float_expr(&neg_cond, None);
            let mut else_smt_vars = smt_int_vars.clone();
            let mut else_premises = smt_premises.clone();
            else_premises.push((neg_cond, BTreeMap::new()));
            self.check_expr(
                eb,
                cur_fn,
                &mut else_env,
                &mut else_smt_vars,
                &mut else_premises,
                var_types,
                mutable_vars,
                active_mutate,
                saw_return,
            );
            else_state = Some((else_env, else_smt_vars, else_premises));
        }
        let then_diverges = block_always_diverges(then_block);
        let else_diverges = else_branch.as_deref().is_some_and(expr_always_diverges);
        let mut mutated = BTreeSet::new();
        self.collect_mutated_targets_in_block(then_block, var_types, &mut mutated);
        if let Some(eb) = else_branch {
            self.collect_mutated_targets_in_expr(eb, var_types, &mut mutated);
        }
        match (then_diverges, else_diverges) {
            (false, true) => {
                *env = *then_env;
                *smt_int_vars = then_smt_vars;
                *smt_premises = then_premises;
            }
            (true, false) => {
                if let Some((e_env, e_vars, e_prems)) = else_state {
                    *env = *e_env;
                    *smt_int_vars = e_vars;
                    *smt_premises = e_prems;
                }
            }
            (true, true) => {
                if !mutated.is_empty() {
                    self.widen_mutated_targets(
                        &mutated,
                        env,
                        smt_int_vars,
                        smt_premises,
                        var_types,
                    );
                }
            }
            (false, false) => {
                if !mutated.is_empty() {
                    let mut branch_envs = Vec::with_capacity(2);
                    branch_envs.push(*then_env);
                    if let Some((e_env, _, _)) = else_state {
                        branch_envs.push(*e_env);
                    } else {
                        branch_envs.push(*pre_env);
                    }
                    let mut cond_mut = BTreeSet::new();
                    self.collect_mutated_targets_in_expr(cond, var_types, &mut cond_mut);
                    let phi_ctx = if cond_mut.is_empty() && self.expr_smt_encodable(cond) {
                        Some((cond, then_block, else_branch.as_deref()))
                    } else {
                        None
                    };
                    self.merge_mutated_targets_after_branches(
                        &mutated,
                        &branch_envs,
                        phi_ctx,
                        env,
                        smt_int_vars,
                        smt_premises,
                        var_types,
                    );
                }
            }
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_expr_match(
        &mut self,
        expr: &Expr,
        scrutinee: &Expr,
        arms: &[MatchArm],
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
            scrutinee,
            cur_fn,
            env,
            smt_int_vars,
            smt_premises,
            var_types,
            mutable_vars,
            active_mutate,
            saw_return,
        );
        let st = self.infer_expr_type(scrutinee, var_types);
        self.validate_match_patterns(&st, arms);
        self.check_match_exhaustiveness(&st, arms, cur_fn, expr.span);
        // Running fallthrough state across match arms so side effects from a failed
        // earlier arm guard (`pat1 if { x = 2; false } => ...`) are soundly merged
        // before checking subsequent arms!
        let mut fall_env = Box::new(env.clone());
        let mut fall_smt_vars = smt_int_vars.clone();
        let mut fall_premises = smt_premises.clone();
        let mut mutated = BTreeSet::new();
        let mut branch_envs: Vec<L0Env> = Vec::new();
        for arm in arms {
            let mut arm_vars = var_types.clone();
            self.bind_match_arm_types(&st, arm, &mut arm_vars);
            if let Some(g) = &arm.guard {
                self.collect_mutated_targets_in_expr(g, &arm_vars, &mut mutated);
            }
            self.collect_mutated_targets_in_expr(&arm.body, &arm_vars, &mut mutated);
            let mut arm_env = Box::new((*fall_env).clone());
            let mut arm_smt_vars = fall_smt_vars.clone();
            let mut arm_premises = fall_premises.clone();
            // Assume type facts for all bound pattern variables (including nested & tuple patterns)
            let mut bound_names = BTreeSet::new();
            for p in &arm.patterns {
                collect_pattern_bindings(p, &mut bound_names);
            }
            let arm_scope_span = arm
                .guard
                .as_ref()
                .map(|g| g.span.merge(arm.body.span))
                .unwrap_or(arm.body.span);
            let mut arm_scope_vars = BTreeMap::new();
            for bname in &bound_names {
                if let Some(bty) = arm_vars.get(bname).cloned() {
                    if let Some(clean) = unshadow_semantic_name(bname) {
                        self.push_semantic_binding_def(arm_scope_span, clean.clone(), arm.span);
                        if let Some(disp) = semantic_display_type(&bty) {
                            arm_scope_vars.insert(clean, disp);
                        }
                    }
                    self.assume_type_facts(
                        bname,
                        &bty,
                        &mut arm_env,
                        &mut arm_smt_vars,
                        &mut arm_premises,
                    );
                }
            }
            self.push_semantic_scope(arm_scope_span, arm_scope_vars);
            // Narrow L0 intervals & Z3 facts for integer/range/`@` binding patterns!
            if !arm.patterns.is_empty() {
                let pat_interval = |p: &Pattern| -> Option<(i128, i128)> {
                    fn inner(p: &Pattern) -> Option<(i128, i128)> {
                        match p {
                            Pattern::Int(n, _) => Some((*n as i128, *n as i128)),
                            Pattern::Range { start, end, inclusive, .. } => {
                                let hi = if *inclusive { *end as i128 } else { (*end as i128) - 1 };
                                let lo = *start as i128;
                                if lo <= hi { Some((lo, hi)) } else { None }
                            }
                            Pattern::Bind { pat, .. } => inner(pat),
                            _ => None,
                        }
                    }
                    inner(p)
                };
                let mut hull: Option<(i128, i128)> = None;
                let mut all_int_ranges = true;
                for p in &arm.patterns {
                    if let Some((lo, hi)) = pat_interval(p) {
                        hull = Some(match hull {
                            None => (lo, hi),
                            Some((a, b)) => (a.min(lo), b.max(hi)),
                        });
                    } else {
                        all_int_ranges = false;
                    }
                    // Direct `name @ pat` binding narrowing
                    if let Pattern::Bind { name, pat, span } = p {
                        if name != "_" {
                            if let Some((lo, hi)) = pat_interval(pat) {
                                let iv = taut_prove::l0::AbsInt::top().refine_interval(taut_prove::l0::Interval { min: lo, max: hi });
                                arm_env.ints.insert(name.clone(), iv);
                                arm_smt_vars.insert(name.clone());
                                if lo >= i64::MIN as i128 && hi <= i64::MAX as i128 {
                                    let ge = Expr {
                                        kind: ExprKind::Binary {
                                            op: BinOp::Ge,
                                            left: Box::new(Expr { kind: ExprKind::Ident(name.clone()), span: *span , id: Default::default() }),
                                            right: Box::new(Expr { kind: ExprKind::Int(lo as i64), span: *span , id: Default::default() }),
                                        },
                                        span: *span,
                                     id: Default::default() };
                                    let le = Expr {
                                        kind: ExprKind::Binary {
                                            op: BinOp::Le,
                                            left: Box::new(Expr { kind: ExprKind::Ident(name.clone()), span: *span , id: Default::default() }),
                                            right: Box::new(Expr { kind: ExprKind::Int(hi as i64), span: *span , id: Default::default() }),
                                        },
                                        span: *span,
                                     id: Default::default() };
                                    arm_premises.push((ge, BTreeMap::new()));
                                    arm_premises.push((le, BTreeMap::new()));
                                }
                            }
                        }
                    }
                }
                if all_int_ranges {
                    if let (Some((lo, hi)), ExprKind::Ident(sname)) = (hull, &scrutinee.kind) {
                        let iv = taut_prove::l0::AbsInt::top().refine_interval(taut_prove::l0::Interval { min: lo, max: hi });
                        arm_env.ints.insert(sname.clone(), iv);
                        arm_smt_vars.insert(sname.clone());
                        if lo >= i64::MIN as i128 && hi <= i64::MAX as i128 {
                            let sp = arm.span;
                            let ge = Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Ge,
                                    left: Box::new(Expr { kind: ExprKind::Ident(sname.clone()), span: sp , id: Default::default() }),
                                    right: Box::new(Expr { kind: ExprKind::Int(lo as i64), span: sp , id: Default::default() }),
                                },
                                span: sp,
                             id: Default::default() };
                            let le = Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Le,
                                    left: Box::new(Expr { kind: ExprKind::Ident(sname.clone()), span: sp , id: Default::default() }),
                                    right: Box::new(Expr { kind: ExprKind::Int(hi as i64), span: sp , id: Default::default() }),
                                },
                                span: sp,
                             id: Default::default() };
                            arm_premises.push((ge, BTreeMap::new()));
                            arm_premises.push((le, BTreeMap::new()));
                        }
                    }
                }
            }
            let prev_adt_vars = self.cur_adt_vars.clone();
            let prev_adt_subterms = self.cur_adt_subterms.clone();
            self.assume_adt_match_arm_facts(
                scrutinee,
                &st,
                arm,
                &mut arm_smt_vars,
                &mut arm_premises,
            );
            if let Some(g) = &arm.guard {
                let mut guard_muts = BTreeSet::new();
                self.collect_mutated_targets_in_expr(g, &arm_vars, &mut guard_muts);
                // Keep only targets rooted outside this arm's local pattern bindings
                guard_muts.retain(|tgt| {
                    !bound_names
                        .iter()
                        .any(|b| crate::l0::key_matches_var(tgt, b))
                });
                self.check_expr(
                    g,
                    cur_fn,
                    &mut arm_env,
                    &mut arm_smt_vars,
                    &mut arm_premises,
                    &arm_vars,
                    mutable_vars,
                    active_mutate,
                    saw_return,
                );
                if !guard_muts.is_empty() {
                    let pre_arm_fall = (*fall_env).clone();
                    let post_guard_env = (*arm_env).clone();
                    self.merge_mutated_targets_after_branches(
                        &guard_muts,
                        &[pre_arm_fall, post_guard_env],
                        None,
                        &mut fall_env,
                        &mut fall_smt_vars,
                        &mut fall_premises,
                        var_types,
                    );
                }
                arm_env.assume_expr(g, None);
                arm_env.assume_float_expr(g, None);
                if self.expr_smt_encodable(g) {
                    arm_premises.push((g.clone(), BTreeMap::new()));
                }
            }
            self.check_expr(
                &arm.body,
                cur_fn,
                &mut arm_env,
                &mut arm_smt_vars,
                &mut arm_premises,
                &arm_vars,
                mutable_vars,
                active_mutate,
                saw_return,
            );
            self.cur_adt_vars = prev_adt_vars;
            self.cur_adt_subterms = prev_adt_subterms;
            if !expr_always_diverges(&arm.body) {
                branch_envs.push(*arm_env);
            }
        }
        if !mutated.is_empty() {
            if branch_envs.is_empty() {
                self.widen_mutated_targets(
                    &mutated,
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
                );
            } else {
                // Conservatively include running fallthrough state if match has guards without an unguarded fallback
                let has_unguarded_catchall = arms.iter().any(|a| {
                    a.guard.is_none()
                        && a.patterns.iter().any(pattern_is_irrefutable)
                });
                if !has_unguarded_catchall && arms.iter().any(|a| a.guard.is_some()) {
                    branch_envs.push(*fall_env);
                }
                self.merge_mutated_targets_after_branches(
                    &mutated,
                    &branch_envs,
                    None,
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
                );
            }
        }
    }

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
        // Check non-lambda arguments upfront; lambda arguments are checked with bidirectional expected fn types!
        for a in args {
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
        let mut lambdas_checked = false;
        match &callee.kind {
            ExprKind::Field { target, field }
                if field == "parse"
                    && matches!(&target.kind, ExprKind::Ident(rname) if self.records.contains_key(rname) && self.resolve_assoc_method_sig(rname, "parse").is_none()) =>
            {
                if let ExprKind::Ident(rname) = &target.kind {
                    if let Some(rec) = self.records.get(rname) {
                        if args.len() != rec.fields.len() {
                            self.diagnostics.push(Diagnostic {
                                code: "E0202".into(),
                                message: format!(
                                    "`{}.parse` expects {} argument(s), found {}",
                                    rname,
                                    rec.fields.len(),
                                    args.len()
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                }
            }
            ExprKind::Field { target, field } => {
                let is_enum_ctor = matches!(&target.kind, ExprKind::Ident(ename)
                    if self.enum_variants.contains_key(&format!("{}.{}", ename, field)));
                if is_enum_ctor {
                    if let ExprKind::Ident(ename) = &target.kind {
                        if let Some(vi) =
                            self.enum_variants.get(&format!("{}.{}", ename, field)).cloned()
                        {
                            self.check_variant_ctor_args(&format!("{}.{}", ename, field), &vi, args, var_types, expr.span);
                        }
                    }
                } else if let ExprKind::GenericInst { expr: inner, type_args } = &target.kind {
                    if let ExprKind::Ident(tname) = &inner.kind {
                        if !var_types.contains_key(tname) && self.is_known_type_name(tname) {
                            let inst_ty = TypeExpr::Named {
                                name: tname.clone(),
                                version: None,
                                args: type_args.clone(),
                                span: inner.span,
                            };
                            self.check_type_bounds(&inst_ty, inner.span);
                            let raw_cands = self.resolve_assoc_method_candidates(tname, field);
                            if !raw_cands.is_empty() {
                                let inst_cands: Vec<FnDecl> = raw_cands
                                    .iter()
                                    .map(|m| self.instantiate_container_method(m, tname, type_args))
                                    .collect();
                                match self.select_overload(
                                    &format!("{}.{}", inst_ty.display_name(), field),
                                    &inst_cands,
                                    false,
                                    &[],
                                    args,
                                    var_types,
                                    expr.span,
                                ) {
                                    Ok(inst0) => {
                                        if let Some(mdecl) = raw_cands.first() {
                                            for (tp, ta) in mdecl.type_params.iter().zip(type_args.iter()) {
                                                if ta.display_name() != "Any" && !self.cur_type_params.contains(&ta.display_name()) {
                                                    if let Some(bounds) = mdecl.type_param_bounds.get(tp) {
                                                        for b in bounds {
                                                            if !self.type_implements(ta, b) {
                                                                self.diagnostics.push(Diagnostic {
                                                                    code: "E0505".into(),
                                                                    message: format!(
                                                                        "type `{}` does not satisfy interface bound `{}` for type parameter `{}` of `{}.{}`",
                                                                        ta.display_name(),
                                                                        b,
                                                                        tp,
                                                                        tname,
                                                                        field
                                                                    ),
                                                                    span: expr.span,
                                                                    notes: vec![format!("add `impl {} for {} {{ ... }}`", b, ta.display_name())],
                                                                    counterexample: BTreeMap::new(),
                                                                });
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                        let inst = self.instantiate_assoc_method_from_args(&inst0, args, var_types);
                                        self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                        self.record_hir_method_call(
                                            expr,
                                            inst_ty.clone(),
                                            field,
                                            false,
                                            &inst,
                                            type_args.clone(),
                                            inst0.span,
                                        );
                                        self.check_method_call_contract(
                                            &format!("{}.{}", inst_ty.display_name(), field),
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
                                        lambdas_checked = true;
                                    }
                                    Err(diag) => {
                                        self.diagnostics.push(diag);
                                        lambdas_checked = true;
                                    }
                                }
                            } else if field == "empty"
                                && args.is_empty()
                                && matches!(
                                    tname.as_str(),
                                    "GhostSeq" | "GhostMap" | "GhostSet" | "GhostMultiset"
                                )
                            {
                                lambdas_checked = true;
                            } else {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0207".into(),
                                    message: format!(
                                        "unknown associated method `{}` on type `{}`",
                                        field, tname
                                    ),
                                    span: expr.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        }
                    }
                } else if let ExprKind::Ident(tname) = &target.kind {
                    if !var_types.contains_key(tname) && self.is_known_type_name(tname) {
                        if let Some(def_fid) = self.lookup_type_def_file_id(tname) {
                            self.check_symbol_visible(tname, def_fid, target.span);
                        }
                        // Built-in Ghost Mathematical Views: `GhostSeq.empty()`, `GhostMap.empty()`,
                        // `GhostSet.empty()`, `GhostMultiset.empty()`
                        if field == "empty"
                            && args.is_empty()
                            && matches!(
                                tname.as_str(),
                                "GhostSeq" | "GhostMap" | "GhostSet" | "GhostMultiset"
                            )
                        {
                            lambdas_checked = true;
                        // Bitfield `from_raw(val)` constructor
                        } else if field == "from_raw" && self.bitfields.contains_key(tname) {
                            if args.len() != 1 {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0202".into(),
                                    message: format!(
                                        "`{}.from_raw` expects 1 argument, found {}",
                                        tname,
                                        args.len()
                                    ),
                                    span: expr.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                            lambdas_checked = true;
                        } else if let Some(res) = self.resolve_assoc_method_overload(tname, field, &[], args, var_types, expr.span) {
                            match res {
                                Ok(mdecl) => {
                                    let inst = self.instantiate_assoc_method_from_args(&mdecl, args, var_types);
                                    self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                    self.record_hir_method_call(
                                        expr,
                                        named_ty(tname),
                                        field,
                                        false,
                                        &inst,
                                        Vec::new(),
                                        mdecl.span,
                                    );
                                    self.check_method_call_contract(
                                        &format!("{}.{}", tname, field),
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
                                Err(diag) => self.diagnostics.push(diag),
                            }
                            lambdas_checked = true;
                        } else {
                            self.diagnostics.push(Diagnostic {
                                code: "E0207".into(),
                                message: format!(
                                    "unknown associated method `{}` on type `{}`",
                                    field, tname
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    } else if !var_types.contains_key(tname)
                        && self
                            .file_visibility
                            .get(if target.span.file_id != 0 {
                                target.span.file_id as usize
                            } else {
                                self.cur_file_id as usize
                            })
                            .is_some_and(|v| v.imported_namespaces.contains_key(tname))
                    {
                        let use_fid = if target.span.file_id != 0 {
                            target.span.file_id
                        } else {
                            self.cur_file_id
                        };
                        let imp_path = self.file_visibility[use_fid as usize]
                            .imported_namespaces
                            .get(tname)
                            .map(|(_, p)| p.clone())
                            .unwrap_or_default();
                        self.diagnostics.push(Diagnostic {
                            code: "E0106".into(),
                            message: format!(
                                "item `{}` not found in module `{}` (`{}`)",
                                field, tname, imp_path
                            ),
                            span: expr.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(),
                        });
                        lambdas_checked = true;
                    } else {
                        // Receiver method call on variable `target.field(args)` (or callable record field!)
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
                        let recv_ty = self.infer_expr_type(target, var_types);
                        self.record_semantic_expr_end_type(target.span, &recv_ty);
                        if field == "raw"
                            && matches!(self.resolve_base_type(&recv_ty), TypeExpr::Named { ref name, .. } if self.bitfields.contains_key(name))
                        {
                            if !args.is_empty() {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0202".into(),
                                    message: "bitfield `.raw()` expects 0 arguments".into(),
                                    span: expr.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                            lambdas_checked = true;
                        } else if let Some(res) = self.resolve_method_overload(&recv_ty, field, &[], args, var_types, expr.span) {
                            match res {
                                Ok(mdecl) => {
                                    let inst = self.instantiate_method_from_args(&mdecl, true, args, var_types);
                                    self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                    self.record_hir_method_call(
                                        expr,
                                        recv_ty.clone(),
                                        field,
                                        true,
                                        &inst,
                                        Vec::new(),
                                        mdecl.span,
                                    );
                                    self.check_method_call_contract(
                                        &format!("{}.{}", recv_ty.display_name(), field),
                                        &inst,
                                        Some(target),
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
                                Err(diag) => self.diagnostics.push(diag),
                            }
                            lambdas_checked = true;
                        } else {
                            let raw_fty = self.infer_expr_type(callee, var_types);
                            if let TypeExpr::Fn { params, .. } = self.resolve_base_type(&raw_fty) {
                                self.check_indirect_fn_call(
                                    &format!("{}.{}", recv_ty.display_name(), field),
                                    &params,
                                    args,
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                    var_types,
                                    expr.span,
                                );
                                lambdas_checked = true;
                            } else if let Some(res) = self.resolve_method_overload(&raw_fty, "call", &[], args, var_types, expr.span) {
                                match res {
                                    Ok(cm) => {
                                        let inst = self.instantiate_method_from_args(&cm, true, args, var_types);
                                        self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                        self.record_hir_method_call(
                                            expr,
                                            raw_fty.clone(),
                                            "call",
                                            true,
                                            &inst,
                                            Vec::new(),
                                            cm.span,
                                        );
                                        self.check_method_call_contract(
                                            &format!("{}.call", raw_fty.display_name()),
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
                                    Err(diag) => self.diagnostics.push(diag),
                                }
                                lambdas_checked = true;
                            } else if self.builtin_structural_method_ret(&recv_ty, field, args.len()).is_some()
                                || (field == "into" && args.is_empty() && self.has_any_from_impl_for_src(&recv_ty))
                            {
                                lambdas_checked = true;
                            } else if recv_ty.display_name() != "Any" {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0207".into(),
                                    message: format!(
                                        "unknown method `{}` on type `{}`",
                                        field,
                                        recv_ty.display_name()
                                    ),
                                    span: expr.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        }
                    }
                } else {
                    // Receiver method call on arbitrary expression `(expr).field(args)`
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
                    let recv_ty = self.infer_expr_type(target, var_types);
                    self.record_semantic_expr_end_type(target.span, &recv_ty);
                    if let Some(res) = self.resolve_method_overload(&recv_ty, field, &[], args, var_types, expr.span) {
                        match res {
                            Ok(mdecl) => {
                                let inst = self.instantiate_method_from_args(&mdecl, true, args, var_types);
                                self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                self.record_hir_method_call(
                                    expr,
                                    recv_ty.clone(),
                                    field,
                                    true,
                                    &inst,
                                    Vec::new(),
                                    mdecl.span,
                                );
                                self.check_method_call_contract(
                                    &format!("{}.{}", recv_ty.display_name(), field),
                                    &inst,
                                    Some(target),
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
                            Err(diag) => self.diagnostics.push(diag),
                        }
                        lambdas_checked = true;
                    } else {
                        let raw_fty = self.infer_expr_type(callee, var_types);
                        if let TypeExpr::Fn { params, .. } = self.resolve_base_type(&raw_fty) {
                            self.check_indirect_fn_call(
                                &format!("{}.{}", recv_ty.display_name(), field),
                                &params,
                                args,
                                env,
                                smt_int_vars,
                                smt_premises,
                                var_types,
                                expr.span,
                            );
                            lambdas_checked = true;
                        } else if let Some(res) = self.resolve_method_overload(&raw_fty, "call", &[], args, var_types, expr.span) {
                            match res {
                                Ok(cm) => {
                                    let inst = self.instantiate_method_from_args(&cm, true, args, var_types);
                                    self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                    self.record_hir_method_call(
                                        expr,
                                        raw_fty.clone(),
                                        "call",
                                        true,
                                        &inst,
                                        Vec::new(),
                                        cm.span,
                                    );
                                    self.check_method_call_contract(
                                        &format!("{}.call", raw_fty.display_name()),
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
                                Err(diag) => self.diagnostics.push(diag),
                            }
                            lambdas_checked = true;
                        } else if self.builtin_structural_method_ret(&recv_ty, field, args.len()).is_some()
                            || (field == "into" && args.is_empty() && self.has_any_from_impl_for_src(&recv_ty))
                        {
                            lambdas_checked = true;
                        } else if recv_ty.display_name() != "Any" {
                            self.diagnostics.push(Diagnostic {
                                code: "E0207".into(),
                                message: format!(
                                    "unknown method `{}` on type `{}`",
                                    field,
                                    recv_ty.display_name()
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                }
            }
            ExprKind::GenericInst { expr: inner, type_args } => {
                if let ExprKind::Ident(fname) = &inner.kind {
                    if fname == "refine_cast" && args.len() == 1 {
                        let dst_ty = type_args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                        match self.eval_refinement_cast(
                            &args[0].value,
                            &dst_ty,
                            env,
                            smt_int_vars,
                            smt_premises,
                        ) {
                            CastVerdict::Infallible => {
                                let src_ty = self.infer_expr_type(&args[0].value, var_types);
                                let ty_dep = self.type_depends_on_active_tparam(&src_ty)
                                    || self.type_depends_on_active_tparam(&dst_ty);
                                self.record_infallible_cast(expr.id, ty_dep);
                                if expr.id.is_valid() {
                                    self.refine_cast_types.insert(expr.id, dst_ty.clone());
                                }
                                self.proofs.push(ProofRecord {
                                    obligation: format!(
                                        "refine_cast[{}] proved infallible (direct `{}`)",
                                        dst_ty.display_name(),
                                        dst_ty.display_name()
                                    ),
                                    tier: ProofTier::L0Fast,
                                    span: expr.span,
                                });
                            }
                            CastVerdict::Fallible => {
                                if expr.id.is_valid() {
                                    self.refine_cast_types.insert(
                                        expr.id,
                                        generic_ty("Result", vec![dst_ty, named_ty("Text")]),
                                    );
                                }
                            }
                            CastVerdict::Disjoint(reason) => {
                                if expr.id.is_valid() {
                                    self.refine_cast_types.insert(
                                        expr.id,
                                        generic_ty("Result", vec![dst_ty.clone(), named_ty("Text")]),
                                    );
                                }
                                self.diagnostics.push(Diagnostic {
                                    code: "E0416".into(),
                                    message: format!(
                                        "impossible `refine_cast[{}]`: source and target refinements are provably disjoint",
                                        dst_ty.display_name()
                                    ),
                                    span: expr.span,
                                    notes: vec![reason],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        }
                    } else if let Some(res) = self.resolve_fn_overload(fname, type_args, args, var_types, inner.span, expr.span) {
                        match res {
                            Ok(fdecl) => {
                                let mut tsubst = BTreeMap::new();
                                for (tp, ta) in fdecl.type_params.iter().zip(type_args.iter()) {
                                    tsubst.insert(tp.clone(), ta.clone());
                                    if let Some(bounds) = fdecl.type_param_bounds.get(tp) {
                                        for b in bounds {
                                            if !self.type_implements(ta, b) {
                                                self.diagnostics.push(Diagnostic {
                                                    code: "E0505".into(),
                                                    message: format!(
                                                        "type `{}` does not satisfy interface bound `{}` for type parameter `{}` of `{}`",
                                                        ta.display_name(),
                                                        b,
                                                        tp,
                                                        fname
                                                    ),
                                                    span: expr.span,
                                                    notes: vec![format!("add `impl {} for {} {{ ... }}`", b, ta.display_name())],
                                                    counterexample: BTreeMap::new(),
                                                });
                                            }
                                        }
                                    }
                                }
                                if !fdecl.type_param_where.is_empty() {
                                    self.check_type_param_where_clauses(
                                        fname,
                                        &fdecl.type_params,
                                        &fdecl.type_param_where,
                                        &tsubst,
                                        expr.span,
                                    );
                                }
                                self.record_generic_instantiation(&fdecl, &tsubst);
                                let mut inst_fn = fdecl.clone();
                                for p in &mut inst_fn.params {
                                    p.ty = subst_type_expr(&p.ty, &tsubst);
                                }
                                if let Some(rt) = &inst_fn.ret_ty {
                                    inst_fn.ret_ty = Some(subst_type_expr(rt, &tsubst));
                                }
                                self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst_fn.clone());
                                self.record_hir_generic_call(
                                    expr,
                                    &fdecl.name,
                                    &inst_fn,
                                    type_args.clone(),
                                    fdecl.span,
                                );
                                self.check_method_call_contract(
                                    fname,
                                    &inst_fn,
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
                            Err(diag) => self.diagnostics.push(diag),
                        }
                        lambdas_checked = true;
                    } else if !var_types.contains_key(fname) && self.is_known_type_name(fname) {
                        let inst_ty = generic_ty(fname, type_args.clone());
                        self.check_type_bounds(&inst_ty, expr.span);
                        let raw_cands = self.resolve_assoc_method_candidates(fname, "new");
                        if !raw_cands.is_empty() {
                            let inst_cands: Vec<FnDecl> = raw_cands
                                .iter()
                                .map(|m| self.instantiate_container_method(m, fname, type_args))
                                .collect();
                            match self.select_overload(
                                &format!("{}.new", inst_ty.display_name()),
                                &inst_cands,
                                false,
                                &[],
                                args,
                                var_types,
                                expr.span,
                            ) {
                                Ok(inst0) => {
                                    let inst = self.instantiate_assoc_method_from_args(&inst0, args, var_types);
                                    self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                    self.record_hir_method_call(
                                        expr,
                                        inst_ty.clone(),
                                        "new",
                                        false,
                                        &inst,
                                        type_args.clone(),
                                        inst0.span,
                                    );
                                    self.check_method_call_contract(
                                        &format!("{}.new", inst_ty.display_name()),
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
                                Err(diag) => self.diagnostics.push(diag),
                            }
                            lambdas_checked = true;
                        }
                    }
                } else if let ExprKind::Field { target, field } = &inner.kind {
                    let mut handled_assoc = false;
                    if let ExprKind::Ident(tname) = &target.kind {
                        if !var_types.contains_key(tname) {
                            if let Some(res) = self.resolve_assoc_method_overload(tname, field, type_args, args, var_types, expr.span) {
                                match res {
                                    Ok(mdecl) => {
                                        let mut tsubst = BTreeMap::new();
                                        for (tp, ta) in mdecl.type_params.iter().zip(type_args.iter()) {
                                            tsubst.insert(tp.clone(), ta.clone());
                                            if let Some(bounds) = mdecl.type_param_bounds.get(tp) {
                                                for b in bounds {
                                                    if !self.type_implements(ta, b) {
                                                        self.diagnostics.push(Diagnostic {
                                                            code: "E0505".into(),
                                                            message: format!(
                                                                "type `{}` does not satisfy interface bound `{}` for type parameter `{}` of `{}.{}`",
                                                                ta.display_name(),
                                                                b,
                                                                tp,
                                                                tname,
                                                                field
                                                            ),
                                                            span: expr.span,
                                                            notes: vec![format!("add `impl {} for {} {{ ... }}`", b, ta.display_name())],
                                                            counterexample: BTreeMap::new(),
                                                        });
                                                    }
                                                }
                                            }
                                        }
                                        let mut pre = mdecl.clone();
                                        for p in &mut pre.params {
                                            p.ty = subst_type_expr(&p.ty, &tsubst);
                                        }
                                        if let Some(rt) = &pre.ret_ty {
                                            pre.ret_ty = Some(subst_type_expr(rt, &tsubst));
                                        }
                                        pre.type_params.retain(|tp| !tsubst.contains_key(tp));
                                        let inst = self.instantiate_assoc_method_from_args(&pre, args, var_types);
                                        self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                        self.record_hir_method_call(
                                            expr,
                                            named_ty(tname),
                                            field,
                                            false,
                                            &inst,
                                            type_args.clone(),
                                            mdecl.span,
                                        );
                                        self.check_method_call_contract(
                                            &format!("{}.{}", tname, field),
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
                                    Err(diag) => self.diagnostics.push(diag),
                                }
                                lambdas_checked = true;
                                handled_assoc = true;
                            }
                        }
                    }
                    if !handled_assoc {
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
                        let recv_ty = self.infer_expr_type(target, var_types);
                        self.record_semantic_expr_end_type(target.span, &recv_ty);
                        if let Some(res) = self.resolve_method_overload(&recv_ty, field, type_args, args, var_types, expr.span) {
                            match res {
                                Ok(mdecl) => {
                                    let mut tsubst = BTreeMap::new();
                                    for (tp, ta) in mdecl.type_params.iter().zip(type_args.iter()) {
                                        tsubst.insert(tp.clone(), ta.clone());
                                        if let Some(bounds) = mdecl.type_param_bounds.get(tp) {
                                            for b in bounds {
                                                if !self.type_implements(ta, b) {
                                                    self.diagnostics.push(Diagnostic {
                                                        code: "E0505".into(),
                                                        message: format!(
                                                            "type `{}` does not satisfy interface bound `{}` for type parameter `{}` of `{}.{}`",
                                                            ta.display_name(),
                                                            b,
                                                            tp,
                                                            recv_ty.display_name(),
                                                            field
                                                        ),
                                                        span: expr.span,
                                                        notes: vec![format!("add `impl {} for {} {{ ... }}`", b, ta.display_name())],
                                                        counterexample: BTreeMap::new(),
                                                    });
                                                }
                                            }
                                        }
                                    }
                                    let mut pre = mdecl.clone();
                                    for p in &mut pre.params {
                                        p.ty = subst_type_expr(&p.ty, &tsubst);
                                    }
                                    if let Some(rt) = &pre.ret_ty {
                                        pre.ret_ty = Some(subst_type_expr(rt, &tsubst));
                                    }
                                    pre.type_params.retain(|tp| !tsubst.contains_key(tp));
                                    let inst = self.instantiate_method_from_args(&pre, true, args, var_types);
                                    self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                    self.record_hir_method_call(
                                        expr,
                                        recv_ty.clone(),
                                        field,
                                        true,
                                        &inst,
                                        type_args.clone(),
                                        mdecl.span,
                                    );
                                    self.check_method_call_contract(
                                        &format!("{}.{}", recv_ty.display_name(), field),
                                        &inst,
                                        Some(target),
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
                                Err(diag) => self.diagnostics.push(diag),
                            }
                            lambdas_checked = true;
                        } else if self.builtin_structural_method_ret(&recv_ty, field, args.len()).is_some()
                            || (field == "into" && args.is_empty() && self.has_any_from_impl_for_src(&recv_ty))
                        {
                            lambdas_checked = true;
                        } else if recv_ty.display_name() != "Any" {
                            self.diagnostics.push(Diagnostic {
                                code: "E0207".into(),
                                message: format!(
                                    "unknown method `{}` on type `{}`",
                                    field,
                                    recv_ty.display_name()
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                }
            }
            ExprKind::Ident(fname) => {
                if let Some(vty) = var_types.get(fname).cloned() {
                    if let TypeExpr::Fn { params, effects, .. } = self.resolve_base_type(&vty) {
                        if cur_fn.is_pure && !effects.is_empty() {
                            self.diagnostics.push(Diagnostic {
                                code: "E0601".into(),
                                message: format!(
                                    "pure function `{}` cannot invoke effectful function value `{}` (effects: {})",
                                    cur_fn.name,
                                    fname,
                                    effects.join(", ")
                                ),
                                span: expr.span,
                                notes: vec!["remove `pure` or accept an effect-free function parameter".into()],
                                counterexample: BTreeMap::new(),
                            });
                        }
                        self.check_indirect_fn_call(
                            fname,
                            &params,
                            args,
                            env,
                            smt_int_vars,
                            smt_premises,
                            var_types,
                            expr.span,
                        );
                        lambdas_checked = true;
                    } else if let Some(res) = self.resolve_method_overload(&vty, "call", &[], args, var_types, expr.span) {
                        match res {
                            Ok(cm) => {
                                let inst = self.instantiate_method_from_args(&cm, true, args, var_types);
                                self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                self.record_hir_method_call(
                                    expr,
                                    vty.clone(),
                                    "call",
                                    true,
                                    &inst,
                                    Vec::new(),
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
                            Err(diag) => self.diagnostics.push(diag),
                        }
                        lambdas_checked = true;
                    } else if let Some(res) = self.resolve_fn_overload(fname, &[], args, var_types, callee.span, expr.span) {
                        match res {
                            Ok(fdecl) => {
                                self.cur_resolved_calls.insert((expr.span.start, expr.span.end), fdecl.clone());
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
                            Err(diag) => self.diagnostics.push(diag),
                        }
                        lambdas_checked = true;
                    } else {
                        self.diagnostics.push(Diagnostic {
                            code: "E0201".into(),
                            message: format!(
                                "`{}` of type `{}` is not callable",
                                fname,
                                vty.display_name()
                            ),
                            span: expr.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(),
                        });
                    }
                } else if let Some(res) = self.resolve_fn_overload(fname, &[], args, var_types, callee.span, expr.span) {
                    let is_overloaded = self.fn_overloads.get(fname).is_some_and(|v| v.len() > 1);
                    match res {
                        Ok(fdecl) => {
                            self.cur_resolved_calls.insert((expr.span.start, expr.span.end), fdecl.clone());
                            self.record_hir_direct_fn_call(expr, &fdecl, args, var_types);
                            if is_overloaded {
                                if fdecl.is_async && !cur_fn.is_async {
                                    self.diagnostics.push(Diagnostic {
                                        code: "E0601".into(),
                                        message: format!(
                                            "async effect violation: `{}` is `async` and cannot be called directly from sync fn `{}`",
                                            fname, cur_fn.name
                                        ),
                                        span: expr.span,
                                        notes: vec![format!("use `await {}(...)` inside an `async fn` or `block_on({}(...))`", fname, fname)],
                                        counterexample: BTreeMap::new(),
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
                                        self.diagnostics.push(Diagnostic {
                                            code: "E0610".into(),
                                            message: format!(
                                                "purity violation: `pure fn {}` cannot call non-pure function `{}`",
                                                cur_fn.name, fname
                                            ),
                                            span: expr.span,
                                            notes: vec![],
                                            counterexample: BTreeMap::new(),
                                        });
                                    }
                                }
                                if cur_fn.attrs.iter().any(|a| a.name == "mem.no_heap")
                                    && !fdecl.attrs.iter().any(|a| a.name == "mem.no_heap")
                                {
                                    self.diagnostics.push(Diagnostic {
                                        code: "E0701".into(),
                                        message: format!(
                                            "`@mem.no_heap` contract violated in `{}`: callee `{}` is not annotated `@mem.no_heap`",
                                            cur_fn.name, fname
                                        ),
                                        span: expr.span,
                                        notes: vec![format!("annotate `{}` with `@mem.no_heap` to call it from a no-alloc hot path", fname)],
                                        counterexample: BTreeMap::new(),
                                    });
                                }
                            }
                            if fdecl.is_unsafe && !self.in_unsafe {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0800".into(),
                                    message: format!(
                                        "calling `unsafe fn {}` requires an `unsafe` block or `unsafe fn`",
                                        fname
                                    ),
                                    span: expr.span,
                                    notes: vec!["wrap the call in `unsafe { ... }`".into()],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                            if !self.same_package(self.cur_file_id, fdecl.span.file_id)
                                && !fdecl.is_pub
                                && !(fdecl.is_pub_pkg
                                    && self.same_pkg_root(self.cur_file_id, fdecl.span.file_id))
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
                                self.diagnostics.push(Diagnostic {
                                    code: "E0105".into(),
                                    message: msg,
                                    span: expr.span,
                                    notes: vec![note],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                            if self.cur_file_id != 0
                                && !self.test_file_ids.contains(&self.cur_file_id)
                                && self.test_file_ids.contains(&fdecl.span.file_id)
                            {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0107".into(),
                                    message: format!(
                                        "production code cannot depend on test-only function `{}`",
                                        fname
                                    ),
                                    span: expr.span,
                                    notes: vec!["move shared helpers out of `*_test.taut` into a production file".into()],
                                    counterexample: BTreeMap::new(),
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
                        Err(diag) => self.diagnostics.push(diag),
                    }
                    lambdas_checked = true;
                } else if let Some(ef) = self.extern_fns.get(fname).cloned() {
                    if !self.in_unsafe {
                        self.diagnostics.push(Diagnostic {
                            code: "E0800".into(),
                            message: format!(
                                "calling `extern \"{}\"` function `{}` requires an `unsafe` block",
                                ef.abi, fname
                            ),
                            span: expr.span,
                            notes: vec!["wrap C FFI calls in `unsafe { ... }`".into()],
                            counterexample: BTreeMap::new(),
                        });
                    }
                    let arity_ok = if ef.is_variadic {
                        args.len() >= ef.params.len()
                    } else {
                        args.len() == ef.params.len()
                    };
                    if !arity_ok {
                        self.diagnostics.push(Diagnostic {
                            code: "E0202".into(),
                            message: format!(
                                "extern function `{}` expects {} argument(s), found {}",
                                fname,
                                ef.params.len(),
                                args.len()
                            ),
                            span: expr.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(),
                        });
                    }
                    for (p, a) in ef.params.iter().zip(args.iter()) {
                        let actual = self.infer_expr_type_expected(&a.value, Some(&p.ty), var_types);
                        if !self.types_compatible(&p.ty, &actual) {
                            self.diagnostics.push(Diagnostic {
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
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                    lambdas_checked = true;
                } else if let Some(vi) = self.enum_variants.get(fname).cloned() {
                    self.check_variant_ctor_args(fname, &vi, args, var_types, expr.span);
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
                        self.diagnostics.push(Diagnostic {
                            code: "E0217".into(),
                            message: format!(
                                "low-level stdlib intrinsic `{}` cannot be called directly outside `std/`",
                                fname
                            ),
                            span: expr.span,
                            notes: vec![std_intrinsic_replacement_hint(fname).into()],
                            counterexample: BTreeMap::new(),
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
                                self.check_expr_satisfies_type(
                                    &args[1].value,
                                    &la[0],
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                    &format!("element pushed to `{}`", lty.display_name()),
                                    args[1].value.span,
                                );
                            }
                        }
                    } else if fname == "chan_send" && args.len() == 2 {
                        let cty = self.infer_expr_type(&args[0].value, var_types);
                        if let TypeExpr::Named { name, args: ca, .. } = self.resolve_base_type(&cty) {
                            if name == "Channel" && ca.len() == 1 {
                                self.check_expr_satisfies_type(
                                    &args[1].value,
                                    &ca[0],
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                    &format!("value sent on `{}`", cty.display_name()),
                                    args[1].value.span,
                                );
                            }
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
                            "mutex_new",
                            args[0].value.span,
                        );
                    }
                    if is_unsafe_builtin(fname) && !self.in_unsafe {
                        self.diagnostics.push(Diagnostic {
                            code: "E0800".into(),
                            message: format!(
                                "calling unsafe memory/pointer builtin `{}` requires an `unsafe` block",
                                fname
                            ),
                            span: expr.span,
                            notes: vec!["wrap raw pointer/memory calls in `unsafe { ... }`".into()],
                            counterexample: BTreeMap::new(),
                        });
                    }
                    if fname == "c_fn_ptr" && args.len() == 1 {
                        match &args[0].value.kind {
                            ExprKind::Ident(target_fn) => {
                                if let Some(fdecl) = self.all_fns.get(target_fn) {
                                    if !fdecl.type_params.is_empty()
                                        || fdecl.is_async
                                        || fdecl.params.iter().any(|p| p.is_inout)
                                    {
                                        self.diagnostics.push(Diagnostic {
                                            code: "E0801".into(),
                                            message: format!(
                                                "`c_fn_ptr({})` requires a concrete synchronous function without `inout` parameters",
                                                target_fn
                                            ),
                                            span: args[0].value.span,
                                            notes: vec![],
                                            counterexample: BTreeMap::new(),
                                        });
                                    }
                                } else {
                                    self.diagnostics.push(Diagnostic {
                                        code: "E0801".into(),
                                        message: format!(
                                            "`c_fn_ptr` target `{}` is not a top-level function",
                                            target_fn
                                        ),
                                        span: args[0].value.span,
                                        notes: vec!["pass the name of a top-level `fn` (capturing closures cannot be converted to C function pointers)".into()],
                                        counterexample: BTreeMap::new(),
                                    });
                                }
                            }
                            _ => {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0801".into(),
                                    message: "`c_fn_ptr` expects a top-level function identifier".into(),
                                    span: args[0].value.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        }
                    }
                    if fname == "offset_of" && args.len() == 2 {
                        match (&args[0].value.kind, &args[1].value.kind) {
                            (ExprKind::Ident(tname), ExprKind::Str(field_name)) => {
                                if self.layout.offset_of(tname, field_name).is_none() {
                                    self.diagnostics.push(Diagnostic {
                                        code: "E0206".into(),
                                        message: format!(
                                            "unknown field `{}` on type `{}` in `offset_of`",
                                            field_name, tname
                                        ),
                                        span: expr.span,
                                        notes: vec![],
                                        counterexample: BTreeMap::new(),
                                    });
                                }
                            }
                            _ => {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: "`offset_of` expects `(TypeName, \"field_name\")`".into(),
                                    span: expr.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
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
                                        self.diagnostics.push(Diagnostic {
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
                                            counterexample: BTreeMap::new(),
                                        });
                                    }
                                }
                            }
                        }
                    }
                    if fname == "print" {
                        if args.is_empty() {
                            self.diagnostics.push(Diagnostic {
                                code: "E0202".into(),
                                message: "builtin `print` expects at least 1 argument, found 0".into(),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                        for a in args {
                            if let Some(ref k) = a.name {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0202".into(),
                                    message: format!("unknown named argument `{}` for builtin `print`", k),
                                    span: a.value.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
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
                                        || self.cur_type_params.contains(name)
                                }
                                _ => false,
                            };
                            if !supported {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: format!(
                                        "builtin `print` expects `Int`, `Float`, `Bool`, or `Text`, found `{}`",
                                        actual.display_name()
                                    ),
                                    span: a.value.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        }
                    } else {
                        if args.len() != b.arity {
                            self.diagnostics.push(Diagnostic {
                                code: "E0202".into(),
                                message: format!(
                                    "builtin `{}` expects {} argument(s), found {}",
                                    fname,
                                    b.arity,
                                    args.len()
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                        for (pt, a) in b.param_types.iter().zip(args.iter()) {
                            let expected = named_ty(pt);
                            let actual =
                                self.infer_expr_type_expected(&a.value, Some(&expected), var_types);
                            if !self.types_compatible(&expected, &actual) {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: format!(
                                        "builtin `{}` argument expects `{}`, found `{}`",
                                        fname,
                                        pt,
                                        actual.display_name()
                                    ),
                                    span: a.value.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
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
                                let inst = self.instantiate_assoc_method_from_args(&mdecl, args, var_types);
                                self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                                self.record_hir_method_call(
                                    expr,
                                    named_ty(fname),
                                    "new",
                                    false,
                                    &inst,
                                    Vec::new(),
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
                            Err(diag) => self.diagnostics.push(diag),
                        }
                        lambdas_checked = true;
                    } else {
                        self.diagnostics.push(Diagnostic {
                            code: "E0201".into(),
                            message: format!(
                                "type `{}` is not directly callable (no associated `new` method)",
                                fname
                            ),
                            span: expr.span,
                            notes: vec![format!("define `impl {} {{ pub fn new(...) {} }}` or use record literal `{} {{ ... }}`", fname, fname, fname)],
                            counterexample: BTreeMap::new(),
                        });
                    }
                } else if let Some(hidden_fid) = self
                    .fn_overloads
                    .get(fname)
                    .and_then(|cs| cs.iter().find(|c| c.is_pub).or_else(|| cs.first()))
                    .map(|c| c.span.file_id)
                {
                    self.check_symbol_visible(fname, hidden_fid, callee.span);
                } else {
                    self.diagnostics.push(Diagnostic {
                        code: "E0201".into(),
                        message: format!("call to undefined function `{}`", fname),
                        span: expr.span,
                        notes: vec![],
                        counterexample: BTreeMap::new(),
                    });
                }
            }
            ExprKind::Index { target, index }
                if matches!(&target.kind, ExprKind::Ident(fname) if !var_types.contains_key(fname) && self.all_fns.contains_key(fname)) =>
            {
                if let ExprKind::Ident(fname) = &target.kind {
                    if let Some(fdecl) = self.all_fns.get(fname).cloned() {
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
                if let TypeExpr::Fn { params, .. } = self.resolve_base_type(&raw_cty) {
                    self.check_indirect_fn_call(
                        "<fn>",
                        &params,
                        args,
                        env,
                        smt_int_vars,
                        smt_premises,
                        var_types,
                        expr.span,
                    );
                    lambdas_checked = true;
                } else if let Some(res) = self.resolve_method_overload(&raw_cty, "call", &[], args, var_types, expr.span) {
                    match res {
                        Ok(cm) => {
                            let inst = self.instantiate_method_from_args(&cm, true, args, var_types);
                            self.cur_resolved_calls.insert((expr.span.start, expr.span.end), inst.clone());
                            self.record_hir_method_call(
                                expr,
                                raw_cty.clone(),
                                "call",
                                true,
                                &inst,
                                Vec::new(),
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
                        Err(diag) => self.diagnostics.push(diag),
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
                        a.value.span,
                    );
                }
            }
        }
    }


}
