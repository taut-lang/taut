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
    fn push_l0_int_bounds(
        &self,
        q: &mut SmtQuery,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
    ) {
        for v in smt_int_vars {
            if v == "_"
                || self.fn_state.cur_adt_vars.contains_key(v)
                || self.fn_state.cur_float_sorts.contains_key(v)
                || self.fn_state.cur_bool_vars.contains(v)
                || self.fn_state.cur_ghost_view_sorts.contains_key(v)
            {
                continue;
            }
            if let Some(ai) = env.ints.get(v) {
                let sym = crate::smt::smt_ident(v);
                if ai.interval.min > i128::MIN / 4 {
                    q.premises
                        .push(format!("(>= {} {})", sym, fmt_smt_i128(ai.interval.min)));
                }
                if ai.interval.max < i128::MAX / 4 {
                    q.premises
                        .push(format!("(<= {} {})", sym, fmt_smt_i128(ai.interval.max)));
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn smt_proves_int_bounds(
        &self,
        expr: &Expr,
        lo: i128,
        hi: i128,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        speculative: bool,
    ) -> bool {
        let mut q = self.new_smt_query();
        if speculative {
            q.speculative = true;
            q.rlimit = 60_000;
        }
        self.declare_query_vars(&mut q, smt_int_vars);
        self.push_l0_int_bounds(&mut q, env, smt_int_vars);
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
        if cur_fn.is_ghost || self.fn_state.in_ghost {
            return;
        }
        let (_, _, bits, _) = scalar_int_bounds_and_bits(sk);
        let r_iv = env.eval_abs_int(right, None).interval;
        if r_iv.max < 0 || r_iv.min >= bits {
            self.acc.diagnostics.push(Diagnostic {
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
        if self.smt.strict_overflow {
            if self.smt_proves_int_bounds(right, 0, bits - 1, env, smt_int_vars, smt_premises, false) {
                self.record_proved_no_overflow(node_id, ty_dep);
                self.acc.proofs.push(ProofRecord {
                    obligation: format!("shift count in 0..{} for `{}`", bits, binop_sym(op)),
                    tier: ProofTier::L1Smt,
                    span,
                });
            } else {
                self.acc.diagnostics.push(Diagnostic {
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
        if cur_fn.is_ghost || self.fn_state.in_ghost {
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
            self.acc.diagnostics.push(Diagnostic {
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
        if self.smt.strict_overflow {
            let mut q = self.new_smt_query();
            self.declare_query_vars(&mut q, smt_int_vars);
            self.push_l0_int_bounds(&mut q, env, smt_int_vars);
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
                self.acc.proofs.push(ProofRecord {
                    obligation: "signed division/modulo != MIN / -1".into(),
                    tier: ProofTier::L1Smt,
                    span,
                });
            } else {
                self.acc.diagnostics.push(Diagnostic {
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
        if cur_fn.is_ghost || self.fn_state.in_ghost {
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
                self.acc.diagnostics.push(Diagnostic {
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
            if self.smt.strict_overflow {
                if self.smt_proves_int_bounds(inner, 0, 0, env, smt_int_vars, smt_premises, false) {
                    self.record_proved_no_overflow(node_id, ty_dep);
                    self.acc.proofs.push(ProofRecord {
                        obligation: format!("unsigned {}-bit negation operand == 0", bits),
                        tier: ProofTier::L1Smt,
                        span,
                    });
                } else {
                    self.acc.diagnostics.push(Diagnostic {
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
            self.acc.diagnostics.push(Diagnostic {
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
        if self.smt.strict_overflow {
            if self.smt_proves_int_bounds(inner, ty_min + 1, ty_max, env, smt_int_vars, smt_premises, false) {
                self.record_proved_no_overflow(node_id, ty_dep);
                self.acc.proofs.push(ProofRecord {
                    obligation: format!("signed negation != {}", ty_min),
                    tier: ProofTier::L1Smt,
                    span,
                });
            } else {
                self.acc.diagnostics.push(Diagnostic {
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
        if cur_fn.is_ghost || self.fn_state.in_ghost {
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
            self.acc.diagnostics.push(Diagnostic {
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
        if !self.smt.strict_overflow {
            return;
        }
        if self.smt_proves_int_bounds(&synth, ty_min, ty_max, env, smt_int_vars, smt_premises, false) {
            self.record_proved_no_overflow(node_id, ty_dep);
            self.acc.proofs.push(ProofRecord {
                obligation: format!("overflow-free `{}` within {}-bit bounds", binop_sym(op), bits),
                tier: ProofTier::L1Smt,
                span,
            });
        } else {
            self.acc.diagnostics.push(Diagnostic {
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

    fn lookup_method_lowered_sym(
        &self,
        receiver_ty: &TypeExpr,
        method_name: &str,
        def_span: Span,
    ) -> Option<String> {
        let base = self.resolve_base_type(receiver_ty);
        if matches!(base, TypeExpr::Dyn { .. }) {
            return None;
        }
        let mut heads: Vec<String> = Vec::new();
        if let TypeExpr::Named { name, .. } = receiver_ty {
            if self.fn_state.cur_type_params.contains(name) {
                return None;
            }
            heads.push(name.clone());
        }
        if let TypeExpr::Named { name, .. } = &base {
            if self.fn_state.cur_type_params.contains(name) {
                return None;
            }
            if !heads.contains(name) {
                heads.push(name.clone());
            }
        }
        let repr = self.resolve_repr_type(receiver_ty);
        if let TypeExpr::Named { name, .. } = &repr {
            if !self.fn_state.cur_type_params.contains(name) && !heads.contains(name) {
                heads.push(name.clone());
            }
        }
        for head in heads {
            // Inside a generic template, leave overloaded inherent method resolution to monomorphization.
            if !self.fn_state.cur_type_params.is_empty()
                && self
                    .defs.inherent_methods
                    .get(&(head.clone(), method_name.to_string()))
                    .is_some_and(|v| v.len() > 1)
            {
                return None;
            }
            if let Some(sym) = self.defs.method_lowered_syms.get(&(
                head,
                method_name.to_string(),
                (def_span.file_id, def_span.start, def_span.end),
            )) {
                return Some(sym.clone());
            }
        }
        None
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
        let resolved_sym = self.lookup_method_lowered_sym(&receiver_ty, method_name, def_span);
        let mut self_sub = BTreeMap::new();
        self_sub.insert("Self".to_string(), receiver_ty.clone());
        let ret_ty = inst
            .ret_ty
            .as_ref()
            .map(|rt| subst_type_expr(rt, &self_sub))
            .unwrap_or_else(|| named_ty("Unit"));
        self.acc.hir.method_calls.insert(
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
                resolved_sym,
            },
        );
    }

    pub(super) fn record_hir_op_call(
        &mut self,
        expr: &Expr,
        receiver_ty: TypeExpr,
        method_name: &str,
        inst: &FnDecl,
        def_span: Span,
    ) {
        if !expr.id.is_valid() {
            return;
        }
        let resolved_sym = self.lookup_method_lowered_sym(&receiver_ty, method_name, def_span);
        let mut self_sub = BTreeMap::new();
        self_sub.insert("Self".to_string(), receiver_ty.clone());
        let ret_ty = inst
            .ret_ty
            .as_ref()
            .map(|rt| subst_type_expr(rt, &self_sub))
            .unwrap_or_else(|| receiver_ty.clone());
        self.acc.hir.op_calls.insert(
            expr.id,
            ResolvedMethodCall {
                node_id: expr.id,
                span: expr.span,
                receiver_ty,
                method_name: method_name.to_string(),
                has_self: true,
                ret_ty,
                type_args: Vec::new(),
                method_def_span: Some(def_span),
                resolved_sym,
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
        let is_overloaded = self
            .defs.fn_overloads
            .get(callee_name)
            .is_some_and(|v| v.len() > 1);
        let resolved_sym = if is_overloaded && !self.fn_state.cur_type_params.is_empty() {
            None
        } else {
            self.defs.fn_lowered_syms
                .get(&(
                    callee_name.to_string(),
                    (def_span.file_id, def_span.start, def_span.end),
                ))
                .cloned()
        };
        let ret_ty = inst.ret_ty.clone().unwrap_or_else(|| named_ty("Unit"));
        self.acc.hir.generic_calls.insert(
            expr.id,
            ResolvedGenericCall {
                node_id: expr.id,
                span: expr.span,
                callee_name: callee_name.to_string(),
                type_args,
                ret_ty,
                callee_def_span: Some(def_span),
                resolved_sym,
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

}
