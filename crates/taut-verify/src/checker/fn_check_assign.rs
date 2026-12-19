use super::*;

impl CheckerCtx {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_stmt_assign(
        &mut self,
        stmt_id: &NodeId,
        target: &Expr,
        op: &AssignOp,
        value: &Expr,
        span: &Span,
        cur_fn: &FnDecl,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &mut BTreeMap<String, TypeExpr>,
        mutable_vars: &mut BTreeSet<String>,
        active_mutate: &mut Option<String>,
        saw_return: &mut bool,
    ) {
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
                    self.record_assign_target_types(target, var_types);
                    self.check_unsealed_record_escape(
                        value,
                        active_mutate,
                        var_types,
                        env,
                        smt_int_vars,
                        smt_premises,
                        "assignment RHS",
                        value.span,
                    );
                    let assign_call_ret_sym = if matches!(op, AssignOp::Set) {
                        self.fn_state.cur_call_ret_syms
                            .get(&(value.span.start, value.span.end))
                            .cloned()
                    } else {
                        None
                    };
                    self.propagate_abstract_assign(target, *op, value);
                    match &target.kind {
                        ExprKind::Ident(vname) => {
                            if !self.fn_state.cur_shadowed_consts.contains(vname) {
                                if let Some((cdecl, _, _)) = self.defs.consts.get(vname).cloned() {
                                    let def_fid = cdecl.span.file_id;
                                    self.check_symbol_visible(vname, def_fid, target.span);
                                    if cdecl.is_mutable_static() {
                                        self.check_mutable_static_access(vname, &cdecl, cur_fn, true, *span);
                                        self.apply_expected_type_to_dot_variants(
                                            value,
                                            Some(&cdecl.ty),
                                            env,
                                            smt_int_vars,
                                            smt_premises,
                                            var_types,
                                        );
                                        let rhs_ty = self.infer_expr_type_expected(
                                            value,
                                            Some(&cdecl.ty),
                                            var_types,
                                        );
                                        self.record_hir_expr_type(value, &rhs_ty);
                                        if !self.is_reported_dot_variant_expr(value)
                                            && !self.types_compatible(&cdecl.ty, &rhs_ty)
                                        {
                                            self.acc.diagnostics.push(Diagnostic {
                                                code: "E0205".into(),
                                                message: format!(
                                                    "type mismatch assigning to `{}`: expected `{}`, found `{}`",
                                                    vname,
                                                    cdecl.ty.display_name(),
                                                    rhs_ty.display_name()
                                                ),
                                                span: *span,
                                                notes: vec![],
                                                counterexample: BTreeMap::new(), counterexample_kind: None,
                                            });
                                        } else {
                                            self.record_dyn_coercion_use(&cdecl.ty, &rhs_ty, value.span);
                                        }
                                        return;
                                    }
                                    self.acc.diagnostics.push(Diagnostic {
                                        code: "E0203".into(),
                                        message: format!(
                                            "cannot assign to immutable constant `{}`",
                                            vname
                                        ),
                                        span: *span,
                                        notes: vec![],
                                        counterexample: BTreeMap::new(), counterexample_kind: None,
                                    });
                                    return;
                                }
                            }
                            if !var_types.contains_key(vname) {
                                let disp = unshadow_semantic_name(vname).unwrap_or_else(|| vname.clone());
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0201".into(),
                                    message: format!(
                                        "cannot assign to undefined variable `{}` in `{}`",
                                        disp, cur_fn.name
                                    ),
                                    span: *span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                });
                                return;
                            }
                            if !mutable_vars.contains(vname) && var_types.contains_key(vname) {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0203".into(),
                                    message: format!(
                                        "cannot assign to immutable binding `{}`",
                                        vname
                                    ),
                                    span: *span,
                                    notes: vec![format!("declare `{}` with `var` (or `inout` parameter) to mutate it", vname)],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                });
                            }
                            if let Some(expected_ty) = var_types.get(vname).cloned() {
                                self.apply_expected_type_to_dot_variants(
                                    value,
                                    Some(&expected_ty),
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                    var_types,
                                );
                                let rhs_ty = self.infer_expr_type_expected(
                                    value,
                                    Some(&expected_ty),
                                    var_types,
                                );
                                self.record_hir_expr_type(value, &rhs_ty);
                                if !self.is_reported_dot_variant_expr(value)
                                    && !self.types_compatible(&expected_ty, &rhs_ty)
                                {
                                    self.acc.diagnostics.push(Diagnostic {
                                        code: "E0205".into(),
                                        message: format!(
                                            "type mismatch assigning to `{}`: expected `{}`, found `{}`",
                                            vname,
                                            expected_ty.display_name(),
                                            rhs_ty.display_name()
                                        ),
                                        span: *span,
                                        notes: vec![],
                                        counterexample: BTreeMap::new(), counterexample_kind: None,
                                    });
                                } else {
                                    self.record_dyn_coercion_use(&expected_ty, &rhs_ty, value.span);
                                }
                            }
                            let new_expr = match assign_op_to_binop(*op) {
                                None => value.clone(),
                                Some(bop) => {
                                    if matches!(bop, BinOp::Div) {
                                        let lhs_is_float = var_types
                                            .get(vname)
                                            .is_some_and(|t| self.is_float_ty(t));
                                        if !lhs_is_float {
                                            let denom = env.eval_abs_int(value, None);
                                            if !denom.non_zero {
                                                self.acc.diagnostics.push(Diagnostic {
                                                    code: "E0430".into(),
                                                    message: "potential division by zero in `/=`: denominator is not proved NonZero".into(),
                                                    span: *span,
                                                    notes: vec!["guard denominator with `if denom != 0`".into()],
                                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                                });
                                            } else {
                                                let ty_dep = var_types
                                                    .get(vname)
                                                    .is_some_and(|t| self.type_depends_on_active_tparam(t));
                                                self.record_proved_nonzero_div(*stmt_id, ty_dep);
                                                if let Some(rule) = self.try_audit_nonzero_div_farkas(value, env) {
                                                    self.record_farkas_audit("`/=` denominator != 0", rule);
                                                }
                                            }
                                            let lhs_ty = var_types.get(vname);
                                            let target_sk = lhs_ty.and_then(|t| self.scalar_kind_of_ty(t));
                                            let ty_dep = lhs_ty
                                                .is_some_and(|t| self.type_depends_on_active_tparam(t));
                                            self.check_signed_div_overflow_safety(
                                                *stmt_id,
                                                target,
                                                value,
                                                target_sk,
                                                ty_dep,
                                                cur_fn,
                                                env,
                                                smt_int_vars,
                                                smt_premises,
                                                *span,
                                            );
                                        }
                                    }
                                    if matches!(bop, BinOp::Shl | BinOp::Shr) {
                                        let lhs_ty = var_types.get(vname);
                                        let lhs_is_float = lhs_ty.is_some_and(|t| self.is_float_ty(t));
                                        if !lhs_is_float {
                                            let lhs_ty = var_types.get(vname);
                                            let target_sk = lhs_ty.and_then(|t| self.scalar_kind_of_ty(t));
                                            let ty_dep = lhs_ty
                                                .is_some_and(|t| self.type_depends_on_active_tparam(t));
                                            self.check_shift_count_safety(
                                                *stmt_id,
                                                bop,
                                                value,
                                                target_sk,
                                                ty_dep,
                                                cur_fn,
                                                env,
                                                smt_int_vars,
                                                smt_premises,
                                                *span,
                                            );
                                        }
                                    }
                                    if matches!(bop, BinOp::Add | BinOp::Sub | BinOp::Mul) {
                                        let lhs_ty = var_types.get(vname);
                                        let lhs_is_float = lhs_ty.is_some_and(|t| self.is_float_ty(t));
                                        if !lhs_is_float {
                                            if self.fn_state.in_wrapping {
                                                if stmt_id.is_valid() {
                                                    self.acc.hir.wrapping_arith_nodes.insert(*stmt_id);
                                                }
                                            } else {
                                            let lhs_ty = var_types.get(vname);
                                            let target_sk = lhs_ty.and_then(|t| self.scalar_kind_of_ty(t));
                                            let ty_dep = lhs_ty
                                                .is_some_and(|t| self.type_depends_on_active_tparam(t));
                                            if crate::mir::prove_binop_no_overflow(bop, target, value, target_sk, env) {
                                                self.record_proved_no_overflow(*stmt_id, ty_dep);
                                                if let Some(rule) = self.try_audit_overflow_farkas(
                                                    bop,
                                                    target,
                                                    value,
                                                    target_sk,
                                                    env,
                                                ) {
                                                    self.record_farkas_audit(
                                                        format!("overflow-free compound `{:?}` (nsw)", bop),
                                                        rule,
                                                    );
                                                }
                                            } else {
                                                self.check_strict_binop_overflow(
                                                    *stmt_id,
                                                    bop,
                                                    target,
                                                    value,
                                                    target_sk,
                                                    ty_dep,
                                                    cur_fn,
                                                    env,
                                                    smt_int_vars,
                                                    smt_premises,
                                                    *span,
                                                );
                                            }
                                            }
                                        }
                                    }
                                    Expr {
                                        kind: ExprKind::Binary {
                                            op: bop,
                                            left: Box::new(target.clone()),
                                            right: Box::new(value.clone()),
                                        },
                                        span: *span,
                                     id: Default::default() }
                                }
                            };
                            if self.fn_state.in_ghost
                                && !cur_fn.is_ghost
                                && !self.fn_state.cur_ghost_local_vars.contains(vname)
                                && var_types.contains_key(vname)
                            {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0702".into(),
                                    message: format!(
                                        "ghost block cannot mutate runtime variable `{}`",
                                        vname
                                    ),
                                    span: *span,
                                    notes: vec!["ghost blocks are erased at compile time and may only assert/prove facts or bind ghost locals".into()],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                });
                            }
                            let expected_ty_opt = var_types.get(vname).cloned();
                            if let Some(expected_ty) = expected_ty_opt.as_ref() {
                                self.check_expr_satisfies_type(
                                    &new_expr,
                                    expected_ty,
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                    var_types,
                                    &format!("assignment to `{}`", vname),
                                    *span,
                                );
                            }
                            // Whole-variable overwrite replaces `vname` with a verified value, sealing it (`D-65`).
                            self.fn_state.cur_unsealed_records.remove(vname);
                            let v_fsk = expected_ty_opt
                                .as_ref()
                                .and_then(|t| self.float_scalar_of_ty(t));
                            let new_abs = if self.fn_state.in_wrapping {
                                AbsInt::unbounded()
                            } else {
                                self.eval_checked_expr_abs_int(&new_expr, env)
                            };
                            let new_float_iv = env.eval_abs_float_with_prec(&new_expr, None, v_fsk);
                            let new_is_finite = env.eval_is_finite_with_prec(&new_expr, None, v_fsk);
                            let old_list_len = env.get_int(&format!("__len__{}", vname));
                            // Snapshot new record-field facts if assigning `p = other` or `p = R { ... }`
                            let assign_rec_fields: Option<Vec<(String, TypeExpr, AbsInt, Option<(f64, f64)>, bool, Option<ScalarKind>, Option<Expr>)>> =
                                expected_ty_opt.as_ref().and_then(|ety| {
                                    let TypeExpr::Named { name: rname, .. } = self.resolve_base_type(ety) else {
                                        return None;
                                    };
                                    let rec = self.defs.records.get(&rname)?;
                                    match &new_expr.kind {
                                        ExprKind::Ident(src) => Some(
                                            rec.fields
                                                .iter()
                                                .map(|f| {
                                                    let src_k = format!("{}.{}", src, f.name);
                                                    let fsk = self.float_scalar_of_ty(&f.ty);
                                                    let fabs = env.get_int(&src_k);
                                                    let fiv = env.floats.get(&src_k).copied();
                                                    let ffin = env.finite_floats.contains(&src_k);
                                                    let rhs = if src != vname {
                                                        Some(Expr { kind: ExprKind::Ident(src_k), span: *span , id: Default::default() })
                                                    } else {
                                                        None
                                                    };
                                                    (f.name.clone(), f.ty.clone(), fabs, fiv, ffin, fsk, rhs)
                                                })
                                                .collect(),
                                        ),
                                        ExprKind::RecordLit { fields, .. } => Some(
                                            fields
                                                .iter()
                                                .map(|(fname, fexpr)| {
                                                    let fty = rec
                                                        .fields
                                                        .iter()
                                                        .find(|f| f.name == *fname)
                                                        .map(|f| f.ty.clone())
                                                        .unwrap_or_else(|| self.infer_expr_type(fexpr, var_types));
                                                    let fsk = self.float_scalar_of_ty(&fty);
                                                    let fabs = self.eval_checked_expr_abs_int(fexpr, env);
                                                    let fiv = env.eval_abs_float_with_prec(fexpr, None, fsk);
                                                    let ffin = env.eval_is_finite_with_prec(fexpr, None, fsk);
                                                    let mut frefs = BTreeSet::new();
                                                    collect_expr_var_refs(fexpr, &BTreeMap::new(), &mut frefs);
                                                    let rhs = if !frefs.contains(vname) && self.expr_smt_encodable(fexpr) {
                                                        Some(fexpr.clone())
                                                    } else {
                                                        None
                                                    };
                                                    (fname.clone(), fty, fabs, fiv, ffin, fsk, rhs)
                                                })
                                                .collect(),
                                        ),
                                        _ => None,
                                    }
                                });

                            // Snapshot shifted difference bounds & linear inequalities for overflow-free
                            // `v += c` / `v -= c` / `v = v + c` / `v = v - c` and `v = v / d` BEFORE wiping `vname`!
                            let (shifted_diffs, shifted_lin_ineqs, div_self_ineqs): (
                                Vec<((String, String), i128)>,
                                Vec<BTreeMap<String, i128>>,
                                Vec<BTreeMap<String, i128>>,
                            ) = {
                                let (delta_opt, no_ov) = match op {
                                    AssignOp::AddSet => (
                                        env.eval_const_int(value, None),
                                        self.acc
                                            .proved_no_overflow
                                            .contains_for(*stmt_id, self.fn_state.cur_proof_inst.as_deref()),
                                    ),
                                    AssignOp::SubSet => (
                                        env.eval_const_int(value, None).and_then(|c| c.checked_neg()),
                                        self.acc
                                            .proved_no_overflow
                                            .contains_for(*stmt_id, self.fn_state.cur_proof_inst.as_deref()),
                                    ),
                                    AssignOp::Set => match &value.kind {
                                        ExprKind::Binary {
                                            op: BinOp::Add,
                                            left,
                                            right,
                                        } => {
                                            let d = if matches!(&left.kind, ExprKind::Ident(s) if s == vname) {
                                                env.eval_const_int(right, None)
                                            } else if matches!(&right.kind, ExprKind::Ident(s) if s == vname) {
                                                env.eval_const_int(left, None)
                                            } else {
                                                None
                                            };
                                            (
                                                d,
                                                self.acc.proved_no_overflow.contains_for(
                                                    value.id,
                                                    self.fn_state.cur_proof_inst.as_deref(),
                                                ),
                                            )
                                        }
                                        ExprKind::Binary {
                                            op: BinOp::Sub,
                                            left,
                                            right,
                                        } if matches!(&left.kind, ExprKind::Ident(s) if s == vname) => (
                                            env.eval_const_int(right, None).and_then(|c| c.checked_neg()),
                                            self.acc.proved_no_overflow.contains_for(
                                                value.id,
                                                self.fn_state.cur_proof_inst.as_deref(),
                                            ),
                                        ),
                                        _ => (None, false),
                                    },
                                    _ => (None, false),
                                };
                                let div_d_opt = match op {
                                    AssignOp::DivSet => env.eval_const_int(value, None),
                                    AssignOp::Set => match &value.kind {
                                        ExprKind::Binary {
                                            op: BinOp::Div,
                                            left,
                                            right,
                                        } if matches!(&left.kind, ExprKind::Ident(s) if s == vname) => {
                                            env.eval_const_int(right, None)
                                        }
                                        ExprKind::Binary {
                                            op: BinOp::Shr,
                                            left,
                                            right,
                                        } if matches!(&left.kind, ExprKind::Ident(s) if s == vname) => {
                                            env.eval_const_int(right, None)
                                                .filter(|&k| (1..=20).contains(&k))
                                                .map(|k| 1i128 << (k as u32))
                                        }
                                        _ => None,
                                    },
                                    _ => None,
                                };
                                let (diffs_out, ineqs_out) = if let (Some(delta), true) = (delta_opt, no_ov) {
                                    let mut out = Vec::new();
                                    for ((a, b), &d) in &env.diffs {
                                        if a == vname && b != vname {
                                            if let Some(nd) = d.checked_add(delta) {
                                                out.push(((vname.clone(), b.clone()), nd));
                                            }
                                        } else if b == vname && a != vname {
                                            if let Some(nd) = d.checked_sub(delta) {
                                                out.push(((a.clone(), vname.clone()), nd));
                                            }
                                        }
                                    }
                                    (out, env.shift_linear_ineqs_for_var(vname, delta))
                                } else {
                                    (Vec::new(), Vec::new())
                                };
                                let div_out = div_d_opt
                                    .filter(|&d| (2..=1_000_000).contains(&d))
                                    .map(|d| env.compute_div_self_linear_ineqs(vname, d))
                                    .unwrap_or_default();
                                (diffs_out, ineqs_out, div_out)
                            };

                            // Preserve exact affine linear equalities across `vname = new_expr` before wiping stale L0 facts.
                            let mut next_lin_env = L0Env {
                                linear_eqs: env.linear_eqs.clone(),
                                ..Default::default()
                            };
                            let is_self_push = matches!(
                                &new_expr.kind,
                                ExprKind::Call { callee, args }
                                    if matches!(&callee.kind, ExprKind::Ident(fnm) if fnm == "push")
                                        && args.len() == 2
                                        && matches!(&args[0].value.kind, ExprKind::Ident(s) if s == vname)
                            );
                            let lhs_is_int_for_lin = !self.fn_state.in_wrapping
                                && expected_ty_opt
                                    .as_ref()
                                    .is_some_and(|t| self.is_repr_int_ty(t));
                            if is_self_push {
                                let lk = format!("__len__{}", vname);
                                let inc_expr = Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::Add,
                                        left: Box::new(Expr { kind: ExprKind::Ident(lk.clone()), span: *span, id: Default::default() }),
                                        right: Box::new(Expr { kind: ExprKind::Int(1), span: *span, id: Default::default() }),
                                    },
                                    span: *span,
                                    id: Default::default(),
                                };
                                next_lin_env.apply_linear_assign(&lk, &inc_expr, None);
                            } else if lhs_is_int_for_lin {
                                next_lin_env.apply_linear_assign(vname, &new_expr, None);
                            } else {
                                next_lin_env.eliminate_linear_var_matching(vname);
                            }

                            // Snapshot known-bits mask & multi-segment bitfield pack BEFORE wiping stale L0 facts for `vname`.
                            let new_bit_mask = env.eval_bit_mask(&new_expr, None);
                            let new_bit_pack = env
                                .extract_bit_pack_expanding_var(&new_expr, None, vname)
                                .filter(|pack| !pack.mentions_var(vname));
                            // Wipe stale L0 facts for `vname` (and `vname.*`) BEFORE writing post-assignment facts!
                            // Without this, `var x = 1.0; x = y` leaves `x` in `finite_floats` and `floats`!
                            env.widen_var_and_fields(vname);
                            env.linear_eqs = next_lin_env.linear_eqs;
                            if let Some(sk) = v_fsk {
                                env.float_precisions.insert(vname.clone(), sk);
                            }
                            env.set_int(vname.clone(), new_abs);
                            if let Some((bm, bp)) = new_bit_mask {
                                env.set_bit_mask(vname.clone(), bm, bp);
                            }
                            if let Some(pack) = new_bit_pack {
                                env.bit_pack_bindings.insert(vname.clone(), pack);
                            }
                            for (k, d) in shifted_diffs {
                                env.diffs.insert(k, d);
                            }
                            for r in shifted_lin_ineqs {
                                env.record_linear_ineq(r);
                            }
                            for r in div_self_ineqs {
                                env.record_linear_ineq(r);
                            }
                            if new_is_finite {
                                env.finite_floats.insert(vname.clone());
                            }
                            if let Some((lo, hi)) = new_float_iv {
                                env.set_float(vname.clone(), lo, hi);
                            }

                            // Unified semantic `List.push` boundary propagation (`xs = push(xs, v)`):
                            if let ExprKind::Call { callee, args } = &new_expr.kind
                                && matches!(&callee.kind, ExprKind::Ident(fnm) if fnm == "push")
                                && args.len() == 2
                                && matches!(&args[0].value.kind, ExprKind::Ident(s) if s == vname)
                            {
                                let elem_ty = expected_ty_opt.as_ref().and_then(|t| {
                                    match self.resolve_base_type(t) {
                                        TypeExpr::Named { name, args: ta, .. } if name == "List" => ta.first().cloned(),
                                        _ => None,
                                    }
                                });
                                let elem_kind = self
                                    .fn_state
                                    .cur_elem_int_kinds
                                    .get(vname)
                                    .copied()
                                    .or_else(|| {
                                        expected_ty_opt
                                            .as_ref()
                                            .and_then(|t| self.container_elem_scalar_kind(t))
                                    });
                                self.apply_list_push_facts(
                                    vname,
                                    vname,
                                    old_list_len,
                                    Vec::new(),
                                    elem_kind,
                                    elem_ty.as_ref(),
                                    args[1].value.clone(),
                                    Vec::new(),
                                    *span,
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                    var_types,
                                );
                            } else if expected_ty_opt
                                .as_ref()
                                .is_some_and(|t| {
                                    self.is_int_ty(t)
                                        || self.is_float_ty(t)
                                        || self.is_bool_ty(t)
                                        || self.ghost_view_sort_of_ty(t).is_some()
                                })
                                && self.expr_smt_encodable(&new_expr)
                            {
                                // Sound SSA renaming in `smt_premises`: preserves `old(x)` & loop inductive relations!
                                let prev_name = self.fresh_internal_name(&format!("__ssa_{}", vname));
                                if let Some(fsort) = expected_ty_opt.as_ref().and_then(|t| self.float_sort_of_ty(t)) {
                                    self.fn_state.cur_float_sorts.insert(prev_name.clone(), fsort);
                                } else if expected_ty_opt.as_ref().is_some_and(|t| self.is_bool_ty(t)) {
                                    self.fn_state.cur_bool_vars.insert(prev_name.clone());
                                    self.fn_state.cur_bool_vars.insert(vname.clone());
                                } else if let Some(gvs) = expected_ty_opt.as_ref().and_then(|t| self.ghost_view_sort_of_ty(t)) {
                                    self.fn_state.cur_ghost_view_sorts.insert(prev_name.clone(), gvs);
                                    self.fn_state.cur_ghost_view_sorts.insert(vname.clone(), gvs);
                                } else {
                                    smt_int_vars.insert(prev_name.clone());
                                    smt_int_vars.insert(vname.clone());
                                    self.propagate_int_var_kind(&prev_name, vname, expected_ty_opt.as_ref());
                                    self.propagate_int_var_kind(vname, vname, expected_ty_opt.as_ref());
                                }
                                let mut rhs_renamed = new_expr.clone();
                                rename_ident_in_expr(&mut rhs_renamed, vname, &prev_name);
                                rename_ident_in_premises(smt_premises, vname, &prev_name);
                                let rhs_smt = self.wrap_smt_rhs(&rhs_renamed, *span);
                                smt_premises.push((
                                    Self::make_bind_eq(vname.clone(), rhs_smt, *span),
                                    BTreeMap::new(),
                                ));
                                self.record_bitand_mask_bounds(
                                    vname,
                                    &rhs_renamed,
                                    *span,
                                    env,
                                    smt_premises,
                                );
                                if let Some(crs) = assign_call_ret_sym {
                                    self.transfer_call_ret_sym(
                                        &crs,
                                        vname,
                                        env,
                                        smt_int_vars,
                                        smt_premises,
                                    );
                                }
                            } else if let Some(crs) = assign_call_ret_sym {
                                let is_scalar_target = expected_ty_opt.as_ref().is_some_and(|t| {
                                    self.is_int_ty(t)
                                        || self.is_float_ty(t)
                                        || self.is_bool_ty(t)
                                });
                                if is_scalar_target {
                                    let prev_name =
                                        self.fresh_internal_name(&format!("__ssa_{}", vname));
                                    if let Some(fsort) = expected_ty_opt
                                        .as_ref()
                                        .and_then(|t| self.float_sort_of_ty(t))
                                    {
                                        self.fn_state.cur_float_sorts.insert(prev_name.clone(), fsort);
                                    } else if expected_ty_opt
                                        .as_ref()
                                        .is_some_and(|t| self.is_bool_ty(t))
                                    {
                                        self.fn_state.cur_bool_vars.insert(prev_name.clone());
                                        self.fn_state.cur_bool_vars.insert(vname.clone());
                                    } else {
                                        smt_int_vars.insert(prev_name.clone());
                                        smt_int_vars.insert(vname.clone());
                                        self.propagate_int_var_kind(&prev_name, vname, expected_ty_opt.as_ref());
                                        self.propagate_int_var_kind(vname, vname, expected_ty_opt.as_ref());
                                    }
                                    rename_ident_in_premises(smt_premises, vname, &prev_name);
                                } else {
                                    smt_premises
                                        .retain(|(p, s)| !premise_mentions_target(p, s, vname));
                                }
                                self.transfer_call_ret_sym(
                                    &crs,
                                    vname,
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                );
                            } else {
                                // Fallback (including record/list assignment): drop ALL stale premises
                                // mentioning `vname`, `vname.*`, `__len__<vname>*`, `__arr__<vname>*`,
                                // then re-populate any new record fields!
                                smt_premises.retain(|(p, s)| !premise_mentions_target(p, s, vname));
                                if let Some(rec_fields) = assign_rec_fields {
                                    for (fname, fty, fabs, fiv, ffin, fsk, rhs_opt) in rec_fields {
                                        let dst_k = format!("{}.{}", vname, fname);
                                        env.set_int(dst_k.clone(), fabs);
                                        if let Some(sk) = fsk {
                                            env.float_precisions.insert(dst_k.clone(), sk);
                                        }
                                        if ffin {
                                            env.finite_floats.insert(dst_k.clone());
                                        }
                                        if let Some((lo, hi)) = fiv {
                                            env.set_float(dst_k.clone(), lo, hi);
                                        }
                                        if let Some(rhs_e) = rhs_opt {
                                            if self.is_int_ty(&fty) || self.is_float_ty(&fty) || self.is_bool_ty(&fty) {
                                                smt_premises.push((
                                                    Self::make_bind_eq(dst_k, rhs_e, *span),
                                                    BTreeMap::new(),
                                                ));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        ExprKind::Field {
                            target: obj,
                            field,
                        } => {
                            self.check_assign_field(
                                stmt_id,
                                target,
                                obj,
                                field,
                                op,
                                value,
                                span,
                                &assign_call_ret_sym,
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
                        ExprKind::Index {
                            target: list_expr,
                            index,
                        } => {
                            if let ExprKind::Ident(v) = &list_expr.kind {
                                if !var_types.contains_key(v) {
                                    let disp = unshadow_semantic_name(v).unwrap_or_else(|| v.clone());
                                    self.acc.diagnostics.push(Diagnostic {
                                        code: "E0201".into(),
                                        message: format!(
                                            "undefined variable `{}` in index assignment in `{}`",
                                            disp, cur_fn.name
                                        ),
                                        span: *span,
                                        notes: vec![],
                                        counterexample: BTreeMap::new(), counterexample_kind: None,
                                    });
                                    return;
                                }
                            } else {
                                self.check_expr(
                                    list_expr,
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
                            let root_var = expr_root_ident(list_expr);
                            if let Some(v) = root_var {
                                if !mutable_vars.contains(v) && var_types.contains_key(v) {
                                    self.acc.diagnostics.push(Diagnostic {
                                        code: "E0203".into(),
                                        message: format!(
                                            "cannot assign to index of immutable binding `{}`",
                                            v
                                        ),
                                        span: *span,
                                        notes: vec![format!("declare `{}` with `var` or `inout`", v)],
                                        counterexample: BTreeMap::new(), counterexample_kind: None,
                                    });
                                }
                            }
                            let raw_list_ty = self.infer_expr_type(list_expr, var_types);
                            let list_ty = self.resolve_base_type(&raw_list_ty);
                            // Record authoritative Typed HIR resolution for `IndexMut` / indexed assignment
                            // (shared across `taut-lower`, `taut-mir`, `taut-llvm`, Cranelift JIT, and LSP).
                            if stmt_id.is_valid() {
                                if let Some(resolved_assign) = self.resolve_index_assign_hir_op(
                                    *stmt_id,
                                    target,
                                    list_expr,
                                    *op,
                                    *span,
                                    &raw_list_ty,
                                    &list_ty,
                                ) {
                                    self.acc.hir.index_assigns.insert(*stmt_id, resolved_assign);
                                }
                            }
                            self.check_builtin_sequence_index_not_distinct(
                                list_expr,
                                &raw_list_ty,
                                &list_ty,
                                index,
                                var_types,
                            );
                            // Structural element refinement check on container index assignment:
                            // `xs[i] = val` on `List[T]` / `Array[T, N]` / `Map[K, V]` MUST prove
                            // the written value satisfies `T` (or `V`, and key satisfies `K`)!
                            let eff_index_val = match assign_op_to_binop(*op) {
                                None => value.clone(),
                                Some(bop) => Expr {
                                    kind: ExprKind::Binary {
                                        op: bop,
                                        left: Box::new(target.clone()),
                                        right: Box::new(value.clone()),
                                    },
                                    span: *span,
                                    id: Default::default(),
                                },
                            };
                            match &list_ty {
                                TypeExpr::Named { name: cn, args: ca, .. } if cn == "List" && ca.len() == 1 => {
                                    self.check_expr_satisfies_type(
                                        &eff_index_val,
                                        &ca[0],
                                        env,
                                        smt_int_vars,
                                        smt_premises,
                                        var_types,
                                        &format!("element write to `{}`", raw_list_ty.display_name()),
                                        value.span,
                                    );
                                }
                                TypeExpr::Named { name: cn, args: ca, .. } if cn == "Map" && ca.len() == 2 => {
                                    self.check_expr_satisfies_type(
                                        index,
                                        &ca[0],
                                        env,
                                        smt_int_vars,
                                        smt_premises,
                                        var_types,
                                        &format!("map key write to `{}`", raw_list_ty.display_name()),
                                        index.span,
                                    );
                                    self.check_expr_satisfies_type(
                                        &eff_index_val,
                                        &ca[1],
                                        env,
                                        smt_int_vars,
                                        smt_premises,
                                        var_types,
                                        &format!("map value write to `{}`", raw_list_ty.display_name()),
                                        value.span,
                                    );
                                }
                                TypeExpr::Array { elem, .. } => {
                                    self.check_expr_satisfies_type(
                                        &eff_index_val,
                                        elem,
                                        env,
                                        smt_int_vars,
                                        smt_premises,
                                        var_types,
                                        &format!("array element write to `{}`", raw_list_ty.display_name()),
                                        value.span,
                                    );
                                }
                                _ => {}
                            }
                            let index_write_kind: Option<(&str, Option<usize>)> = match &list_ty {
                                TypeExpr::Named { name: ln, .. }
                                    if matches!(ln.as_str(), "List" | "Bytes") =>
                                {
                                    Some((ln.as_str(), None))
                                }
                                TypeExpr::Array { len, .. } => Some(("Array", Some(*len))),
                                _ => None,
                            };
                            if let Some((ln, fixed_arr_len)) = index_write_kind {
                                if expr_simple_path(list_expr).is_some() {
                                    let lpath = expr_simple_path(list_expr).unwrap();
                                    let idx_proved_in_bounds = if let Some(alen) = fixed_arr_len {
                                        let idx_abs = self.eval_checked_expr_abs_int(index, env);
                                        if idx_abs.interval.max < 0
                                            || idx_abs.interval.min >= alen as i128
                                        {
                                            self.acc.diagnostics.push(Diagnostic {
                                                code: "E0410".into(),
                                                message: format!(
                                                    "fixed array index out of bounds for length {}",
                                                    alen
                                                ),
                                                span: index.span,
                                                notes: vec![format!(
                                                    "index interval [{}, {}] outside 0..{}",
                                                    idx_abs.interval.min,
                                                    idx_abs.interval.max,
                                                    alen
                                                )],
                                                counterexample: BTreeMap::new(), counterexample_kind: None,
                                            });
                                            false
                                        } else if idx_abs.interval.min >= 0
                                            && idx_abs.interval.max < alen as i128
                                        {
                                            self.record_proved_safe_index(target.id);
                                            if let Some(rule) =
                                                self.try_audit_list_bounds_farkas(&lpath, index, env)
                                            {
                                                self.record_farkas_audit(
                                                    format!(
                                                        "in-bounds array index write `{}[...]`",
                                                        lpath
                                                    ),
                                                    rule,
                                                );
                                            }
                                            self.push_proof(
                                                ObligationKind::Safety,
                                                ObligationCategory::Bounds,
                                                ProofTier::L0Fast,
                                                target.span,
                                                format!(
                                                    "array index write in bounds 0..{} (elided)",
                                                    alen
                                                ),
                                            );
                                            true
                                        } else if let Some(tier) = self
                                            .try_prove_list_index_in_bounds(
                                                list_expr,
                                                index,
                                                env,
                                                smt_int_vars,
                                                smt_premises,
                                                !cur_fn.attrs.iter().any(|a| a.name == "verify.checkfree"),
                                            )
                                        {
                                            self.record_proved_safe_index(target.id);
                                            self.push_proof(
                                                ObligationKind::Safety,
                                                ObligationCategory::Bounds,
                                                tier,
                                                target.span,
                                                format!(
                                                    "in-bounds array index write `{}[...]`",
                                                    lpath
                                                ),
                                            );
                                            true
                                        } else {
                                            self.check_list_index_guaranteed_oob(
                                                list_expr,
                                                &lpath,
                                                index,
                                                cur_fn,
                                                env,
                                            );
                                            false
                                        }
                                    } else if let Some(tier) = self
                                        .try_prove_list_index_in_bounds(
                                            list_expr,
                                            index,
                                            env,
                                            smt_int_vars,
                                            smt_premises,
                                            !cur_fn.attrs.iter().any(|a| a.name == "verify.checkfree"),
                                        )
                                    {
                                        self.record_proved_safe_index(target.id);
                                        if let Some(rule) = self.try_audit_list_bounds_farkas(&lpath, index, env) {
                                            self.record_farkas_audit(
                                                format!("in-bounds index write `{}[...]`", lpath),
                                                rule,
                                            );
                                        }
                                        self.push_proof(
                                            ObligationKind::Safety,
                                            ObligationCategory::Bounds,
                                            tier,
                                            target.span,
                                            format!(
                                                "in-bounds index write `{}[...]`",
                                                lpath
                                            ),
                                        );
                                        true
                                    } else {
                                        self.check_list_index_guaranteed_oob(
                                            list_expr,
                                            &lpath,
                                            index,
                                            cur_fn,
                                            env,
                                        );
                                        false
                                    };
                                    // Always advance/invalidate `__arr__<lpath_flat>` (and SoA `__arr__<lpath_flat>__f_*`
                                    // for `List[Record]` / `Array[Record, N]`) on ANY index write so stale pre-write
                                    // arrays can NEVER survive!
                                    let lpath_flat = lpath.replace('.', "__");
                                    env.invalidate_euf_array_selects(&lpath);
                                    let ak = format!("__arr__{}", lpath_flat);
                                    let lk = format!("__len__{}", lpath_flat);
                                    let prev_ak = self.fresh_internal_name(&format!("__arr__ssa_{}", lpath_flat));
                                    self.copy_elem_int_kind(&prev_ak, &lpath);
                                    if let Some(esort) = self.container_smt_array_elem_sort(&list_ty) {
                                        self.fn_state
                                            .cur_array_elem_sorts
                                            .insert(ak.clone(), esort.clone());
                                        self.fn_state
                                            .cur_array_elem_sorts
                                            .insert(prev_ak.clone(), esort);
                                    } else {
                                        self.copy_array_elem_sort(&prev_ak, &ak);
                                    }
                                    let mut soa_prevs: Vec<(String, String, String)> = Vec::new();
                                    for (ef_name, ef_sort) in self.list_elem_record_soa_fields(&list_ty) {
                                        let fak = format!("__arr__{}__f_{}", lpath_flat, ef_name);
                                        let prev_fak = self.fresh_internal_name(&format!("__arr__ssa_{}__f_{}", lpath_flat, ef_name));
                                        self.fn_state
                                            .cur_array_elem_sorts
                                            .insert(fak.clone(), ef_sort.clone());
                                        self.fn_state
                                            .cur_array_elem_sorts
                                            .insert(prev_fak.clone(), ef_sort);
                                        rename_ident_in_premises(smt_premises, &fak, &prev_fak);
                                        soa_prevs.push((ef_name, fak, prev_fak));
                                    }
                                    rename_ident_in_premises(smt_premises, &ak, &prev_ak);
                                    let view_idx_update: Option<(String, String)> =
                                        if self.fn_state.cur_uses_list_view
                                            && ln == "List"
                                            && self.container_smt_array_elem_sort(&list_ty)
                                                == Some(crate::smt::SmtArrayElemSort::Int)
                                        {
                                            let vk = format!("__view__{}", lpath_flat);
                                            let prev_vk = self.fresh_internal_name(&format!(
                                                "__view__ssa_{}",
                                                lpath_flat
                                            ));
                                            self.fn_state
                                                .cur_ghost_view_sorts
                                                .insert(vk.clone(), crate::smt::SmtSort::IntSeq);
                                            self.fn_state
                                                .cur_ghost_view_sorts
                                                .insert(prev_vk.clone(), crate::smt::SmtSort::IntSeq);
                                            rename_ident_in_premises(smt_premises, &vk, &prev_vk);
                                            Some((vk, prev_vk))
                                        } else {
                                            None
                                        };
                                    let store_val_ty = self.infer_expr_type(value, var_types);
                                    if matches!(op, AssignOp::DivSet) && self.is_int_ty(&store_val_ty) {
                                        let denom = env.eval_abs_int(value, None);
                                        if !denom.non_zero {
                                            self.acc.diagnostics.push(Diagnostic {
                                                code: "E0430".into(),
                                                message: "potential division by zero in `/=`: denominator is not proved NonZero".into(),
                                                span: *span,
                                                notes: vec!["guard denominator with `if denom != 0`".into()],
                                                counterexample: BTreeMap::new(), counterexample_kind: None,
                                            });
                                        }
                                    }
                                    let eff_val = match assign_op_to_binop(*op) {
                                        None => value.clone(),
                                        Some(bop) => Expr {
                                            kind: ExprKind::Binary {
                                                op: bop,
                                                left: Box::new(target.clone()),
                                                right: Box::new(value.clone()),
                                            },
                                            span: *span,
                                         id: Default::default() },
                                    };
                                    let container_esort = self.container_smt_array_elem_sort(&list_ty);
                                    let store_esort = self.smt_array_elem_sort_of_ty(&store_val_ty);
                                    let direct_store_ok = (ln == "List" || ln == "Bytes" || ln == "Array")
                                        && matches!(
                                            container_esort,
                                            Some(
                                                crate::smt::SmtArrayElemSort::Int
                                                    | crate::smt::SmtArrayElemSort::Bool
                                                    | crate::smt::SmtArrayElemSort::Adt(_)
                                            )
                                        )
                                        && container_esort.as_ref() == Some(&store_esort)
                                        && (matches!(store_esort, crate::smt::SmtArrayElemSort::Int)
                                            || matches!(op, AssignOp::Set));
                                    if direct_store_ok
                                        && self.expr_smt_encodable(index)
                                        && self.expr_smt_encodable(&eff_val)
                                    {
                                        let mut idx_ren = index.clone();
                                        let mut val_ren = if ln == "Bytes" {
                                            Expr {
                                                kind: ExprKind::Binary {
                                                    op: BinOp::BitAnd,
                                                    left: Box::new(eff_val),
                                                    right: Box::new(Expr { kind: ExprKind::Int(255), span: *span, id: Default::default() }),
                                                },
                                                span: *span,
                                                id: Default::default(),
                                            }
                                        } else {
                                            eff_val
                                        };
                                        let idx_ok = rename_ident_in_expr_checked(&mut idx_ren, &ak, &prev_ak);
                                        let val_ok = rename_ident_in_expr_checked(&mut val_ren, &ak, &prev_ak);
                                        if idx_ok && val_ok {
                                            if let Some((ref vk, ref prev_vk)) = view_idx_update {
                                                let mut v_idx = (*idx_ren).clone();
                                                let mut v_val = val_ren.clone();
                                                rename_ident_in_expr(&mut v_idx, vk, prev_vk);
                                                rename_ident_in_expr(&mut v_val, vk, prev_vk);
                                                let set_seq = Self::make_ghost_seq_set_expr(
                                                    Expr { kind: ExprKind::Ident(prev_vk.clone()), span: *span, id: Default::default() },
                                                    v_idx.clone(),
                                                    v_val,
                                                    *span,
                                                );
                                                let next_view_expr = if idx_proved_in_bounds {
                                                    set_seq
                                                } else {
                                                    let ib = Expr {
                                                        kind: ExprKind::Binary {
                                                            op: BinOp::And,
                                                            left: Box::new(Expr {
                                                                kind: ExprKind::Binary {
                                                                    op: BinOp::Ge,
                                                                    left: Box::new(v_idx.clone()),
                                                                    right: Box::new(Expr { kind: ExprKind::Int(0), span: *span, id: Default::default() }),
                                                                },
                                                                span: *span,
                                                                id: Default::default(),
                                                            }),
                                                            right: Box::new(Expr {
                                                                kind: ExprKind::Binary {
                                                                    op: BinOp::Lt,
                                                                    left: Box::new(v_idx),
                                                                    right: Box::new(Expr { kind: ExprKind::Ident(lk.clone()), span: *span, id: Default::default() }),
                                                                },
                                                                span: *span,
                                                                id: Default::default(),
                                                            }),
                                                        },
                                                        span: *span,
                                                        id: Default::default(),
                                                    };
                                                    Expr {
                                                        kind: ExprKind::If {
                                                            cond: Box::new(ib),
                                                            then_block: Block { stmts: Vec::new(), tail: Some(Box::new(set_seq)), span: *span },
                                                            else_branch: Some(Box::new(Expr { kind: ExprKind::Ident(prev_vk.clone()), span: *span, id: Default::default() })),
                                                        },
                                                        span: *span,
                                                        id: Default::default(),
                                                    }
                                                };
                                                smt_premises.push((Self::make_bind_eq(vk.clone(), next_view_expr, *span), BTreeMap::new()));
                                            }
                                            let store_expr = Expr {
                                                kind: ExprKind::Call {
                                                    callee: Box::new(Expr { kind: ExprKind::Ident("__smt_store".into()), span: *span , id: Default::default() }),
                                                    args: vec![
                                                        CallArg { name: None, value: Expr { kind: ExprKind::Ident(prev_ak.clone()), span: *span , id: Default::default() } },
                                                        CallArg { name: None, value: (*idx_ren).clone() },
                                                        CallArg { name: None, value: val_ren },
                                                    ],
                                                },
                                                span: *span,
                                             id: Default::default() };
                                            // Only emit unconditional `(store prev_ak idx val)` when bounds
                                            // are statically proved; otherwise model runtime OOB no-op
                                            // `(ite (and (>= idx 0) (< idx __len__xs)) (store ...) prev_ak)`.
                                            let next_arr_expr = if idx_proved_in_bounds {
                                                store_expr
                                            } else {
                                                let in_bounds_cond = Expr {
                                                    kind: ExprKind::Binary {
                                                        op: BinOp::And,
                                                        left: Box::new(Expr {
                                                            kind: ExprKind::Binary {
                                                                op: BinOp::Ge,
                                                                left: Box::new((*idx_ren).clone()),
                                                                right: Box::new(Expr { kind: ExprKind::Int(0), span: *span , id: Default::default() }),
                                                            },
                                                            span: *span,
                                                         id: Default::default() }),
                                                        right: Box::new(Expr {
                                                            kind: ExprKind::Binary {
                                                                op: BinOp::Lt,
                                                                left: Box::new(*idx_ren),
                                                                right: Box::new(Expr { kind: ExprKind::Ident(lk), span: *span , id: Default::default() }),
                                                            },
                                                            span: *span,
                                                         id: Default::default() }),
                                                    },
                                                    span: *span,
                                                 id: Default::default() };
                                                Expr {
                                                    kind: ExprKind::If {
                                                        cond: Box::new(in_bounds_cond),
                                                        then_block: Block {
                                                            stmts: Vec::new(),
                                                            tail: Some(Box::new(store_expr)),
                                                            span: *span,
                                                        },
                                                        else_branch: Some(Box::new(Expr {
                                                            kind: ExprKind::Ident(prev_ak),
                                                            span: *span,
                                                         id: Default::default() })),
                                                    },
                                                    span: *span,
                                                 id: Default::default() }
                                            };
                                                smt_premises.push((
                                                    Expr {
                                                        kind: ExprKind::Binary {
                                                            op: BinOp::Eq,
                                                            left: Box::new(Expr { kind: ExprKind::Ident(ak), span: *span , id: Default::default() }),
                                                            right: Box::new(next_arr_expr),
                                                        },
                                                        span: *span,
                                                     id: Default::default() },
                                                    BTreeMap::new(),
                                                ));
                                            }
                                        } else if !soa_prevs.is_empty()
                                            && matches!(op, AssignOp::Set)
                                            && self.expr_smt_encodable(index)
                                        {
                                            let mut idx_ren = index.clone();
                                            let mut idx_ok = rename_ident_in_expr_checked(&mut idx_ren, &ak, &prev_ak);
                                            for (_, ofak, oprev) in &soa_prevs {
                                                idx_ok &= rename_ident_in_expr_checked(&mut idx_ren, ofak, oprev);
                                            }
                                            if idx_ok {
                                                for (ef_name, fak, prev_fak) in &soa_prevs {
                                                    if let Some(mut fval) = self.resolve_record_field_val_expr(value, ef_name, *span)
                                                        && self.expr_smt_encodable(&fval)
                                                    {
                                                        let mut val_ok = rename_ident_in_expr_checked(&mut fval, &ak, &prev_ak);
                                                        for (_, ofak, oprev) in &soa_prevs {
                                                            val_ok &= rename_ident_in_expr_checked(&mut fval, ofak, oprev);
                                                        }
                                                        if val_ok {
                                                            let store_expr = Expr {
                                                                kind: ExprKind::Call {
                                                                    callee: Box::new(Expr { kind: ExprKind::Ident("__smt_store".into()), span: *span, id: Default::default() }),
                                                                    args: vec![
                                                                        CallArg { name: None, value: Expr { kind: ExprKind::Ident(prev_fak.clone()), span: *span, id: Default::default() } },
                                                                        CallArg { name: None, value: (*idx_ren).clone() },
                                                                        CallArg { name: None, value: fval },
                                                                    ],
                                                                },
                                                                span: *span,
                                                                id: Default::default(),
                                                            };
                                                            let next_arr_expr = if idx_proved_in_bounds {
                                                                store_expr
                                                            } else {
                                                                let in_bounds_cond = Expr {
                                                                    kind: ExprKind::Binary {
                                                                        op: BinOp::And,
                                                                        left: Box::new(Expr {
                                                                            kind: ExprKind::Binary {
                                                                                op: BinOp::Ge,
                                                                                left: Box::new((*idx_ren).clone()),
                                                                                right: Box::new(Expr { kind: ExprKind::Int(0), span: *span, id: Default::default() }),
                                                                            },
                                                                            span: *span,
                                                                            id: Default::default(),
                                                                        }),
                                                                        right: Box::new(Expr {
                                                                            kind: ExprKind::Binary {
                                                                                op: BinOp::Lt,
                                                                                left: Box::new((*idx_ren).clone()),
                                                                                right: Box::new(Expr { kind: ExprKind::Ident(lk.clone()), span: *span, id: Default::default() }),
                                                                            },
                                                                            span: *span,
                                                                            id: Default::default(),
                                                                        }),
                                                                    },
                                                                    span: *span,
                                                                    id: Default::default(),
                                                                };
                                                                Expr {
                                                                    kind: ExprKind::If {
                                                                        cond: Box::new(in_bounds_cond),
                                                                        then_block: Block { stmts: Vec::new(), tail: Some(Box::new(store_expr)), span: *span },
                                                                        else_branch: Some(Box::new(Expr { kind: ExprKind::Ident(prev_fak.clone()), span: *span, id: Default::default() })),
                                                                    },
                                                                    span: *span,
                                                                    id: Default::default(),
                                                                }
                                                            };
                                                            smt_premises.push((
                                                                Self::make_bind_eq(fak.clone(), next_arr_expr, *span),
                                                                BTreeMap::new(),
                                                            ));
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                }
                            }
                            if let TypeExpr::Named { name: ln, args: la, .. } = &list_ty {
                                let ln = ln.as_str();
                                if ln == "List" && la.len() == 1 {
                                    self.apply_expected_type_to_dot_variants(
                                        value,
                                        Some(&la[0]),
                                        env,
                                        smt_int_vars,
                                        smt_premises,
                                        var_types,
                                    );
                                    let rhs_ty = self.infer_expr_type_expected(value, Some(&la[0]), var_types);
                                    if let TypeExpr::Dyn { interface, .. } = &la[0] {
                                        if !self.type_implements(&rhs_ty, interface) {
                                            self.acc.diagnostics.push(Diagnostic {
                                                code: "E0505".into(),
                                                message: format!(
                                                    "cannot assign `{}` into `List[dyn {}]`: `{}` does not implement `{}`",
                                                    rhs_ty.display_name(),
                                                    interface,
                                                    rhs_ty.display_name(),
                                                    interface
                                                ),
                                                span: *span,
                                                notes: vec![],
                                                counterexample: BTreeMap::new(), counterexample_kind: None,
                                            });
                                        } else {
                                            self.record_dyn_coercion_use(&la[0], &rhs_ty, value.span);
                                        }
                                    } else if !self.types_compatible(&la[0], &rhs_ty) {
                                        self.acc.diagnostics.push(Diagnostic {
                                            code: "E0205".into(),
                                            message: format!(
                                                "type mismatch assigning to list element: expected `{}`, found `{}`",
                                                la[0].display_name(),
                                                rhs_ty.display_name()
                                            ),
                                            span: *span,
                                            notes: vec![],
                                            counterexample: BTreeMap::new(), counterexample_kind: None,
                                        });
                                    }
                                } else if ln != "List" && ln != "Bytes" {
                                    if let Some(m) = self.resolve_op_method(&raw_list_ty, "index_set") {
                                        if m.params.len() >= 3 {
                                            let key_ty = &m.params[1].ty;
                                            let val_ty = &m.params[2].ty;
                                            let actual_key = self.infer_expr_type_expected(index, Some(key_ty), var_types);
                                            if !self.types_compatible(key_ty, &actual_key) {
                                                self.acc.diagnostics.push(Diagnostic {
                                                    code: "E0205".into(),
                                                    message: format!(
                                                        "type mismatch in `IndexMut` key for `{}`: expected `{}`, found `{}`",
                                                        raw_list_ty.display_name(),
                                                        key_ty.display_name(),
                                                        actual_key.display_name()
                                                    ),
                                                    span: index.span,
                                                    notes: vec![],
                                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                                });
                                            }
                                            self.apply_expected_type_to_dot_variants(
                                                value,
                                                Some(val_ty),
                                                env,
                                                smt_int_vars,
                                                smt_premises,
                                                var_types,
                                            );
                                            let actual_val = self.infer_expr_type_expected(value, Some(val_ty), var_types);
                                            if !self.types_compatible(val_ty, &actual_val) {
                                                self.acc.diagnostics.push(Diagnostic {
                                                    code: "E0205".into(),
                                                    message: format!(
                                                        "type mismatch in `IndexMut` value for `{}`: expected `{}`, found `{}`",
                                                        raw_list_ty.display_name(),
                                                        val_ty.display_name(),
                                                        actual_val.display_name()
                                                    ),
                                                    span: *span,
                                                    notes: vec![],
                                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                                });
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
    }

    fn record_assign_target_types(&mut self, target: &Expr, var_types: &BTreeMap<String, TypeExpr>) {
        if target.id.is_valid() {
            let ty = self.infer_expr_type(target, var_types);
            self.record_hir_expr_type(target, &ty);
        }
        match &target.kind {
            ExprKind::Field { target: inner, .. }
            | ExprKind::Index { target: inner, .. }
            | ExprKind::TupleIndex { target: inner, .. } => {
                self.record_assign_target_types(inner, var_types);
            }
            _ => {}
        }
    }
}
