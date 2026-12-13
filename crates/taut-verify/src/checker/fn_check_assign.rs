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
                        self.cur_call_ret_syms
                            .get(&(value.span.start, value.span.end))
                            .cloned()
                    } else {
                        None
                    };
                    match &target.kind {
                        ExprKind::Ident(vname) => {
                            if !self.cur_shadowed_consts.contains(vname) {
                                if let Some((cdecl, _, _)) = self.consts.get(vname).cloned() {
                                    let def_fid = cdecl.span.file_id;
                                    self.check_symbol_visible(vname, def_fid, target.span);
                                    if cdecl.is_mutable_static() {
                                        self.check_mutable_static_access(vname, &cdecl, cur_fn, true, *span);
                                        let rhs_ty = self.infer_expr_type_expected(
                                            value,
                                            Some(&cdecl.ty),
                                            var_types,
                                        );
                                        if !self.types_compatible(&cdecl.ty, &rhs_ty) {
                                            self.diagnostics.push(Diagnostic {
                                                code: "E0205".into(),
                                                message: format!(
                                                    "type mismatch assigning to `{}`: expected `{}`, found `{}`",
                                                    vname,
                                                    cdecl.ty.display_name(),
                                                    rhs_ty.display_name()
                                                ),
                                                span: *span,
                                                notes: vec![],
                                                counterexample: BTreeMap::new(),
                                            });
                                        }
                                        return;
                                    }
                                    self.diagnostics.push(Diagnostic {
                                        code: "E0203".into(),
                                        message: format!(
                                            "cannot assign to immutable constant `{}`",
                                            vname
                                        ),
                                        span: *span,
                                        notes: vec![],
                                        counterexample: BTreeMap::new(),
                                    });
                                    return;
                                }
                            }
                            if !var_types.contains_key(vname) {
                                let disp = unshadow_semantic_name(vname).unwrap_or_else(|| vname.clone());
                                self.diagnostics.push(Diagnostic {
                                    code: "E0201".into(),
                                    message: format!(
                                        "cannot assign to undefined variable `{}` in `{}`",
                                        disp, cur_fn.name
                                    ),
                                    span: *span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                                return;
                            }
                            if !mutable_vars.contains(vname) && var_types.contains_key(vname) {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0203".into(),
                                    message: format!(
                                        "cannot assign to immutable binding `{}`",
                                        vname
                                    ),
                                    span: *span,
                                    notes: vec![format!("declare `{}` with `var` (or `inout` parameter) to mutate it", vname)],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                            if let Some(expected_ty) = var_types.get(vname).cloned() {
                                let rhs_ty = self.infer_expr_type_expected(
                                    value,
                                    Some(&expected_ty),
                                    var_types,
                                );
                                if !self.types_compatible(&expected_ty, &rhs_ty) {
                                    self.diagnostics.push(Diagnostic {
                                        code: "E0205".into(),
                                        message: format!(
                                            "type mismatch assigning to `{}`: expected `{}`, found `{}`",
                                            vname,
                                            expected_ty.display_name(),
                                            rhs_ty.display_name()
                                        ),
                                        span: *span,
                                        notes: vec![],
                                        counterexample: BTreeMap::new(),
                                    });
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
                                                self.diagnostics.push(Diagnostic {
                                                    code: "E0430".into(),
                                                    message: "potential division by zero in `/=`: denominator is not proved NonZero".into(),
                                                    span: *span,
                                                    notes: vec!["guard denominator with `if denom != 0`".into()],
                                                    counterexample: BTreeMap::new(),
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
                                            if self.in_wrapping {
                                                if stmt_id.is_valid() {
                                                    self.hir.wrapping_arith_nodes.insert(*stmt_id);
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
                            if self.in_ghost
                                && !cur_fn.is_ghost
                                && !self.cur_ghost_local_vars.contains(vname)
                                && var_types.contains_key(vname)
                            {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0702".into(),
                                    message: format!(
                                        "ghost block cannot mutate runtime variable `{}`",
                                        vname
                                    ),
                                    span: *span,
                                    notes: vec!["ghost blocks are erased at compile time and may only assert/prove facts or bind ghost locals".into()],
                                    counterexample: BTreeMap::new(),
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
                                    &format!("assignment to `{}`", vname),
                                    *span,
                                );
                            }
                            let v_fsk = expected_ty_opt
                                .as_ref()
                                .and_then(|t| self.float_scalar_of_ty(t));
                            let new_abs = if self.in_wrapping {
                                AbsInt::top()
                            } else {
                                env.eval_abs_int(&new_expr, None)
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
                                    let rec = self.records.get(&rname)?;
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
                                                    let fabs = env.eval_abs_int(fexpr, None);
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

                            // Snapshot shifted difference bounds for overflow-free `v += c` / `v -= c` BEFORE wiping `vname`!
                            let shifted_diffs: Vec<((String, String), i128)> = {
                                let delta_opt = match op {
                                    AssignOp::AddSet => env.eval_const_int(value, None),
                                    AssignOp::SubSet => env.eval_const_int(value, None).and_then(|c| c.checked_neg()),
                                    _ => None,
                                };
                                let no_ov = self
                                    .proved_no_overflow
                                    .contains_for(*stmt_id, self.cur_proof_inst.as_deref());
                                if let (Some(delta), true) = (delta_opt, no_ov) {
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
                                    out
                                } else {
                                    Vec::new()
                                }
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
                            } else {
                                next_lin_env.apply_linear_assign(vname, &new_expr, None);
                            }

                            // Snapshot known-bits mask & multi-segment bitfield pack BEFORE wiping stale L0 facts for `vname`.
                            let new_bit_mask = env.eval_bit_mask(&new_expr, None);
                            let new_bit_pack = env
                                .extract_bit_pack_expanding_var(&new_expr, None, vname)
                                .filter(|pack| !pack.mentions_var(vname));
                            // Wipe stale L0 facts for `vname` (and `vname.*`) BEFORE writing post-assignment facts!
                            // Without this, `var x = 1.0; x = y` leaves `x` in `finite_floats` and `floats`!
                            env.remove_var_and_fields(vname);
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
                            if new_is_finite {
                                env.finite_floats.insert(vname.clone());
                            }
                            if let Some((lo, hi)) = new_float_iv {
                                env.set_float(vname.clone(), lo, hi);
                            }

                            // Update tracked `__len__<vname>` AND `__arr__<vname>` on `xs = push(xs, v)`!
                            if let ExprKind::Call { callee, args } = &new_expr.kind
                                && matches!(&callee.kind, ExprKind::Ident(fnm) if fnm == "push")
                                && args.len() == 2
                                && matches!(&args[0].value.kind, ExprKind::Ident(s) if s == vname)
                            {
                                let lk = format!("__len__{}", vname);
                                env.set_int(
                                    lk.clone(),
                                    AbsInt::top().refine_interval(old_list_len.interval.add(Interval::exact(1))),
                                );
                                let prev_l = self.fresh_internal_name(&format!("__ssa_{}", lk));
                                smt_int_vars.insert(lk.clone());
                                smt_int_vars.insert(prev_l.clone());
                                rename_ident_in_premises(smt_premises, &lk, &prev_l);
                                smt_premises.push((
                                    Expr {
                                        kind: ExprKind::Binary {
                                            op: BinOp::Eq,
                                            left: Box::new(Expr { kind: ExprKind::Ident(lk.clone()), span: *span , id: Default::default() }),
                                            right: Box::new(Expr {
                                                kind: ExprKind::Binary {
                                                    op: BinOp::Add,
                                                    left: Box::new(Expr { kind: ExprKind::Ident(prev_l.clone()), span: *span , id: Default::default() }),
                                                    right: Box::new(Expr { kind: ExprKind::Int(1), span: *span , id: Default::default() }),
                                                },
                                                span: *span,
                                             id: Default::default() }),
                                        },
                                        span: *span,
                                     id: Default::default() },
                                    BTreeMap::new(),
                                ));
                                // Soundly advance `__arr__<vname>` via SSA store at index `prev_l`
                                // (or detach it from the old array when element is non-Int / non-SMT)
                                // so `xs = push(xs, v)` NEVER leaves a stale constant array at `xs[prev_l]`!
                                let ak = format!("__arr__{}", vname);
                                let prev_ak = self.fresh_internal_name(&format!("__arr__ssa_{}", vname));
                                rename_ident_in_premises(smt_premises, &ak, &prev_ak);
                                let push_val_ty = self.infer_expr_type(&args[1].value, var_types);
                                if self.is_int_ty(&push_val_ty) && self.expr_smt_encodable(&args[1].value) {
                                    let mut val_ren = args[1].value.clone();
                                    rename_ident_in_expr(&mut val_ren, &lk, &prev_l);
                                    rename_ident_in_expr(&mut val_ren, &ak, &prev_ak);
                                    smt_premises.push((
                                        Expr {
                                            kind: ExprKind::Binary {
                                                op: BinOp::Eq,
                                                left: Box::new(Expr { kind: ExprKind::Ident(ak), span: *span , id: Default::default() }),
                                                right: Box::new(Expr {
                                                    kind: ExprKind::Call {
                                                        callee: Box::new(Expr { kind: ExprKind::Ident("__smt_store".into()), span: *span , id: Default::default() }),
                                                        args: vec![
                                                            CallArg { name: None, value: Expr { kind: ExprKind::Ident(prev_ak), span: *span , id: Default::default() } },
                                                            CallArg { name: None, value: Expr { kind: ExprKind::Ident(prev_l), span: *span , id: Default::default() } },
                                                            CallArg { name: None, value: val_ren },
                                                        ],
                                                    },
                                                    span: *span,
                                                 id: Default::default() }),
                                            },
                                            span: *span,
                                         id: Default::default() },
                                        BTreeMap::new(),
                                    ));
                                }
                            } else if expected_ty_opt
                                .as_ref()
                                .is_some_and(|t| {
                                    self.is_int_type_name(&t.display_name())
                                        || self.is_float_ty(t)
                                        || self.is_bool_ty(t)
                                        || self.ghost_view_sort_of_ty(t).is_some()
                                })
                                && self.expr_smt_encodable(&new_expr)
                            {
                                // Sound SSA renaming in `smt_premises`: preserves `old(x)` & loop inductive relations!
                                let prev_name = self.fresh_internal_name(&format!("__ssa_{}", vname));
                                if let Some(fsort) = expected_ty_opt.as_ref().and_then(|t| self.float_sort_of_ty(t)) {
                                    self.cur_float_sorts.insert(prev_name.clone(), fsort);
                                } else if expected_ty_opt.as_ref().is_some_and(|t| self.is_bool_ty(t)) {
                                    self.cur_bool_vars.insert(prev_name.clone());
                                    self.cur_bool_vars.insert(vname.clone());
                                } else if let Some(gvs) = expected_ty_opt.as_ref().and_then(|t| self.ghost_view_sort_of_ty(t)) {
                                    self.cur_ghost_view_sorts.insert(prev_name.clone(), gvs);
                                    self.cur_ghost_view_sorts.insert(vname.clone(), gvs);
                                } else {
                                    smt_int_vars.insert(prev_name.clone());
                                    smt_int_vars.insert(vname.clone());
                                }
                                let mut rhs_renamed = new_expr.clone();
                                rename_ident_in_expr(&mut rhs_renamed, vname, &prev_name);
                                rename_ident_in_premises(smt_premises, vname, &prev_name);
                                let rhs_smt = if self.in_wrapping {
                                    Expr {
                                        kind: ExprKind::Wrapping(Block {
                                            stmts: Vec::new(),
                                            tail: Some(Box::new(rhs_renamed.clone())),
                                            span: *span,
                                        }),
                                        span: *span,
                                        id: Default::default(),
                                    }
                                } else {
                                    rhs_renamed.clone()
                                };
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
                                    self.is_int_type_name(&t.display_name())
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
                                        self.cur_float_sorts.insert(prev_name.clone(), fsort);
                                    } else if expected_ty_opt
                                        .as_ref()
                                        .is_some_and(|t| self.is_bool_ty(t))
                                    {
                                        self.cur_bool_vars.insert(prev_name.clone());
                                        self.cur_bool_vars.insert(vname.clone());
                                    } else {
                                        smt_int_vars.insert(prev_name.clone());
                                        smt_int_vars.insert(vname.clone());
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
                            if let ExprKind::Ident(var) = &obj.kind {
                                if !var_types.contains_key(var) {
                                    let disp = unshadow_semantic_name(var).unwrap_or_else(|| var.clone());
                                    self.diagnostics.push(Diagnostic {
                                        code: "E0201".into(),
                                        message: format!(
                                            "undefined variable `{}` in field assignment `{}.{}`",
                                            disp, disp, field
                                        ),
                                        span: *span,
                                        notes: vec![],
                                        counterexample: BTreeMap::new(),
                                    });
                                    return;
                                }
                                if !mutable_vars.contains(var) && var_types.contains_key(var) {
                                    self.diagnostics.push(Diagnostic {
                                        code: "E0203".into(),
                                        message: format!(
                                            "cannot mutate field `{}.{}` on immutable binding `{}`",
                                            var, field, var
                                        ),
                                        span: *span,
                                        notes: vec![format!("declare `{}` with `var` or `inout`", var)],
                                        counterexample: BTreeMap::new(),
                                    });
                                }
                                let is_inside_mutate = active_mutate.as_deref() == Some(var.as_str());
                                if let Some(ty) = var_types.get(var).cloned() {
                                    let resolved_ty = self.resolve_base_type(&ty);
                                    let rec_name = type_head_name(&resolved_ty);
                                    if let Some(rec) = self.records.get(&rec_name).cloned() {
                                        let field_decl = rec.fields.iter().find(|f| f.name == *field);
                                        let Some(fdecl) = field_decl else {
                                            self.diagnostics.push(Diagnostic {
                                                code: "E0206".into(),
                                                message: format!(
                                                    "unknown field `{}` on record `{}`",
                                                    field, rec_name
                                                ),
                                                span: *span,
                                                notes: vec![],
                                                counterexample: BTreeMap::new(),
                                            });
                                            return;
                                        };
                                        let mut eff_fty = fdecl.ty.clone();
                                        if let TypeExpr::Named { args: obj_args, .. } = &resolved_ty {
                                            if !rec.type_params.is_empty() && !obj_args.is_empty() {
                                                let mut fsubst = BTreeMap::new();
                                                for (tp, ta) in rec.type_params.iter().zip(obj_args.iter()) {
                                                    fsubst.insert(tp.clone(), ta.clone());
                                                }
                                                eff_fty = subst_type_expr(&eff_fty, &fsubst);
                                            }
                                        }
                                        if matches!(op, AssignOp::ShlSet | AssignOp::ShrSet) {
                                            if self.is_float_ty(&eff_fty) {
                                                self.diagnostics.push(Diagnostic {
                                                    code: "E0205".into(),
                                                    message: format!(
                                                        "bitwise shift assignment is not supported on `Float` field `{}.{}`",
                                                        rec_name, field
                                                    ),
                                                    span: *span,
                                                    notes: vec![],
                                                    counterexample: BTreeMap::new(),
                                                });
                                            } else {
                                                let rhs_base = self.resolve_base_type(&self.infer_expr_type(value, var_types));
                                                if rhs_base.display_name() != "Any" && !self.is_int_ty(&rhs_base) {
                                                    self.diagnostics.push(Diagnostic {
                                                        code: "E0205".into(),
                                                        message: format!(
                                                            "shift count for `{}.{}` expects an integer, found `{}`",
                                                            rec_name,
                                                            field,
                                                            rhs_base.display_name()
                                                        ),
                                                        span: *span,
                                                        notes: vec![],
                                                        counterexample: BTreeMap::new(),
                                                    });
                                                }
                                            }
                                        } else if matches!(
                                            op,
                                            AssignOp::BitAndSet | AssignOp::BitOrSet | AssignOp::BitXorSet
                                        ) && self.is_float_ty(&eff_fty)
                                        {
                                            self.diagnostics.push(Diagnostic {
                                                code: "E0205".into(),
                                                message: format!(
                                                    "bitwise assignment is not supported on `Float` field `{}.{}`",
                                                    rec_name, field
                                                ),
                                                span: *span,
                                                notes: vec![],
                                                counterexample: BTreeMap::new(),
                                            });
                                        } else {
                                            let rhs_ty = self.infer_expr_type_expected(value, Some(&eff_fty), var_types);
                                            if !self.types_compatible(&eff_fty, &rhs_ty) {
                                                self.diagnostics.push(Diagnostic {
                                                    code: "E0205".into(),
                                                    message: format!(
                                                        "type mismatch assigning to field `{}.{}`: expected `{}`, found `{}`",
                                                        rec_name,
                                                        field,
                                                        eff_fty.display_name(),
                                                        rhs_ty.display_name()
                                                    ),
                                                    span: *span,
                                                    notes: vec![],
                                                    counterexample: BTreeMap::new(),
                                                });
                                            }
                                        }
                                        let has_cross_inv = !rec.where_clauses.is_empty()
                                            || rec.fields.iter().any(|f| {
                                                f.predicate.is_some()
                                                    || self
                                                        .type_aliases
                                                        .get(&f.ty.display_name())
                                                        .is_some_and(|a| a.predicate.is_some())
                                            });
                                        if has_cross_inv && !is_inside_mutate {
                                            self.diagnostics.push(Diagnostic {
                                                code: "E0420".into(),
                                                message: format!(
                                                    "direct field mutation `{}.{}` on invariant record `{}` must be wrapped in `mutate {} {{ ... }}`",
                                                    var, field, rec_name, var
                                                ),
                                                span: *span,
                                                notes: vec![
                                                    "mutating one field directly could expose an intermediate invalid invariant state".into(),
                                                ],
                                                counterexample: BTreeMap::new(),
                                            });
                                        }
                                        let fkey = format!("{}.{}", var, field);
                                        let new_val_expr = match assign_op_to_binop(*op) {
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
                                        if self.in_ghost
                                            && !cur_fn.is_ghost
                                            && !fdecl.is_ghost
                                        {
                                            self.diagnostics.push(Diagnostic {
                                                code: "E0702".into(),
                                                message: format!(
                                                    "ghost block cannot mutate non-ghost field `{}.{}`",
                                                    var, field
                                                ),
                                                span: *span,
                                                notes: vec!["only `ghost` fields may be updated inside a `ghost { ... }` block".into()],
                                                counterexample: BTreeMap::new(),
                                            });
                                        }
                                        if let Some(bw) = fdecl.bit_width {
                                            if !self.is_bool_ty(&fdecl.ty) {
                                                let max_v = if bw >= 64 {
                                                    u64::MAX as i128
                                                } else {
                                                    ((1u64 << bw) - 1) as i128
                                                };
                                                let babs = env.eval_abs_int(&new_val_expr, None);
                                                if babs.interval.max < 0 || babs.interval.min > max_v {
                                                    self.diagnostics.push(Diagnostic {
                                                        code: "E0410".into(),
                                                        message: format!(
                                                            "bitfield `{}.{}` ({}-bit) value out of range 0..={}",
                                                            rec.name, field, bw, max_v
                                                        ),
                                                        span: *span,
                                                        notes: vec![],
                                                        counterexample: BTreeMap::new(),
                                                    });
                                                }
                                            }
                                        }
                                        if let Some(bop) = assign_op_to_binop(*op) {
                                            let f_is_float = self.is_float_ty(&eff_fty);
                                            if !f_is_float {
                                                let target_sk = self.scalar_kind_of_ty(&eff_fty);
                                                let ty_dep = self.type_depends_on_active_tparam(&eff_fty);
                                                if matches!(bop, BinOp::Add | BinOp::Sub | BinOp::Mul) {
                                                    if self.in_wrapping {
                                                        if stmt_id.is_valid() {
                                                            self.hir.wrapping_arith_nodes.insert(*stmt_id);
                                                        }
                                                    } else if crate::mir::prove_binop_no_overflow(bop, target, value, target_sk, env) {
                                                        self.record_proved_no_overflow(*stmt_id, ty_dep);
                                                        if let Some(rule) = self.try_audit_overflow_farkas(
                                                            bop,
                                                            target,
                                                            value,
                                                            target_sk,
                                                            env,
                                                        ) {
                                                            self.record_farkas_audit(
                                                                format!("overflow-free field `{:?}` (nsw)", bop),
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
                                                } else if matches!(bop, BinOp::Div | BinOp::Mod) {
                                                    let denom = env.eval_abs_int(value, None);
                                                    if !denom.non_zero {
                                                        self.diagnostics.push(Diagnostic {
                                                            code: "E0430".into(),
                                                            message: "potential division by zero in `/=`: denominator is not proved NonZero".into(),
                                                            span: *span,
                                                            notes: vec!["guard denominator with `if denom != 0`".into()],
                                                            counterexample: BTreeMap::new(),
                                                        });
                                                    } else {
                                                        self.record_proved_nonzero_div(*stmt_id, ty_dep);
                                                        if let Some(rule) = self.try_audit_nonzero_div_farkas(value, env) {
                                                            self.record_farkas_audit("field `/=` denominator != 0", rule);
                                                        }
                                                    }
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
                                                } else if matches!(bop, BinOp::Shl | BinOp::Shr) {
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
                                        }
                                        let f_sk = field_decl.and_then(|f| self.float_scalar_of_ty(&f.ty));
                                        let dst_lk = format!("__len__{}__{}", var, field);
                                        let old_field_len = env.get_int(&dst_lk);
                                        let new_abs = env.eval_abs_int(&new_val_expr, None);
                                        let new_float_iv = env.eval_abs_float_with_prec(&new_val_expr, None, f_sk);
                                        let new_is_finite = env.eval_is_finite_with_prec(&new_val_expr, None, f_sk);
                                        let new_list_lit_len: Option<i64> = match &new_val_expr.kind {
                                            ExprKind::List(elems) => Some(elems.len() as i64),
                                            _ => None,
                                        };
                                        // Detect list-length-preserving/transforming field updates BEFORE wiping L0 facts:
                                        enum FieldListLenOp {
                                            None,
                                            PushSame,
                                            PopSame,
                                            Filled(Expr),
                                            CopyFrom(String, AbsInt),
                                        }
                                        let field_list_op = if op == &AssignOp::Set
                                            && field_decl.is_some_and(|f| {
                                                matches!(
                                                    self.resolve_base_type(&f.ty),
                                                    TypeExpr::Named { ref name, .. }
                                                        if name == "List" || name == "Text" || name == "Bytes"
                                                )
                                            }) {
                                            match &new_val_expr.kind {
                                                ExprKind::Call { callee, args } => {
                                                    if is_list_filled_callee(callee) && args.len() == 2 {
                                                        FieldListLenOp::Filled(args[0].value.clone())
                                                    } else if let ExprKind::Ident(cn) = &callee.kind {
                                                        if cn == "push"
                                                            && args.len() == 2
                                                            && expr_simple_path(&args[0].value).as_deref() == Some(fkey.as_str())
                                                        {
                                                            FieldListLenOp::PushSame
                                                        } else if cn == "list_pop_shrink"
                                                            && args.len() == 1
                                                            && expr_simple_path(&args[0].value).as_deref() == Some(fkey.as_str())
                                                        {
                                                            FieldListLenOp::PopSame
                                                        } else if let Some(ref crs) = assign_call_ret_sym {
                                                            let src_lk = format!("__len__{}", crs);
                                                            let src_abs = env.get_int(&src_lk);
                                                            FieldListLenOp::CopyFrom(src_lk, src_abs)
                                                        } else {
                                                            FieldListLenOp::None
                                                        }
                                                    } else if let Some(ref crs) = assign_call_ret_sym {
                                                        let src_lk = format!("__len__{}", crs);
                                                        let src_abs = env.get_int(&src_lk);
                                                        FieldListLenOp::CopyFrom(src_lk, src_abs)
                                                    } else {
                                                        FieldListLenOp::None
                                                    }
                                                }
                                                _ => {
                                                    if let Some(sp_src) = expr_simple_path(&new_val_expr) {
                                                        if sp_src != fkey {
                                                            let src_lk = format!("__len__{}", sp_src.replace('.', "__"));
                                                            let src_abs = env.get_int(&src_lk);
                                                            FieldListLenOp::CopyFrom(src_lk, src_abs)
                                                        } else {
                                                            FieldListLenOp::None
                                                        }
                                                    } else {
                                                        FieldListLenOp::None
                                                    }
                                                }
                                            }
                                        } else {
                                            FieldListLenOp::None
                                        };
                                        // Preserve exact affine linear equalities across `fkey = new_val_expr` (e.g., `self.avail -= qty; self.reserved += qty`).
                                        let mut next_lin_env = L0Env {
                                            linear_eqs: env.linear_eqs.clone(),
                                            ..Default::default()
                                        };
                                        next_lin_env.apply_linear_assign(&fkey, &new_val_expr, None);
                                        // Wipe stale L0 facts for `fkey` (`p.v`, `__len__p__v`, `__arr__p__v`) BEFORE storing post-assignment facts!
                                        env.remove_var_and_fields(&fkey);
                                        env.linear_eqs = next_lin_env.linear_eqs;
                                        if let Some(sk) = f_sk {
                                            env.float_precisions.insert(fkey.clone(), sk);
                                        }
                                        env.set_int(fkey.clone(), new_abs);
                                        if new_is_finite {
                                            env.finite_floats.insert(fkey.clone());
                                        }
                                        if let Some((lo, hi)) = new_float_iv {
                                            env.set_float(fkey.clone(), lo, hi);
                                        }
                                        let is_scalar_field = field_decl.is_some_and(|f| {
                                            self.is_int_ty(&f.ty)
                                                || self.is_float_ty(&f.ty)
                                                || self.is_bool_ty(&f.ty)
                                                || self.ghost_view_sort_of_ty(&f.ty).is_some()
                                        });
                                        if is_scalar_field && self.expr_smt_encodable(&new_val_expr) {
                                            let prev_fkey = self.fresh_internal_name(&format!("__ssa_{}_{}", var, field));
                                            if let Some(fsort) = field_decl.and_then(|f| self.float_sort_of_ty(&f.ty)) {
                                                self.cur_float_sorts.insert(prev_fkey.clone(), fsort);
                                                self.cur_float_sorts.insert(fkey.clone(), fsort);
                                            } else if field_decl.is_some_and(|f| self.is_bool_ty(&f.ty)) {
                                                self.cur_bool_vars.insert(prev_fkey.clone());
                                                self.cur_bool_vars.insert(fkey.clone());
                                            } else if let Some(gvs) = field_decl.and_then(|f| self.ghost_view_sort_of_ty(&f.ty)) {
                                                self.cur_ghost_view_sorts.insert(prev_fkey.clone(), gvs);
                                                self.cur_ghost_view_sorts.insert(fkey.clone(), gvs);
                                            } else {
                                                smt_int_vars.insert(prev_fkey.clone());
                                                smt_int_vars.insert(fkey.clone());
                                            }
                                            let mut rhs_renamed = new_val_expr.clone();
                                            rename_ident_in_expr(&mut rhs_renamed, &fkey, &prev_fkey);
                                            rename_ident_in_premises(smt_premises, &fkey, &prev_fkey);
                                            smt_premises.push((
                                                Self::make_bind_eq(fkey, rhs_renamed, *span),
                                                BTreeMap::new(),
                                            ));
                                        } else {
                                            match field_list_op {
                                                FieldListLenOp::PushSame => {
                                                    let prev_lk = self.fresh_internal_name(&format!("__ssa_len_{}_{}", var, field));
                                                    let new_len_abs = AbsInt::top().refine_interval(
                                                        old_field_len.interval.add(Interval { min: 1, max: 1 }),
                                                    );
                                                    env.set_int(dst_lk.clone(), new_len_abs);
                                                    smt_int_vars.insert(prev_lk.clone());
                                                    smt_int_vars.insert(dst_lk.clone());
                                                    rename_ident_in_premises(smt_premises, &dst_lk, &prev_lk);
                                                    // Also drop stale array element premises for `fkey` without losing `prev_lk`!
                                                    let arr_key = format!("__arr__{}", fkey.replace('.', "__"));
                                                    smt_premises.retain(|(p, s)| !premise_mentions_target(p, s, &arr_key));
                                                    smt_premises.push((
                                                        Expr {
                                                            kind: ExprKind::Binary {
                                                                op: BinOp::Eq,
                                                                left: Box::new(Expr { kind: ExprKind::Ident(dst_lk), span: *span , id: Default::default() }),
                                                                right: Box::new(Expr {
                                                                    kind: ExprKind::Binary {
                                                                        op: BinOp::Add,
                                                                        left: Box::new(Expr { kind: ExprKind::Ident(prev_lk), span: *span , id: Default::default() }),
                                                                        right: Box::new(Expr { kind: ExprKind::Int(1), span: *span , id: Default::default() }),
                                                                    },
                                                                    span: *span,
                                                                 id: Default::default() }),
                                                            },
                                                            span: *span,
                                                         id: Default::default() },
                                                        BTreeMap::new(),
                                                    ));
                                                }
                                                FieldListLenOp::PopSame => {
                                                    let prev_lk = self.fresh_internal_name(&format!("__ssa_len_{}_{}", var, field));
                                                    let popped_min = (old_field_len.interval.min - 1).max(0);
                                                    let popped_max = (old_field_len.interval.max - 1).max(0);
                                                    env.set_int(
                                                        dst_lk.clone(),
                                                        AbsInt::top().refine_interval(Interval { min: popped_min, max: popped_max }),
                                                    );
                                                    smt_int_vars.insert(prev_lk.clone());
                                                    smt_int_vars.insert(dst_lk.clone());
                                                    rename_ident_in_premises(smt_premises, &dst_lk, &prev_lk);
                                                    let arr_key = format!("__arr__{}", fkey.replace('.', "__"));
                                                    smt_premises.retain(|(p, s)| !premise_mentions_target(p, s, &arr_key));
                                                    let ite_expr = Expr {
                                                        kind: ExprKind::If {
                                                            cond: Box::new(Expr {
                                                                kind: ExprKind::Binary {
                                                                    op: BinOp::Gt,
                                                                    left: Box::new(Expr { kind: ExprKind::Ident(prev_lk.clone()), span: *span , id: Default::default() }),
                                                                    right: Box::new(Expr { kind: ExprKind::Int(0), span: *span , id: Default::default() }),
                                                                },
                                                                span: *span,
                                                             id: Default::default() }),
                                                            then_block: Block {
                                                                stmts: vec![],
                                                                tail: Some(Box::new(Expr {
                                                                    kind: ExprKind::Binary {
                                                                        op: BinOp::Sub,
                                                                        left: Box::new(Expr { kind: ExprKind::Ident(prev_lk), span: *span , id: Default::default() }),
                                                                        right: Box::new(Expr { kind: ExprKind::Int(1), span: *span , id: Default::default() }),
                                                                    },
                                                                    span: *span,
                                                                 id: Default::default() })),
                                                                span: *span,
                                                            },
                                                            else_branch: Some(Box::new(Expr { kind: ExprKind::Int(0), span: *span , id: Default::default() })),
                                                        },
                                                        span: *span,
                                                     id: Default::default() };
                                                    smt_premises.push((
                                                        Expr {
                                                            kind: ExprKind::Binary {
                                                                op: BinOp::Eq,
                                                                left: Box::new(Expr { kind: ExprKind::Ident(dst_lk), span: *span , id: Default::default() }),
                                                                right: Box::new(ite_expr),
                                                            },
                                                            span: *span,
                                                         id: Default::default() },
                                                        BTreeMap::new(),
                                                    ));
                                                }
                                                FieldListLenOp::Filled(n_expr) => {
                                                    smt_premises.retain(|(p, s)| !premise_mentions_target(p, s, &fkey));
                                                    let n_abs = env.eval_abs_int(&n_expr, None);
                                                    let fl_min = n_abs.interval.min.max(0);
                                                    let fl_max = n_abs.interval.max.max(0);
                                                    env.set_int(
                                                        dst_lk.clone(),
                                                        AbsInt::top().refine_interval(Interval { min: fl_min, max: fl_max }),
                                                    );
                                                    if self.expr_smt_encodable(&n_expr) {
                                                        smt_int_vars.insert(dst_lk.clone());
                                                        let rhs_len = if n_abs.interval.min >= 0 {
                                                            n_expr
                                                        } else {
                                                            Expr {
                                                                kind: ExprKind::If {
                                                                    cond: Box::new(Expr {
                                                                        kind: ExprKind::Binary {
                                                                            op: BinOp::Ge,
                                                                            left: Box::new(n_expr.clone()),
                                                                            right: Box::new(Expr { kind: ExprKind::Int(0), span: *span , id: Default::default() }),
                                                                        },
                                                                        span: *span,
                                                                     id: Default::default() }),
                                                                    then_block: Block {
                                                                        stmts: vec![],
                                                                        tail: Some(Box::new(n_expr)),
                                                                        span: *span,
                                                                    },
                                                                    else_branch: Some(Box::new(Expr { kind: ExprKind::Int(0), span: *span , id: Default::default() })),
                                                                },
                                                                span: *span,
                                                             id: Default::default() }
                                                        };
                                                        smt_premises.push((
                                                            Expr {
                                                                kind: ExprKind::Binary {
                                                                    op: BinOp::Eq,
                                                                    left: Box::new(Expr { kind: ExprKind::Ident(dst_lk), span: *span , id: Default::default() }),
                                                                    right: Box::new(rhs_len),
                                                                },
                                                                span: *span,
                                                             id: Default::default() },
                                                            BTreeMap::new(),
                                                        ));
                                                    }
                                                }
                                                FieldListLenOp::CopyFrom(src_lk, src_abs) => {
                                                    smt_premises.retain(|(p, s)| !premise_mentions_target(p, s, &fkey));
                                                    env.set_int(dst_lk.clone(), src_abs);
                                                    smt_int_vars.insert(dst_lk.clone());
                                                    smt_int_vars.insert(src_lk.clone());
                                                    smt_premises.push((
                                                        Expr {
                                                            kind: ExprKind::Binary {
                                                                op: BinOp::Eq,
                                                                left: Box::new(Expr { kind: ExprKind::Ident(dst_lk), span: *span , id: Default::default() }),
                                                                right: Box::new(Expr { kind: ExprKind::Ident(src_lk), span: *span , id: Default::default() }),
                                                            },
                                                            span: *span,
                                                         id: Default::default() },
                                                        BTreeMap::new(),
                                                    ));
                                                }
                                                FieldListLenOp::None => {
                                                    smt_premises.retain(|(p, s)| !premise_mentions_target(p, s, &fkey));
                                                    if let Some(n) = new_list_lit_len {
                                                        env.set_int(dst_lk.clone(), AbsInt::exact(n as i128));
                                                        smt_int_vars.insert(dst_lk.clone());
                                                        smt_premises.push((
                                                            Expr {
                                                                kind: ExprKind::Binary {
                                                                    op: BinOp::Eq,
                                                                    left: Box::new(Expr { kind: ExprKind::Ident(dst_lk), span: *span , id: Default::default() }),
                                                                    right: Box::new(Expr { kind: ExprKind::Int(n), span: *span , id: Default::default() }),
                                                                },
                                                                span: *span,
                                                             id: Default::default() },
                                                            BTreeMap::new(),
                                                        ));
                                                    }
                                                }
                                            }
                                        }
                                    } else if let Some(bf) = self.bitfields.get(&rec_name).cloned() {
                                        if let Some(bfd) = bf.fields.iter().find(|f| f.name == *field) {
                                            let expected_fty = bfd
                                                .ty
                                                .clone()
                                                .unwrap_or_else(|| bf.backing_ty.clone());
                                            let actual_ty = self.infer_expr_type_expected(
                                                value,
                                                Some(&expected_fty),
                                                var_types,
                                            );
                                            if !self.types_compatible(&expected_fty, &actual_ty) {
                                                self.diagnostics.push(Diagnostic {
                                                    code: "E0205".into(),
                                                    message: format!(
                                                        "type mismatch assigning to bitfield `{}.{}`: expected `{}`, found `{}`",
                                                        bf.name,
                                                        field,
                                                        expected_fty.display_name(),
                                                        actual_ty.display_name()
                                                    ),
                                                    span: *span,
                                                    notes: vec![],
                                                    counterexample: BTreeMap::new(),
                                                });
                                            } else if !self.is_bool_ty(&expected_fty) {
                                                let max_v = if bfd.bits >= 64 {
                                                    u64::MAX as i128
                                                } else {
                                                    ((1u64 << bfd.bits) - 1) as i128
                                                };
                                                let babs = env.eval_abs_int(value, None);
                                                if babs.interval.max < 0 || babs.interval.min > max_v {
                                                    self.diagnostics.push(Diagnostic {
                                                        code: "E0410".into(),
                                                        message: format!(
                                                            "bitfield `{}.{}` ({}-bit) value out of range 0..={}",
                                                            bf.name, field, bfd.bits, max_v
                                                        ),
                                                        span: *span,
                                                        notes: vec![],
                                                        counterexample: BTreeMap::new(),
                                                    });
                                                }
                                                if let Some(pred) = &bfd.predicate {
                                                    let mut local_env = env.clone();
                                                    local_env.set_int(bfd.name.clone(), babs);
                                                    if let L0Result::Disproved(reason) =
                                                        local_env.check_predicate(pred, Some(&bfd.name))
                                                    {
                                                        self.diagnostics.push(Diagnostic {
                                                            code: "E0412".into(),
                                                            message: format!(
                                                                "refinement constraint not satisfied assigning to bitfield `{}.{}`",
                                                                bf.name, field
                                                            ),
                                                            span: *span,
                                                            notes: vec![reason],
                                                            counterexample: BTreeMap::new(),
                                                        });
                                                    }
                                                }
                                            }
                                        } else {
                                            self.diagnostics.push(Diagnostic {
                                                code: "E0206".into(),
                                                message: format!(
                                                    "unknown field `{}` on bitfield `{}`",
                                                    field, bf.name
                                                ),
                                                span: *span,
                                                notes: vec![],
                                                counterexample: BTreeMap::new(),
                                            });
                                        }
                                    } else if let Some(u) = self.unions.get(&rec_name).cloned() {
                                        if let Some(uf) = u.fields.iter().find(|f| f.name == *field) {
                                            let rhs_ty = self.infer_expr_type_expected(value, Some(&uf.ty), var_types);
                                            if !self.types_compatible(&uf.ty, &rhs_ty) {
                                                self.diagnostics.push(Diagnostic {
                                                    code: "E0205".into(),
                                                    message: format!(
                                                        "type mismatch assigning to union field `{}.{}`: expected `{}`, found `{}`",
                                                        u.name,
                                                        field,
                                                        uf.ty.display_name(),
                                                        rhs_ty.display_name()
                                                    ),
                                                    span: *span,
                                                    notes: vec![],
                                                    counterexample: BTreeMap::new(),
                                                });
                                            }
                                        } else {
                                            self.diagnostics.push(Diagnostic {
                                                code: "E0206".into(),
                                                message: format!(
                                                    "unknown field `{}` on union `{}`",
                                                    field, u.name
                                                ),
                                                span: *span,
                                                notes: vec![],
                                                counterexample: BTreeMap::new(),
                                            });
                                        }
                                    } else if rec_name != "Any" && !self.cur_type_params.contains(&rec_name) {
                                        self.diagnostics.push(Diagnostic {
                                            code: "E0206".into(),
                                            message: format!(
                                                "cannot assign to field `{}` on non-record type `{}`",
                                                field,
                                                resolved_ty.display_name()
                                            ),
                                            span: *span,
                                            notes: vec![],
                                            counterexample: BTreeMap::new(),
                                        });
                                    }
                                }
                            } else {
                                self.check_expr(
                                    obj,
                                    cur_fn,
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                    var_types,
                                    mutable_vars,
                                    active_mutate,
                                    saw_return,
                                );
                                if let Some(v) = expr_root_ident(obj) {
                                    if !mutable_vars.contains(v) && var_types.contains_key(v) {
                                        self.diagnostics.push(Diagnostic {
                                            code: "E0203".into(),
                                            message: format!(
                                                "cannot mutate field `.{}` through immutable binding `{}`",
                                                field, v
                                            ),
                                            span: *span,
                                            notes: vec![format!("declare `{}` with `var` or `inout`", v)],
                                            counterexample: BTreeMap::new(),
                                        });
                                    }
                                }
                                let obj_ty = self.resolve_base_type(&self.infer_expr_type(obj, var_types));
                                let rec_name = type_head_name(&obj_ty);
                                if let Some(rec) = self.records.get(&rec_name).cloned() {
                                    if let Some(fdecl) = rec.fields.iter().find(|f| f.name == *field) {
                                        let mut fty = fdecl.ty.clone();
                                        if let TypeExpr::Named { args: obj_args, .. } = &obj_ty {
                                            if !rec.type_params.is_empty() && !obj_args.is_empty() {
                                                let mut fsubst = BTreeMap::new();
                                                for (tp, ta) in rec.type_params.iter().zip(obj_args.iter()) {
                                                    fsubst.insert(tp.clone(), ta.clone());
                                                }
                                                fty = subst_type_expr(&fty, &fsubst);
                                            }
                                        }
                                        let rhs_ty = self.infer_expr_type_expected(value, Some(&fty), var_types);
                                        if !self.types_compatible(&fty, &rhs_ty) {
                                            self.diagnostics.push(Diagnostic {
                                                code: "E0205".into(),
                                                message: format!(
                                                    "type mismatch assigning to field `{}.{}`: expected `{}`, found `{}`",
                                                    rec_name,
                                                    field,
                                                    fty.display_name(),
                                                    rhs_ty.display_name()
                                                ),
                                                span: *span,
                                                notes: vec![],
                                                counterexample: BTreeMap::new(),
                                            });
                                        }
                                    } else {
                                        self.diagnostics.push(Diagnostic {
                                            code: "E0206".into(),
                                            message: format!("unknown field `{}` on record `{}`", field, rec_name),
                                            span: *span,
                                            notes: vec![],
                                            counterexample: BTreeMap::new(),
                                        });
                                    }
                                } else if let Some(bf) = self.bitfields.get(&rec_name).cloned() {
                                    if !bf.fields.iter().any(|f| f.name == *field) {
                                        self.diagnostics.push(Diagnostic {
                                            code: "E0206".into(),
                                            message: format!("unknown field `{}` on bitfield `{}`", field, bf.name),
                                            span: *span,
                                            notes: vec![],
                                            counterexample: BTreeMap::new(),
                                        });
                                    }
                                } else if let Some(u) = self.unions.get(&rec_name).cloned() {
                                    if !u.fields.iter().any(|f| f.name == *field) {
                                        self.diagnostics.push(Diagnostic {
                                            code: "E0206".into(),
                                            message: format!("unknown field `{}` on union `{}`", field, u.name),
                                            span: *span,
                                            notes: vec![],
                                            counterexample: BTreeMap::new(),
                                        });
                                    }
                                } else if rec_name != "Any" && !self.cur_type_params.contains(&rec_name) {
                                    self.diagnostics.push(Diagnostic {
                                        code: "E0206".into(),
                                        message: format!(
                                            "cannot assign to field `{}` on non-record type `{}`",
                                            field,
                                            obj_ty.display_name()
                                        ),
                                        span: *span,
                                        notes: vec![],
                                        counterexample: BTreeMap::new(),
                                    });
                                }
                            }
                        }
                        ExprKind::Index {
                            target: list_expr,
                            index,
                        } => {
                            if let ExprKind::Ident(v) = &list_expr.kind {
                                if !var_types.contains_key(v) {
                                    let disp = unshadow_semantic_name(v).unwrap_or_else(|| v.clone());
                                    self.diagnostics.push(Diagnostic {
                                        code: "E0201".into(),
                                        message: format!(
                                            "undefined variable `{}` in index assignment in `{}`",
                                            disp, cur_fn.name
                                        ),
                                        span: *span,
                                        notes: vec![],
                                        counterexample: BTreeMap::new(),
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
                                    self.diagnostics.push(Diagnostic {
                                        code: "E0203".into(),
                                        message: format!(
                                            "cannot assign to index of immutable binding `{}`",
                                            v
                                        ),
                                        span: *span,
                                        notes: vec![format!("declare `{}` with `var` or `inout`", v)],
                                        counterexample: BTreeMap::new(),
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
                                    self.hir.index_assigns.insert(*stmt_id, resolved_assign);
                                }
                            }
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
                                        &format!("map key write to `{}`", raw_list_ty.display_name()),
                                        index.span,
                                    );
                                    self.check_expr_satisfies_type(
                                        &eff_index_val,
                                        &ca[1],
                                        env,
                                        smt_int_vars,
                                        smt_premises,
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
                                        let idx_abs = env.eval_abs_int(index, None);
                                        if idx_abs.interval.max < 0
                                            || idx_abs.interval.min >= alen as i128
                                        {
                                            self.diagnostics.push(Diagnostic {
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
                                                counterexample: BTreeMap::new(),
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
                                            self.proofs.push(ProofRecord {
                                                obligation: format!(
                                                    "array index write in bounds 0..{} (elided)",
                                                    alen
                                                ),
                                                tier: ProofTier::L0Fast,
                                                span: target.span,
                                            });
                                            true
                                        } else if let Some(tier) = self
                                            .try_prove_list_index_in_bounds(
                                                list_expr,
                                                index,
                                                env,
                                                smt_int_vars,
                                                smt_premises,
                                            )
                                        {
                                            self.record_proved_safe_index(target.id);
                                            self.proofs.push(ProofRecord {
                                                obligation: format!(
                                                    "in-bounds array index write `{}[...]`",
                                                    lpath
                                                ),
                                                tier,
                                                span: target.span,
                                            });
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
                                        )
                                    {
                                        self.record_proved_safe_index(target.id);
                                        if let Some(rule) = self.try_audit_list_bounds_farkas(&lpath, index, env) {
                                            self.record_farkas_audit(
                                                format!("in-bounds index write `{}[...]`", lpath),
                                                rule,
                                            );
                                        }
                                        self.proofs.push(ProofRecord {
                                            obligation: format!(
                                                "in-bounds index write `{}[...]`",
                                                lpath
                                            ),
                                            tier,
                                            span: target.span,
                                        });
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
                                    // Always advance/invalidate `__arr__<lpath_flat>` on ANY index write
                                    // (`xs[i] = v`, `xs[i] += v`, `p.xs[i] = v`, or non-SMT values) so
                                    // stale pre-write constant arrays can NEVER survive!
                                    let lpath_flat = lpath.replace('.', "__");
                                    let ak = format!("__arr__{}", lpath_flat);
                                    let lk = format!("__len__{}", lpath_flat);
                                    let prev_ak = self.fresh_internal_name(&format!("__arr__ssa_{}", lpath_flat));
                                    rename_ident_in_premises(smt_premises, &ak, &prev_ak);
                                    let store_val_ty = self.infer_expr_type(value, var_types);
                                    if matches!(op, AssignOp::DivSet) && self.is_int_ty(&store_val_ty) {
                                        let denom = env.eval_abs_int(value, None);
                                        if !denom.non_zero {
                                            self.diagnostics.push(Diagnostic {
                                                code: "E0430".into(),
                                                message: "potential division by zero in `/=`: denominator is not proved NonZero".into(),
                                                span: *span,
                                                notes: vec!["guard denominator with `if denom != 0`".into()],
                                                counterexample: BTreeMap::new(),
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
                                    if (ln == "List" || ln == "Bytes" || ln == "Array")
                                        && self.is_int_ty(&store_val_ty)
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
                                    }
                                }
                            }
                            if let TypeExpr::Named { name: ln, args: la, .. } = &list_ty {
                                let ln = ln.as_str();
                                if ln == "List" && la.len() == 1 {
                                    let rhs_ty = self.infer_expr_type_expected(value, Some(&la[0]), var_types);
                                    if let TypeExpr::Dyn { interface, .. } = &la[0] {
                                        if !self.type_implements(&rhs_ty, interface) {
                                            self.diagnostics.push(Diagnostic {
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
                                                counterexample: BTreeMap::new(),
                                            });
                                        }
                                    } else if !self.types_compatible(&la[0], &rhs_ty) {
                                        self.diagnostics.push(Diagnostic {
                                            code: "E0205".into(),
                                            message: format!(
                                                "type mismatch assigning to list element: expected `{}`, found `{}`",
                                                la[0].display_name(),
                                                rhs_ty.display_name()
                                            ),
                                            span: *span,
                                            notes: vec![],
                                            counterexample: BTreeMap::new(),
                                        });
                                    }
                                } else if ln != "List" && ln != "Bytes" {
                                    if let Some(m) = self.resolve_op_method(&raw_list_ty, "index_set") {
                                        if m.params.len() >= 3 {
                                            let key_ty = &m.params[1].ty;
                                            let val_ty = &m.params[2].ty;
                                            let actual_key = self.infer_expr_type_expected(index, Some(key_ty), var_types);
                                            if !self.types_compatible(key_ty, &actual_key) {
                                                self.diagnostics.push(Diagnostic {
                                                    code: "E0205".into(),
                                                    message: format!(
                                                        "type mismatch in `IndexMut` key for `{}`: expected `{}`, found `{}`",
                                                        raw_list_ty.display_name(),
                                                        key_ty.display_name(),
                                                        actual_key.display_name()
                                                    ),
                                                    span: index.span,
                                                    notes: vec![],
                                                    counterexample: BTreeMap::new(),
                                                });
                                            }
                                            let actual_val = self.infer_expr_type_expected(value, Some(val_ty), var_types);
                                            if !self.types_compatible(val_ty, &actual_val) {
                                                self.diagnostics.push(Diagnostic {
                                                    code: "E0205".into(),
                                                    message: format!(
                                                        "type mismatch in `IndexMut` value for `{}`: expected `{}`, found `{}`",
                                                        raw_list_ty.display_name(),
                                                        val_ty.display_name(),
                                                        actual_val.display_name()
                                                    ),
                                                    span: *span,
                                                    notes: vec![],
                                                    counterexample: BTreeMap::new(),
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
}
