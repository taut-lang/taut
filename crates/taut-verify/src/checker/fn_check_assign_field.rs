use super::*;

impl CheckerCtx {
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_assign_field(
        &mut self,
        stmt_id: &NodeId,
        target: &Expr,
        obj: &Expr,
        field: &str,
        op: &AssignOp,
        value: &Expr,
        span: &Span,
        assign_call_ret_sym: &Option<String>,
        cur_fn: &FnDecl,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &mut BTreeMap<String, TypeExpr>,
        mutable_vars: &mut BTreeSet<String>,
        active_mutate: &mut Option<String>,
        saw_return: &mut bool,
    ) {
                            if let ExprKind::Ident(var) = &obj.kind {
                                if !var_types.contains_key(var) {
                                    let disp = unshadow_semantic_name(var).unwrap_or_else(|| var.clone());
                                    self.acc.diagnostics.push(Diagnostic {
                                        code: "E0201".into(),
                                        message: format!(
                                            "undefined variable `{}` in field assignment `{}.{}`",
                                            disp, disp, field
                                        ),
                                        span: *span,
                                        notes: vec![],
                                        counterexample: BTreeMap::new(), counterexample_kind: None,
                                    });
                                    return;
                                }
                                if !mutable_vars.contains(var) && var_types.contains_key(var) {
                                    self.acc.diagnostics.push(Diagnostic {
                                        code: "E0203".into(),
                                        message: format!(
                                            "cannot mutate field `{}.{}` on immutable binding `{}`",
                                            var, field, var
                                        ),
                                        span: *span,
                                        notes: vec![format!("declare `{}` with `var` or `inout`", var)],
                                        counterexample: BTreeMap::new(), counterexample_kind: None,
                                    });
                                }
                                let is_inside_mutate = active_mutate.as_deref() == Some(var.as_str());
                                if let Some(ty) = var_types.get(var).cloned() {
                                    let resolved_ty = self.resolve_base_type(&ty);
                                    let rec_name = type_head_name(&resolved_ty);
                                    if let Some(rec) = self.defs.records.get(&rec_name).cloned() {
                                        let field_decl = rec.fields.iter().find(|f| f.name == *field);
                                        let Some(fdecl) = field_decl else {
                                            self.acc.diagnostics.push(Diagnostic {
                                                code: "E0206".into(),
                                                message: format!(
                                                    "unknown field `{}` on record `{}`",
                                                    field, rec_name
                                                ),
                                                span: *span,
                                                notes: vec![],
                                                counterexample: BTreeMap::new(), counterexample_kind: None,
                                            });
                                            return;
                                        };
                                        self.check_record_field_visible(&rec, fdecl, *span);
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
                                                self.acc.diagnostics.push(Diagnostic {
                                                    code: "E0205".into(),
                                                    message: format!(
                                                        "bitwise shift assignment is not supported on `Float` field `{}.{}`",
                                                        rec_name, field
                                                    ),
                                                    span: *span,
                                                    notes: vec![],
                                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                                });
                                            } else {
                                                let rhs_base = self.resolve_base_type(&self.infer_expr_type(value, var_types));
                                                if rhs_base.display_name() != "Any" && !self.is_int_ty(&rhs_base) {
                                                    self.acc.diagnostics.push(Diagnostic {
                                                        code: "E0205".into(),
                                                        message: format!(
                                                            "shift count for `{}.{}` expects an integer, found `{}`",
                                                            rec_name,
                                                            field,
                                                            rhs_base.display_name()
                                                        ),
                                                        span: *span,
                                                        notes: vec![],
                                                        counterexample: BTreeMap::new(), counterexample_kind: None,
                                                    });
                                                }
                                            }
                                        } else if matches!(
                                            op,
                                            AssignOp::BitAndSet | AssignOp::BitOrSet | AssignOp::BitXorSet
                                        ) && self.is_float_ty(&eff_fty)
                                        {
                                            self.acc.diagnostics.push(Diagnostic {
                                                code: "E0205".into(),
                                                message: format!(
                                                    "bitwise assignment is not supported on `Float` field `{}.{}`",
                                                    rec_name, field
                                                ),
                                                span: *span,
                                                notes: vec![],
                                                counterexample: BTreeMap::new(), counterexample_kind: None,
                                            });
                                        } else {
                                            self.apply_expected_type_to_dot_variants(
                                                value,
                                                Some(&eff_fty),
                                                env,
                                                smt_int_vars,
                                                smt_premises,
                                                var_types,
                                            );
                                            let rhs_ty = self.infer_expr_type_expected(value, Some(&eff_fty), var_types);
                                            if !self.is_reported_dot_variant_expr(value)
                                                && !self.types_compatible(&eff_fty, &rhs_ty)
                                            {
                                                self.acc.diagnostics.push(Diagnostic {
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
                                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                                });
                                            } else {
                                                self.record_dyn_coercion_use(&eff_fty, &rhs_ty, value.span);
                                            }
                                        }
                                        // D-65 + DEF-91: Direct field mutation on an invariant-bearing
                                        // record marks `var` as unsealed for automatic `where` restoration
                                        // on scope exit, early `return`, or whole-value escape (zero
                                        // `mutate` wrapper required; `@distinct` fields don't escalate).
                                        let _ = is_inside_mutate;
                                        if self.record_has_field_or_where_invariant(&rec) {
                                            self.mark_record_unsealed(var, &rec, *span, smt_premises);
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
                                        if self.fn_state.in_ghost
                                            && !cur_fn.is_ghost
                                            && !fdecl.is_ghost
                                        {
                                            self.acc.diagnostics.push(Diagnostic {
                                                code: "E0702".into(),
                                                message: format!(
                                                    "ghost block cannot mutate non-ghost field `{}.{}`",
                                                    var, field
                                                ),
                                                span: *span,
                                                notes: vec!["only `ghost` fields may be updated inside a `ghost { ... }` block".into()],
                                                counterexample: BTreeMap::new(), counterexample_kind: None,
                                            });
                                        }
                                        let mut bf_width_ok = true;
                                        if let Some(bw) = fdecl.bit_width {
                                            if !self.is_bool_ty(&fdecl.ty) {
                                                let babs = self.eval_checked_expr_abs_int(&new_val_expr, env);
                                                bf_width_ok = self.prove_bitfield_width_fit(
                                                    &rec.name,
                                                    field,
                                                    bw,
                                                    &eff_fty,
                                                    &new_val_expr,
                                                    babs,
                                                    env,
                                                    smt_int_vars,
                                                    smt_premises,
                                                    *span,
                                                );
                                            }
                                        }
                                        self.check_compound_field_assign_arith_safety(
                                            *stmt_id,
                                            op,
                                            target,
                                            value,
                                            &eff_fty,
                                            cur_fn,
                                            env,
                                            smt_int_vars,
                                            smt_premises,
                                            *span,
                                        );
                                        let f_sk = field_decl.and_then(|f| self.float_scalar_of_ty(&f.ty));
                                        let dst_lk = format!("__len__{}__{}", var, field);
                                        let old_field_len = env.get_int(&dst_lk);
                                        let new_abs = self.eval_checked_expr_abs_int(&new_val_expr, env);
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
                                                        } else if let Some(crs) = assign_call_ret_sym {
                                                            let src_lk = format!("__len__{}", crs);
                                                            let src_abs = env.get_int(&src_lk);
                                                            FieldListLenOp::CopyFrom(src_lk, src_abs)
                                                        } else {
                                                            FieldListLenOp::None
                                                        }
                                                    } else if let Some(crs) = assign_call_ret_sym {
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
                                        let field_is_int_for_lin = bf_width_ok
                                            && !self.fn_state.in_wrapping
                                            && field_decl.is_some_and(|f| self.is_repr_int_ty(&f.ty));
                                        if field_is_int_for_lin {
                                            next_lin_env.apply_linear_assign(&fkey, &new_val_expr, None);
                                        } else {
                                            next_lin_env.eliminate_linear_var_matching(&fkey);
                                        }
                                        // Wipe stale L0 facts for `fkey` (`p.v`, `__len__p__v`, `__arr__p__v`) BEFORE storing post-assignment facts!
                                        env.widen_var_and_fields(&fkey);
                                        env.linear_eqs = next_lin_env.linear_eqs;
                                        if let Some(sk) = f_sk {
                                            env.float_precisions.insert(fkey.clone(), sk);
                                        }
                                        let post_abs = if bf_width_ok {
                                            new_abs
                                        } else if let Some(bw) = fdecl.bit_width {
                                            let max_v: i128 = if bw >= 64 {
                                                u64::MAX as i128
                                            } else {
                                                ((1u64 << bw) - 1) as i128
                                            };
                                            AbsInt::top().refine_interval(Interval { min: 0, max: max_v })
                                        } else {
                                            new_abs
                                        };
                                        env.set_int(fkey.clone(), post_abs);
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
                                                self.fn_state.cur_float_sorts.insert(prev_fkey.clone(), fsort);
                                                self.fn_state.cur_float_sorts.insert(fkey.clone(), fsort);
                                            } else if field_decl.is_some_and(|f| self.is_bool_ty(&f.ty)) {
                                                self.fn_state.cur_bool_vars.insert(prev_fkey.clone());
                                                self.fn_state.cur_bool_vars.insert(fkey.clone());
                                            } else if let Some(gvs) = field_decl.and_then(|f| self.ghost_view_sort_of_ty(&f.ty)) {
                                                self.fn_state.cur_ghost_view_sorts.insert(prev_fkey.clone(), gvs);
                                                self.fn_state.cur_ghost_view_sorts.insert(fkey.clone(), gvs);
                                            } else {
                                                smt_int_vars.insert(prev_fkey.clone());
                                                smt_int_vars.insert(fkey.clone());
                                                let fty = field_decl.map(|f| &f.ty);
                                                self.propagate_int_var_kind(&prev_fkey, &fkey, fty);
                                                self.propagate_int_var_kind(&fkey, &fkey, fty);
                                            }
                                            let mut rhs_renamed = new_val_expr.clone();
                                            rename_ident_in_expr(&mut rhs_renamed, &fkey, &prev_fkey);
                                            rename_ident_in_premises(smt_premises, &fkey, &prev_fkey);
                                            if bf_width_ok {
                                                smt_premises.push((
                                                    Self::make_bind_eq(fkey, rhs_renamed, *span),
                                                    BTreeMap::new(),
                                                ));
                                            }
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
                                    } else if let Some(bf) = self.defs.bitfields.get(&rec_name).cloned() {
                                        self.check_and_update_bitfield_field_assign(
                                            &bf,
                                            Some(var.as_str()),
                                            *stmt_id,
                                            cur_fn,
                                            target,
                                            obj,
                                            field,
                                            op,
                                            value,
                                            *span,
                                            env,
                                            smt_int_vars,
                                            smt_premises,
                                            var_types,
                                        );
                                    } else if let Some(u) = self.defs.unions.get(&rec_name).cloned() {
                                        if let Some(uf) = u.fields.iter().find(|f| f.name == *field) {
                                            let rhs_ty = self.infer_expr_type_expected(value, Some(&uf.ty), var_types);
                                            if !self.types_compatible(&uf.ty, &rhs_ty) {
                                                self.acc.diagnostics.push(Diagnostic {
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
                                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                                });
                                            }
                                        } else {
                                            self.acc.diagnostics.push(Diagnostic {
                                                code: "E0206".into(),
                                                message: format!(
                                                    "unknown field `{}` on union `{}`",
                                                    field, u.name
                                                ),
                                                span: *span,
                                                notes: vec![],
                                                counterexample: BTreeMap::new(), counterexample_kind: None,
                                            });
                                        }
                                    } else if rec_name != "Any" && !self.fn_state.cur_type_params.contains(&rec_name) {
                                        self.acc.diagnostics.push(Diagnostic {
                                            code: "E0206".into(),
                                            message: format!(
                                                "cannot assign to field `{}` on non-record type `{}`",
                                                field,
                                                resolved_ty.display_name()
                                            ),
                                            span: *span,
                                            notes: vec![],
                                            counterexample: BTreeMap::new(), counterexample_kind: None,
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
                                        self.acc.diagnostics.push(Diagnostic {
                                            code: "E0203".into(),
                                            message: format!(
                                                "cannot mutate field `.{}` through immutable binding `{}`",
                                                field, v
                                            ),
                                            span: *span,
                                            notes: vec![format!("declare `{}` with `var` or `inout`", v)],
                                            counterexample: BTreeMap::new(), counterexample_kind: None,
                                        });
                                    }
                                }
                                let obj_ty = self.resolve_base_type(&self.infer_expr_type(obj, var_types));
                                let rec_name = type_head_name(&obj_ty);
                                if let Some(rec) = self.defs.records.get(&rec_name).cloned() {
                                    if let Some(fdecl) = rec.fields.iter().find(|f| f.name == *field) {
                                        self.check_record_field_visible(&rec, fdecl, *span);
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
                                        self.apply_expected_type_to_dot_variants(
                                            value,
                                            Some(&fty),
                                            env,
                                            smt_int_vars,
                                            smt_premises,
                                            var_types,
                                        );
                                        let rhs_ty = self.infer_expr_type_expected(value, Some(&fty), var_types);
                                        let nested_type_ok = if !self.is_reported_dot_variant_expr(value)
                                            && !self.types_compatible(&fty, &rhs_ty)
                                        {
                                            self.acc.diagnostics.push(Diagnostic {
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
                                                counterexample: BTreeMap::new(), counterexample_kind: None,
                                            });
                                            false
                                        } else {
                                            true
                                        };
                                        let new_val_expr = match assign_op_to_binop(*op) {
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
                                        if nested_type_ok {
                                            self.check_compound_field_assign_arith_safety(
                                                *stmt_id,
                                                op,
                                                target,
                                                value,
                                                &fty,
                                                cur_fn,
                                                env,
                                                smt_int_vars,
                                                smt_premises,
                                                *span,
                                            );
                                            let mut width_ok = true;
                                            if let Some(bw) = fdecl.bit_width
                                                && !self.is_bool_ty(&fty)
                                            {
                                                let babs = self.eval_checked_expr_abs_int(&new_val_expr, env);
                                                width_ok = self.prove_bitfield_width_fit(
                                                    &rec.name,
                                                    field,
                                                    bw,
                                                    &fty,
                                                    &new_val_expr,
                                                    babs,
                                                    env,
                                                    smt_int_vars,
                                                    smt_premises,
                                                    *span,
                                                );
                                            }
                                            if width_ok
                                                && let Some(pred) = &fdecl.predicate
                                            {
                                                // Rewrite every sibling field of `rec` to a fresh hygienic
                                                // symbol bound from `opath.<sibling>` (or widened to the
                                                // sibling's declared scalar/bitfield range when unknown) so
                                                // a field predicate like `where self <= limit` NEVER captures
                                                // a caller-local variable `limit`!
                                                let mut sib_env = env.clone();
                                                let mut sib_smt_vars = smt_int_vars.clone();
                                                let mut sib_smt_premises = smt_premises.clone();
                                                let mut sib_subst: BTreeMap<String, Expr> = BTreeMap::new();
                                                let mut sib_nc: BTreeSet<String> = BTreeSet::new();
                                                let mut repl_nc = non_callable_idents_from_type_map(var_types);
                                                let opath_opt = expr_simple_path(obj);
                                                let mut added_bool_syms: Vec<String> = Vec::new();
                                                let mut added_int_kind_syms: Vec<String> = Vec::new();
                                                let mut added_float_sort_syms: Vec<String> = Vec::new();
                                                for sf in &rec.fields {
                                                    if sf.name == fdecl.name {
                                                        continue;
                                                    }
                                                    let ssym = self.fresh_internal_name(&format!("__nf_{}", sf.name));
                                                    sib_env.remove_var_and_fields(&ssym);
                                                    sib_subst.insert(
                                                        sf.name.clone(),
                                                        Expr {
                                                            kind: ExprKind::Ident(ssym.clone()),
                                                            span: *span,
                                                            id: Default::default(),
                                                        },
                                                    );
                                                    let sf_ty = if let TypeExpr::Named { args: obj_args, .. } = &obj_ty
                                                        && !rec.type_params.is_empty()
                                                        && !obj_args.is_empty()
                                                    {
                                                        let mut fsubst = BTreeMap::new();
                                                        for (tp, ta) in rec.type_params.iter().zip(obj_args.iter()) {
                                                            fsubst.insert(tp.clone(), ta.clone());
                                                        }
                                                        subst_type_expr(&sf.ty, &fsubst)
                                                    } else {
                                                        sf.ty.clone()
                                                    };
                                                    if !matches!(self.resolve_base_type(&sf_ty), TypeExpr::Fn { .. }) {
                                                        sib_nc.insert(sf.name.clone());
                                                        repl_nc.insert(ssym.clone());
                                                    }
                                                    if self.is_bool_ty(&sf_ty) {
                                                        self.fn_state.cur_bool_vars.insert(ssym.clone());
                                                        added_bool_syms.push(ssym.clone());
                                                        if let Some(opath) = &opath_opt {
                                                            let skey = format!("{}.{}", opath, sf.name);
                                                            if let Some(&b) = env.bools.get(&skey) {
                                                                sib_env.bools.insert(ssym.clone(), b);
                                                                sib_smt_premises.push((
                                                                    Self::make_bind_eq(
                                                                        ssym.clone(),
                                                                        Expr {
                                                                            kind: ExprKind::Bool(b),
                                                                            span: *span,
                                                                            id: Default::default(),
                                                                        },
                                                                        *span,
                                                                    ),
                                                                    BTreeMap::new(),
                                                                ));
                                                            } else if self.fn_state.cur_bool_vars.contains(&skey) {
                                                                sib_smt_premises.push((
                                                                    Self::make_bind_eq(
                                                                        ssym.clone(),
                                                                        Expr {
                                                                            kind: ExprKind::Ident(skey),
                                                                            span: *span,
                                                                            id: Default::default(),
                                                                        },
                                                                        *span,
                                                                    ),
                                                                    BTreeMap::new(),
                                                                ));
                                                            }
                                                        }
                                                    } else if self.is_repr_int_ty(&sf_ty) {
                                                        sib_smt_vars.insert(ssym.clone());
                                                        let sf_sk = self
                                                            .repr_scalar_kind_of_ty(&sf_ty)
                                                            .filter(|k| k.is_int());
                                                        if let Some(sk) = sf_sk {
                                                            sib_env.int_kinds.insert(ssym.clone(), sk);
                                                            self.fn_state.cur_int_var_kinds.insert(ssym.clone(), sk);
                                                            added_int_kind_syms.push(ssym.clone());
                                                        }
                                                        let mut bound_from_path = false;
                                                        if let Some(opath) = &opath_opt {
                                                            let skey = format!("{}.{}", opath, sf.name);
                                                            if env.ints.contains_key(&skey) {
                                                                sib_env.set_int(ssym.clone(), env.get_int(&skey));
                                                                bound_from_path = true;
                                                            }
                                                            if smt_int_vars.contains(&skey) {
                                                                sib_smt_premises.push((
                                                                    Self::make_bind_eq(
                                                                        ssym.clone(),
                                                                        Expr {
                                                                            kind: ExprKind::Ident(skey),
                                                                            span: *span,
                                                                            id: Default::default(),
                                                                        },
                                                                        *span,
                                                                    ),
                                                                    BTreeMap::new(),
                                                                ));
                                                            }
                                                        }
                                                        if let Some(sbw) = sf.bit_width {
                                                            let smax: i128 = if sbw >= 64 {
                                                                u64::MAX as i128
                                                            } else {
                                                                ((1u64 << sbw) - 1) as i128
                                                            };
                                                            if !bound_from_path {
                                                                sib_env.set_int(
                                                                    ssym.clone(),
                                                                    AbsInt::top().refine_interval(Interval { min: 0, max: smax }),
                                                                );
                                                            }
                                                            sib_smt_premises.push((
                                                                Expr {
                                                                    kind: ExprKind::Binary {
                                                                        op: BinOp::Ge,
                                                                        left: Box::new(Expr {
                                                                            kind: ExprKind::Ident(ssym.clone()),
                                                                            span: *span,
                                                                            id: Default::default(),
                                                                        }),
                                                                        right: Box::new(Expr {
                                                                            kind: ExprKind::Int(0),
                                                                            span: *span,
                                                                            id: Default::default(),
                                                                        }),
                                                                    },
                                                                    span: *span,
                                                                    id: Default::default(),
                                                                },
                                                                BTreeMap::new(),
                                                            ));
                                                            if smax <= i64::MAX as i128 {
                                                                sib_smt_premises.push((
                                                                    Expr {
                                                                        kind: ExprKind::Binary {
                                                                            op: BinOp::Le,
                                                                            left: Box::new(Expr {
                                                                                kind: ExprKind::Ident(ssym.clone()),
                                                                                span: *span,
                                                                                id: Default::default(),
                                                                            }),
                                                                            right: Box::new(Expr {
                                                                                kind: ExprKind::Int(smax as i64),
                                                                                span: *span,
                                                                                id: Default::default(),
                                                                            }),
                                                                        },
                                                                        span: *span,
                                                                        id: Default::default(),
                                                                    },
                                                                    BTreeMap::new(),
                                                                ));
                                                            }
                                                        }
                                                    } else if let Some(fsort) = self.float_sort_of_ty(&sf_ty) {
                                                        self.fn_state.cur_float_sorts.insert(ssym.clone(), fsort);
                                                        added_float_sort_syms.push(ssym.clone());
                                                        if let Some(sk) = self.float_scalar_of_ty(&sf_ty) {
                                                            sib_env.float_precisions.insert(ssym.clone(), sk);
                                                        }
                                                    }
                                                }
                                                let pred_self_norm = substitute_self_fields(pred);
                                                let pred_sib_hygienic =
                                                    substitute_expr_idents_with_non_callable_env(
                                                        &pred_self_norm,
                                                        &sib_subst,
                                                        &sib_nc,
                                                        &repl_nc,
                                                    );
                                                let bf_fields: Vec<BitfieldFieldDecl> = rec
                                                    .fields
                                                    .iter()
                                                    .map(|sf| BitfieldFieldDecl {
                                                        name: sf.name.clone(),
                                                        ty: Some(if sf.name == fdecl.name {
                                                            fty.clone()
                                                        } else {
                                                            sf.ty.clone()
                                                        }),
                                                        bits: sf.bit_width.unwrap_or(64),
                                                        default: sf.default.clone(),
                                                        predicate: if sf.name == fdecl.name {
                                                            Some(pred_sib_hygienic.clone())
                                                        } else {
                                                            sf.predicate.clone()
                                                        },
                                                        span: sf.span,
                                                    })
                                                    .collect();
                                                let target_idx = rec
                                                    .fields
                                                    .iter()
                                                    .position(|sf| sf.name == fdecl.name)
                                                    .unwrap_or(0);
                                                let full_bf = BitfieldDecl {
                                                    name: rec.name.clone(),
                                                    backing_ty: fty.clone(),
                                                    fields: bf_fields,
                                                    is_pub: rec.is_pub,
                                                    is_pub_pkg: rec.is_pub_pkg,
                                                    attrs: vec![],
                                                    span: rec.span,
                                                };
                                                let babs = if self.is_bool_ty(&fty) {
                                                    AbsInt::unbounded()
                                                } else {
                                                    self.eval_checked_expr_abs_int(&new_val_expr, env)
                                                };
                                                self.verify_bitfield_field_predicate(
                                                    &full_bf,
                                                    &full_bf.fields[target_idx],
                                                    &new_val_expr,
                                                    babs,
                                                    &sib_env,
                                                    &sib_smt_vars,
                                                    &sib_smt_premises,
                                                    var_types,
                                                    *span,
                                                );
                                                for bs in added_bool_syms {
                                                    self.fn_state.cur_bool_vars.remove(&bs);
                                                }
                                                for ik in added_int_kind_syms {
                                                    self.fn_state.cur_int_var_kinds.remove(&ik);
                                                }
                                                for fs in added_float_sort_syms {
                                                    self.fn_state.cur_float_sorts.remove(&fs);
                                                }
                                            }
                                        }
                                        if let Some(opath) = expr_simple_path(obj) {
                                            env.widen_var_and_fields(&opath);
                                            smt_premises.retain(|(p, s)| !premise_mentions_target(p, s, &opath));
                                            let mut cur = opath.as_str();
                                            while let Some((anc, _)) = cur.rsplit_once('.') {
                                                env.widen_exact_var(anc);
                                                smt_premises.retain(|(p, s)| !premise_mentions_target(p, s, anc));
                                                cur = anc;
                                            }
                                        } else if let Some(root) = expr_root_ident(obj) {
                                            env.widen_var_and_fields(root);
                                            smt_premises.retain(|(p, s)| !premise_mentions_target(p, s, root));
                                        }
                                        if let Some(root) = expr_root_ident(obj)
                                            && let Some(rty) = var_types.get(root).cloned()
                                        {
                                            let rname = type_head_name(&self.resolve_base_type(&rty));
                                            if let Some(root_rec) = self.defs.records.get(&rname).cloned()
                                                && self.record_has_field_or_where_invariant(&root_rec)
                                            {
                                                self.mark_record_unsealed(root, &root_rec, *span, smt_premises);
                                            }
                                        }
                                    } else {
                                        self.acc.diagnostics.push(Diagnostic {
                                            code: "E0206".into(),
                                            message: format!("unknown field `{}` on record `{}`", field, rec_name),
                                            span: *span,
                                            notes: vec![],
                                            counterexample: BTreeMap::new(), counterexample_kind: None,
                                        });
                                    }
                                } else if let Some(bf) = self.defs.bitfields.get(&rec_name).cloned() {
                                    self.check_and_update_bitfield_field_assign(
                                        &bf,
                                        None,
                                        *stmt_id,
                                        cur_fn,
                                        target,
                                        obj,
                                        field,
                                        op,
                                        value,
                                        *span,
                                        env,
                                        smt_int_vars,
                                        smt_premises,
                                        var_types,
                                    );
                                } else if let Some(u) = self.defs.unions.get(&rec_name).cloned() {
                                    if !u.fields.iter().any(|f| f.name == *field) {
                                        self.acc.diagnostics.push(Diagnostic {
                                            code: "E0206".into(),
                                            message: format!("unknown field `{}` on union `{}`", field, u.name),
                                            span: *span,
                                            notes: vec![],
                                            counterexample: BTreeMap::new(), counterexample_kind: None,
                                        });
                                    }
                                } else if rec_name != "Any" && !self.fn_state.cur_type_params.contains(&rec_name) {
                                    self.acc.diagnostics.push(Diagnostic {
                                        code: "E0206".into(),
                                        message: format!(
                                            "cannot assign to field `{}` on non-record type `{}`",
                                            field,
                                            obj_ty.display_name()
                                        ),
                                        span: *span,
                                        notes: vec![],
                                        counterexample: BTreeMap::new(), counterexample_kind: None,
                                    });
                                }
                            }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_compound_field_assign_arith_safety(
        &mut self,
        stmt_id: NodeId,
        op: &AssignOp,
        target: &Expr,
        value: &Expr,
        eff_fty: &TypeExpr,
        cur_fn: &FnDecl,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        span: Span,
    ) {
        let Some(bop) = assign_op_to_binop(*op) else {
            return;
        };
        if self.is_float_ty(eff_fty) {
            return;
        }
        let target_sk = self.scalar_kind_of_ty(eff_fty);
        let ty_dep = self.type_depends_on_active_tparam(eff_fty);
        if matches!(bop, BinOp::Add | BinOp::Sub | BinOp::Mul) {
            if self.fn_state.in_wrapping {
                if stmt_id.is_valid() {
                    self.acc.hir.wrapping_arith_nodes.insert(stmt_id);
                }
            } else if crate::mir::prove_binop_no_overflow(bop, target, value, target_sk, env) {
                self.record_proved_no_overflow(stmt_id, ty_dep);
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
                    stmt_id,
                    bop,
                    target,
                    value,
                    target_sk,
                    ty_dep,
                    cur_fn,
                    env,
                    smt_int_vars,
                    smt_premises,
                    span,
                );
            }
        } else if matches!(bop, BinOp::Div | BinOp::Mod) {
            let denom = env.eval_abs_int(value, None);
            if !denom.non_zero {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0430".into(),
                    message: "potential division by zero in `/=`: denominator is not proved NonZero".into(),
                    span,
                    notes: vec!["guard denominator with `if denom != 0`".into()],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            } else {
                self.record_proved_nonzero_div(stmt_id, ty_dep);
                if let Some(rule) = self.try_audit_nonzero_div_farkas(value, env) {
                    self.record_farkas_audit("field `/=` denominator != 0", rule);
                }
            }
            self.check_signed_div_overflow_safety(
                stmt_id,
                target,
                value,
                target_sk,
                ty_dep,
                cur_fn,
                env,
                smt_int_vars,
                smt_premises,
                span,
            );
        } else if matches!(bop, BinOp::Shl | BinOp::Shr) {
            self.check_shift_count_safety(
                stmt_id,
                bop,
                value,
                target_sk,
                ty_dep,
                cur_fn,
                env,
                smt_int_vars,
                smt_premises,
                span,
            );
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_and_update_bitfield_field_assign(
        &mut self,
        bf: &BitfieldDecl,
        direct_var: Option<&str>,
        stmt_id: NodeId,
        cur_fn: &FnDecl,
        target: &Expr,
        obj: &Expr,
        field: &str,
        op: &AssignOp,
        value: &Expr,
        span: Span,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
    ) {
        let Some(bfd) = bf.fields.iter().find(|f| f.name == *field) else {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0206".into(),
                message: format!("unknown field `{}` on bitfield `{}`", field, bf.name),
                span,
                notes: vec![],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
            return;
        };
        let expected_fty = bfd.ty.clone().unwrap_or_else(|| bf.backing_ty.clone());
        let is_bool = self.is_bool_ty(&expected_fty);
        let type_ok = if is_bool && assign_op_to_binop(*op).is_some() {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0205".into(),
                message: format!(
                    "compound assignment is not supported on `Bool` bitfield field `{}.{}`",
                    bf.name, field
                ),
                span,
                notes: vec![],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
            false
        } else if matches!(op, AssignOp::ShlSet | AssignOp::ShrSet) {
            let rhs_base = self.resolve_base_type(&self.infer_expr_type(value, var_types));
            if rhs_base.display_name() != "Any" && !self.is_int_ty(&rhs_base) {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0205".into(),
                    message: format!(
                        "shift count for bitfield `{}.{}` expects an integer, found `{}`",
                        bf.name,
                        field,
                        rhs_base.display_name()
                    ),
                    span,
                    notes: vec![],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
                false
            } else {
                true
            }
        } else {
            let actual_ty = self.infer_expr_type_expected(value, Some(&expected_fty), var_types);
            if !self.types_compatible(&expected_fty, &actual_ty) {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0205".into(),
                    message: format!(
                        "type mismatch assigning to bitfield `{}.{}`: expected `{}`, found `{}`",
                        bf.name,
                        field,
                        expected_fty.display_name(),
                        actual_ty.display_name()
                    ),
                    span,
                    notes: vec![],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
                false
            } else {
                true
            }
        };

        let new_val_expr = match assign_op_to_binop(*op) {
            None => value.clone(),
            Some(bop) => Expr {
                kind: ExprKind::Binary {
                    op: bop,
                    left: Box::new(target.clone()),
                    right: Box::new(value.clone()),
                },
                span,
                id: Default::default(),
            },
        };
        let max_v = if bfd.bits >= 64 {
            u64::MAX as i128
        } else {
            ((1u64 << bfd.bits) - 1) as i128
        };
        let babs = if is_bool {
            AbsInt::unbounded()
        } else {
            self.eval_checked_expr_abs_int(&new_val_expr, env)
        };
        let new_bool = if is_bool {
            env.eval_const_bool(&new_val_expr, None)
        } else {
            None
        };

        let mut width_ok = false;
        if type_ok {
            if !is_bool {
                self.check_compound_field_assign_arith_safety(
                    stmt_id,
                    op,
                    target,
                    value,
                    &expected_fty,
                    cur_fn,
                    env,
                    smt_int_vars,
                    smt_premises,
                    span,
                );
            }
            width_ok = if is_bool {
                true
            } else {
                self.prove_bitfield_width_fit(
                    &bf.name,
                    field,
                    bfd.bits,
                    &expected_fty,
                    &new_val_expr,
                    babs,
                    env,
                    smt_int_vars,
                    smt_premises,
                    span,
                )
            };
            if bfd.predicate.is_some() && width_ok {
                self.verify_bitfield_field_predicate(
                    bf,
                    bfd,
                    &new_val_expr,
                    babs,
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
                    span,
                );
            }
        }

        // Invalidate/SSA-version stale L0 facts & SMT premises for BOTH the mutated field
        // AND the packed bitfield value (including nested containers like `outer.flags.x`).
        if let Some(var) = direct_var {
            let fkey = format!("{}.{}", var, field);
            env.widen_var_and_fields(&fkey);
            env.widen_exact_var(var);
            if is_bool {
                if let Some(b) = new_bool {
                    env.bools.insert(fkey.clone(), b);
                }
            } else {
                let post_abs = if width_ok {
                    babs.refine_interval(Interval { min: 0, max: max_v })
                } else {
                    AbsInt::top().refine_interval(Interval { min: 0, max: max_v })
                };
                env.set_int(fkey.clone(), post_abs);
            }

            let prev_var = self.fresh_internal_name(&format!("__ssa_{}", var));
            smt_int_vars.insert(prev_var.clone());
            self.propagate_int_var_kind(&prev_var, var, Some(&bf.backing_ty));
            for sf in &bf.fields {
                let cur_sf = format!("{}.{}", var, sf.name);
                let prev_sf = format!("{}.{}", prev_var, sf.name);
                let sf_ty = sf.ty.clone().unwrap_or_else(|| bf.backing_ty.clone());
                if self.is_bool_ty(&sf_ty) {
                    self.fn_state.cur_bool_vars.insert(prev_sf);
                    self.fn_state.cur_bool_vars.insert(cur_sf);
                } else {
                    smt_int_vars.insert(prev_sf.clone());
                    smt_int_vars.insert(cur_sf.clone());
                    self.propagate_int_var_kind(&prev_sf, &cur_sf, Some(&sf_ty));
                    self.propagate_int_var_kind(&cur_sf, &cur_sf, Some(&sf_ty));
                }
            }
            let mut rhs_renamed = self.replace_call_ret_syms(&new_val_expr);
            rename_ident_in_expr(&mut rhs_renamed, var, &prev_var);
            rename_ident_in_premises(smt_premises, var, &prev_var);
            for sf in &bf.fields {
                if sf.name != field {
                    let cur_sf = format!("{}.{}", var, sf.name);
                    let prev_sf = format!("{}.{}", prev_var, sf.name);
                    smt_premises.push((
                        Self::make_bind_eq(
                            cur_sf,
                            Expr {
                                kind: ExprKind::Ident(prev_sf),
                                span,
                                id: Default::default(),
                            },
                            span,
                        ),
                        BTreeMap::new(),
                    ));
                }
            }
            if is_bool {
                if self.expr_smt_encodable(&rhs_renamed) {
                    smt_premises.push((Self::make_bind_eq(fkey, rhs_renamed, span), BTreeMap::new()));
                }
            } else {
                if width_ok && self.expr_smt_encodable(&rhs_renamed) {
                    smt_premises.push((
                        Self::make_bind_eq(fkey.clone(), rhs_renamed, span),
                        BTreeMap::new(),
                    ));
                }
                smt_premises.push((
                    Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Ge,
                            left: Box::new(Expr {
                                kind: ExprKind::Ident(fkey.clone()),
                                span,
                                id: Default::default(),
                            }),
                            right: Box::new(Expr {
                                kind: ExprKind::Int(0),
                                span,
                                id: Default::default(),
                            }),
                        },
                        span,
                        id: Default::default(),
                    },
                    BTreeMap::new(),
                ));
                if max_v <= i64::MAX as i128 {
                    smt_premises.push((
                        Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Le,
                                left: Box::new(Expr {
                                    kind: ExprKind::Ident(fkey),
                                    span,
                                    id: Default::default(),
                                }),
                                right: Box::new(Expr {
                                    kind: ExprKind::Int(max_v as i64),
                                    span,
                                    id: Default::default(),
                                }),
                            },
                            span,
                            id: Default::default(),
                        },
                        BTreeMap::new(),
                    ));
                }
            }
        } else {
            if let Some(opath) = expr_simple_path(obj) {
                env.widen_var_and_fields(&opath);
                smt_premises.retain(|(p, s)| !premise_mentions_target(p, s, &opath));
                let mut cur = opath.as_str();
                while let Some((anc, _)) = cur.rsplit_once('.') {
                    env.widen_exact_var(anc);
                    smt_premises.retain(|(p, s)| !premise_mentions_target(p, s, anc));
                    cur = anc;
                }
            } else if let Some(root) = expr_root_ident(obj) {
                env.widen_var_and_fields(root);
                smt_premises.retain(|(p, s)| !premise_mentions_target(p, s, root));
            }
            if let Some(root) = expr_root_ident(obj)
                && let Some(rty) = var_types.get(root).cloned()
            {
                let rname = type_head_name(&self.resolve_base_type(&rty));
                if let Some(rec) = self.defs.records.get(&rname).cloned()
                    && self.record_has_field_or_where_invariant(&rec)
                {
                    self.mark_record_unsealed(root, &rec, span, smt_premises);
                }
            }
        }
    }
}
