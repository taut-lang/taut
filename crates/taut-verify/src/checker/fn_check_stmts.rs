use super::*;

impl CheckerCtx {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_block(
        &mut self,
        blk: &Block,
        cur_fn: &FnDecl,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &mut BTreeMap<String, TypeExpr>,
        mutable_vars: &mut BTreeSet<String>,
        active_mutate: &mut Option<String>,
        saw_return: &mut bool,
    ) -> Option<Expr> {
        let saved_outer_mut = self.cur_outer_mutable_vars.clone();
        self.cur_outer_mutable_vars = mutable_vars.clone();
        let mut block_scope_vars: BTreeMap<String, String> = BTreeMap::new();
        for stmt in &blk.stmts {
            self.cur_outer_mutable_vars = mutable_vars.clone();
            if !self.cur_closure_mutated_vars.is_empty() {
                let cmv = self.cur_closure_mutated_vars.clone();
                self.widen_mutated_targets(&cmv, env, smt_int_vars, smt_premises, var_types);
            }
            self.check_stmt_in_block(
                stmt,
                blk.span,
                cur_fn,
                env,
                smt_int_vars,
                smt_premises,
                var_types,
                mutable_vars,
                active_mutate,
                saw_return,
                &mut block_scope_vars,
            );
        }
        let ret_tail = if let Some(tail) = &blk.tail {
            self.cur_outer_mutable_vars = mutable_vars.clone();
            if !self.cur_closure_mutated_vars.is_empty() {
                let cmv = self.cur_closure_mutated_vars.clone();
                self.widen_mutated_targets(&cmv, env, smt_int_vars, smt_premises, var_types);
            }
            if let ExprKind::Lambda { params, ret_ty, body } = &tail.kind {
                let exp = match cur_fn.ret_ty.as_ref().map(|t| self.resolve_base_type(t)) {
                    Some(t @ TypeExpr::Fn { .. }) => Some(t),
                    _ => None,
                };
                self.check_lambda(params, ret_ty.as_ref(), body, exp.as_ref(), var_types, tail.span);
            } else {
                self.check_expr(
                    tail,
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
            Some((**tail).clone())
        } else {
            None
        };
        self.push_semantic_scope(blk.span, block_scope_vars);
        self.cur_outer_mutable_vars = saved_outer_mut;
        ret_tail
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn check_stmt_in_block(
        &mut self,
        stmt: &Stmt,
        blk_span: Span,
        cur_fn: &FnDecl,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &mut BTreeMap<String, TypeExpr>,
        mutable_vars: &mut BTreeSet<String>,
        active_mutate: &mut Option<String>,
        saw_return: &mut bool,
        block_scope_vars: &mut BTreeMap<String, String>,
    ) {
        match stmt {
                Stmt::Let {
                    name,
                    ty,
                    value,
                    is_mut,
                    span,
                } => {
                    if self.in_ghost {
                        self.cur_ghost_local_vars.insert(name.clone());
                    }
                    let errors_before_value = self.diagnostics.len();
                    let call_ret_sym = if let ExprKind::Lambda { params, ret_ty, body } = &value.kind {
                        self.check_lambda(
                            params,
                            ret_ty.as_ref(),
                            body,
                            ty.as_ref(),
                            var_types,
                            value.span,
                        );
                        None
                    } else {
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
                        self.cur_call_ret_syms
                            .get(&(value.span.start, value.span.end))
                            .cloned()
                    };
                    let inferred = self.infer_expr_type_expected(value, ty.as_ref(), var_types);
                    let effective_ty = if let Some(t) = ty {
                        self.check_dyn_type_valid(t, *span);
                        self.check_type_bounds(t, *span);
                        if let TypeExpr::Dyn { interface, .. } = t {
                            if !self.type_implements(&inferred, interface) {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0505".into(),
                                    message: format!(
                                        "type `{}` does not implement interface `{}` required by `{}`",
                                        inferred.display_name(),
                                        interface,
                                        t.display_name()
                                    ),
                                    span: *span,
                                    notes: vec![format!("add `impl {} for {} {{ ... }}`", interface, inferred.display_name())],
                                    counterexample: BTreeMap::new(),
                                });
                            } else if !matches!(inferred, TypeExpr::Dyn { .. })
                                && cur_fn.attrs.iter().any(|a| a.name == "mem.no_heap")
                            {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0701".into(),
                                    message: format!(
                                        "`@mem.no_heap` contract violated in `{}`: boxing `{}` into `dyn {}` allocates",
                                        cur_fn.name,
                                        inferred.display_name(),
                                        interface
                                    ),
                                    span: *span,
                                    notes: vec!["use static generic parameter `[T Interface]` on `@mem.no_heap` paths".into()],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        } else if !self.types_compatible(t, &inferred) {
                            self.diagnostics.push(Diagnostic {
                                code: "E0205".into(),
                                message: format!(
                                    "type mismatch in binding `{}`: expected `{}`, found `{}`",
                                    name,
                                    t.display_name(),
                                    inferred.display_name()
                                ),
                                span: *span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                        self.check_expr_satisfies_type(
                            value,
                            t,
                            env,
                            smt_int_vars,
                            smt_premises,
                            &format!("binding `{}`", name),
                            *span,
                        );
                        t.clone()
                    } else {
                        inferred
                    };

                    if self.diagnostics.len() == errors_before_value && crate::gpu_graph::has_kernel_attr(&cur_fn.attrs) {
                        self.check_kernel_precision(cur_fn, &effective_ty, *span);
                    }

                    if call_ret_sym.is_some() {
                        self.cur_call_ret_syms
                            .remove(&(value.span.start, value.span.end));
                    }

                    // Discard binding `let _ = expr`: never declare `_` (reserved SMT-LIB2 keyword!).
                    // Call postconditions were already instantiated ONCE with a fresh isolated
                    // `__call_ret_*` symbol inside `check_expr(value)` -> `apply_call_postconditions`.
                    if name == "_" {
                        let _ = call_ret_sym;
                        return;
                    }

                    if let Some(clean_name) = unshadow_semantic_name(name) {
                        self.push_semantic_binding_def(blk_span, clean_name.clone(), *span);
                        if let Some(disp) = semantic_display_type(&effective_ty) {
                            self.semantic_local_types
                                .insert(SemanticIndex::span_key(span.file_id, span.start), disp.clone());
                            block_scope_vars.insert(clean_name, disp);
                        }
                    } else if let Some(disp) = semantic_display_type(&effective_ty) {
                        self.semantic_local_types
                            .insert(SemanticIndex::span_key(span.file_id, span.start), disp);
                    }

                    self.check_unsealed_record_escape(
                        value,
                        active_mutate,
                        var_types,
                        env,
                        smt_int_vars,
                        smt_premises,
                        &format!("`let {}` copy", name),
                        value.span,
                    );
                    let was_shadowed = var_types.contains_key(name);
                    let old_var_ty = var_types.get(name).cloned();
                    let target_fscalar = self.float_scalar_of_ty(&effective_ty);
                    // Evaluate RHS abstract facts BEFORE clearing shadowed outer `name` / `name.*`!
                    // Also recognize `let Pat = scrut else { diverge }` record-field projection
                    // (`match p { Pair { tag = 7, val } => val, _ => { return ... } }`) so `val == p.val`
                    // and its L0/SMT facts propagate seamlessly after `let ... else`!
                    let let_else_rec_field_src: Option<String> =
                        if let ExprKind::Match { scrutinee, arms } = &value.kind {
                            let surviving: Vec<&MatchArm> = arms
                                .iter()
                                .filter(|a| !expr_always_diverges(&a.body))
                                .collect();
                            if surviving.len() == 1
                                && surviving[0].patterns.len() == 1
                                && let Pattern::Record { fields, .. } = &surviving[0].patterns[0]
                                && let ExprKind::Ident(body_id) = &surviving[0].body.kind
                                && let Some(sname) = expr_simple_path(scrutinee)
                            {
                                fields.iter().find_map(|(fname, fpat)| {
                                    if matches!(fpat, Pattern::Ident(b, _) if b == body_id) {
                                        Some(format!("{}.{}", sname, fname))
                                    } else {
                                        None
                                    }
                                })
                            } else {
                                None
                            }
                        } else {
                            None
                        };
                    let pre_abs = if let Some(ref fk) = let_else_rec_field_src {
                        env.get_int(fk)
                    } else {
                        env.eval_abs_int(value, None)
                    };
                    let pre_bit_mask = if let Some(ref fk) = let_else_rec_field_src {
                        env.bit_masks.get(fk).copied()
                    } else {
                        env.eval_bit_mask(value, None)
                    };
                    let pre_float_iv = env.eval_abs_float_with_prec(value, None, target_fscalar);
                    let pre_is_finite = env.eval_is_finite_with_prec(value, None, target_fscalar);
                    let mut val_refs = BTreeSet::new();
                    collect_expr_var_refs(value, &BTreeMap::new(), &mut val_refs);
                    let value_mentions_name = val_refs.contains(name);

                    // Snapshot record-literal / record-update / copied-record field facts BEFORE clearing shadowed `name.*`.
                    let pre_reclit_fields: Option<Vec<(String, TypeExpr, AbsInt, Option<(f64, f64)>, bool, Option<ScalarKind>, Option<(String, AbsInt, Vec<(String, String)>)>, Expr)>> =
                        if let Some((rname, fields)) = self.unwrap_record_lit_or_update(value) {
                            let rec_decl = self.records.get(&rname).cloned();
                            let mut snap = Vec::with_capacity(fields.len());
                            for (fname, fexpr) in &fields {
                                let fty = rec_decl
                                    .as_ref()
                                    .and_then(|r| r.fields.iter().find(|f| f.name == *fname))
                                    .map(|f| f.ty.clone())
                                    .unwrap_or_else(|| self.infer_expr_type(fexpr, var_types));
                                let fsk = self.float_scalar_of_ty(&fty);
                                let fabs = env.eval_abs_int(fexpr, None);
                                let fiv = env.eval_abs_float_with_prec(fexpr, None, fsk);
                                let ffin = env.eval_is_finite_with_prec(fexpr, None, fsk);
                                let fp_info = expr_simple_path(fexpr).map(|fp| {
                                    let src_lk = format!("__len__{}", fp.replace('.', "__"));
                                    let labs = env.get_int(&src_lk);
                                    let prods = env.product_lbs.get(&src_lk).cloned().unwrap_or_default();
                                    (fp, labs, prods)
                                });
                                snap.push((fname.clone(), fty, fabs, fiv, ffin, fsk, fp_info, fexpr.clone()));
                            }
                            Some(snap)
                        } else {
                            None
                        };
                    let pre_ident_rec_fields: Option<(String, Vec<(String, TypeExpr, AbsInt, Option<(f64, f64)>, bool, Option<ScalarKind>)>)> =
                        if let ExprKind::Ident(src) = &value.kind {
                            if let TypeExpr::Named { name: rname, .. } = self.resolve_base_type(&effective_ty) {
                                self.records.get(&rname).map(|rec| {
                                    let fs = rec
                                        .fields
                                        .iter()
                                        .map(|f| {
                                            let src_k = format!("{}.{}", src, f.name);
                                            let fabs = env.get_int(&src_k);
                                            let fiv = env.floats.get(&src_k).copied();
                                            let ffin = env.finite_floats.contains(&src_k);
                                            let fsk = self.float_scalar_of_ty(&f.ty);
                                            (f.name.clone(), f.ty.clone(), fabs, fiv, ffin, fsk)
                                        })
                                        .collect();
                                    (src.clone(), fs)
                                })
                            } else {
                                None
                            }
                        } else {
                            None
                        };
                    let pre_list_filled_n: Option<AbsInt> = match &value.kind {
                        ExprKind::Call { callee, args }
                            if (is_list_filled_callee(callee) || is_bytes_filled_callee(callee))
                                && args.len() == 2 =>
                        {
                            Some(env.eval_abs_int(&args[0].value, None))
                        }
                        _ => None,
                    };

                    // When `let name = ...` shadows an existing binding in scope, wipe ALL old
                    // L0 facts (including dotted record fields `name.*`!) and stale SMT premises!
                    let mut rhs_for_smt = value.clone();
                    let mut allow_smt_bind_eq = true;
                    if was_shadowed {
                        env.remove_var_and_fields(name);
                        self.cur_float_sorts.remove(name);
                        self.cur_bool_vars.remove(name);
                        smt_int_vars.remove(name);
                        let dot_pfx = format!("{}.", name);
                        self.cur_float_sorts.retain(|k, _| !k.starts_with(&dot_pfx));
                        self.cur_bool_vars.retain(|k| !k.starts_with(&dot_pfx));
                        smt_int_vars.retain(|k| !k.starts_with(&dot_pfx));
                        let is_scalar_self_shadow = value_mentions_name
                            && self.expr_smt_encodable(value)
                            && old_var_ty.as_ref().is_some_and(|t| {
                                self.is_int_ty(t) || self.is_float_ty(t) || self.is_bool_ty(t)
                            });
                        if is_scalar_self_shadow {
                            let prev_name = self.fresh_internal_name(&format!("__ssa_{}", name));
                            if let Some(ot) = &old_var_ty {
                                if let Some(fsort) = self.float_sort_of_ty(ot) {
                                    self.cur_float_sorts.insert(prev_name.clone(), fsort);
                                } else if self.is_bool_ty(ot) {
                                    self.cur_bool_vars.insert(prev_name.clone());
                                } else {
                                    smt_int_vars.insert(prev_name.clone());
                                }
                            }
                            rename_ident_in_expr(&mut rhs_for_smt, name, &prev_name);
                            rename_ident_in_premises(smt_premises, name, &prev_name);
                        } else {
                            smt_premises.retain(|(p, s)| !premise_mentions_target(p, s, name));
                            if value_mentions_name {
                                allow_smt_bind_eq = false;
                            }
                        }
                    }

                    var_types.insert(name.clone(), effective_ty.clone());
                    if *is_mut {
                        mutable_vars.insert(name.clone());
                    } else {
                        mutable_vars.remove(name);
                    }
                    self.assume_type_facts(name, &effective_ty, env, smt_int_vars, smt_premises);

                    // Propagate concrete RecordLit fields or copied Ident record fields into `env` & `smt_premises`!
                    if let Some(fields_snap) = pre_reclit_fields {
                        for (fname, fty, fabs, fiv, ffin, fsk, fp_info, fexpr) in fields_snap {
                            let fkey = format!("{}.{}", name, fname);
                            env.set_int(fkey.clone(), fabs);
                            if let Some(fsort) = self.float_sort_of_ty(&fty) {
                                self.cur_float_sorts.insert(fkey.clone(), fsort);
                                if let Some(sk) = fsk {
                                    env.float_precisions.insert(fkey.clone(), sk);
                                }
                                if let Some((lo, hi)) = fiv {
                                    env.set_float(fkey.clone(), lo, hi);
                                }
                                if ffin {
                                    env.finite_floats.insert(fkey.clone());
                                }
                            } else if self.is_bool_ty(&fty) {
                                self.cur_bool_vars.insert(fkey.clone());
                            } else if self.is_int_ty(&fty) {
                                smt_int_vars.insert(fkey.clone());
                            }
                            if let Some((fp, labs, prods)) = fp_info {
                                if !was_shadowed || !fp.starts_with(&format!("{}.", name)) && fp != *name {
                                    env.diffs.insert((fkey.clone(), fp.clone()), 0);
                                    env.diffs.insert((fp.clone(), fkey.clone()), 0);
                                    let dst_lk = format!("__len__{}__{}", name, fname);
                                    let src_lk = format!("__len__{}", fp.replace('.', "__"));
                                    env.set_int(dst_lk.clone(), labs);
                                    env.diffs.insert((dst_lk.clone(), src_lk.clone()), 0);
                                    env.diffs.insert((src_lk.clone(), dst_lk.clone()), 0);
                                    for (a, b) in prods {
                                        env.record_product_lb(dst_lk.clone(), a, b);
                                    }
                                    smt_int_vars.insert(dst_lk.clone());
                                    smt_premises.push((
                                        Expr {
                                            kind: ExprKind::Binary {
                                                op: BinOp::Eq,
                                                left: Box::new(Expr { kind: ExprKind::Ident(dst_lk), span: fexpr.span , id: Default::default() }),
                                                right: Box::new(Expr { kind: ExprKind::Ident(src_lk), span: fexpr.span , id: Default::default() }),
                                            },
                                            span: fexpr.span,
                                         id: Default::default() },
                                        BTreeMap::new(),
                                    ));
                                }
                            } else if let ExprKind::List(elems) = &fexpr.kind {
                                let dst_lk = format!("__len__{}__{}", name, fname);
                                let n = elems.len() as i64;
                                env.set_int(dst_lk.clone(), AbsInt::exact(n as i128));
                                smt_int_vars.insert(dst_lk.clone());
                                smt_premises.push((
                                    Expr {
                                        kind: ExprKind::Binary {
                                            op: BinOp::Eq,
                                            left: Box::new(Expr { kind: ExprKind::Ident(dst_lk), span: fexpr.span , id: Default::default() }),
                                            right: Box::new(Expr { kind: ExprKind::Int(n), span: fexpr.span , id: Default::default() }),
                                        },
                                        span: fexpr.span,
                                     id: Default::default() },
                                    BTreeMap::new(),
                                ));
                            }
                            if allow_smt_bind_eq
                                && (self.is_int_ty(&fty)
                                    || self.is_float_ty(&fty)
                                    || self.is_bool_ty(&fty)
                                    || self.ghost_view_sort_of_ty(&fty).is_some())
                                && self.expr_smt_encodable(&fexpr)
                            {
                                if let Some(gvs) = self.ghost_view_sort_of_ty(&fty) {
                                    self.cur_ghost_view_sorts.insert(fkey.clone(), gvs);
                                }
                                smt_premises.push((
                                    Self::make_bind_eq(fkey, fexpr.clone(), fexpr.span),
                                    BTreeMap::new(),
                                ));
                            }
                        }
                    } else if let ExprKind::Tuple(telems) = &value.kind {
                        // Propagate concrete tuple literal elements (`t.0 == e0`, `t.1 == e1`, ...) into L0 & L1 SMT.
                        for (tidx, eexpr) in telems.iter().enumerate() {
                            let tkey = format!("{}.{}", name, tidx);
                            let ety = self.infer_expr_type(eexpr, var_types);
                            let eabs = env.eval_abs_int(eexpr, None);
                            env.set_int(tkey.clone(), eabs);
                            if let Some(fsort) = self.float_sort_of_ty(&ety) {
                                self.cur_float_sorts.insert(tkey.clone(), fsort);
                                if let Some(sk) = self.float_scalar_of_ty(&ety) {
                                    env.float_precisions.insert(tkey.clone(), sk);
                                }
                                if let Some((lo, hi)) = env.eval_abs_float(eexpr, None) {
                                    env.set_float(tkey.clone(), lo, hi);
                                }
                                if env.eval_is_finite(eexpr, None) {
                                    env.finite_floats.insert(tkey.clone());
                                }
                            } else if self.is_bool_ty(&ety) {
                                self.cur_bool_vars.insert(tkey.clone());
                            } else if self.is_int_ty(&ety) {
                                smt_int_vars.insert(tkey.clone());
                            }
                            if let Some(ep) = expr_simple_path(eexpr) {
                                if !was_shadowed || (!ep.starts_with(&format!("{}.", name)) && ep != *name) {
                                    env.diffs.insert((tkey.clone(), ep.clone()), 0);
                                    env.diffs.insert((ep, tkey.clone()), 0);
                                }
                            }
                            if allow_smt_bind_eq
                                && (self.is_int_ty(&ety)
                                    || self.is_float_ty(&ety)
                                    || self.is_bool_ty(&ety))
                                && self.expr_smt_encodable(eexpr)
                            {
                                smt_premises.push((
                                    Self::make_bind_eq(tkey, eexpr.clone(), eexpr.span),
                                    BTreeMap::new(),
                                ));
                            }
                        }
                    } else if let Some((src, fields_snap)) = pre_ident_rec_fields {
                        for (fname, fty, fabs, fiv, ffin, fsk) in fields_snap {
                            let src_k = format!("{}.{}", src, fname);
                            let dst_k = format!("{}.{}", name, fname);
                            env.set_int(dst_k.clone(), fabs);
                            if let Some(fsort) = self.float_sort_of_ty(&fty) {
                                self.cur_float_sorts.insert(dst_k.clone(), fsort);
                                if let Some(sk) = fsk {
                                    env.float_precisions.insert(dst_k.clone(), sk);
                                }
                                if let Some((lo, hi)) = fiv {
                                    env.set_float(dst_k.clone(), lo, hi);
                                }
                                if ffin {
                                    env.finite_floats.insert(dst_k.clone());
                                }
                                if src != *name {
                                    smt_premises.push((
                                        Self::make_bind_eq(
                                            dst_k,
                                            Expr { kind: ExprKind::Ident(src_k), span: *span , id: Default::default() },
                                            *span,
                                        ),
                                        BTreeMap::new(),
                                    ));
                                }
                            } else if self.is_bool_ty(&fty) {
                                self.cur_bool_vars.insert(dst_k.clone());
                                if src != *name {
                                    smt_premises.push((
                                        Self::make_bind_eq(
                                            dst_k,
                                            Expr { kind: ExprKind::Ident(src_k), span: *span , id: Default::default() },
                                            *span,
                                        ),
                                        BTreeMap::new(),
                                    ));
                                }
                            } else if self.is_int_ty(&fty) {
                                smt_int_vars.insert(dst_k.clone());
                                if src != *name {
                                    smt_premises.push((
                                        Self::make_bind_eq(
                                            dst_k,
                                            Expr { kind: ExprKind::Ident(src_k), span: *span , id: Default::default() },
                                            *span,
                                        ),
                                        BTreeMap::new(),
                                    ));
                                }
                            }
                        }
                    }

                    // Preserve newly assumed refined type facts when `pre_abs` returns Top!
                    let existing = env.get_int(name);
                    let refined = AbsInt {
                        interval: existing.interval.intersect(pre_abs.interval),
                        cong: existing.cong.meet(pre_abs.cong),
                        non_zero: existing.non_zero || pre_abs.non_zero,
                    };
                    env.set_int(name.clone(), refined);
                    if let Some((bm, bp)) = pre_bit_mask {
                        env.set_bit_mask(name.clone(), bm, bp);
                    }
                    if let Some(ref fk) = let_else_rec_field_src {
                        env.diffs.insert((name.clone(), fk.clone()), 0);
                        env.diffs.insert((fk.clone(), name.clone()), 0);
                        env.add_linear_var_eq(name, fk);
                        if self.is_int_ty(&effective_ty) || self.is_bool_ty(&effective_ty) {
                            if self.is_int_ty(&effective_ty) {
                                smt_int_vars.insert(name.clone());
                                smt_int_vars.insert(fk.clone());
                            }
                            smt_premises.push((
                                Self::make_bind_eq(
                                    name.clone(),
                                    Expr { kind: ExprKind::Ident(fk.clone()), span: *span, id: Default::default() },
                                    *span,
                                ),
                                BTreeMap::new(),
                            ));
                        }
                    }
                    if self.is_int_ty(&effective_ty)
                        && !expr_mentions_ident(value, name)
                    {
                        let bind_eq = Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Eq,
                                left: Box::new(Expr {
                                    kind: ExprKind::Ident(name.clone()),
                                    span: *span,
                                 id: Default::default() }),
                                right: Box::new(value.clone()),
                            },
                            span: *span,
                         id: Default::default() };
                        env.assume_expr(&bind_eq, None);
                    }
                    if let Some(fsort) = self.float_sort_of_ty(&effective_ty) {
                        self.cur_float_sorts.insert(name.clone(), fsort);
                        if let Some(sk) = target_fscalar {
                            env.float_precisions.insert(name.clone(), sk);
                        }
                        if let Some((lo, hi)) = pre_float_iv {
                            env.set_float(name.clone(), lo, hi);
                        }
                        if pre_is_finite {
                            env.finite_floats.insert(name.clone());
                        }
                        if allow_smt_bind_eq && self.expr_smt_encodable(&rhs_for_smt) {
                            smt_premises.push((
                                Self::make_bind_eq(name.clone(), rhs_for_smt.clone(), *span),
                                BTreeMap::new(),
                            ));
                        }
                    } else if self.is_bool_ty(&effective_ty) {
                        self.cur_bool_vars.insert(name.clone());
                        if allow_smt_bind_eq && self.expr_smt_encodable(&rhs_for_smt) {
                            smt_premises.push((
                                Self::make_bind_eq(name.clone(), rhs_for_smt.clone(), *span),
                                BTreeMap::new(),
                            ));
                        }
                    }
                    // Track symbolic List / Bytes lengths `__len__<name>` for bounds-check elimination!
                    self.track_let_list_length(
                        name,
                        value,
                        &effective_ty,
                        pre_list_filled_n,
                        *span,
                        env,
                        smt_int_vars,
                        smt_premises,
                        var_types,
                    );
                    // Transfer unified call postcondition return symbol (`__call_ret_*` -> `name`)
                    // instantiated ONCE during `check_expr(value)` -> `apply_call_postconditions`.
                    if let Some(crs) = call_ret_sym {
                        self.transfer_call_ret_sym(&crs, name, env, smt_int_vars, smt_premises);
                    }
                    if self.is_int_type_name(&effective_ty.display_name()) {
                        smt_int_vars.insert(name.clone());
                        if allow_smt_bind_eq && self.expr_smt_encodable(&rhs_for_smt) {
                            let eq = Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Eq,
                                    left: Box::new(Expr {
                                        kind: ExprKind::Ident(name.clone()),
                                        span: *span,
                                     id: Default::default() }),
                                    right: Box::new(rhs_for_smt.clone()),
                                },
                                span: *span,
                             id: Default::default() };
                            smt_premises.push((eq, BTreeMap::new()));
                        } else {
                            // Bridge sound L0 domain bounds (e.g. `len(x) >= 0`, `byte_at in [-1, 255]`,
                            // callee `ensures` bounds) into L1 SMT premises.
                            if refined.interval.min > i64::MIN as i128
                                && refined.interval.min <= i64::MAX as i128
                            {
                                let ge = Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::Ge,
                                        left: Box::new(Expr {
                                            kind: ExprKind::Ident(name.clone()),
                                            span: *span,
                                         id: Default::default() }),
                                        right: Box::new(Expr {
                                            kind: ExprKind::Int(refined.interval.min as i64),
                                            span: *span,
                                         id: Default::default() }),
                                    },
                                    span: *span,
                                 id: Default::default() };
                                smt_premises.push((ge, BTreeMap::new()));
                            }
                            if refined.interval.max < i64::MAX as i128
                                && refined.interval.max >= i64::MIN as i128
                            {
                                let le = Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::Le,
                                        left: Box::new(Expr {
                                            kind: ExprKind::Ident(name.clone()),
                                            span: *span,
                                         id: Default::default() }),
                                        right: Box::new(Expr {
                                            kind: ExprKind::Int(refined.interval.max as i64),
                                            span: *span,
                                         id: Default::default() }),
                                    },
                                    span: *span,
                                 id: Default::default() };
                                smt_premises.push((le, BTreeMap::new()));
                            }
                        }
                        self.record_bitand_mask_bounds(
                            name,
                            &rhs_for_smt,
                            *span,
                            env,
                            smt_premises,
                        );
                    } else if let Some(gvs) = self.ghost_view_sort_of_ty(&effective_ty) {
                        self.cur_ghost_view_sorts.insert(name.clone(), gvs);
                        if allow_smt_bind_eq && self.expr_smt_encodable(&rhs_for_smt) {
                            smt_premises.push((
                                Self::make_bind_eq(name.clone(), rhs_for_smt.clone(), *span),
                                BTreeMap::new(),
                            ));
                        }
                    }
                }
                Stmt::Assert { cond, proof, span } => {
                    if let Some(pblk) = proof {
                        self.check_assert_by_proof(
                            cond,
                            pblk,
                            *span,
                            cur_fn,
                            env,
                            smt_int_vars,
                            smt_premises,
                            var_types,
                            mutable_vars,
                            active_mutate,
                        );
                    } else if let ExprKind::Block(blk) = &cond.kind {
                        if let Some(tail_p) = &blk.tail {
                            self.check_assert_scoped_block(
                                blk,
                                tail_p,
                                *span,
                                cur_fn,
                                env,
                                smt_int_vars,
                                smt_premises,
                                var_types,
                                mutable_vars,
                                active_mutate,
                            );
                        } else {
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
                        }
                    } else {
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
                        if self.in_ghost || cur_fn.is_ghost {
                            self.check_predicate_obligation(
                                cond,
                                None,
                                env,
                                smt_int_vars,
                                smt_premises,
                                &format!("ghost assertion in `{}`", cur_fn.name),
                                "E0434",
                                "E0434",
                                *span,
                            );
                        }
                        env.assume_expr(cond, None);
                        env.assume_float_expr(cond, None);
                        smt_premises.push((cond.clone(), BTreeMap::new()));
                    }
                }
                Stmt::Assign {
                    id: stmt_id,
                    target,
                    op,
                    value,
                    span,
                } => {
                    self.check_stmt_assign(
                        stmt_id,
                        target,
                        op,
                        value,
                        span,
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
                Stmt::Mutate { target, body, span } => {
                    if !var_types.contains_key(target) {
                        let disp = unshadow_semantic_name(target).unwrap_or_else(|| target.clone());
                        self.diagnostics.push(Diagnostic {
                            code: "E0201".into(),
                            message: format!(
                                "undefined variable `{}` in `mutate {}` block in `{}`",
                                disp, disp, cur_fn.name
                            ),
                            span: *span,
                            notes: vec![],
                            counterexample: BTreeMap::new(),
                        });
                    } else if !mutable_vars.contains(target) {
                        let disp = unshadow_semantic_name(target).unwrap_or_else(|| target.clone());
                        self.diagnostics.push(Diagnostic {
                            code: "E0203".into(),
                            message: format!(
                                "cannot mutate immutable binding `{}` in `mutate {}` block",
                                disp, disp
                            ),
                            span: *span,
                            notes: vec![format!("declare `{}` with `var` or `inout`", disp)],
                            counterexample: BTreeMap::new(),
                        });
                    }
                    let pre_mutate_premises = smt_premises.clone();
                    let prev = active_mutate.replace(target.clone());
                    let mut m_types = var_types.clone();
                    let mut m_mut = mutable_vars.clone();
                    let _ = self.check_block(
                        body,
                        cur_fn,
                        env,
                        smt_int_vars,
                        smt_premises,
                        &mut m_types,
                        &mut m_mut,
                        active_mutate,
                        saw_return,
                    );
                    *active_mutate = prev;

                    if let Some(ty) = var_types.get(target).cloned() {
                        let rec_name = type_head_name(&self.resolve_base_type(&ty));
                        if let Some(rec) = self.records.get(&rec_name).cloned() {
                            self.verify_record_invariants_after_mutate(
                                target,
                                &rec,
                                body,
                                env,
                                smt_int_vars,
                                &pre_mutate_premises,
                                smt_premises,
                                *span,
                            );
                        }
                    }
                }
                Stmt::Phase { target, body, span } => {
                    if !var_types.contains_key(target) {
                        self.diagnostics.push(Diagnostic {
                            code: "E0201".into(),
                            message: format!(
                                "undefined store variable `{}` in `phase({})` block in `{}`",
                                target, target, cur_fn.name
                            ),
                            span: *span,
                            notes: vec![],
                            counterexample: BTreeMap::new(),
                        });
                    }
                    let mut p_types = var_types.clone();
                    let mut p_mut = mutable_vars.clone();
                    let _ = self.check_block(
                        body,
                        cur_fn,
                        env,
                        smt_int_vars,
                        smt_premises,
                        &mut p_types,
                        &mut p_mut,
                        active_mutate,
                        saw_return,
                    );
                }
                Stmt::While {
                    label,
                    cond,
                    invariants,
                    decreases,
                    body,
                    span,
                    ..
                } => {
                    // Soundness gate for `ghost` total correctness:
                    // Ghost lemmas are erased at runtime and their `ensures` are trusted as axioms
                    // by callers. Without termination (`decreases`), an infinite loop like
                    // `while x >= 0 invariant x >= 0 { x = 0 }` exits vacuously (`!(x >= 0) && x >= 0`)
                    // and proves `ensures false`! Therefore every `while` inside `ghost` MUST carry
                    // an explicit verified `decreases` measure.
                    if (cur_fn.is_ghost || self.in_ghost) && decreases.is_none() {
                        self.diagnostics.push(Diagnostic {
                            code: "E0433".into(),
                            message: format!(
                                "`while` loop inside `ghost`/proof context in `{}` requires an explicit `decreases` clause for total correctness",
                                cur_fn.name
                            ),
                            span: *span,
                            notes: vec![
                                "ghost lemmas are erased at runtime; non-terminating loops can vacuously prove `false`".into(),
                                "add `decreases <non-negative integer variant>` to prove termination".into(),
                            ],
                            counterexample: BTreeMap::new(),
                        });
                    }
                    // 1. Base Case: BEFORE widening loop-mutated variables, prove every `invariant` holds on loop entry!
                    for inv in invariants {
                        self.check_predicate_obligation(
                            inv,
                            None,
                            env,
                            smt_int_vars,
                            smt_premises,
                            &format!("while invariant (base case) in `{}`", cur_fn.name),
                            "E0431",
                            "E0431",
                            inv.span,
                        );
                    }

                    // 1b. Sound Canonical Counting Loop Auto-Invariant Synthesis (`0 <= i && i <= bound`):
                    // Automatically infers sound invariants for canonical loops like `var i = 0; while i < n { ...; i += 1 }`
                    // BEFORE widening mutated variables, so `@verify.checkfree` and bounds-check elision work effortlessly!
                    let mut cond_muts = BTreeSet::new();
                    self.collect_mutated_targets_in_expr(cond, var_types, &mut cond_muts);
                    let mut mutated = cond_muts.clone();
                    self.collect_mutated_targets_in_block(body, var_types, &mut mutated);
                    let mut auto_invariants = if cond_muts.is_empty() {
                        self.synthesize_canonical_loop_invariants(cond, body, &mutated, env, var_types)
                    } else {
                        Vec::new()
                    };
                    let mono_len_invs = self.synthesize_monotonic_list_len_invariants(
                        Some(cond),
                        body,
                        &mutated,
                        env,
                        var_types,
                        *span,
                    );
                    auto_invariants.extend(mono_len_invs.iter().cloned());

                    // 2. Soundly widen variables mutated inside cond & body BEFORE checking cond & body!
                    // Check `cond` in a cloned environment so any side effect in `cond` cannot
                    // re-establish a stale constant in post-loop `env` when `body` also mutates it!
                    self.widen_mutated_targets(&mutated, env, smt_int_vars, smt_premises, var_types);
                    let mut body_env = env.clone();
                    let mut body_vars = smt_int_vars.clone();
                    let mut body_premises = smt_premises.clone();
                    let mut body_types = var_types.clone();
                    let mut body_mut = mutable_vars.clone();
                    // 2b. Loop Header Invariants: by induction (proved in Step 1 base case and Step 5 inductive step),
                    // every `invariant` and sound `auto_invariant` holds BEFORE evaluating the loop condition `cond`.
                    for inv in invariants.iter().chain(auto_invariants.iter()) {
                        body_env.assume_expr(inv, None);
                        body_env.assume_float_expr(inv, None);
                        body_premises.push((inv.clone(), BTreeMap::new()));
                    }
                    self.check_expr(
                        cond,
                        cur_fn,
                        &mut body_env,
                        &mut body_vars,
                        &mut body_premises,
                        &body_types,
                        &body_mut,
                        active_mutate,
                        saw_return,
                    );

                    // 3. Inductive Hypothesis: inside body, assume `cond` holds (and re-trigger L0 invariant
                    // narrowing when `cond` is side-effect-free so `cond`-gated invariant facts propagate).
                    body_env.assume_expr(cond, None);
                    if self.expr_smt_encodable(cond) {
                        body_premises.push((cond.clone(), BTreeMap::new()));
                    }
                    if cond_muts.is_empty() {
                        for inv in invariants.iter().chain(auto_invariants.iter()) {
                            body_env.assume_expr(inv, None);
                            body_env.assume_float_expr(inv, None);
                        }
                    }

                    // 4. Termination (`decreases`): prove `measure >= 0` at body entry and snapshot `__dec_entry`.
                    let dec_entry_name = if let Some(dec) = decreases.as_deref() {
                        let ge0 = Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Ge,
                                left: Box::new(dec.clone()),
                                right: Box::new(Expr { kind: ExprKind::Int(0), span: dec.span , id: Default::default() }),
                            },
                            span: dec.span,
                         id: Default::default() };
                        self.check_predicate_obligation(
                            &ge0,
                            None,
                            &body_env,
                            &body_vars,
                            &body_premises,
                            &format!("while `decreases` measure >= 0 in `{}`", cur_fn.name),
                            "E0433",
                            "E0433",
                            dec.span,
                        );
                        let dname = self.fresh_internal_name("__dec_entry");
                        body_vars.insert(dname.clone());
                        body_premises.push((
                            Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Eq,
                                    left: Box::new(Expr { kind: ExprKind::Ident(dname.clone()), span: dec.span , id: Default::default() }),
                                    right: Box::new(dec.clone()),
                                },
                                span: dec.span,
                             id: Default::default() },
                            BTreeMap::new(),
                        ));
                        Some(dname)
                    } else {
                        None
                    };

                    let mut body_saw_return = false;
                    self.loop_stack.push((label.clone(), false));
                    if let Some(btail) = self.check_block(
                        body,
                        cur_fn,
                        &mut body_env,
                        &mut body_vars,
                        &mut body_premises,
                        &mut body_types,
                        &mut body_mut,
                        active_mutate,
                        &mut body_saw_return,
                    ) {
                        self.check_unused_must_use_expr(&btail, &cur_fn.name, &body_types, btail.span);
                    }
                    self.loop_stack.pop();

                    // 5. Inductive Step & Termination Decrease at end of loop body!
                    if !block_always_diverges(body) {
                        for inv in invariants {
                            self.check_predicate_obligation(
                                inv,
                                None,
                                &body_env,
                                &body_vars,
                                &body_premises,
                                &format!("while invariant (inductive step) in `{}`", cur_fn.name),
                                "E0432",
                                "E0432",
                                inv.span,
                            );
                        }
                        if let (Some(dec), Some(dname)) = (decreases.as_deref(), dec_entry_name) {
                            let strictly_dec = Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::And,
                                    left: Box::new(Expr {
                                        kind: ExprKind::Binary {
                                            op: BinOp::Ge,
                                            left: Box::new(dec.clone()),
                                            right: Box::new(Expr { kind: ExprKind::Int(0), span: dec.span , id: Default::default() }),
                                        },
                                        span: dec.span,
                                     id: Default::default() }),
                                    right: Box::new(Expr {
                                        kind: ExprKind::Binary {
                                            op: BinOp::Lt,
                                            left: Box::new(dec.clone()),
                                            right: Box::new(Expr { kind: ExprKind::Ident(dname), span: dec.span , id: Default::default() }),
                                        },
                                        span: dec.span,
                                     id: Default::default() }),
                                },
                                span: dec.span,
                             id: Default::default() };
                            self.check_predicate_obligation(
                                &strictly_dec,
                                None,
                                &body_env,
                                &body_vars,
                                &body_premises,
                                &format!("while `decreases` strictly decreases in `{}`", cur_fn.name),
                                "E0433",
                                "E0433",
                                dec.span,
                            );
                        }
                    }

                    // 6. Post-Loop Exit Propagation: assume all proved `invariants` & `auto_invariants`, plus `!cond` if no `break`!
                    for inv in invariants.iter().chain(auto_invariants.iter()) {
                        env.assume_expr(inv, None);
                        env.assume_float_expr(inv, None);
                        smt_premises.push((inv.clone(), BTreeMap::new()));
                    }
                    if (!invariants.is_empty() || !auto_invariants.is_empty())
                        && cond_muts.is_empty()
                        && !block_contains_break(body)
                    {
                        let neg_cond = Expr {
                            kind: ExprKind::Unary {
                                op: UnOp::Not,
                                expr: Box::new(cond.clone()),
                            },
                            span: cond.span,
                         id: Default::default() };
                        env.assume_expr(&neg_cond, None);
                        smt_premises.push((neg_cond, BTreeMap::new()));
                    }
                }
                Stmt::Expr { expr, is_discard, span } => {
                    // Snapshot pre-call length & array premises for OOP `xs.push(v)` on `List[T]` / `Bytes`
                    // so straight-line pushes advance BOTH `__len__<xs>` and `__arr__<xs>` identically to
                    // `xs = push(xs, v)` while preserving quantified element invariants on `0..old_len`!
                    let oop_push_target: Option<(
                        String,
                        AbsInt,
                        Expr,
                        Vec<(Expr, BTreeMap<String, String>)>,
                    )> = if let ExprKind::Call { callee, args } = &expr.kind
                        && args.len() == 1
                        && args[0].name.is_none()
                        && let ExprKind::Field { target, field } = &callee.kind
                        && field == "push"
                        && let ExprKind::Ident(xs) = &target.kind
                        && var_types.get(xs).is_some_and(|ty| {
                            matches!(
                                self.resolve_base_type(ty),
                                TypeExpr::Named { name, .. } if name == "List" || name == "Bytes"
                            )
                        })
                    {
                        let lk = format!("__len__{}", xs);
                        let ak = format!("__arr__{}", xs);
                        let saved_xs_premises: Vec<(Expr, BTreeMap<String, String>)> = smt_premises
                            .iter()
                            .filter(|(p, s)| {
                                premise_mentions_target(p, s, &lk)
                                    || premise_mentions_target(p, s, &ak)
                                    || premise_mentions_target(p, s, xs)
                                    || expr_mentions_ident(p, &ak)
                                    || expr_mentions_ident(p, xs)
                            })
                            .cloned()
                            .collect();
                        Some((
                            xs.clone(),
                            env.get_int(&lk),
                            args[0].value.clone(),
                            saved_xs_premises,
                        ))
                    } else {
                        None
                    };
                    self.check_expr(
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
                    if let Some((vname, old_list_len, push_val, mut saved_xs_premises)) =
                        oop_push_target
                    {
                        let lk = format!("__len__{}", vname);
                        let ak = format!("__arr__{}", vname);
                        env.set_int(
                            lk.clone(),
                            AbsInt::top()
                                .refine_interval(old_list_len.interval.add(Interval::exact(1))),
                        );
                        let prev_ak = self.fresh_internal_name(&format!("__arr__ssa_{}", vname));
                        let prev_l = self.fresh_internal_name(&format!("__ssa_{}", lk));
                        smt_int_vars.insert(lk.clone());
                        smt_int_vars.insert(prev_l.clone());
                        // Rename array accesses (`xs[i]` -> `__smt_list_get(prev_ak, __len__xs, i)`)
                        // FIRST, then rename `__len__xs` -> `prev_l`, so saved element premises refer
                        // cleanly to `(prev_ak, prev_l)`!
                        rename_ident_in_premises(smt_premises, &ak, &prev_ak);
                        rename_ident_in_premises(&mut saved_xs_premises, &ak, &prev_ak);
                        rename_ident_in_premises(smt_premises, &lk, &prev_l);
                        rename_ident_in_premises(&mut saved_xs_premises, &lk, &prev_l);
                        smt_premises.extend(saved_xs_premises);
                        smt_premises.push((
                            Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Eq,
                                    left: Box::new(Expr {
                                        kind: ExprKind::Ident(lk.clone()),
                                        span: *span,
                                        id: Default::default(),
                                    }),
                                    right: Box::new(Expr {
                                        kind: ExprKind::Binary {
                                            op: BinOp::Add,
                                            left: Box::new(Expr {
                                                kind: ExprKind::Ident(prev_l.clone()),
                                                span: *span,
                                                id: Default::default(),
                                            }),
                                            right: Box::new(Expr {
                                                kind: ExprKind::Int(1),
                                                span: *span,
                                                id: Default::default(),
                                            }),
                                        },
                                        span: *span,
                                        id: Default::default(),
                                    }),
                                },
                                span: *span,
                                id: Default::default(),
                            },
                            BTreeMap::new(),
                        ));
                        let push_val_ty = self.infer_expr_type(&push_val, var_types);
                        if self.is_int_ty(&push_val_ty) && self.expr_smt_encodable(&push_val) {
                            let mut val_ren = push_val;
                            rename_ident_in_expr(&mut val_ren, &ak, &prev_ak);
                            rename_ident_in_expr(&mut val_ren, &lk, &prev_l);
                            smt_premises.push((
                                Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::Eq,
                                        left: Box::new(Expr {
                                            kind: ExprKind::Ident(ak),
                                            span: *span,
                                            id: Default::default(),
                                        }),
                                        right: Box::new(Expr {
                                            kind: ExprKind::Call {
                                                callee: Box::new(Expr {
                                                    kind: ExprKind::Ident("__smt_store".into()),
                                                    span: *span,
                                                    id: Default::default(),
                                                }),
                                                args: vec![
                                                    CallArg {
                                                        name: None,
                                                        value: Expr {
                                                            kind: ExprKind::Ident(prev_ak),
                                                            span: *span,
                                                            id: Default::default(),
                                                        },
                                                    },
                                                    CallArg {
                                                        name: None,
                                                        value: Expr {
                                                            kind: ExprKind::Ident(prev_l),
                                                            span: *span,
                                                            id: Default::default(),
                                                        },
                                                    },
                                                    CallArg {
                                                        name: None,
                                                        value: val_ren,
                                                    },
                                                ],
                                            },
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
                    if !*is_discard {
                        self.check_unused_must_use_expr(expr, &cur_fn.name, var_types, *span);
                    }
                    // Flow-sensitive continuation narrowing: if `if cond { ... return/break/continue }`
                    // has no `else`, then execution reaching the next statement guarantees `!cond`!
                    if let ExprKind::If {
                        cond,
                        then_block,
                        else_branch: None,
                    } = &expr.kind
                    {
                        if block_always_diverges(then_block) {
                            let neg = Expr {
                                kind: ExprKind::Unary {
                                    op: UnOp::Not,
                                    expr: cond.clone(),
                                },
                                span: cond.span,
                             id: Default::default() };
                            env.assume_expr(&neg, None);
                            smt_premises.push((neg, BTreeMap::new()));
                        }
                    }
                }
                Stmt::Return { value, span } => {
                    *saw_return = true;
                    if let Some(e) = value {
                        if let ExprKind::Lambda { params, ret_ty, body } = &e.kind {
                            self.check_lambda(
                                params,
                                ret_ty.as_ref(),
                                body,
                                cur_fn.ret_ty.as_ref(),
                                var_types,
                                e.span,
                            );
                        } else {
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
                        }
                        if let Some(ret_ty) = &cur_fn.ret_ty {
                            let actual_ty = self.infer_expr_type_expected(e, Some(ret_ty), var_types);
                            if !self.types_compatible(ret_ty, &actual_ty) {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: format!(
                                        "return type mismatch in `{}`: expected `{}`, found `{}`",
                                        cur_fn.name,
                                        ret_ty.display_name(),
                                        actual_ty.display_name()
                                    ),
                                    span: *span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                            self.check_expr_satisfies_type(
                                e,
                                ret_ty,
                                env,
                                smt_int_vars,
                                smt_premises,
                                &format!("return value of `{}`", cur_fn.name),
                                e.span,
                            );
                        }
                        for ens in &cur_fn.ensures {
                            self.check_ensures(cur_fn, ens, Some(e), env, smt_int_vars, smt_premises, var_types);
                        }
                    }
                    if let Some((rec, _)) = self.cur_auto_mutate_self.clone() {
                        let empty_blk = Block {
                            stmts: Vec::new(),
                            tail: None,
                            span: *span,
                        };
                        self.verify_record_invariants_after_mutate(
                            "self",
                            &rec,
                            &empty_blk,
                            env,
                            smt_int_vars,
                            smt_premises,
                            smt_premises,
                            *span,
                        );
                    }
                    if let Some(mtarget) = active_mutate.clone() {
                        if mtarget != "self" || self.cur_auto_mutate_self.is_none() {
                            if let Some(ty) = var_types.get(&mtarget).cloned() {
                                let rec_name = type_head_name(&self.resolve_base_type(&ty));
                                if let Some(rec) = self.records.get(&rec_name).cloned() {
                                    let empty_blk = Block {
                                        stmts: Vec::new(),
                                        tail: None,
                                        span: *span,
                                    };
                                    self.verify_record_invariants_after_mutate(
                                        &mtarget,
                                        &rec,
                                        &empty_blk,
                                        env,
                                        smt_int_vars,
                                        smt_premises,
                                        smt_premises,
                                        *span,
                                    );
                                }
                            }
                        }
                    }
                }
                Stmt::LetTuple {
                    names,
                    ty,
                    value,
                    is_mut,
                    span,
                } => {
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
                    let inferred = self.infer_expr_type(value, var_types);
                    let effective_ty = if let Some(t) = ty {
                        self.check_dyn_type_valid(t, *span);
                        self.check_type_bounds(t, *span);
                        if !self.types_compatible(t, &inferred) {
                            self.diagnostics.push(Diagnostic {
                                code: "E0205".into(),
                                message: format!(
                                    "type mismatch in tuple binding: expected `{}`, found `{}`",
                                    t.display_name(),
                                    inferred.display_name()
                                ),
                                span: *span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                        t.clone()
                    } else {
                        inferred
                    };
                    let base = self.resolve_base_type(&effective_ty);
                    let pre_tup_lit_snap: Option<Vec<(AbsInt, Option<(f64, f64)>, bool, Option<String>, Expr)>> =
                        if let ExprKind::Tuple(telems) = &value.kind {
                            Some(
                                telems
                                    .iter()
                                    .map(|e| {
                                        (
                                            env.eval_abs_int(e, None),
                                            env.eval_abs_float(e, None),
                                            env.eval_is_finite(e, None),
                                            expr_simple_path(e),
                                            e.clone(),
                                        )
                                    })
                                    .collect(),
                            )
                        } else {
                            None
                        };
                    let pre_tup_ident_snap: Option<(String, Vec<(AbsInt, Option<(f64, f64)>, bool)>)> =
                        if let ExprKind::Ident(src) = &value.kind {
                            if let TypeExpr::Tuple(ref te, _) = base {
                                Some((
                                    src.clone(),
                                    (0..te.len())
                                        .map(|i| {
                                            let k = format!("{}.{}", src, i);
                                            (
                                                env.get_int(&k),
                                                env.floats.get(&k).copied(),
                                                env.finite_floats.contains(&k),
                                            )
                                        })
                                        .collect(),
                                ))
                            } else {
                                None
                            }
                        } else {
                            None
                        };
                    match base {
                        TypeExpr::Tuple(elems, _) => {
                            if elems.len() != names.len() {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: format!(
                                        "tuple destructuring arity mismatch: expected {} element(s), found {}",
                                        elems.len(),
                                        names.len()
                                    ),
                                    span: *span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                            for (i, n) in names.iter().enumerate() {
                                if n == "_" {
                                    continue;
                                }
                                let ety = elems.get(i).cloned().unwrap_or_else(|| named_ty("Any"));
                                if let Some(clean_name) = unshadow_semantic_name(n) {
                                    self.push_semantic_binding_def(blk_span, clean_name.clone(), *span);
                                    if let Some(disp) = semantic_display_type(&ety) {
                                        block_scope_vars.insert(clean_name, disp);
                                    }
                                }
                                var_types.insert(n.clone(), ety.clone());
                                if *is_mut {
                                    mutable_vars.insert(n.clone());
                                } else {
                                    mutable_vars.remove(n);
                                }
                                self.assume_type_facts(n, &ety, env, smt_int_vars, smt_premises);
                                if let Some(ref snaps) = pre_tup_lit_snap
                                    && let Some((eabs, efiv, effin, ep, eexpr)) = snaps.get(i)
                                {
                                    let cur = env.get_int(n);
                                    env.set_int(
                                        n.clone(),
                                        cur.refine_interval(eabs.interval),
                                    );
                                    if let Some((lo, hi)) = *efiv {
                                        env.set_float(n.clone(), lo, hi);
                                    }
                                    if *effin {
                                        env.finite_floats.insert(n.clone());
                                    }
                                    if let Some(p) = ep
                                        && p != n
                                    {
                                        env.diffs.insert((n.clone(), p.clone()), 0);
                                        env.diffs.insert((p.clone(), n.clone()), 0);
                                    }
                                    let self_mentions = premise_mentions_target(eexpr, &BTreeMap::new(), n);
                                    if !self_mentions
                                        && (self.is_int_ty(&ety)
                                            || self.is_float_ty(&ety)
                                            || self.is_bool_ty(&ety))
                                        && self.expr_smt_encodable(eexpr)
                                    {
                                        env.assume_expr(
                                            &Self::make_bind_eq(n.clone(), eexpr.clone(), eexpr.span),
                                            None,
                                        );
                                        smt_premises.push((
                                            Self::make_bind_eq(n.clone(), eexpr.clone(), eexpr.span),
                                            BTreeMap::new(),
                                        ));
                                    }
                                } else if let Some((ref src, ref snaps)) = pre_tup_ident_snap
                                    && let Some((eabs, efiv, effin)) = snaps.get(i)
                                {
                                    let cur = env.get_int(n);
                                    env.set_int(n.clone(), cur.refine_interval(eabs.interval));
                                    if let Some((lo, hi)) = *efiv {
                                        env.set_float(n.clone(), lo, hi);
                                    }
                                    if *effin {
                                        env.finite_floats.insert(n.clone());
                                    }
                                    let src_k = format!("{}.{}", src, i);
                                    if src != n {
                                        env.diffs.insert((n.clone(), src_k.clone()), 0);
                                        env.diffs.insert((src_k.clone(), n.clone()), 0);
                                        if self.is_int_ty(&ety)
                                            || self.is_float_ty(&ety)
                                            || self.is_bool_ty(&ety)
                                        {
                                            let src_e = Expr {
                                                kind: ExprKind::TupleIndex {
                                                    target: Box::new(Expr {
                                                        kind: ExprKind::Ident(src.clone()),
                                                        span: *span,
                                                        id: Default::default(),
                                                    }),
                                                    index: i,
                                                },
                                                span: *span,
                                                id: Default::default(),
                                            };
                                            smt_premises.push((
                                                Self::make_bind_eq(n.clone(), src_e, *span),
                                                BTreeMap::new(),
                                            ));
                                        }
                                    }
                                }
                            }
                        }
                        TypeExpr::Named { ref name, .. } if name == "Any" => {
                            for n in names {
                                if n != "_" {
                                    var_types.insert(n.clone(), named_ty("Any"));
                                    if *is_mut {
                                        mutable_vars.insert(n.clone());
                                    } else {
                                        mutable_vars.remove(n);
                                    }
                                }
                            }
                        }
                        other => {
                            self.diagnostics.push(Diagnostic {
                                code: "E0205".into(),
                                message: format!(
                                    "cannot destructure non-tuple type `{}`",
                                    other.display_name()
                                ),
                                span: *span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                }
                Stmt::For {
                    label,
                    binding,
                    iter,
                    step,
                    invariants,
                    decreases,
                    body,
                    span,
                } => {
                    // 1. Check the once-evaluated `iter` (and optional `step`) expression FIRST in the pre-loop environment,
                    // BEFORE widening variables mutated by `body`, so mutations inside `iter`
                    // (e.g. `for i in { x = 1.0; 0..n } { x = y }`) are properly widened for both
                    // loop entry and post-loop exit!
                    self.check_expr(
                        iter,
                        cur_fn,
                        env,
                        smt_int_vars,
                        smt_premises,
                        var_types,
                        mutable_vars,
                        active_mutate,
                        saw_return,
                    );
                    let step_is_positive = if let Some(se) = step {
                        self.check_expr(
                            se,
                            cur_fn,
                            env,
                            smt_int_vars,
                            smt_premises,
                            var_types,
                            mutable_vars,
                            active_mutate,
                            saw_return,
                        );
                        env.eval_abs_int(se, None).interval.min > 0
                    } else {
                        true
                    };
                    if !invariants.is_empty() {
                        self.check_for_invariants_base(
                            invariants,
                            binding,
                            iter,
                            cur_fn,
                            env,
                            smt_int_vars,
                            smt_premises,
                        );
                    }
                    let iter_ty = if matches!(iter.kind, ExprKind::Range { .. }) {
                        named_ty("Range")
                    } else {
                        self.resolve_base_type(&self.infer_expr_type(iter, var_types))
                    };
                    // Pre-compute loop-body variable types including `binding` so method calls on
                    // the loop element receiver resolve `inout` arguments accurately.
                    let mut mut_scan_types = var_types.clone();
                    match (&iter_ty, binding) {
                        (TypeExpr::Named { name, .. }, ForBinding::Ident(v))
                            if name == "Range" && v != "_" =>
                        {
                            mut_scan_types.insert(v.clone(), named_ty("Int"));
                        }
                        (TypeExpr::Array { elem, .. }, ForBinding::Ident(v)) if v != "_" => {
                            mut_scan_types.insert(v.clone(), (**elem).clone());
                        }
                        (TypeExpr::Named { name, args, .. }, ForBinding::Ident(v))
                            if name == "List" && args.len() == 1 && v != "_" =>
                        {
                            mut_scan_types.insert(v.clone(), args[0].clone());
                        }
                        _ => {
                            if let Some(elem_ty) = self.resolve_iterator_elem_ty(&iter_ty) {
                                match binding {
                                    ForBinding::Ident(v) if v != "_" => {
                                        mut_scan_types.insert(v.clone(), elem_ty);
                                    }
                                    ForBinding::Tuple(names) => {
                                        if let TypeExpr::Tuple(elems, _) = self.resolve_base_type(&elem_ty) {
                                            for (i, n) in names.iter().enumerate() {
                                                if n != "_" {
                                                    if let Some(et) = elems.get(i) {
                                                        mut_scan_types.insert(n.clone(), et.clone());
                                                    }
                                                }
                                            }
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                    let mut mutated = BTreeSet::new();
                    self.collect_mutated_targets_in_block(body, &mut_scan_types, &mut mutated);
                    // Snapshot pre-loop range endpoints if `body` mutates any variable mentioned
                    // in `start` or `end` (so `i < end` never conflates entry bound with mutated `end`).
                    let range_bounds_snap: Option<(Expr, Expr, AbsInt, AbsInt)> =
                        if step_is_positive {
                        if let ExprKind::Range { start, end } = &iter.kind {
                            let start_abs = env.eval_abs_int(start, None);
                            let end_abs = env.eval_abs_int(end, None);
                            let start_mutated = mutated
                                .iter()
                                .any(|mv| premise_mentions_target(start, &BTreeMap::new(), mv));
                            let end_mutated = mutated
                                .iter()
                                .any(|mv| premise_mentions_target(end, &BTreeMap::new(), mv));
                            let eff_start = if start_mutated {
                                let lo_sym = self.fresh_internal_name("__for_lo");
                                Expr { kind: ExprKind::Ident(lo_sym), span: start.span , id: Default::default() }
                            } else {
                                (**start).clone()
                            };
                            let eff_end = if end_mutated {
                                let hi_sym = self.fresh_internal_name("__for_hi");
                                Expr { kind: ExprKind::Ident(hi_sym), span: end.span , id: Default::default() }
                            } else {
                                (**end).clone()
                            };
                            Some((eff_start, eff_end, start_abs, end_abs))
                        } else {
                            None
                        }
                        } else {
                            None
                        };
                    // Snapshot unit-step `for _ in 0..n` push-length postconditions BEFORE widening!
                    let for_push_posts: Vec<Expr> = if step.is_none()
                        && let Some((_, ref eff_end, ref start_abs, _)) = range_bounds_snap
                        && start_abs.interval.min == 0
                        && start_abs.interval.max == 0
                        && !matches!(&eff_end.kind, ExprKind::Ident(s) if s.starts_with("__for_hi_"))
                    {
                        self.synthesize_for_range_push_postconditions(body, eff_end, env, var_types, *span)
                    } else {
                        Vec::new()
                    };
                    let for_mono_len_invs = self.synthesize_monotonic_list_len_invariants(
                        None,
                        body,
                        &mutated,
                        env,
                        var_types,
                        *span,
                    );
                    // 2. Now soundly widen all targets mutated inside `body` for both loop entry and post-loop exit!
                    self.widen_mutated_targets(&mutated, env, smt_int_vars, smt_premises, var_types);
                    let mut body_env = env.clone();
                    let mut body_vars = smt_int_vars.clone();
                    let mut body_premises = smt_premises.clone();
                    for inv in &for_mono_len_invs {
                        body_env.assume_expr(inv, None);
                        body_premises.push((inv.clone(), BTreeMap::new()));
                    }
                    let mut body_types = var_types.clone();
                    let mut body_mut = mutable_vars.clone();

                    match &iter_ty {
                        TypeExpr::Named { name, .. } if name == "Range" => match binding {
                            ForBinding::Ident(v) => {
                                if v != "_" {
                                    body_types.insert(v.clone(), named_ty("Int"));
                                    body_mut.remove(v);
                                    body_vars.insert(v.clone());
                                    if let Some((eff_start, eff_end, start_abs, end_abs)) =
                                        range_bounds_snap
                                    {
                                        if let ExprKind::Ident(ref s) = eff_start.kind {
                                            if s.starts_with("__for_lo_") {
                                                body_env.set_int(s.clone(), start_abs);
                                                body_vars.insert(s.clone());
                                            }
                                        }
                                        if let ExprKind::Ident(ref s) = eff_end.kind {
                                            if s.starts_with("__for_hi_") {
                                                body_env.set_int(s.clone(), end_abs);
                                                body_vars.insert(s.clone());
                                            }
                                        }
                                        let ge = Expr {
                                            kind: ExprKind::Binary {
                                                op: BinOp::Ge,
                                                left: Box::new(Expr {
                                                    kind: ExprKind::Ident(v.clone()),
                                                    span: *span,
                                                 id: Default::default() }),
                                                right: Box::new(eff_start),
                                            },
                                            span: *span,
                                         id: Default::default() };
                                        let lt = Expr {
                                            kind: ExprKind::Binary {
                                                op: BinOp::Lt,
                                                left: Box::new(Expr {
                                                    kind: ExprKind::Ident(v.clone()),
                                                    span: *span,
                                                 id: Default::default() }),
                                                right: Box::new(eff_end),
                                            },
                                            span: *span,
                                         id: Default::default() };
                                        body_env.assume_expr(&ge, None);
                                        body_env.assume_expr(&lt, None);
                                        body_premises.push((ge, BTreeMap::new()));
                                        body_premises.push((lt, BTreeMap::new()));
                                    }
                                }
                            }
                            ForBinding::Tuple(_) => {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: "cannot destructure `Int` range item as tuple in `for` loop".into(),
                                    span: *span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        },
                        TypeExpr::Array { elem, .. } => match binding {
                            ForBinding::Ident(v) => {
                                if v != "_" {
                                    let ety: TypeExpr = (**elem).clone();
                                    body_types.insert(v.clone(), ety.clone());
                                    body_mut.remove(v);
                                    self.assume_type_facts(
                                        v,
                                        &ety,
                                        &mut body_env,
                                        &mut body_vars,
                                        &mut body_premises,
                                    );
                                }
                            }
                            ForBinding::Tuple(_) => {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: "tuple destructuring in `for` over fixed array requires tuple elements".into(),
                                    span: *span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        },
                        TypeExpr::Named { name, args, .. } if name == "List" => {
                            let elem_ty = args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                            match binding {
                                ForBinding::Ident(v) => {
                                    if v != "_" {
                                        body_types.insert(v.clone(), elem_ty.clone());
                                        body_mut.remove(v);
                                        self.assume_type_facts(
                                            v,
                                            &elem_ty,
                                            &mut body_env,
                                            &mut body_vars,
                                            &mut body_premises,
                                        );
                                    }
                                }
                                ForBinding::Tuple(names) => {
                                    let eb = self.resolve_base_type(&elem_ty);
                                    match eb {
                                        TypeExpr::Tuple(elems, _) => {
                                            if elems.len() != names.len() {
                                                self.diagnostics.push(Diagnostic {
                                                    code: "E0205".into(),
                                                    message: format!(
                                                        "for-loop tuple pattern expects {} element(s), found {}",
                                                        elems.len(),
                                                        names.len()
                                                    ),
                                                    span: *span,
                                                    notes: vec![],
                                                    counterexample: BTreeMap::new(),
                                                });
                                            }
                                            for (i, n) in names.iter().enumerate() {
                                                if n != "_" {
                                                    let ety = elems.get(i).cloned().unwrap_or_else(|| named_ty("Any"));
                                                    body_types.insert(n.clone(), ety.clone());
                                                    body_mut.remove(n);
                                                    self.assume_type_facts(
                                                        n,
                                                        &ety,
                                                        &mut body_env,
                                                        &mut body_vars,
                                                        &mut body_premises,
                                                    );
                                                }
                                            }
                                        }
                                        TypeExpr::Named { ref name, .. } if name == "Any" => {
                                            for n in names {
                                                if n != "_" {
                                                    body_types.insert(n.clone(), named_ty("Any"));
                                                    body_mut.remove(n);
                                                }
                                            }
                                        }
                                        other => {
                                            self.diagnostics.push(Diagnostic {
                                                code: "E0205".into(),
                                                message: format!(
                                                    "cannot destructure list element `{}` as tuple in `for` loop",
                                                    other.display_name()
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
                        TypeExpr::Named { name, args, .. } if name == "Map" => {
                            let k_ty = args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                            let v_ty = args.get(1).cloned().unwrap_or_else(|| named_ty("Any"));
                            match binding {
                                ForBinding::Tuple(names) if names.len() == 2 => {
                                    if names[0] != "_" {
                                        body_types.insert(names[0].clone(), k_ty.clone());
                                        body_mut.remove(&names[0]);
                                        self.assume_type_facts(
                                            &names[0],
                                            &k_ty,
                                            &mut body_env,
                                            &mut body_vars,
                                            &mut body_premises,
                                        );
                                    }
                                    if names[1] != "_" {
                                        body_types.insert(names[1].clone(), v_ty.clone());
                                        body_mut.remove(&names[1]);
                                        self.assume_type_facts(
                                            &names[1],
                                            &v_ty,
                                            &mut body_env,
                                            &mut body_vars,
                                            &mut body_premises,
                                        );
                                    }
                                }
                                ForBinding::Ident(k) => {
                                    if k != "_" {
                                        body_types.insert(k.clone(), k_ty.clone());
                                        body_mut.remove(k);
                                        self.assume_type_facts(
                                            k,
                                            &k_ty,
                                            &mut body_env,
                                            &mut body_vars,
                                            &mut body_premises,
                                        );
                                    }
                                }
                                _ => {
                                    self.diagnostics.push(Diagnostic {
                                        code: "E0205".into(),
                                        message: "`for` over `Map` expects `for (k, v) in m` or `for k in m`".into(),
                                        span: *span,
                                        notes: vec![],
                                        counterexample: BTreeMap::new(),
                                    });
                                }
                            }
                        }
                        TypeExpr::Named { name, .. } if name == "Any" => match binding {
                            ForBinding::Ident(v) => {
                                if v != "_" {
                                    body_types.insert(v.clone(), named_ty("Any"));
                                    body_mut.remove(v);
                                }
                            }
                            ForBinding::Tuple(names) => {
                                for n in names {
                                    if n != "_" {
                                        body_types.insert(n.clone(), named_ty("Any"));
                                        body_mut.remove(n);
                                    }
                                }
                            }
                        },
                        other => {
                            if let Some(elem_ty) = self.resolve_iterator_elem_ty(other) {
                                match binding {
                                    ForBinding::Ident(v) => {
                                        if v != "_" {
                                            body_types.insert(v.clone(), elem_ty.clone());
                                            body_mut.remove(v);
                                            self.assume_type_facts(
                                                v,
                                                &elem_ty,
                                                &mut body_env,
                                                &mut body_vars,
                                                &mut body_premises,
                                            );
                                        }
                                    }
                                    ForBinding::Tuple(names) => {
                                        let eb = self.resolve_base_type(&elem_ty);
                                        match eb {
                                            TypeExpr::Tuple(elems, _) => {
                                                if elems.len() != names.len() {
                                                    self.diagnostics.push(Diagnostic {
                                                        code: "E0205".into(),
                                                        message: format!(
                                                            "for-loop tuple pattern expects {} element(s), found {}",
                                                            elems.len(),
                                                            names.len()
                                                        ),
                                                        span: *span,
                                                        notes: vec![],
                                                        counterexample: BTreeMap::new(),
                                                    });
                                                }
                                                for (i, n) in names.iter().enumerate() {
                                                    if n != "_" {
                                                        let ety = elems.get(i).cloned().unwrap_or_else(|| named_ty("Any"));
                                                        body_types.insert(n.clone(), ety.clone());
                                                        body_mut.remove(n);
                                                        self.assume_type_facts(
                                                            n,
                                                            &ety,
                                                            &mut body_env,
                                                            &mut body_vars,
                                                            &mut body_premises,
                                                        );
                                                    }
                                                }
                                            }
                                            TypeExpr::Named { ref name, .. } if name == "Any" => {
                                                for n in names {
                                                    if n != "_" {
                                                        body_types.insert(n.clone(), named_ty("Any"));
                                                        body_mut.remove(n);
                                                    }
                                                }
                                            }
                                            other_el => {
                                                self.diagnostics.push(Diagnostic {
                                                    code: "E0205".into(),
                                                    message: format!(
                                                        "cannot destructure iterator item `{}` as tuple in `for` loop",
                                                        other_el.display_name()
                                                    ),
                                                    span: *span,
                                                    notes: vec![],
                                                    counterexample: BTreeMap::new(),
                                                });
                                            }
                                        }
                                    }
                                }
                            } else {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: format!(
                                        "cannot iterate over `{}` in `for` loop (expected Range, List, Map, or Iterator)",
                                        other.display_name()
                                    ),
                                    span: *span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        }
                    }
                    {
                        let mut for_scope_vars = BTreeMap::new();
                        match binding {
                            ForBinding::Ident(v) => {
                                if let Some(clean) = unshadow_semantic_name(v) {
                                    self.push_semantic_binding_def(body.span, clean.clone(), *span);
                                    if let Some(ty) = body_types.get(v) {
                                        if let Some(disp) = semantic_display_type(ty) {
                                            for_scope_vars.insert(clean, disp);
                                        }
                                    }
                                }
                            }
                            ForBinding::Tuple(names) => {
                                for n in names {
                                    if let Some(clean) = unshadow_semantic_name(n) {
                                        self.push_semantic_binding_def(body.span, clean.clone(), *span);
                                        if let Some(ty) = body_types.get(n) {
                                            if let Some(disp) = semantic_display_type(ty) {
                                                for_scope_vars.insert(clean, disp);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        self.push_semantic_scope(body.span, for_scope_vars);
                    }
                    let dec_entry_name = if !invariants.is_empty() || decreases.is_some() {
                        self.setup_for_body_contracts(
                            invariants,
                            decreases.as_deref(),
                            cur_fn,
                            &mut body_env,
                            &mut body_vars,
                            &mut body_premises,
                        )
                    } else {
                        None
                    };
                    self.loop_stack.push((label.clone(), false));
                    if let Some(btail) = self.check_block(
                        body,
                        cur_fn,
                        &mut body_env,
                        &mut body_vars,
                        &mut body_premises,
                        &mut body_types,
                        &mut body_mut,
                        active_mutate,
                        saw_return,
                    ) {
                        self.check_unused_must_use_expr(&btail, &cur_fn.name, &body_types, btail.span);
                    }
                    self.loop_stack.pop();
                    if !invariants.is_empty() || decreases.is_some() {
                        self.check_for_inductive_and_post(
                            invariants,
                            decreases.as_deref(),
                            dec_entry_name,
                            binding,
                            &iter_ty,
                            step.as_deref(),
                            body,
                            cur_fn,
                            &mut body_env,
                            &mut body_vars,
                            &mut body_premises,
                            env,
                            smt_premises,
                        );
                    }
                    for post in for_push_posts.iter().chain(for_mono_len_invs.iter()) {
                        env.assume_expr(post, None);
                        smt_premises.push((post.clone(), BTreeMap::new()));
                    }
                }
                Stmt::Defer { body, .. } => {
                    let mut d_env = env.clone();
                    let mut d_vars = smt_int_vars.clone();
                    let mut d_prem = smt_premises.clone();
                    let mut d_types = var_types.clone();
                    let mut d_mut = mutable_vars.clone();
                    let mut d_sr = false;
                    if let Some(dtail) = self.check_block(
                        body,
                        cur_fn,
                        &mut d_env,
                        &mut d_vars,
                        &mut d_prem,
                        &mut d_types,
                        &mut d_mut,
                        active_mutate,
                        &mut d_sr,
                    ) {
                        self.check_unused_must_use_expr(&dtail, &cur_fn.name, &d_types, dtail.span);
                    }
                }
                Stmt::Ghost { body, .. } => {
                    // Ghost verification block: prove assertions & invoke lemmas, propagate proved
                    // facts back into the enclosing verification environment, zero runtime footprint!
                    let prev_ghost = self.in_ghost;
                    let prev_ghost_locals = self.cur_ghost_local_vars.clone();
                    self.in_ghost = true;
                    let mut g_types = var_types.clone();
                    let mut g_mut = mutable_vars.clone();
                    let mut g_sr = false;
                    let _ = self.check_block(
                        body,
                        cur_fn,
                        env,
                        smt_int_vars,
                        smt_premises,
                        &mut g_types,
                        &mut g_mut,
                        active_mutate,
                        &mut g_sr,
                    );
                    self.in_ghost = prev_ghost;
                    self.cur_ghost_local_vars = prev_ghost_locals;
                }
                Stmt::Break { label, value, span } => {
                    let target = if let Some(lbl) = label {
                        self.loop_stack.iter().rev().find(|(l, _)| l.as_deref() == Some(lbl.as_str())).cloned()
                    } else {
                        self.loop_stack.last().cloned()
                    };
                    if let Some(v) = value {
                        self.check_expr(
                            v,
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
                    match target {
                        None => {
                            let msg = if let Some(lbl) = label {
                                format!("unknown loop label `'{}` in `break`", lbl)
                            } else {
                                "`break` used outside of a loop".into()
                            };
                            self.diagnostics.push(Diagnostic {
                                code: "E0201".into(),
                                message: msg,
                                span: *span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                        Some((_, is_val_loop)) => {
                            if value.is_some() && !is_val_loop {
                                self.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: "`break <value>` is only allowed inside a `loop { ... }` expression, not `while` or `for`".into(),
                                    span: *span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        }
                    }
                }
                Stmt::Continue { label, span } => {
                    let found = if let Some(lbl) = label {
                        self.loop_stack.iter().rev().any(|(l, _)| l.as_deref() == Some(lbl.as_str()))
                    } else {
                        !self.loop_stack.is_empty()
                    };
                    if !found {
                        let msg = if let Some(lbl) = label {
                            format!("unknown loop label `'{}` in `continue`", lbl)
                        } else {
                            "`continue` used outside of a loop".into()
                        };
                        self.diagnostics.push(Diagnostic {
                            code: "E0201".into(),
                            message: msg,
                            span: *span,
                            notes: vec![],
                            counterexample: BTreeMap::new(),
                        });
                    }
                }
            }
    }

}
