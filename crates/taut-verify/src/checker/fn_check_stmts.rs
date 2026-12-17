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
        let saved_outer_mut = self.fn_state.cur_outer_mutable_vars.clone();
        self.fn_state.cur_outer_mutable_vars = mutable_vars.clone();
        let block_entry_vars: BTreeSet<String> = var_types.keys().cloned().collect();
        let mut block_scope_vars: BTreeMap<String, String> = BTreeMap::new();
        for stmt in &blk.stmts {
            self.fn_state.cur_outer_mutable_vars = mutable_vars.clone();
            if !self.fn_state.cur_closure_mutated_vars.is_empty() {
                let cmv = self.fn_state.cur_closure_mutated_vars.clone();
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
            self.fn_state.cur_outer_mutable_vars = mutable_vars.clone();
            if !self.fn_state.cur_closure_mutated_vars.is_empty() {
                let cmv = self.fn_state.cur_closure_mutated_vars.clone();
                self.widen_mutated_targets(&cmv, env, smt_int_vars, smt_premises, var_types);
            }
            if let ExprKind::Lambda { params, ret_ty, body } = &tail.kind {
                let exp = match cur_fn.ret_ty.as_ref().map(|t| self.resolve_base_type(t)) {
                    Some(t @ TypeExpr::Fn { .. }) => Some(t),
                    _ => None,
                };
                self.check_lambda(
                    params,
                    ret_ty.as_ref(),
                    body,
                    exp.as_ref(),
                    var_types,
                    env,
                    smt_int_vars,
                    smt_premises,
                    tail.span,
                );
            } else {
                let oop_seq_snap = self.snapshot_oop_seq_mut(tail, env, smt_premises, var_types);
                let prev_defer =
                    std::mem::replace(&mut self.fn_state.cur_defer_field_inv_check, oop_seq_snap.is_some());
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
                self.finish_oop_seq_mut_stmt(
                    prev_defer,
                    oop_seq_snap,
                    tail.span,
                    active_mutate,
                    var_types,
                    env,
                    smt_int_vars,
                    smt_premises,
                );
            }
            Some((**tail).clone())
        } else {
            None
        };
        if !block_always_diverges(blk) && !self.fn_state.cur_unsealed_records.is_empty() {
            // D-65: Any invariant-bearing record declared inside this block goes out of scope here;
            // force-verify its `where` / field invariants before dropping it.
            let dying_locals: BTreeSet<String> = self
                .fn_state.cur_unsealed_records
                .keys()
                .filter(|v| !block_entry_vars.contains(v.as_str()))
                .cloned()
                .collect();
            if !dying_locals.is_empty() {
                self.seal_unsealed_records(
                    None,
                    Some(&dying_locals),
                    true,
                    env,
                    smt_int_vars,
                    smt_premises,
                    blk.span,
                );
            }
        }
        self.push_semantic_scope(blk.span, block_scope_vars);
        self.fn_state.cur_outer_mutable_vars = saved_outer_mut;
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
                    if self.fn_state.in_ghost {
                        self.fn_state.cur_ghost_local_vars.insert(name.clone());
                    }
                    let errors_before_value = self.acc.diagnostics.len();
                    let call_ret_sym = if let ExprKind::Lambda { params, ret_ty, body } = &value.kind {
                        self.check_lambda(
                            params,
                            ret_ty.as_ref(),
                            body,
                            ty.as_ref(),
                            var_types,
                            env,
                            smt_int_vars,
                            smt_premises,
                            value.span,
                        );
                        None
                    } else {
                        let oop_seq_snap = self.snapshot_oop_seq_mut(value, env, smt_premises, var_types);
                        let prev_defer = std::mem::replace(
                            &mut self.fn_state.cur_defer_field_inv_check,
                            oop_seq_snap.is_some(),
                        );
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
                        self.finish_oop_seq_mut_stmt(
                            prev_defer,
                            oop_seq_snap,
                            *span,
                            active_mutate,
                            var_types,
                            env,
                            smt_int_vars,
                            smt_premises,
                        );
                        self.fn_state.cur_call_ret_syms
                            .get(&(value.span.start, value.span.end))
                            .cloned()
                    };
                    self.check_unqualified_variant_ambiguity(value, ty.as_ref(), var_types);
                    self.apply_expected_type_to_dot_variants(
                        value,
                        ty.as_ref(),
                        env,
                        smt_int_vars,
                        smt_premises,
                        var_types,
                    );
                    // Track immutable `let r = p.raw()` bindings from refined `@distinct` types for `W0451`.
                    if !*is_mut {
                        if let ExprKind::Call { callee, args } = &value.kind
                            && args.is_empty()
                            && let ExprKind::Field { target, field } = &callee.kind
                            && field == "raw"
                        {
                            let recv_ty = self.infer_expr_type(target, var_types);
                            if self.distinct_type_info(&recv_ty).is_some()
                                && self.resolve_alias_predicate(&recv_ty).is_some()
                            {
                                self.fn_state
                                    .cur_distinct_raw_origins
                                    .insert(name.clone(), recv_ty);
                            } else {
                                self.fn_state.cur_distinct_raw_origins.remove(name);
                            }
                        } else {
                            self.fn_state.cur_distinct_raw_origins.remove(name);
                        }
                    } else {
                        self.fn_state.cur_distinct_raw_origins.remove(name);
                    }
                    let inferred = self.infer_expr_type_expected(value, ty.as_ref(), var_types);
                    self.record_hir_expr_type(value, &inferred);
                    let effective_ty = if let Some(t) = ty {
                        self.check_dyn_type_valid(t, *span);
                        self.check_type_bounds(t, *span);
                        if let TypeExpr::Named { name: tn, args: ta, .. } = self.resolve_base_type(t)
                            && tn == "Channel"
                            && let Some(elem_ty) = ta.first()
                            && matches!(&value.kind, ExprKind::Call { callee, .. } if matches!(&callee.kind, ExprKind::Field { target, field } if matches!(&target.kind, ExprKind::Ident(s) if s == "Channel") && matches!(field.as_str(), "new" | "bounded")))
                        {
                            self.check_channel_send_type(elem_ty, "Channel creation", *span);
                        }
                        if let TypeExpr::Dyn { interface, .. } = t {
                            if !self.type_implements(&inferred, interface) {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0505".into(),
                                    message: format!(
                                        "type `{}` does not implement trait `{}` required by `{}`",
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
                                self.acc.diagnostics.push(Diagnostic {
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
                        } else if !self.is_reported_dot_variant_expr(value)
                            && !self.types_compatible(t, &inferred)
                        {
                            self.acc.diagnostics.push(Diagnostic {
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
                        } else {
                            self.check_fn_arg_liskov_subsumption(
                                value,
                                t,
                                var_types,
                                &format!("binding `{}`", name),
                                *span,
                            );
                        }
                        self.check_expr_satisfies_type(
                            value,
                            t,
                            env,
                            smt_int_vars,
                            smt_premises,
                            var_types,
                            &format!("binding `{}`", name),
                            *span,
                        );
                        t.clone()
                    } else {
                        inferred
                    };

                    if self.acc.diagnostics.len() == errors_before_value && crate::gpu_graph::has_kernel_attr(&cur_fn.attrs) {
                        self.check_kernel_precision(cur_fn, &effective_ty, *span);
                    }

                    if call_ret_sym.is_some() {
                        self.fn_state.cur_call_ret_syms
                            .remove(&(value.span.start, value.span.end));
                    }

                    // Discard binding `let _ = expr`: never declare `_` (reserved SMT-LIB2 keyword!).
                    // Call postconditions were already instantiated ONCE with a fresh isolated
                    // `__call_ret_*` symbol inside `check_expr(value)` -> `apply_call_postconditions`.
                    if name == "_" {
                        let _ = call_ret_sym;
                        return;
                    }

                    if self.smt.collect_semantic {
                        if let Some(clean_name) = unshadow_semantic_name(name) {
                            self.push_semantic_binding_def(blk_span, clean_name.clone(), *span);
                            if let Some(disp) = semantic_display_type(&effective_ty) {
                                self.acc.semantic_local_types
                                    .insert(SemanticIndex::span_key(span.file_id, span.start), disp.clone());
                                block_scope_vars.insert(clean_name, disp);
                            }
                        } else if let Some(disp) = semantic_display_type(&effective_ty) {
                            self.acc.semantic_local_types
                                .insert(SemanticIndex::span_key(span.file_id, span.start), disp);
                        }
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
                    let pre_abs = if self.fn_state.in_wrapping { AbsInt::unbounded() } else if let Some(ref fk) = let_else_rec_field_src { env.get_int(fk) } else { self.eval_checked_expr_abs_int(value, env) };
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
                    // Soundness guard (R3 #8): skip field equalities/snapshots when the field or any
                    // sibling field may mutate a referenced mutable local (e.g. `Pair { a = x, b = bump(x) }`).
                    let pre_reclit_fields: Option<Vec<(String, TypeExpr, AbsInt, Option<(f64, f64)>, bool, Option<ScalarKind>, Option<(String, AbsInt, Vec<(String, String)>)>, Expr, bool)>> =
                        if let Some((rname, fields)) = self.unwrap_record_lit_or_update(value, var_types) {
                            let rec_decl = self.defs.records.get(&rname).cloned();
                            let mut snap = Vec::with_capacity(fields.len());
                            for (fidx, (fname, fexpr)) in fields.iter().enumerate() {
                                let fty = rec_decl
                                    .as_ref()
                                    .and_then(|r| r.fields.iter().find(|f| f.name == *fname))
                                    .map(|f| f.ty.clone())
                                    .unwrap_or_else(|| self.infer_expr_type(fexpr, var_types));
                                let fsk = self.float_scalar_of_ty(&fty);
                                let field_has_mut = self.expr_may_have_mutation(fexpr, var_types);
                                let earlier_mutates = fields[..fidx]
                                    .iter()
                                    .any(|(_, e)| self.expr_may_have_mutation(e, var_types));
                                let later_mutates = fields[fidx + 1..]
                                    .iter()
                                    .any(|(_, e)| self.expr_may_have_mutation(e, var_types));
                                let mentions_mut = expr_mentions_any_ident(fexpr, mutable_vars);
                                let stale_pre_snap = field_has_mut || (earlier_mutates && mentions_mut);
                                let safe_for_eq = !field_has_mut && !((earlier_mutates || later_mutates) && mentions_mut);
                                let fabs = if stale_pre_snap {
                                    AbsInt::unbounded()
                                } else {
                                    self.eval_checked_expr_abs_int(fexpr, env)
                                };
                                let fiv = if stale_pre_snap {
                                    None
                                } else {
                                    env.eval_abs_float_with_prec(fexpr, None, fsk)
                                };
                                let ffin = if stale_pre_snap {
                                    false
                                } else {
                                    env.eval_is_finite_with_prec(fexpr, None, fsk)
                                };
                                let fp_info = if safe_for_eq {
                                    expr_simple_path(fexpr).map(|fp| {
                                        let src_lk = format!("__len__{}", fp.replace('.', "__"));
                                        let labs = env.get_int(&src_lk);
                                        let prods = env.product_lbs.get(&src_lk).cloned().unwrap_or_default();
                                        (fp, labs, prods)
                                    })
                                } else {
                                    None
                                };
                                snap.push((fname.clone(), fty, fabs, fiv, ffin, fsk, fp_info, fexpr.clone(), safe_for_eq));
                            }
                            Some(snap)
                        } else {
                            None
                        };
                    let pre_ident_rec_fields: Option<(String, Vec<(String, TypeExpr, AbsInt, Option<(f64, f64)>, bool, Option<ScalarKind>)>)> =
                        if let ExprKind::Ident(src) = &value.kind {
                            if let TypeExpr::Named { name: rname, .. } = self.resolve_base_type(&effective_ty) {
                                self.defs.records.get(&rname).map(|rec| {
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
                        let prev_int_kind = self.fn_state.cur_int_var_kinds.remove(name);
                        self.fn_state.cur_elem_int_kinds.remove(name);
                        self.fn_state.cur_uint64_vars.remove(name);
                        self.fn_state.cur_float_sorts.remove(name);
                        self.fn_state.cur_bool_vars.remove(name);
                        self.fn_state.cur_var_type_names.remove(name);
                        smt_int_vars.remove(name);
                        let dot_pfx = format!("{}.", name);
                        self.fn_state.cur_int_var_kinds.retain(|k, _| !k.starts_with(&dot_pfx));
                        self.fn_state.cur_elem_int_kinds.retain(|k, _| !k.starts_with(&dot_pfx));
                        self.fn_state.cur_uint64_vars.retain(|k| !k.starts_with(&dot_pfx));
                        self.fn_state.cur_float_sorts.retain(|k, _| !k.starts_with(&dot_pfx));
                        self.fn_state.cur_bool_vars.retain(|k| !k.starts_with(&dot_pfx));
                        self.fn_state.cur_var_type_names.retain(|k, _| !k.starts_with(&dot_pfx));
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
                                    self.fn_state.cur_float_sorts.insert(prev_name.clone(), fsort);
                                } else if self.is_bool_ty(ot) {
                                    self.fn_state.cur_bool_vars.insert(prev_name.clone());
                                } else {
                                    smt_int_vars.insert(prev_name.clone());
                                    if let Some(sk) = prev_int_kind
                                        .or_else(|| self.scalar_kind_of_ty(ot).filter(|s| s.is_int()))
                                    {
                                        self.fn_state.cur_int_var_kinds.insert(prev_name.clone(), sk);
                                        if sk == ScalarKind::U64 {
                                            self.fn_state.cur_uint64_vars.insert(prev_name.clone());
                                        }
                                    }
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
                    } else if name != "_" {
                        self.clear_var_and_field_kinds(name);
                    }

                    // Resolve intrinsic nominal-type constructor BEFORE inserting `name` into `var_types`
                    // so user-defined `impl T { fn new/from(...) }` overrides (and local variable shadows)
                    // never inject a false `name == arg` equality into L0/SMT.
                    let resolved_distinct_ctor = if let ExprKind::Call { callee, args } = &value.kind
                        && let ExprKind::Field { target, field } = &callee.kind
                        && args.len() == 1
                    {
                        self.resolve_distinct_ctor_target(target, field, var_types)
                            .map(|(ta, _, _)| ta)
                    } else {
                        None
                    };
                    var_types.insert(name.clone(), effective_ty.clone());
                    if *is_mut {
                        mutable_vars.insert(name.clone());
                    } else {
                        mutable_vars.remove(name);
                    }
                    self.assume_type_facts(name, &effective_ty, env, smt_int_vars, smt_premises);

                    // Propagate concrete RecordLit fields or copied Ident record fields into `env` & `smt_premises`!
                    bind_bytestr_let_facts(name, value, env, smt_int_vars, smt_premises);
                    self.bind_distinct_let_facts(
                        name,
                        value,
                        &effective_ty,
                        resolved_distinct_ctor.as_ref(),
                        env,
                        smt_int_vars,
                        smt_premises,
                    );
                    if let Some(fields_snap) = pre_reclit_fields {
                        for (fname, fty, fabs, fiv, ffin, fsk, fp_info, fexpr, safe_for_eq) in fields_snap {
                            let fkey = format!("{}.{}", name, fname);
                            env.set_int(fkey.clone(), fabs);
                            if let Some(fsort) = self.float_sort_of_ty(&fty) {
                                self.fn_state.cur_float_sorts.insert(fkey.clone(), fsort);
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
                                self.fn_state.cur_bool_vars.insert(fkey.clone());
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
                                    let is_int_seq = match self.resolve_base_type(&fty) {
                                        TypeExpr::Named { name: tn, args: ta, .. } if tn == "List" => {
                                            ta.first().is_some_and(|e| self.is_int_ty(e))
                                        }
                                        TypeExpr::Named { name: tn, .. } if tn == "Bytes" => true,
                                        TypeExpr::Array { elem, .. } => self.is_int_ty(&elem),
                                        _ => false,
                                    };
                                    if is_int_seq {
                                        let dst_ak = format!("__arr__{}__{}", name, fname);
                                        let src_ak = format!("__arr__{}", fp.replace('.', "__"));
                                        smt_premises.push((
                                            Expr {
                                                kind: ExprKind::Binary {
                                                    op: BinOp::Eq,
                                                    left: Box::new(Expr { kind: ExprKind::Ident(dst_ak), span: fexpr.span, id: Default::default() }),
                                                    right: Box::new(Expr { kind: ExprKind::Ident(src_ak), span: fexpr.span, id: Default::default() }),
                                                },
                                                span: fexpr.span,
                                                id: Default::default(),
                                            },
                                            BTreeMap::new(),
                                        ));
                                    }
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
                                if allow_smt_bind_eq && safe_for_eq && elems.len() <= 16 {
                                    for (ei, ee) in elems.iter().enumerate() {
                                        let ety = self.infer_expr_type(ee, var_types);
                                        if self.is_int_ty(&ety) && self.expr_smt_encodable(ee) {
                                            let sel = Expr {
                                                kind: ExprKind::Index {
                                                    target: Box::new(Expr {
                                                        kind: ExprKind::Field {
                                                            target: Box::new(Expr {
                                                                kind: ExprKind::Ident(name.clone()),
                                                                span: ee.span,
                                                                id: Default::default(),
                                                            }),
                                                            field: fname.clone(),
                                                        },
                                                        span: ee.span,
                                                        id: Default::default(),
                                                    }),
                                                    index: Box::new(Expr {
                                                        kind: ExprKind::Int(ei as i64),
                                                        span: ee.span,
                                                        id: Default::default(),
                                                    }),
                                                },
                                                span: ee.span,
                                                id: Default::default(),
                                            };
                                            smt_premises.push((
                                                Expr {
                                                    kind: ExprKind::Binary {
                                                        op: BinOp::Eq,
                                                        left: Box::new(sel),
                                                        right: Box::new(ee.clone()),
                                                    },
                                                    span: ee.span,
                                                    id: Default::default(),
                                                },
                                                BTreeMap::new(),
                                            ));
                                        }
                                    }
                                }
                            }
                            if allow_smt_bind_eq
                                && safe_for_eq
                                && (self.is_int_ty(&fty)
                                    || self.is_float_ty(&fty)
                                    || self.is_bool_ty(&fty)
                                    || self.ghost_view_sort_of_ty(&fty).is_some())
                                && self.expr_smt_encodable(&fexpr)
                            {
                                if let Some(gvs) = self.ghost_view_sort_of_ty(&fty) {
                                    self.fn_state.cur_ghost_view_sorts.insert(fkey.clone(), gvs);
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
                            let eabs = self.eval_checked_expr_abs_int(eexpr, env);
                            env.set_int(tkey.clone(), eabs);
                            if let Some(fsort) = self.float_sort_of_ty(&ety) {
                                self.fn_state.cur_float_sorts.insert(tkey.clone(), fsort);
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
                                self.fn_state.cur_bool_vars.insert(tkey.clone());
                            } else if self.is_int_ty(&ety) {
                                smt_int_vars.insert(tkey.clone());
                            }
                            if let Some(esk) = self.container_elem_scalar_kind(&ety) {
                                self.fn_state.cur_elem_int_kinds.insert(tkey.clone(), esk);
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
                                self.fn_state.cur_float_sorts.insert(dst_k.clone(), fsort);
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
                                self.fn_state.cur_bool_vars.insert(dst_k.clone());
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

                    // Preserve newly assumed refined type facts (including wide UInt64 [0, u64::MAX]) when `pre_abs` returns Top!
                    let existing = env.get_int(name);
                    let refined = existing.meet_preserving_wide(pre_abs);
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
                    if !self.fn_state.in_wrapping
                        && self.is_repr_int_ty(&effective_ty)
                        && !expr_mentions_ident(value, name)
                    {
                        let lin_rhs = env.distinct_ctor_arg(value).unwrap_or(value);
                        let bind_eq = Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Eq,
                                left: Box::new(Expr {
                                    kind: ExprKind::Ident(name.clone()),
                                    span: *span,
                                 id: Default::default() }),
                                right: Box::new(lin_rhs.clone()),
                            },
                            span: *span,
                         id: Default::default() };
                        env.assume_expr(&bind_eq, None);
                    }
                    if name != "_"
                        && let Some(sk) = self
                            .scalar_kind_of_ty(&effective_ty)
                            .filter(|sk| sk.is_int())
                    {
                        env.int_kinds.insert(name.clone(), sk);
                        self.fn_state.cur_int_var_kinds.insert(name.clone(), sk);
                    }
                    if let Some(fsort) = self.float_sort_of_ty(&effective_ty) {
                        self.fn_state.cur_float_sorts.insert(name.clone(), fsort);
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
                        self.fn_state.cur_bool_vars.insert(name.clone());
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
                    if self.is_repr_int_ty(&effective_ty) {
                        smt_int_vars.insert(name.clone());
                        let rhs_smt_expr = env.distinct_ctor_arg(&rhs_for_smt).unwrap_or(&rhs_for_smt);
                        if allow_smt_bind_eq && self.expr_smt_encodable(rhs_smt_expr) {
                            let rhs_smt = self.wrap_smt_rhs(rhs_smt_expr, *span);
                            let eq = Expr { kind: ExprKind::Binary { op: BinOp::Eq, left: Box::new(Expr { kind: ExprKind::Ident(name.clone()), span: *span, id: Default::default() }), right: Box::new(rhs_smt) }, span: *span, id: Default::default() };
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
                        self.fn_state.cur_ghost_view_sorts.insert(name.clone(), gvs);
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
                        let cond_folded = self.fold_comptime_type_exprs_for_proof(cond, var_types);
                        if self.fn_state.in_ghost || cur_fn.is_ghost {
                            self.check_predicate_obligation(
                                &cond_folded,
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
                        env.assume_expr(&cond_folded, None);
                        env.assume_float_expr(&cond_folded, None);
                        smt_premises.push((cond_folded, BTreeMap::new()));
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
                Stmt::Phase { target, body, span } => {
                    if !var_types.contains_key(target) {
                        self.acc.diagnostics.push(Diagnostic {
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
                    self.check_stmt_while(
                        label,
                        cond,
                        invariants,
                        decreases,
                        body,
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
                Stmt::Expr { expr, is_discard, span } => {
                    // Snapshot pre-call length & array premises for OOP sequence/Bytes mutations
                    // (`xs.push`, `arena.ops.push`, `b.push_u*`, `b.write_u*`, `b.set`) so straight-line
                    // & loop mutations advance `__len__`/`__arr__` with exact frame preservation!
                    let oop_seq_snap = self.snapshot_oop_seq_mut(expr, env, smt_premises, var_types);
                    let prev_defer = std::mem::replace(&mut self.fn_state.cur_defer_field_inv_check, oop_seq_snap.is_some());
                    self.check_expr(expr, cur_fn, env, smt_int_vars, smt_premises, var_types, mutable_vars, active_mutate, saw_return);
                    self.finish_oop_seq_mut_stmt(prev_defer, oop_seq_snap, *span, active_mutate, var_types, env, smt_int_vars, smt_premises);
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
                                env,
                                smt_int_vars,
                                smt_premises,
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
                            self.check_unqualified_variant_ambiguity(e, Some(ret_ty), var_types);
                            self.apply_expected_type_to_dot_variants(
                                e,
                                Some(ret_ty),
                                env,
                                smt_int_vars,
                                smt_premises,
                                var_types,
                            );
                            let actual_ty = self.infer_expr_type_expected(e, Some(ret_ty), var_types);
                            self.record_hir_expr_type(e, &actual_ty);
                            if !self.is_reported_dot_variant_expr(e)
                                && !self.types_compatible(ret_ty, &actual_ty)
                            {
                                self.acc.diagnostics.push(Diagnostic {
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
                                var_types,
                                &format!("return value of `{}`", cur_fn.name),
                                e.span,
                            );
                        }
                        if !self.fn_state.cur_fn_handled_by_lean {
                            let diag_before_ret_ens = self.acc.diagnostics.len();
                            for ens in &cur_fn.ensures {
                                self.check_ensures(cur_fn, ens, Some(e), env, smt_int_vars, smt_premises, var_types);
                            }
                            if self.fn_state.cur_fn_lean_fallback_active
                                && self.acc.diagnostics.len() > diag_before_ret_ens
                            {
                                let drained: Vec<_> =
                                    self.acc.diagnostics.drain(diag_before_ret_ens..).collect();
                                self.fn_state.cur_fn_early_return_ensures_diags.extend(drained);
                            }
                        }
                    } else {
                        let non_unit_ret = cur_fn.ret_ty.as_ref().filter(|rt| {
                            !matches!(
                                self.resolve_base_type(rt),
                                TypeExpr::Named { name, .. } if name == "Unit" || name == "Any"
                            )
                        });
                        if let Some(ret_ty) = non_unit_ret {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0205".into(),
                                message: format!(
                                    "return type mismatch in `{}`: expected `{}`, found `Unit`",
                                    cur_fn.name,
                                    ret_ty.display_name(),
                                ),
                                span: *span,
                                notes: vec![
                                    "provide a return value matching the function signature".into(),
                                ],
                                counterexample: BTreeMap::new(),
                            });
                        } else if !self.fn_state.cur_fn_handled_by_lean {
                            let diag_before_ret_ens = self.acc.diagnostics.len();
                            for ens in &cur_fn.ensures {
                                self.check_ensures(cur_fn, ens, None, env, smt_int_vars, smt_premises, var_types);
                            }
                            if self.fn_state.cur_fn_lean_fallback_active
                                && self.acc.diagnostics.len() > diag_before_ret_ens
                            {
                                let drained: Vec<_> =
                                    self.acc.diagnostics.drain(diag_before_ret_ens..).collect();
                                self.fn_state.cur_fn_early_return_ensures_diags.extend(drained);
                            }
                        }
                    }
                    // D-65: Verify all unsealed invariant-bearing records before returning!
                    self.seal_unsealed_records(
                        None,
                        None,
                        false,
                        env,
                        smt_int_vars,
                        smt_premises,
                        *span,
                    );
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
                        if let TypeExpr::Named { name: tn, args: ta, .. } = self.resolve_base_type(t)
                            && tn == "Channel"
                            && let Some(elem_ty) = ta.first()
                            && matches!(&value.kind, ExprKind::Call { callee, .. } if matches!(&callee.kind, ExprKind::Field { target, field } if matches!(&target.kind, ExprKind::Ident(s) if s == "Channel") && matches!(field.as_str(), "new" | "bounded")))
                        {
                            self.check_channel_send_type(elem_ty, "Channel creation", *span);
                        }
                        if !self.types_compatible(t, &inferred) {
                            self.acc.diagnostics.push(Diagnostic {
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
                                            self.eval_checked_expr_abs_int(e, env),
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
                                self.acc.diagnostics.push(Diagnostic {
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
                            self.acc.diagnostics.push(Diagnostic {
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
                Stmt::LetRecord {
                    ty,
                    fields,
                    has_rest: _,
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
                    self.check_unsealed_record_escape(
                        value,
                        active_mutate,
                        var_types,
                        env,
                        smt_int_vars,
                        smt_premises,
                        "record destructuring",
                        value.span,
                    );
                    self.check_dyn_type_valid(ty, *span);
                    self.check_type_bounds(ty, *span);
                    let inferred = self.infer_expr_type_expected(value, Some(ty), var_types);
                    let resolved_pat = self.resolve_base_type(ty);
                    let resolved_inf = self.resolve_base_type(&inferred);
                    if value.id.is_valid() {
                        self.fn_state
                            .cur_let_record_rhs_tys
                            .insert(value.id, resolved_inf.clone());
                    }
                    // Allow omitting generic type args on the LHS pattern (`let Pair { a, b } = p`)
                    // when `value`'s inferred type is an instantiation of the same record.
                    let (rec_name, rec_args) = match (&resolved_pat, &resolved_inf) {
                        (
                            TypeExpr::Named { name: pn, args: pa, .. },
                            TypeExpr::Named { name: inf_n, args: inf_a, .. },
                        ) if pa.is_empty()
                            && !inf_a.is_empty()
                            && (pn == inf_n
                                || pn.rsplit('.').next() == inf_n.rsplit('.').next()) =>
                        {
                            (pn.clone(), inf_a.clone())
                        }
                        (TypeExpr::Named { name: pn, args: pa, .. }, _) => (pn.clone(), pa.clone()),
                        _ => (resolved_pat.display_name(), Vec::new()),
                    };
                    let effective_pat_ty = TypeExpr::Named {
                        name: rec_name.clone(),
                        args: rec_args.clone(),
                        version: None,
                        span: *span,
                    };
                    if !self.types_compatible(&effective_pat_ty, &inferred) {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0205".into(),
                            message: format!(
                                "type mismatch in record destructuring: expected `{}`, found `{}`",
                                effective_pat_ty.display_name(),
                                inferred.display_name()
                            ),
                            span: *span,
                            notes: vec![],
                            counterexample: BTreeMap::new(),
                        });
                    }
                    let rec_opt = self.defs.records.get(&rec_name).cloned().or_else(|| {
                        let short = rec_name.rsplit('.').next().unwrap_or(&rec_name);
                        self.defs.records.get(short).cloned()
                    });
                    if let Some(rec) = rec_opt {
                        let mut tp_subst: BTreeMap<String, TypeExpr> = BTreeMap::new();
                        for (tp, arg) in rec.type_params.iter().zip(rec_args.iter()) {
                            tp_subst.insert(tp.clone(), arg.clone());
                        }
                        // D-63 encapsulation guard on `@linear` records: outside the defining package,
                        // destructuring a `@linear` record that contains ANY package-private field is
                        // forbidden (even if omitted via `..`), preventing capability token drops.
                        let is_lin_rec =
                            rec.is_linear || self.defs.linear_records.contains(&rec.name);
                        if is_lin_rec
                            && !self.same_package(self.fn_state.cur_file_id, rec.span.file_id)
                        {
                            for fdecl in &rec.fields {
                                if !fdecl.is_pub
                                    && !fields.iter().any(|(fnm, _, _)| fnm == &fdecl.name)
                                {
                                    self.check_record_field_visible(&rec, fdecl, *span);
                                }
                            }
                        }
                        let mut seen_fields: BTreeSet<&str> = BTreeSet::new();
                        let src_ident = match &value.kind {
                            ExprKind::Ident(s) => Some(s.clone()),
                            _ => None,
                        };
                        let all_bound_names: BTreeSet<String> = fields
                            .iter()
                            .filter(|(_, b, _)| b != "_")
                            .map(|(_, b, _)| b.clone())
                            .collect();
                        // Soundness guard: only propagate record-literal field equalities/intervals
                        // when neither the field expression itself nor any subsequent field in the
                        // literal can mutate locals (`inout`/calls/blocks) or be shadowed by bindings.
                        let rec_lit_fields: Option<BTreeMap<String, Expr>> =
                            if let ExprKind::RecordLit { fields: lfs, .. } = &value.kind {
                                let mut safe_map = BTreeMap::new();
                                for (idx, (fnm, fe)) in lfs.iter().enumerate() {
                                    let fe_pure = !self.expr_may_have_mutation(fe, var_types);
                                    let later_mutates = lfs[idx + 1..]
                                        .iter()
                                        .any(|(_, later)| self.expr_may_have_mutation(later, var_types));
                                    let mentions_mut =
                                        expr_mentions_any_ident(fe, mutable_vars);
                                    let mentions_bound =
                                        expr_mentions_any_ident(fe, &all_bound_names);
                                    if fe_pure
                                        && !mentions_bound
                                        && !(later_mutates && mentions_mut)
                                    {
                                        safe_map.insert(fnm.clone(), fe.clone());
                                    }
                                }
                                Some(safe_map)
                            } else {
                                None
                            };
                        for (fname, bname, fspan) in fields {
                            if !seen_fields.insert(fname.as_str()) {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0204".into(),
                                    message: format!(
                                        "duplicate field `{}` in record destructuring of `{}`",
                                        fname, rec.name
                                    ),
                                    span: *fspan,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                                continue;
                            }
                            let Some(fdecl) = rec.fields.iter().find(|f| f.name == *fname) else {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0204".into(),
                                    message: format!(
                                        "record `{}` has no field `{}`",
                                        rec.name, fname
                                    ),
                                    span: *fspan,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(),
                                });
                                continue;
                            };
                            // D-63: Enforce package-private visibility on every destructured field.
                            self.check_record_field_visible(&rec, fdecl, *fspan);
                            if bname == "_" {
                                continue;
                            }
                            if self.fn_state.in_ghost {
                                self.fn_state.cur_ghost_local_vars.insert(bname.clone());
                            }
                            let fty = if tp_subst.is_empty() {
                                fdecl.ty.clone()
                            } else {
                                subst_type_expr(&fdecl.ty, &tp_subst)
                            };
                            if let Some(clean_name) = unshadow_semantic_name(bname) {
                                self.push_semantic_binding_def(blk_span, clean_name.clone(), *fspan);
                                if let Some(disp) = semantic_display_type(&fty) {
                                    block_scope_vars.insert(clean_name, disp);
                                }
                            }
                            var_types.insert(bname.clone(), fty.clone());
                            if *is_mut {
                                mutable_vars.insert(bname.clone());
                            } else {
                                mutable_vars.remove(bname);
                            }
                            self.assume_type_facts(bname, &fty, env, smt_int_vars, smt_premises);
                            if let Some(ref fpred) = fdecl.predicate {
                                let mut sub_map = BTreeMap::new();
                                sub_map.insert(
                                    "self".to_string(),
                                    Expr {
                                        kind: ExprKind::Ident(bname.clone()),
                                        span: *fspan,
                                        id: Default::default(),
                                    },
                                );
                                let p_sub = substitute_expr_idents_with_non_callable(
                                    fpred,
                                    &sub_map,
                                    &BTreeSet::new(),
                                );
                                env.assume_expr(&p_sub, None);
                                if self.expr_smt_encodable(&p_sub) {
                                    smt_premises.push((p_sub, BTreeMap::new()));
                                }
                            }
                            if let Some(ref lit_map) = rec_lit_fields
                                && let Some(fe) = lit_map.get(fname)
                            {
                                let fabs = self.eval_checked_expr_abs_int(fe, env);
                                let cur = env.get_int(bname);
                                env.set_int(bname.clone(), cur.refine_interval(fabs.interval));
                                if !premise_mentions_target(fe, &BTreeMap::new(), bname)
                                    && (self.is_int_ty(&fty)
                                        || self.is_float_ty(&fty)
                                        || self.is_bool_ty(&fty))
                                    && self.expr_smt_encodable(fe)
                                {
                                    let eq_e = Self::make_bind_eq(bname.clone(), fe.clone(), *fspan);
                                    env.assume_expr(&eq_e, None);
                                    smt_premises.push((eq_e, BTreeMap::new()));
                                }
                            } else if let Some(ref src) = src_ident
                                && src != bname
                            {
                                let field_key = format!("{}.{}", src, fname);
                                let fabs = env.get_int(&field_key);
                                let cur = env.get_int(bname);
                                env.set_int(bname.clone(), cur.refine_interval(fabs.interval));
                                if let Some((lo, hi)) = env.floats.get(&field_key).copied() {
                                    env.set_float(bname.clone(), lo, hi);
                                }
                                if env.finite_floats.contains(&field_key) {
                                    env.finite_floats.insert(bname.clone());
                                }
                                env.diffs.insert((bname.clone(), field_key.clone()), 0);
                                env.diffs.insert((field_key.clone(), bname.clone()), 0);
                                if self.is_int_ty(&fty)
                                    || self.is_float_ty(&fty)
                                    || self.is_bool_ty(&fty)
                                {
                                    let fe = Expr {
                                        kind: ExprKind::Field {
                                            target: Box::new(Expr {
                                                kind: ExprKind::Ident(src.clone()),
                                                span: *fspan,
                                                id: Default::default(),
                                            }),
                                            field: fname.clone(),
                                        },
                                        span: *fspan,
                                        id: Default::default(),
                                    };
                                    let eq_e = Self::make_bind_eq(bname.clone(), fe, *fspan);
                                    env.assume_expr(&eq_e, None);
                                    smt_premises.push((eq_e, BTreeMap::new()));
                                }
                            }
                        }
                    } else {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0205".into(),
                            message: format!(
                                "cannot destructure unknown record type `{}`",
                                effective_pat_ty.display_name()
                            ),
                            span: *span,
                            notes: vec![],
                            counterexample: BTreeMap::new(),
                        });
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
                    self.check_stmt_for(
                        label,
                        binding,
                        iter,
                        step,
                        invariants,
                        decreases,
                        body,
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
                Stmt::Ghost { body, proof_steps, .. } => {
                    if proof_steps.is_none() {
                        // Ghost verification block: prove assertions & invoke lemmas, propagate proved
                        // facts back into the enclosing verification environment, zero runtime footprint!
                        let prev_ghost = self.fn_state.in_ghost;
                        let prev_ghost_locals = self.fn_state.cur_ghost_local_vars.clone();
                        let prev_smt_revealed = self.fn_state.cur_revealed_fns.clone();
                        let prev_l0_revealed = env.revealed_fns.clone();
                        self.fn_state.in_ghost = true;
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
                        self.fn_state.in_ghost = prev_ghost;
                        self.fn_state.cur_ghost_local_vars = prev_ghost_locals;
                        self.fn_state.cur_revealed_fns = prev_smt_revealed;
                        env.revealed_fns = prev_l0_revealed;
                    }
                }
                Stmt::Break { label, value, span } => {
                    let target = if let Some(lbl) = label {
                        self.fn_state.loop_stack.iter().rev().find(|(l, _)| l.as_deref() == Some(lbl.as_str())).cloned()
                    } else {
                        self.fn_state.loop_stack.last().cloned()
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
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0201".into(),
                                message: msg,
                                span: *span,
                                notes: vec![],
                                counterexample: BTreeMap::new(),
                            });
                        }
                        Some((_, is_val_loop)) => {
                            if value.is_some() && !is_val_loop {
                                self.acc.diagnostics.push(Diagnostic {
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
                        self.fn_state.loop_stack.iter().rev().any(|(l, _)| l.as_deref() == Some(lbl.as_str()))
                    } else {
                        !self.fn_state.loop_stack.is_empty()
                    };
                    if !found {
                        let msg = if let Some(lbl) = label {
                            format!("unknown loop label `'{}` in `continue`", lbl)
                        } else {
                            "`continue` used outside of a loop".into()
                        };
                        self.acc.diagnostics.push(Diagnostic {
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

    /// Conservatively returns `true` if `expr` may mutate any local variable or perform impure
    /// side effects (failing closed for unknown / `inout` / impure calls, blocks, or control flow),
    /// while recognizing statically pure calls (pure fns with no `inout` params, ghost collection
    /// constructors/methods, enum/bitfield/distinct constructors, and synthesized `.raw()`/`.tag()`).
    fn expr_may_have_mutation(&self, expr: &Expr, var_types: &BTreeMap<String, TypeExpr>) -> bool {
        match &expr.kind {
            ExprKind::Call { callee, args } => {
                if args
                    .iter()
                    .any(|a| self.expr_may_have_mutation(&a.value, var_types))
                {
                    return true;
                }
                match &callee.kind {
                    ExprKind::Ident(fname) => {
                        if var_types.contains_key(fname) {
                            return true;
                        }
                        if self.smt.adt_registry.lookup_variant(fname).is_some()
                            || matches!(
                                fname.as_str(),
                                "len"
                                    | "abs"
                                    | "min"
                                    | "max"
                                    | "bytes_len"
                                    | "bytes_get"
                                    | "bytes_read_u16_le"
                                    | "bytes_read_u16_be"
                                    | "bytes_read_u32_le"
                                    | "bytes_read_u32_be"
                                    | "bytes_read_u64_le"
                                    | "bytes_read_u64_be"
                            )
                        {
                            return false;
                        }
                        if let Some(ovs) = self.defs.fn_overloads.get(fname) {
                            return !(!ovs.is_empty()
                                && ovs.iter().all(|f| {
                                    (f.is_pure || self.defs.inferred_pure_fns.contains(&f.name))
                                        && f.params.iter().all(|p| !p.is_inout)
                                }));
                        }
                        if let Some(f) = self.defs.all_fns.get(fname) {
                            return !((f.is_pure || self.defs.inferred_pure_fns.contains(&f.name))
                                && f.params.iter().all(|p| !p.is_inout));
                        }
                        if let Some(f) = self.defs.pure_fns.get(fname) {
                            return !f.params.iter().all(|p| !p.is_inout);
                        }
                        true
                    }
                    ExprKind::Field { target, field } => {
                        if self.expr_may_have_mutation(target, var_types) {
                            return true;
                        }
                        let is_gv_ctor = field == "empty"
                            && args.is_empty()
                            && match &target.kind {
                                ExprKind::Ident(n) => matches!(
                                    n.as_str(),
                                    "GhostSeq" | "GhostMap" | "GhostSet" | "GhostMultiset"
                                ),
                                ExprKind::GenericInst { expr, .. } => matches!(
                                    &expr.kind,
                                    ExprKind::Ident(n)
                                        if matches!(
                                            n.as_str(),
                                            "GhostSeq" | "GhostMap" | "GhostSet" | "GhostMultiset"
                                        )
                                ),
                                _ => false,
                            };
                        if is_gv_ctor {
                            return false;
                        }
                        if let ExprKind::Ident(ename) = &target.kind
                            && !var_types.contains_key(ename)
                            && self.smt.adt_registry.lookup_qualified(ename, field).is_some()
                        {
                            return false;
                        }
                        if field == "from_raw"
                            && args.len() == 1
                            && matches!(&target.kind, ExprKind::Ident(tn) if !var_types.contains_key(tn) && self.defs.bitfields.contains_key(tn))
                        {
                            return false;
                        }
                        if matches!(field.as_str(), "from" | "new")
                            && args.len() == 1
                            && self
                                .resolve_distinct_ctor_target(target, field, var_types)
                                .is_some()
                        {
                            return false;
                        }
                        let target_ty = self.infer_expr_type(target, var_types);
                        if self.ghost_view_sort_of_ty(&target_ty).is_some()
                            && matches!(
                                (field.as_str(), args.len()),
                                ("len" | "is_empty", 0)
                                    | (
                                        "push"
                                            | "get"
                                            | "concat"
                                            | "remove"
                                            | "contains"
                                            | "union"
                                            | "intersect"
                                            | "subset"
                                            | "count",
                                        1
                                    )
                                    | ("set" | "slice", 2)
                                    | ("insert", 1 | 2)
                            )
                        {
                            return false;
                        }
                        if args.is_empty() && field == "raw" {
                            if let TypeExpr::Named { name, .. } = &target_ty
                                && self
                                    .defs
                                    .type_aliases
                                    .get(name)
                                    .is_some_and(|ta| ta.is_distinct)
                                && !self
                                    .defs
                                    .inherent_methods
                                    .contains_key(&(name.clone(), "raw".to_string()))
                                && !self
                                    .defs
                                    .impl_methods
                                    .contains_key(&(name.clone(), "raw".to_string()))
                            {
                                return false;
                            }
                        }
                        if args.is_empty() && field == "tag" {
                            if let TypeExpr::Named { name, .. } = self.resolve_base_type(&target_ty)
                                && self.defs.enums.get(&name).is_some_and(|ed| {
                                    ed.variants.iter().all(|v| v.fields.is_empty())
                                })
                                && !self
                                    .defs
                                    .inherent_methods
                                    .contains_key(&(name.clone(), "tag".to_string()))
                                && !self
                                    .defs
                                    .impl_methods
                                    .contains_key(&(name.clone(), "tag".to_string()))
                            {
                                return false;
                            }
                        }
                        if matches!(field.as_str(), "len" | "byte_len" | "is_empty")
                            && args.is_empty()
                            && matches!(
                                self.resolve_base_type(&target_ty),
                                TypeExpr::Named { name, .. }
                                    if matches!(
                                        name.as_str(),
                                        "List" | "Bytes" | "Text" | "Map" | "Set" | "Slice" | "Array"
                                    )
                            )
                        {
                            return false;
                        }
                        let recv_type_name = match self.resolve_base_type(&target_ty) {
                            TypeExpr::Named { name, .. } => Some(name),
                            _ => match &target.kind {
                                ExprKind::Ident(n) if !var_types.contains_key(n) => Some(n.clone()),
                                _ => None,
                            },
                        };
                        if let Some(tname) = recv_type_name
                            && !self
                                .defs
                                .impl_methods
                                .contains_key(&(tname.clone(), field.clone()))
                            && let Some(ms) = self
                                .defs
                                .inherent_methods
                                .get(&(tname.clone(), field.clone()))
                            && !ms.is_empty()
                            && ms.iter().all(|m| {
                                let key = format!("{}::{}", tname, m.name);
                                (m.is_pure || self.defs.inferred_pure_fns.contains(&key))
                                    && m.params.iter().all(|p| !p.is_inout)
                            })
                        {
                            return false;
                        }
                        true
                    }
                    _ => true,
                }
            }
            ExprKind::Block(_)
            | ExprKind::Unsafe(_)
            | ExprKind::Wrapping(_)
            | ExprKind::Await(_)
            | ExprKind::Try(_)
            | ExprKind::Match { .. } => true,
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                self.expr_may_have_mutation(cond, var_types)
                    || !then_block.stmts.is_empty()
                    || then_block
                        .tail
                        .as_deref()
                        .is_some_and(|e| self.expr_may_have_mutation(e, var_types))
                    || else_branch
                        .as_deref()
                        .is_some_and(|e| self.expr_may_have_mutation(e, var_types))
            }
            ExprKind::Binary { left, right, .. } => {
                self.expr_may_have_mutation(left, var_types)
                    || self.expr_may_have_mutation(right, var_types)
            }
            ExprKind::Unary { expr: e, .. }
            | ExprKind::Cast { expr: e, .. }
            | ExprKind::TryCast { expr: e, .. }
            | ExprKind::MatchPred { scrutinee: e, .. }
            | ExprKind::Field { target: e, .. }
            | ExprKind::TupleIndex { target: e, .. }
            | ExprKind::GenericInst { expr: e, .. }
            | ExprKind::ArrayRepeat { value: e, .. } => self.expr_may_have_mutation(e, var_types),
            ExprKind::Index { target, index } => {
                self.expr_may_have_mutation(target, var_types)
                    || self.expr_may_have_mutation(index, var_types)
            }
            ExprKind::Range { start, end } => {
                self.expr_may_have_mutation(start, var_types)
                    || self.expr_may_have_mutation(end, var_types)
            }
            ExprKind::Tuple(es) | ExprKind::List(es) => {
                es.iter().any(|e| self.expr_may_have_mutation(e, var_types))
            }
            ExprKind::RecordLit { fields, .. } => fields
                .iter()
                .any(|(_, e)| self.expr_may_have_mutation(e, var_types)),
            ExprKind::RecordUpdate { base, fields, .. } => {
                self.expr_may_have_mutation(base, var_types)
                    || fields
                        .iter()
                        .any(|(_, e)| self.expr_may_have_mutation(e, var_types))
            }
            _ => false,
        }
    }
}

/// Returns `true` if `expr` references any identifier in `names`.
fn expr_mentions_any_ident(expr: &Expr, names: &BTreeSet<String>) -> bool {
    if names.is_empty() {
        return false;
    }
    match &expr.kind {
        ExprKind::Ident(s) => names.contains(s),
        ExprKind::Binary { left, right, .. } => {
            expr_mentions_any_ident(left, names) || expr_mentions_any_ident(right, names)
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::MatchPred { scrutinee: e, .. }
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::GenericInst { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Await(e)
        | ExprKind::Old(e)
        | ExprKind::ArrayRepeat { value: e, .. } => expr_mentions_any_ident(e, names),
        ExprKind::Index { target, index } => {
            expr_mentions_any_ident(target, names) || expr_mentions_any_ident(index, names)
        }
        ExprKind::Range { start, end } => {
            expr_mentions_any_ident(start, names) || expr_mentions_any_ident(end, names)
        }
        ExprKind::Call { callee, args } => {
            expr_mentions_any_ident(callee, names)
                || args.iter().any(|a| expr_mentions_any_ident(&a.value, names))
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => {
            es.iter().any(|e| expr_mentions_any_ident(e, names))
        }
        ExprKind::RecordLit { fields, .. } => {
            fields.iter().any(|(_, e)| expr_mentions_any_ident(e, names))
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            expr_mentions_any_ident(base, names)
                || fields.iter().any(|(_, e)| expr_mentions_any_ident(e, names))
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            expr_mentions_any_ident(cond, names)
                || then_block.tail.as_deref().is_some_and(|t| expr_mentions_any_ident(t, names))
                || else_branch.as_deref().is_some_and(|e| expr_mentions_any_ident(e, names))
        }
        _ => false,
    }
}
