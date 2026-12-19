use super::*;

impl CheckerCtx {
    pub(super) fn check_fn(&mut self, f: &FnDecl) {
        let diag_start = self.acc.diagnostics.len();
        let proof_start = self.acc.proofs.len();
        let warn_start = self.acc.warnings.len();
        let kw_start = self.acc.kernel_witnesses.len();
        let farkas_start = self.acc.farkas_kernel_audited;
        let named = graph_calls::named_graph_calls(f, |op| self.defs.all_fns.get(op)
            .is_some_and(|d|d.is_pure && d.params.iter().all(|p|!p.is_inout)));
        if f.is_evolution_lens_fn() {
            return;
        }
        // Layer-3 `proof fn` / pure tactic-body functions are verified by the zero-dep De Bruijn LCF
        // kernel pass in `check_program_with_options` (gated behind `import std.proof`).
        // Ordinary runtime functions that merely embed an inline `proof { ... }` statement MUST NOT
        // skip normal verification or be erased!
        let is_layer3_proof_fn = f.attrs.iter().any(|a| a.name == "proof.fn")
            || purity_ghost::body_is_pure_tactic_proof(&f.body);
        if is_layer3_proof_fn {
            return;
        }
        let f = named.as_ref().unwrap_or(f);
        let prev_tp = self.fn_state.cur_type_params.clone();
        let prev_bounds = self.fn_state.cur_type_param_bounds.clone();
        let prev_unsafe = self.fn_state.in_unsafe;
        let prev_ghost = self.fn_state.in_ghost;
        let prev_wrapping = self.fn_state.in_wrapping;
        let prev_revealed = std::mem::take(&mut self.fn_state.cur_revealed_fns);
        let prev_gv_sorts = std::mem::take(&mut self.fn_state.cur_ghost_view_sorts);
        let prev_floats = std::mem::take(&mut self.fn_state.cur_float_sorts);
        let prev_bools = std::mem::take(&mut self.fn_state.cur_bool_vars);
        let prev_uint64s = std::mem::take(&mut self.fn_state.cur_uint64_vars);
        let prev_int_kinds = std::mem::take(&mut self.fn_state.cur_int_var_kinds);
        let prev_elem_int_kinds = std::mem::take(&mut self.fn_state.cur_elem_int_kinds);
        let prev_array_elem_sorts = std::mem::take(&mut self.fn_state.cur_array_elem_sorts);
        let prev_map_vars = std::mem::take(&mut self.fn_state.cur_map_vars);
        let prev_non_refl = std::mem::take(&mut self.fn_state.cur_non_reflexive_eq_vars);
        let prev_shadowed_consts = std::mem::take(&mut self.fn_state.cur_shadowed_consts);
        let prev_used_idents = std::mem::take(&mut self.fn_state.cur_used_idents);
        let prev_call_ret_syms = std::mem::take(&mut self.fn_state.cur_call_ret_syms);
        let prev_obligation_ordinals = std::mem::take(&mut self.fn_state.cur_obligation_ordinals);
        let prev_abstract_call_spans = std::mem::take(&mut self.fn_state.cur_abstract_call_spans);
        let prev_abstract_vars = std::mem::take(&mut self.fn_state.cur_abstract_vars);
        let prev_old_roots = std::mem::take(&mut self.fn_state.cur_old_roots);
        let prev_immutable_vars = std::mem::take(&mut self.fn_state.cur_immutable_vars);
        let prev_old_arr_vars = std::mem::take(&mut self.fn_state.cur_old_arr_vars);
        let prev_uses_list_view = self.fn_state.cur_uses_list_view;
        self.fn_state.cur_uses_list_view = fn_uses_list_view(f);
        let prev_resolved_calls = std::mem::take(&mut self.fn_state.cur_resolved_calls);
        let prev_outer_mutable_vars = std::mem::take(&mut self.fn_state.cur_outer_mutable_vars);
        let prev_closure_mutated_vars = std::mem::take(&mut self.fn_state.cur_closure_mutated_vars);
        let prev_file_id = self.fn_state.cur_file_id;
        let prev_ssa_counter = self.fn_state.ssa_counter;
        let prev_fn_name = self.fn_state.cur_fn_name.replace(f.name.clone());
        let prev_fn_span = self.fn_state.cur_fn_span.replace(f.span);
        let prev_adt_vars = std::mem::take(&mut self.fn_state.cur_adt_vars);
        let prev_var_type_names = std::mem::take(&mut self.fn_state.cur_var_type_names);
        let prev_adt_subterms = std::mem::take(&mut self.fn_state.cur_adt_subterms);
        let prev_fn_decreases = std::mem::take(&mut self.fn_state.cur_fn_decreases);
        let prev_expr_abs_ints = std::mem::take(&mut self.fn_state.expr_abs_ints);
        let prev_expr_types = std::mem::take(&mut self.fn_state.cur_expr_types);
        let prev_pending_dots = std::mem::take(&mut self.fn_state.cur_pending_dot_variants);
        let prev_reported_dots = std::mem::take(&mut self.fn_state.cur_reported_dot_variants);
        let prev_spacer_snapshots = std::mem::take(&mut self.fn_state.spacer_loop_snapshots);
        self.fn_state.ssa_counter = 0;
        self.fn_state.in_unsafe = f.is_unsafe;
        self.fn_state.in_ghost = f.is_ghost;
        self.fn_state.in_wrapping = false;
        if f.span.file_id != 0 {
            self.fn_state.cur_file_id = f.span.file_id;
        }
        for tp in &f.type_params {
            self.fn_state.cur_type_params.insert(tp.clone());
        }
        for (k, v) in &f.type_param_bounds {
            self.fn_state.cur_type_param_bounds.insert(k.clone(), v.clone());
        }
        for p in &f.params {
            self.check_type_bounds(&p.ty, p.span);
        }
        if let Some(rt) = &f.ret_ty {
            self.check_type_bounds(rt, f.span);
        }
        if let Some(mt_attr) = f
            .attrs
            .iter()
            .find(|a| matches!(a.name.as_str(), "codegen.musttail" | "musttail"))
        {
            fn block_contains_defer(b: &Block) -> bool {
                b.stmts.iter().any(|s| match s {
                    Stmt::Defer { .. } => true,
                    Stmt::While { body, .. }
                    | Stmt::For { body, .. }
                   
                    | Stmt::Phase { body, .. } => block_contains_defer(body),
                    Stmt::Expr { expr, .. } | Stmt::Let { value: expr, .. } => {
                        expr_contains_defer(expr)
                    }
                    _ => false,
                }) || b.tail.as_deref().is_some_and(expr_contains_defer)
            }
            fn expr_contains_defer(e: &Expr) -> bool {
                match &e.kind {
                    ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => block_contains_defer(b),
                    ExprKind::If { then_block, else_branch, .. } => {
                        block_contains_defer(then_block)
                            || else_branch.as_deref().is_some_and(expr_contains_defer)
                    }
                    ExprKind::Match { arms, .. } => {
                        arms.iter().any(|a| expr_contains_defer(&a.body))
                    }
                    _ => false,
                }
            }
            if f.is_async {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0218".into(),
                    message: format!(
                        "`@codegen.musttail` cannot be applied to `async fn {}`",
                        f.name
                    ),
                    span: mt_attr.span,
                    notes: vec!["async state machines cannot perform guaranteed `musttail` frame replacement".into()],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
            if block_contains_defer(&f.body) {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0218".into(),
                    message: format!(
                        "`@codegen.musttail` cannot be applied to `{}` because its body contains `defer`",
                        f.name
                    ),
                    span: mt_attr.span,
                    notes: vec!["`defer` cleanup blocks must run after the tail expression, preventing `musttail`".into()],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
        }

        // Pre-populate `cur_used_idents` BEFORE creating ANY verifier-synthesized symbols
        // (`old__*`, `__len__*`, `__arr__*`, `__up_*`, `__uc_*`, `__sh_*`, `__ssa_*`, `__call_ret_*`)!
        for p in &f.params {
            self.fn_state.cur_used_idents.insert(p.name.clone());
            if let Some(pred) = &p.predicate {
                collect_all_idents_expr(pred, &mut self.fn_state.cur_used_idents);
            }
        }
        for cname in self.defs.consts.keys() {
            self.fn_state.cur_used_idents.insert(cname.clone());
        }
        for (tp, pred) in &f.type_param_where {
            self.fn_state.cur_used_idents.insert(tp.clone());
            collect_all_idents_expr(pred, &mut self.fn_state.cur_used_idents);
        }
        for req in &f.requires {
            collect_all_idents_expr(req, &mut self.fn_state.cur_used_idents);
        }
        for ens in &f.ensures {
            collect_all_idents_expr(ens, &mut self.fn_state.cur_used_idents);
        }
        for dec in &f.decreases {
            collect_all_idents_expr(dec, &mut self.fn_state.cur_used_idents);
        }
        collect_all_idents_block(&f.body, &mut self.fn_state.cur_used_idents);

        let mut rec_cycle_fns: BTreeSet<String> = BTreeSet::new();
        if let Some(&cid) = self.defs.recursive_sccs.get(&f.name) {
            for (fnm, &c) in self.defs.recursive_sccs.iter() {
                if c == cid {
                    rec_cycle_fns.insert(fnm.clone());
                }
            }
        }
        let mut env = L0Env {
            pure_fns: self.defs.pure_fns.clone(),
            pure_fn_overloads: self.defs.pure_fn_overloads.clone(),
            type_aliases: self.defs.type_aliases.clone(),
            overridden_distinct_ctors: self.defs.overridden_distinct_ctors.clone(),
            rec_cycle_fns,
            ptr_width_bits: self.defs.ptr_width_bits,
            ..Default::default()
        };
        let mut smt_premises: Vec<(Expr, BTreeMap<String, String>)> = Vec::new();
        let mut smt_int_vars: BTreeSet<String> = BTreeSet::new();
        let mut var_types: BTreeMap<String, TypeExpr> = BTreeMap::new();
        let mut mutable_vars: BTreeSet<String> = BTreeSet::new();
        let raw_param_names: BTreeSet<String> = f.params.iter().map(|p| p.name.clone()).collect();

        // Canonicalize user parameters and constants whose names collide with verifier-reserved
        // namespaces (`result` or any name containing `__`, e.g. `old__x`, `__len__xs`, `p__f`,
        // `__sh_x_0`). Keep receiver `"self"` intact so method `self` resolution is preserved.
        let mut canon_map: BTreeMap<String, String> = BTreeMap::new();
        for p in &f.params {
            if p.name != "self" && (p.name == "result" || p.name.contains("__")) {
                let fresh = self.fresh_internal_name("__up");
                canon_map.insert(p.name.clone(), fresh);
            }
        }
        let const_entries: Vec<(String, ConstDecl, Option<i64>, Option<f64>)> = self
            .defs.consts
            .iter()
            .map(|(k, (c, iv, fv))| (k.clone(), c.clone(), *iv, *fv))
            .collect();
        for (cname, cdecl, iv, fv) in const_entries {
            let def_pkg = self
                .defs.file_packages
                .get(cdecl.span.file_id as usize)
                .copied()
                .unwrap_or(0);
            let reachable = self.is_symbol_visible_quiet(&cname, cdecl.span.file_id, Span::default())
                || self
                    .defs.file_visibility
                    .get(self.fn_state.cur_file_id as usize)
                    .is_some_and(|vis| vis.qualified_spans.values().any(|pkgs| pkgs.contains(&def_pkg)));
            if !reachable {
                continue;
            }
            if raw_param_names.contains(&cname) {
                self.fn_state.cur_shadowed_consts.insert(cname);
                continue;
            }
            let trusted_embed_dir_fact = if self.defs.duplicate_const_names.contains(&cname) {
                None
            } else {
                self.defs.embedded_dir_consts.get(&cname).and_then(|meta| {
                    if cdecl.attrs.iter().any(|a| a.name == "embed")
                        && meta.file_id == cdecl.span.file_id
                        && meta.span_start == cdecl.span.start
                        && meta.span_end == cdecl.span.end
                    {
                        Some((meta.dir_id, meta.entry_count))
                    } else {
                        None
                    }
                })
            };
            let eff_cname = if cname == "result" || cname.contains("__") {
                self.fn_state.cur_shadowed_consts.insert(cname.clone());
                let fresh = self.fresh_internal_name("__uc");
                canon_map.insert(cname, fresh.clone());
                fresh
            } else {
                cname
            };
            let was_canonicalized = eff_cname.starts_with("__uc_");
            var_types.insert(eff_cname.clone(), cdecl.ty.clone());
            if cdecl.is_mutable_static() {
                if self.is_int_ty(&cdecl.ty) {
                    smt_int_vars.insert(eff_cname.clone());
                    if let TypeExpr::Named { name: tname, .. } = self.resolve_repr_type(&cdecl.ty)
                        && let Some(sk) = self.target_scalar_kind(&tname)
                        && sk.is_int()
                    {
                        env.int_kinds.insert(eff_cname.clone(), sk);
                        self.fn_state.cur_int_var_kinds.insert(eff_cname.clone(), sk);
                    }
                } else if self.is_float_ty(&cdecl.ty) {
                    let fsort = self
                        .float_sort_of_ty(&cdecl.ty)
                        .unwrap_or(crate::smt::SmtSort::Float64);
                    self.fn_state.cur_float_sorts.insert(eff_cname.clone(), fsort);
                } else if self.is_bool_ty(&cdecl.ty) {
                    self.fn_state.cur_bool_vars.insert(eff_cname.clone());
                }
                continue;
            }
            if let Some(n) = iv {
                env.set_int(&eff_cname, AbsInt::exact(n as i128));
                if let TypeExpr::Named { name: tname, .. } = self.resolve_repr_type(&cdecl.ty)
                    && let Some(sk) = self.target_scalar_kind(&tname)
                    && sk.is_int()
                {
                    env.int_kinds.insert(eff_cname.clone(), sk);
                    self.fn_state.cur_int_var_kinds.insert(eff_cname.clone(), sk);
                }
                smt_int_vars.insert(eff_cname.clone());
                smt_premises.push((
                    Self::make_bind_eq(
                        eff_cname.clone(),
                        Expr { kind: ExprKind::Int(n), span: cdecl.span , id: Default::default() },
                        cdecl.span,
                    ),
                    BTreeMap::new(),
                ));
            }
            if let Some(x) = fv {
                env.set_float(&eff_cname, x, x);
                if let Some(sk) = self.float_scalar_of_ty(&cdecl.ty) {
                    env.float_precisions.insert(eff_cname.clone(), sk);
                }
                let fsort = self
                    .float_sort_of_ty(&cdecl.ty)
                    .unwrap_or(crate::smt::SmtSort::Float64);
                self.fn_state.cur_float_sorts.insert(eff_cname.clone(), fsort);
                if was_canonicalized {
                    smt_premises.push((
                        Self::make_bind_eq(
                            eff_cname.clone(),
                            Expr { kind: ExprKind::Float(x), span: cdecl.span , id: Default::default() },
                            cdecl.span,
                        ),
                        BTreeMap::new(),
                    ));
                }
            }
            if self.is_bool_ty(&cdecl.ty) {
                self.fn_state.cur_bool_vars.insert(eff_cname.clone());
                if was_canonicalized {
                    if let ExprKind::Bool(b) = cdecl.value.kind {
                        env.bools.insert(eff_cname.clone(), b);
                        smt_premises.push((
                            Self::make_bind_eq(
                                eff_cname.clone(),
                                Expr { kind: ExprKind::Bool(b), span: cdecl.span , id: Default::default() },
                                cdecl.span,
                            ),
                            BTreeMap::new(),
                        ));
                    }
                }
            }
            if matches!(self.resolve_base_type(&cdecl.ty), TypeExpr::Array { .. }) {
                let arr_ty = self.resolve_base_type(&cdecl.ty);
                self.assume_type_facts(
                    &eff_cname,
                    &arr_ty,
                    &mut env,
                    &mut smt_int_vars,
                    &mut smt_premises,
                );
            }
            let resolved_bytestr = {
                let mut cur_val = &cdecl.value;
                let mut seen_c: BTreeSet<&str> = BTreeSet::new();
                for _ in 0..8 {
                    if matches!(&cur_val.kind, ExprKind::ByteStr(_)) {
                        break;
                    }
                    if let ExprKind::Ident(next_name) = &cur_val.kind
                        && !self.defs.duplicate_const_names.contains(next_name)
                        && seen_c.insert(next_name.as_str())
                        && let Some((next_c, _, _)) = self.defs.consts.get(next_name)
                        && !next_c.is_mutable_static()
                    {
                        cur_val = &next_c.value;
                        continue;
                    }
                    break;
                }
                if matches!(&cur_val.kind, ExprKind::ByteStr(_)) {
                    Some(cur_val)
                } else {
                    None
                }
            };
            if let Some(bs_expr) = resolved_bytestr {
                bind_bytestr_let_facts(
                    &eff_cname,
                    bs_expr,
                    &mut env,
                    &mut smt_int_vars,
                    &mut smt_premises,
                );
            }
            // Seed trusted resolver-produced `@embed("dir/")` facts (`dir_id`, `entry_count`)
            // exclusively from `Program.embedded_dir_consts` (never scraping user-authored contracts).
            if let Some((dir_id, cnt)) = trusted_embed_dir_fact {
                env.set_int(&eff_cname, AbsInt::exact(dir_id as i128));
                smt_int_vars.insert(eff_cname.clone());
                smt_premises.push((
                    Self::make_bind_eq(
                        eff_cname.clone(),
                        Expr {
                            kind: ExprKind::Int(dir_id),
                            span: cdecl.span,
                            id: Default::default(),
                        },
                        cdecl.span,
                    ),
                    BTreeMap::new(),
                ));
                for key in [format!("{}.len", eff_cname), format!("__len__{}", eff_cname)] {
                    env.set_int(key.clone(), AbsInt::exact(cnt as i128));
                    smt_int_vars.insert(key.clone());
                    smt_premises.push((
                        Self::make_bind_eq(
                            key,
                            Expr {
                                kind: ExprKind::Int(cnt),
                                span: cdecl.span,
                                id: Default::default(),
                            },
                            cdecl.span,
                        ),
                        BTreeMap::new(),
                    ));
                }
            }
        }

        let mut f_canon = f.clone();
        if !canon_map.is_empty() {
            let empty_scope = BTreeSet::new();
            let mut pred_canon = canon_map.clone();
            pred_canon.remove("self");
            for p in &mut f_canon.params {
                if let Some(new_name) = canon_map.get(&p.name) {
                    p.name = new_name.clone();
                }
                if let Some(pred) = &mut p.predicate {
                    *pred = self.alpha_rename_expr_with_init(
                        pred,
                        &empty_scope,
                        &pred_canon,
                        &pred_canon,
                    );
                }
            }
            for req in &mut f_canon.requires {
                *req = self.alpha_rename_expr_with_init(
                    req,
                    &empty_scope,
                    &canon_map,
                    &canon_map,
                );
            }
            for dec in &mut f_canon.decreases {
                *dec = self.alpha_rename_expr_with_init(
                    dec,
                    &empty_scope,
                    &canon_map,
                    &canon_map,
                );
            }
            // In `ensures`, `result` ALWAYS denotes the function's return value, NEVER a parameter/const!
            let mut ens_canon = canon_map.clone();
            ens_canon.remove("result");
            if !ens_canon.is_empty() {
                for ens in &mut f_canon.ensures {
                    *ens = self.alpha_rename_expr_with_init(
                        ens,
                        &empty_scope,
                        &ens_canon,
                        &ens_canon,
                    );
                }
            }
        }
        let param_names: BTreeSet<String> = f_canon.params.iter().map(|p| p.name.clone()).collect();
        collect_lambda_mutated_vars_block(&f_canon.body, &mut self.fn_state.cur_closure_mutated_vars);

        // 0b. Validate parameter default expressions in isolated const-only scope (no param/local capture)
        for (tp, pred) in &f.type_param_where {
            smt_int_vars.insert(tp.clone());
            var_types.entry(tp.clone()).or_insert_with(|| named_ty("Int"));
            env.assume_expr(pred, Some(tp));
            let mut subst = BTreeMap::new();
            subst.insert("self".into(), tp.clone());
            smt_premises.push((pred.clone(), subst));
        }
        for p in &f_canon.params {
            if let Some(def) = &p.default {
                if p.is_inout {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0202".into(),
                        message: format!(
                            "`inout` parameter `{}` of `{}` cannot have a default value",
                            p.name, f.name
                        ),
                        span: def.span,
                        notes: vec![],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                } else {
                    let mut def_env = env.clone();
                    let mut def_smt_vars = smt_int_vars.clone();
                    let mut def_smt_premises = smt_premises.clone();
                    let def_var_types = var_types.clone();
                    let def_mut = BTreeSet::new();
                    let mut def_ret = false;
                    self.check_expr(
                        def,
                        &f_canon,
                        &mut def_env,
                        &mut def_smt_vars,
                        &mut def_smt_premises,
                        &def_var_types,
                        &def_mut,
                        &None,
                        &mut def_ret,
                    );
                    self.apply_expected_type_to_dot_variants(
                        def,
                        Some(&p.ty),
                        &def_env,
                        &def_smt_vars,
                        &def_smt_premises,
                        &def_var_types,
                    );
                    let def_ty = self.infer_expr_type_expected(def, Some(&p.ty), &def_var_types);
                    if !self.is_reported_dot_variant_expr(def)
                        && !self.types_compatible(&p.ty, &def_ty)
                    {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0205".into(),
                            message: format!(
                                "default value for parameter `{}` of `{}`: expected `{}`, found `{}`",
                                p.name,
                                f.name,
                                p.ty.display_name(),
                                def_ty.display_name()
                            ),
                            span: def.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    } else {
                        self.record_dyn_coercion_use(&p.ty, &def_ty, def.span);
                    }
                    self.check_expr_satisfies_type(
                        def,
                        &p.ty,
                        &def_env,
                        &def_smt_vars,
                        &def_smt_premises,
                        &def_var_types,
                        &format!("default value for parameter `{}` of `{}`", p.name, f.name),
                        def.span,
                    );
                }
            }
        }

        // 1. Register parameters, mutability, dyn object-safety, refinements, `old(...)` snapshots & record invariants
        {
            let fn_scope_span = Span {
                file_id: f.span.file_id,
                start: f.span.start,
                end: f.body.span.end.max(f.span.end),
                line: f.span.line,
                col: f.span.col,
            };
            let mut fn_param_scope = BTreeMap::new();
            for p in &f.params {
                if let Some(clean_name) = unshadow_semantic_name(&p.name) {
                    if let Some(disp) = semantic_display_type(&p.effective_type()) {
                        fn_param_scope.insert(clean_name.clone(), disp);
                    }
                    self.push_semantic_binding_def(fn_scope_span, clean_name, p.span);
                }
            }
            self.push_semantic_scope(fn_scope_span, fn_param_scope);
        }
        let (fn_has_old, fn_has_old_array) = Self::scan_fn_old_usage(&f_canon);
        for p in &f_canon.params {
            let eff_ty = p.effective_type();
            self.check_dyn_type_valid(&eff_ty, p.span);
            var_types.insert(p.name.clone(), eff_ty.clone());
            if p.is_inout {
                mutable_vars.insert(p.name.clone());
                self.fn_state.cur_old_roots.insert(p.name.clone());
            } else {
                self.fn_state.cur_immutable_vars.insert(p.name.clone());
            }
            self.assume_type_facts(
                &p.name,
                &eff_ty,
                &mut env,
                &mut smt_int_vars,
                &mut smt_premises,
            );
            if let Some(pred) = &p.predicate {
                env.assume_expr(pred, Some(&p.name));
                if self.is_float_ty(&p.ty) {
                    env.assume_float_expr(pred, Some(&p.name));
                }
                let mut subst = BTreeMap::new();
                subst.insert("self".into(), p.name.clone());
                smt_premises.push((pred.clone(), subst));
            }
            // Snapshot entry state `old__p`, `old__p__field`, `__len__old__*`, and (when indexed)
            // `__arr__old__*` for `inout` parameters so `ensures` / `assert` can prove general pure
            // `old(...)` expressions (`D-78` Phase 3A.3).
            if p.is_inout {
                self.seed_inout_old_snapshots(
                    &p.name,
                    &p.name,
                    &eff_ty,
                    p.span,
                    0,
                    fn_has_old,
                    fn_has_old_array,
                    &mut env,
                    &mut smt_int_vars,
                    &mut smt_premises,
                );
            }
        }
        if !self.fn_state.cur_type_param_bounds.is_empty() {
            self.assume_generic_binary_trait_laws(
                &f_canon.params,
                &mut env,
                &mut smt_int_vars,
                &mut smt_premises,
            );
        }
        if let Some(rt) = &f_canon.ret_ty {
            self.check_dyn_type_valid(rt, f_canon.span);
        }

        // 2. Assume function `requires` (spec identifier resolution already enforced by `resolve::resolve_program`)
        //    and run S1 Automatic Precondition Vacuity Check (never opt-outable for contradictory `requires`).
        let is_checkfree = f.attrs.iter().any(|a| a.name == "verify.checkfree");
        let has_preconditions = !f_canon.requires.is_empty()
            || f_canon.params.iter().any(|p| p.predicate.is_some())
            || !f_canon.type_param_where.is_empty();
        let mut vacuous_reason: Option<String> = None;
        fn collect_and_conjuncts<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
            if let ExprKind::Binary {
                op: BinOp::And,
                left,
                right,
            } = &e.kind
            {
                collect_and_conjuncts(left, out);
                collect_and_conjuncts(right, out);
            } else {
                out.push(e);
            }
        }
        for req in &f_canon.requires {
            let folded = self.fold_comptime_type_exprs_for_proof(req, &var_types);
            let mut conjuncts = Vec::new();
            collect_and_conjuncts(&folded, &mut conjuncts);
            for c in conjuncts {
                if vacuous_reason.is_none() {
                    if matches!(c.kind, ExprKind::Bool(false)) {
                        vacuous_reason = Some("precondition evaluates to `false`".into());
                    } else if let L0Result::Disproved(reason) = env.check_predicate(c, None) {
                        vacuous_reason = Some(reason);
                    }
                }
                env.assume_expr(c, None);
                env.assume_float_expr(c, None);
            }
            push_smt_premise_conjuncts(&mut smt_premises, folded, BTreeMap::new(), false);
        }
        if vacuous_reason.is_none() {
            vacuous_reason = env.has_contradiction();
        }
        if vacuous_reason.is_none()
            && has_preconditions
            && (!f_canon.ensures.is_empty() || is_checkfree || !f_canon.requires.is_empty())
        {
            let mut vq = self.new_smt_query();
            self.declare_query_vars(&mut vq, &smt_int_vars);
            for (p, s) in &smt_premises {
                let _ = vq.add_premise_expr(p, s);
            }
            if vq.check_premises_unsat() {
                vacuous_reason = Some(
                    "SMT solver proved the conjunction of `requires` and parameter `where` predicates is unsatisfiable (UNSAT)"
                        .into(),
                );
            }
        }
        let vacuous_preconditions = vacuous_reason.is_some();
        if let Some(reason) = vacuous_reason {
            let vac_span = f
                .requires
                .first()
                .map(|r| r.span)
                .or_else(|| f.params.iter().find_map(|p| p.predicate.as_ref().map(|e| e.span)))
                .unwrap_or(f.span);
            if !f_canon.ensures.is_empty() || is_checkfree {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0460".into(),
                    message: format!(
                        "vacuous preconditions on `{}`: `requires` + parameter `where` predicates are contradictory (UNSAT), which would make postconditions vacuously true",
                        f.name
                    ),
                    span: vac_span,
                    notes: vec![
                        reason,
                        "fix contradictory `requires` / parameter `where` clauses so at least one valid input state exists".into(),
                    ],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            } else {
                self.acc.warnings.push(Diagnostic {
                    code: "W0460".into(),
                    message: format!(
                        "vacuous preconditions on `{}`: `requires` + parameter `where` predicates are unsatisfiable (UNSAT)",
                        f.name
                    ),
                    span: vac_span,
                    notes: vec![reason],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
        }

        // 2b. Verify explicit recursive `decreases` measures are non-negative on entry and
        // snapshot `__fn_dec_*` entry values for strict lexicographic checking at recursive calls.
        let orig_decreases = Self::flatten_decreases(&f.decreases);
        let canon_decreases = Self::flatten_decreases(&f_canon.decreases);
        for (orig_d, canon_d) in orig_decreases.into_iter().zip(canon_decreases.into_iter()) {
            let ge0 = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Ge,
                    left: Box::new(canon_d.clone()),
                    right: Box::new(Expr {
                        kind: ExprKind::Int(0),
                        span: canon_d.span,
                        id: Default::default(),
                    }),
                },
                span: canon_d.span,
                id: Default::default(),
            };
            self.check_predicate_obligation(
                &ge0,
                None,
                &env,
                &smt_int_vars,
                &smt_premises,
                &format!("recursive function `decreases` measure >= 0 on entry in `{}`", f.name),
                "E0433",
                "E0433",
                canon_d.span,
            );
            let snap = self.fresh_internal_name("__fn_dec");
            smt_int_vars.insert(snap.clone());
            let eq = Self::make_bind_eq(snap.clone(), canon_d.clone(), canon_d.span);
            env.assume_expr(&eq, None);
            smt_premises.push((eq, BTreeMap::new()));
            self.fn_state.cur_fn_decreases.push((orig_d, snap));
        }

        // 3. Static Effect, Purity & Memory Contract Checks (`async`, `pure`, `@mem.no_heap`, `@mem.fip`, `@mem.arena`, `@mem.no_cow`, Tier-2 Escape & Stack Promotion)
        let no_heap = f.attrs.iter().any(|a| a.name == "mem.no_heap");
        let is_fip = f.attrs.iter().any(|a| a.name == "mem.fip");
        let is_arena = f.attrs.iter().any(|a| a.name == "mem.arena");
        let is_no_cow = f.attrs.iter().any(|a| a.name == "mem.no_cow");
        let non_esc = if f.is_ghost {
            BTreeSet::new()
        } else {
            analyze_function_escapes(f)
        };
        if !non_esc.is_empty() {
            self.acc.non_escaping_vars.insert(f.name.clone(), non_esc.clone());
        }
        let scalar_only_records: BTreeSet<String> = self
            .defs.records
            .iter()
            .filter(|(_, r)| {
                !r.attrs.iter().any(|a| a.name == "ffi.repr" || a.name == "ffi.packed")
                    && r.fields.iter().all(|fl| {
                        if self.defs.layout.niche_option_spec(&fl.ty).is_some() {
                            return true;
                        }
                        let base = self.resolve_base_type(&fl.ty);
                        matches!(
                            base,
                            TypeExpr::Named { name, .. }
                            if matches!(
                                name.as_str(),
                                "Int" | "Int8" | "Int16" | "Int32" | "Int64" | "ISize"
                                | "UInt8" | "UInt16" | "UInt32" | "UInt64" | "USize" | "Byte"
                                | "CInt" | "CUInt" | "CSize" | "Float" | "Float32" | "Float64" | "Bool"
                            )
                        )
                    })
            })
            .map(|(k, _)| k.clone())
            .collect();
        let effective_ghost = f.is_ghost || self.defs.inferred_ghost_fns.contains(&f.name);
        let stack_promo = if effective_ghost {
            BTreeSet::new()
        } else {
            compute_stack_promotable_vars(f, &non_esc, &scalar_only_records)
        };
        if !stack_promo.is_empty() {
            self.acc.stack_promotable_vars
                .insert(f.name.clone(), stack_promo.clone());
        }
        self.acc.fn_summaries.insert(
            f.name.clone(),
            MirFnSummary {
                name: f.name.clone(),
                is_pure: f.is_pure || self.defs.inferred_pure_fns.contains(&f.name),
                is_ghost: effective_ghost,
                is_fip,
                is_arena,
                is_no_heap_alloc: no_heap,
                is_no_cow,
                is_checkfree,
                param_count: f.params.len(),
                non_escaping_locals: non_esc.into_iter().collect(),
                stack_promotable_locals: stack_promo.into_iter().collect(),
                inferred_ret_interval: None,
            },
        );
        if !effective_ghost && !self.smt.branch_audit_only {
            if is_fip {
                let non_alloc_builtins: BTreeSet<&str> = BUILTIN_SIGS
                    .iter()
                    .filter(|b| !b.allocates)
                    .map(|b| b.name)
                    .collect();
                let fip_diags = verify_fip_function(f, &self.defs.fip_fns, &self.defs.no_heap_fns, &non_alloc_builtins);
                if fip_diags.is_empty() {
                    self.acc.fip_verified_fns.insert(f.name.clone());
                    self.push_proof(
                        ObligationKind::Safety,
                        ObligationCategory::Linear,
                        ProofTier::L0Fast,
                        f.span,
                        format!("@mem.fip zero-net-alloc proof for `{}`", f.name),
                    );
                } else {
                    self.acc.diagnostics.extend(fip_diags);
                }
            }
            if is_arena {
                let is_rc_ty = |t: &TypeExpr| -> bool {
                    if self.defs.layout.niche_option_spec(t).is_some() {
                        return false;
                    }
                    let base = self.resolve_repr_type(t);
                    !matches!(
                        base,
                        TypeExpr::Named { name, .. }
                            if matches!(
                                name.as_str(),
                                "Unit" | "Int" | "Int8" | "Int16" | "Int32" | "Int64" | "ISize"
                                | "UInt8" | "UInt16" | "UInt32" | "UInt64" | "USize" | "Byte"
                                | "CInt" | "CUInt" | "CSize" | "Float" | "Float32" | "Float64" | "Bool"
                            )
                    )
                };
                let arena_diags = verify_arena_function(f, &is_rc_ty);
                if arena_diags.is_empty() {
                    self.acc.arena_verified_fns.insert(f.name.clone());
                    self.push_proof(
                        ObligationKind::Safety,
                        ObligationCategory::Linear,
                        ProofTier::L0Fast,
                        f.span,
                        format!("@mem.arena Tier-2 slab scope safety proof for `{}`", f.name),
                    );
                } else {
                    self.acc.diagnostics.extend(arena_diags);
                }
            }
        }

        // 4. Walk statements & tail expression checking types, exhaustiveness, requires, div-by-zero, mutate & early returns.
        // Alpha-rename any shadowed local/pattern/for bindings in a cloned body (preserving ALL spans
        // and keeping function parameters untouched!) so:
        //   - `ensures` contracts ALWAYS refer to the original function parameters (not shadowed locals),
        //   - self-shadowing (`let x = x + 1`, `let p = R { v = p.v + 1 }`, `let a = list_filled(len(a)+1, 0)`,
        //     `let x = f(x)`) NEVER generates contradictory SMT equations,
        //   - cross-type shadowing (`x Float` -> `let x = i Int`) NEVER collides in SMT variable sorts, and
        //   - shadowed global `const` names NEVER inherit global constant values!
        let mut initial_scope = param_names.clone();
        for k in raw_param_names {
            initial_scope.insert(k);
        }
        for cname in self.defs.consts.keys() {
            initial_scope.insert(cname.clone());
        }
        for v in canon_map.values() {
            initial_scope.insert(v.clone());
        }
        // Reserve contract/verifier special symbols so local bindings like `let result = 1`
        // or `let __val = 1` are alpha-renamed and never collide with `ensures result` or `__val`!
        for reserved in ["result", "__val", "self", "__elem__"] {
            initial_scope.insert(reserved.to_string());
        }
        let alpha_body =
            self.alpha_rename_body_with_init(&f.body, &initial_scope, &canon_map, &canon_map);
        let mut active_mutate: Option<String> = None;
        let prev_unsealed = std::mem::take(&mut self.fn_state.cur_unsealed_records);
        let prev_in_ghost = self.fn_state.in_ghost;
        let prev_ghost_locals = self.fn_state.cur_ghost_local_vars.clone();
        if effective_ghost {
            self.fn_state.in_ghost = true;
        }
        let pre_body_env = env.clone();
        let pre_body_smt_vars = smt_int_vars.clone();
        let pre_body_premises = smt_premises.clone();
        let pre_body_var_types = var_types.clone();
        let pre_body_mut_vars = mutable_vars.clone();
        let pre_body_adt_vars = self.fn_state.cur_adt_vars.clone();
        if !self.smt.branch_audit_only
            && !vacuous_preconditions
            && crate::spec_audit::has_unique_result_attr(&f.attrs)
        {
            crate::spec_audit::enforce_unique_result_in_check_fn(
                self,
                f,
                &f_canon,
                &canon_map,
                &pre_body_smt_vars,
                &pre_body_premises,
                &pre_body_var_types,
            );
        }
        let lean_action = if self.smt.branch_audit_only {
            lean_bridge::LeanVerifyAction::NotAnnotated
        } else {
            self.try_verify_fn_via_lean4(f)
        };
        let handled_by_lean = matches!(lean_action, lean_bridge::LeanVerifyAction::Handled);
        let prev_handled_by_lean = self.fn_state.cur_fn_handled_by_lean;
        let prev_lean_fallback = self.fn_state.cur_fn_lean_fallback_active;
        let prev_early_ret_diags =
            std::mem::take(&mut self.fn_state.cur_fn_early_return_ensures_diags);
        self.fn_state.cur_fn_handled_by_lean = handled_by_lean || self.smt.branch_audit_only;
        self.fn_state.cur_fn_lean_fallback_active =
            matches!(lean_action, lean_bridge::LeanVerifyAction::FallbackAfterL0L1 { .. });
        let prev_branch_audit_active = self.fn_state.cur_branch_audit_active;
        self.fn_state.cur_branch_audit_active = self.smt.audit_branch_reachability
            && !self.fn_state.cur_allow_unreachable_branch
            && !effective_ghost;
        let prev_fn_is_checkfree = self.fn_state.cur_fn_is_checkfree;
        self.fn_state.cur_fn_is_checkfree = is_checkfree;
        let mut saw_return = false;
        let tail_expr = self.check_block(
            &alpha_body,
            &f_canon,
            &mut env,
            &mut smt_int_vars,
            &mut smt_premises,
            &mut var_types,
            &mut mutable_vars,
            &mut active_mutate,
            &mut saw_return,
        );
        self.fn_state.cur_fn_is_checkfree = prev_fn_is_checkfree;
        self.fn_state.cur_branch_audit_active = prev_branch_audit_active;
        let early_return_ensures_diags = std::mem::replace(
            &mut self.fn_state.cur_fn_early_return_ensures_diags,
            prev_early_ret_diags,
        );
        self.fn_state.cur_fn_handled_by_lean = prev_handled_by_lean;
        self.fn_state.cur_fn_lean_fallback_active = prev_lean_fallback;
        self.fn_state.in_ghost = prev_in_ghost;
        self.fn_state.cur_ghost_local_vars = prev_ghost_locals;
        // Run effect checks AFTER `check_block` so `self.fn_state.cur_expr_types` and
        // `self.acc.hir.expr_type` carry authoritative resolved types for `@layout.niche` `Some(...)`
        // / `Option.Some(...)` inside `@mem.no_heap` without duplicating a type-inference walker.
        if !effective_ghost && !self.smt.branch_audit_only {
            let prev_io_caps = self.fn_state.cur_io_caps.clone();
            let prev_eff_params = std::mem::take(&mut self.fn_state.cur_effect_params);
            let eff_params = f.effect_params();
            let decl_effs = f.declared_effects();
            let has_unrestricted_eff = decl_effs
                .iter()
                .any(|e| matches!(e.as_str(), "io" | "net" | "db" | "async"));
            let is_restricted_eff_poly =
                !eff_params.is_empty() && !decl_effs.is_empty() && !has_unrestricted_eff;
            self.fn_state.cur_effect_params = eff_params.into_iter().collect();
            self.fn_state.cur_io_caps = if let Some(caps) = f.declared_io_caps() {
                Some(caps)
            } else if is_restricted_eff_poly {
                Some(BTreeSet::new())
            } else {
                None
            };
            let initial_locals: BTreeSet<String> = f
                .params
                .iter()
                .filter(|p| p.name != "_")
                .map(|p| p.name.clone())
                .collect();
            self.check_block_effects(
                &f.body,
                f.is_async,
                f.is_pure,
                no_heap,
                &f.name,
                false,
                initial_locals,
            );
            self.fn_state.cur_io_caps = prev_io_caps;
            self.fn_state.cur_effect_params = prev_eff_params;
        }
        if !block_always_diverges(&alpha_body) {
            self.seal_unsealed_records(
                Some(&alpha_body),
                None,
                true,
                &mut env,
                &smt_int_vars,
                &mut smt_premises,
                f.span,
            );
        }
        self.fn_state.cur_unsealed_records = prev_unsealed;

        if !self.smt.branch_audit_only {
        // Verify `@mem.no_cow` AFTER Step 4 so `self.hir.method_calls` (keyed by `NodeId`)
        // carries exact resolved `(receiver_ty, method_name)` for every call in `f`'s body,
        // preventing cross-type method-name collisions (e.g. `ReNfa.add(inout self)` vs
        // `Ptr[T].add(self)` in `std/mem/span.taut` — DEF-39).
        if !effective_ghost && is_no_cow {
            let is_rc_ty = |t: &TypeExpr| -> bool { self.type_is_rc_for_no_cow(t, 0) };
            let is_mutating_method_call = |call_expr: &Expr, target: &Expr, field: &str| -> bool {
                // 1. Authoritative HIR resolution keyed strictly by `NodeId`.
                if call_expr.id.is_valid()
                    && let Some(mc) = self.acc.hir.method_calls.get(&call_expr.id)
                {
                    if !mc.has_self {
                        return false;
                    }
                    if !self.type_is_rc_for_no_cow(&mc.receiver_ty, 0) {
                        return false;
                    }
                    let cands = self.resolve_method_candidates(&mc.receiver_ty, &mc.method_name);
                    if let Some(def_sp) = mc.method_def_span
                        && let Some(exact) = cands.iter().find(|m| m.span == def_sp)
                    {
                        return exact
                            .params
                            .first()
                            .is_some_and(|p| p.name == "self" && p.is_inout);
                    }
                    return cands
                        .iter()
                        .any(|m| m.params.first().is_some_and(|p| p.name == "self" && p.is_inout));
                }
                // 2. Fallback for calls not recorded in `hir.method_calls` (e.g. builtin
                //    structural methods, ghost views, synthetic ASTs): check resolved receiver
                //    type first, and NEVER mix unrelated user types' `inout self` method names.
                let recv_ty = self.infer_expr_type(target, &var_types);
                if recv_ty.display_name() != "Any" {
                    if !self.type_is_rc_for_no_cow(&recv_ty, 0) {
                        return false;
                    }
                    let cands = self.resolve_method_candidates(&recv_ty, field);
                    if !cands.is_empty() {
                        return cands.iter().any(|m| {
                            m.params
                                .first()
                                .is_some_and(|p| p.name == "self" && p.is_inout)
                        });
                    }
                    return false;
                }
                matches!(
                    field,
                    "set"
                        | "insert"
                        | "remove"
                        | "clear"
                        | "extend"
                        | "retain"
                        | "reserve"
                        | "rehash"
                        | "push"
                        | "pop"
                        | "append"
                        | "append_range"
                        | "copy_range"
                        | "push_text"
                        | "append_text"
                        | "push_u16_le"
                        | "push_u16_be"
                        | "push_u32_le"
                        | "push_u32_be"
                        | "push_u64_le"
                        | "push_u64_be"
                        | "write_u16_le"
                        | "write_u16_be"
                        | "write_u32_le"
                        | "write_u32_be"
                        | "write_u64_le"
                        | "write_u64_be"
                )
            };
            let mut fn_inout_params: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
            for (fname, fds) in self.defs.fn_overloads.iter() {
                let mut idxs = BTreeSet::new();
                for fd in fds {
                    for (pi, p) in fd.params.iter().enumerate() {
                        if p.is_inout {
                            idxs.insert(pi);
                        }
                    }
                }
                if !idxs.is_empty() {
                    fn_inout_params.insert(fname.clone(), idxs);
                }
            }
            let no_cow_diags = verify_no_cow_contract(
                f,
                &is_rc_ty,
                &is_mutating_method_call,
                &fn_inout_params,
            );
            if no_cow_diags.is_empty() {
                self.acc.no_cow_fns.insert(f.name.clone());
                let ob = format!("@mem.no_cow zero-CoW uniqueness proof for `{}`", f.name);
                let rule = taut_prove::proof_kernel::KernelRule::EqualSubst {
                    lhs: "cow_sites".into(),
                    rhs: "0".into(),
                    template: format!("no_cow({}): cow_sites", f.name),
                    substituted: format!("no_cow({}): 0", f.name),
                };
                if taut_prove::proof_kernel::verify_kernel_rule(&rule, None).is_ok() {
                    self.record_farkas_audit(ob.clone(), rule);
                }
                self.push_proof(
                    ObligationKind::Safety,
                    ObligationCategory::OtherSafety,
                    ProofTier::L0Fast,
                    f.span,
                    ob,
                );
            } else {
                self.acc.diagnostics.extend(no_cow_diags);
            }
        }

        // 5. Verify return type & refinement on final tail expression (early `Stmt::Return` paths were already checked!)
        if let Some(ret_expr) = &tail_expr {
            let is_unit_fn = match &f_canon.ret_ty {
                None => true,
                Some(rt) => matches!(
                    self.resolve_base_type(rt),
                    TypeExpr::Named { name, .. } if name == "Unit"
                ),
            };
            if is_unit_fn {
                // Default implicit discard in `Unit`-returning functions: non-`@must_use` tail values
                // are silently discarded; `@must_use` (including `Result`) must be handled or `discard`ed!
                self.check_unused_must_use_expr(ret_expr, &f_canon.name, &var_types, ret_expr.span);
            } else if let Some(ret_ty) = &f_canon.ret_ty {
                self.check_unqualified_variant_ambiguity(ret_expr, Some(ret_ty), &var_types);
                self.apply_expected_type_to_dot_variants(
                    ret_expr,
                    Some(ret_ty),
                    &env,
                    &smt_int_vars,
                    &smt_premises,
                    &var_types,
                );
                let actual_ty = self.infer_expr_type_expected(ret_expr, Some(ret_ty), &var_types);
                self.record_hir_expr_type(ret_expr, &actual_ty);
                self.upgrade_hir_expr_type_from_expected(ret_expr, &actual_ty, ret_ty);
                if !self.is_reported_dot_variant_expr(ret_expr)
                    && !self.types_compatible(ret_ty, &actual_ty)
                {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0205".into(),
                        message: format!(
                            "return type mismatch in `{}`: expected `{}`, found `{}`",
                            f_canon.name,
                            ret_ty.display_name(),
                            actual_ty.display_name()
                        ),
                        span: ret_expr.span,
                        notes: vec![],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                } else {
                    self.record_dyn_coercion_use(ret_ty, &actual_ty, ret_expr.span);
                }
                self.check_expr_satisfies_type(
                    ret_expr,
                    ret_ty,
                    &env,
                    &smt_int_vars,
                    &smt_premises,
                    &var_types,
                    &format!("return value of `{}`", f_canon.name),
                    ret_expr.span,
                );
            }
            if !handled_by_lean && !vacuous_preconditions {
                let diag_before_ensures = self.acc.diagnostics.len();
                for ens in &f_canon.ensures {
                    self.check_ensures_with_auto_induction(
                        &f_canon,
                        ens,
                        Some(ret_expr),
                        &alpha_body,
                        &env,
                        &smt_int_vars,
                        &smt_premises,
                        &var_types,
                        &pre_body_env,
                        &pre_body_smt_vars,
                        &pre_body_premises,
                        &pre_body_var_types,
                        &pre_body_mut_vars,
                        &pre_body_adt_vars,
                    );
                }
                if let lean_bridge::LeanVerifyAction::FallbackAfterL0L1 {
                    attr_span,
                    ref proof_path,
                    ref theorem,
                    ref receipt_reason,
                } = lean_action
                {
                    self.finalize_lean4_fallback_failure(
                        f,
                        early_return_ensures_diags,
                        diag_before_ensures,
                        attr_span,
                        proof_path,
                        theorem.as_deref(),
                        receipt_reason,
                    );
                }
            }
        } else if !block_always_diverges(&alpha_body) && !handled_by_lean && !vacuous_preconditions {
            let diag_before_ensures = self.acc.diagnostics.len();
            for ens in &f_canon.ensures {
                self.check_ensures_with_auto_induction(
                    &f_canon,
                    ens,
                    None,
                    &alpha_body,
                    &env,
                    &smt_int_vars,
                    &smt_premises,
                    &var_types,
                    &pre_body_env,
                    &pre_body_smt_vars,
                    &pre_body_premises,
                    &pre_body_var_types,
                    &pre_body_mut_vars,
                    &pre_body_adt_vars,
                );
            }
            if let lean_bridge::LeanVerifyAction::FallbackAfterL0L1 {
                attr_span,
                ref proof_path,
                ref theorem,
                ref receipt_reason,
            } = lean_action
            {
                self.finalize_lean4_fallback_failure(
                    f,
                    early_return_ensures_diags,
                    diag_before_ensures,
                    attr_span,
                    proof_path,
                    theorem.as_deref(),
                    receipt_reason,
                );
            }
        } else if !handled_by_lean && !vacuous_preconditions && !early_return_ensures_diags.is_empty() {
            if let lean_bridge::LeanVerifyAction::FallbackAfterL0L1 {
                attr_span,
                ref proof_path,
                ref theorem,
                ref receipt_reason,
            } = lean_action
            {
                let diag_now = self.acc.diagnostics.len();
                self.finalize_lean4_fallback_failure(
                    f,
                    early_return_ensures_diags,
                    diag_now,
                    attr_span,
                    proof_path,
                    theorem.as_deref(),
                    receipt_reason,
                );
            }
        }
        // Flush all deferred per-function L1 safety obligations (bounds-check elision &
        // `@verify.checkfree` overflow/shift/div checks) via conjunctive `(push)/(pop)` batching
        // before pure-summary inference (`diag_start` check) and Step 6 (`@verify.checkfree`).
        self.flush_pending_l1_safety_batch();

        // I4 + E1: Interprocedural Pure Return Summary Inference — automatically infer
        // `[lo, hi]` intervals, exact affine equalities, relational bounds (min/max/abs/clamp/div/mod/early-return),
        // and List/Text/Bytes/Span length summaries for unannotated pure / private pure helpers
        // so callers discharge bounds, refinement, and overflow proofs with ZERO annotations!
        if !vacuous_preconditions && self.acc.diagnostics.len() == diag_start && self.may_infer_pure_summary(f) {
            let summary_target: Option<(Expr, bool)> = if !saw_return {
                alpha_body.tail.as_deref().map(|t| (t.clone(), false))
            } else {
                normalize_guard_returns_to_expr(&f_canon, &alpha_body).map(|e| (e, true))
            };
            if let Some((sum_expr, use_pre_body)) = summary_target {
                let (sum_env, sum_vars, sum_prems) = if use_pre_body {
                    (&pre_body_env, &pre_body_smt_vars, &pre_body_premises)
                } else {
                    (&env, &smt_int_vars, &smt_premises)
                };
                let mut inferred_ens = Vec::new();
                let mut inferred_interval: Option<(i64, i64)> = None;

                let is_int_ret = f
                    .ret_ty
                    .as_ref()
                    .is_some_and(|rt| self.is_repr_int_ty(rt));

                if is_int_ret {
                    let abs = eval_abs_int_branch_sensitive(sum_env, &sum_expr);
                    let has_lo = abs.interval.min > (i64::MIN as i128) / 2
                        && abs.interval.min <= i64::MAX as i128;
                    let has_hi = abs.interval.max < (i64::MAX as i128) / 2
                        && abs.interval.max >= i64::MIN as i128;
                    if has_lo || has_hi {
                        let res_id = Expr {
                            kind: ExprKind::Ident("result".into()),
                            span: f.span,
                            id: Default::default(),
                        };
                        if has_lo {
                            inferred_ens.push(Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Ge,
                                    left: Box::new(res_id.clone()),
                                    right: Box::new(Expr {
                                        kind: ExprKind::Int(abs.interval.min as i64),
                                        span: f.span,
                                        id: Default::default(),
                                    }),
                                },
                                span: f.span,
                                id: Default::default(),
                            });
                        }
                        if has_hi {
                            inferred_ens.push(Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Le,
                                    left: Box::new(res_id),
                                    right: Box::new(Expr {
                                        kind: ExprKind::Int(abs.interval.max as i64),
                                        span: f.span,
                                        id: Default::default(),
                                    }),
                                },
                                span: f.span,
                                id: Default::default(),
                            });
                        }
                        if has_lo && has_hi {
                            inferred_interval =
                                Some((abs.interval.min as i64, abs.interval.max as i64));
                        }
                    }
                }

                // Skip parameter-referencing relational/length summary inference when `canon_map`
                // renamed colliding parameter identifiers (e.g. `__len__xs` -> `__up_0`), preventing
                // un-canonicalized parameter names from aliasing internal verifier symbols.
                let rel_ens = if canon_map.is_empty() {
                    self.infer_pure_relational_and_length_ensures(
                        f,
                        &f_canon,
                        &sum_expr,
                        sum_env,
                        sum_vars,
                        sum_prems,
                        inferred_interval.map(|(lo, _)| lo),
                    )
                } else {
                    Vec::new()
                };
                inferred_ens.extend(rel_ens);

                if !inferred_ens.is_empty() {
                    self.fn_state.cur_inferred_ensures.extend(inferred_ens.clone());
                    // Drop `env` and `pre_body_env` first so `Arc::strong_count == 1` and `Arc::make_mut` mutates in-place (zero clone!).
                    drop(env);
                    drop(pre_body_env);
                    if !self.smt.is_worker {
                        self.apply_phase1_inferred_ensures(f, &inferred_ens);
                    }
                    if let Some((lo, hi)) = inferred_interval {
                        if let Some(sum) = self.acc.fn_summaries.get_mut(&f.name) {
                            sum.inferred_ret_interval = Some((lo, hi));
                        }
                    }
                }
            }
        }
        // 6. Post-checking contracts: `@verify.checkfree` (E0622) and `@linear`/`@must_use` resource tokens (E0821)
        if !effective_ghost {
            if is_checkfree {
                let is_flt_expr = |e: &Expr| -> bool {
                    let t = self.infer_expr_type(e, &var_types);
                    matches!(
                        self.resolve_base_type(&t),
                        TypeExpr::Named { name, .. } if matches!(name.as_str(), "Float" | "Float32" | "Float64")
                    )
                };
                let cf_diags = verify_checkfree_function(
                    f,
                    &self.acc.proved_safe_indices,
                    &self.acc.proved_no_overflow,
                    &self.acc.proved_nonzero_divs,
                    &self.acc.infallible_casts,
                    &self.fn_state.cur_unproved_narrow_casts,
                    &is_flt_expr,
                );
                if cf_diags.is_empty() {
                    self.acc.checkfree_verified_fns.insert(f.name.clone());
                    let ob = format!("@verify.checkfree zero-runtime-checks proof for `{}`", f.name);
                    let rule = taut_prove::proof_kernel::KernelRule::EqualSubst {
                        lhs: "unproved_checks".into(),
                        rhs: "0".into(),
                        template: format!("checkfree({}): unproved_checks", f.name),
                        substituted: format!("checkfree({}): 0", f.name),
                    };
                    if taut_prove::proof_kernel::verify_kernel_rule(&rule, None).is_ok() {
                        self.record_farkas_audit(ob.clone(), rule);
                    }
                    self.push_proof(
                        ObligationKind::Safety,
                        ObligationCategory::OtherSafety,
                        ProofTier::L0Fast,
                        f.span,
                        ob,
                    );
                } else {
                    self.acc.diagnostics.extend(cf_diags);
                }
            }
        }
        if !self.defs.linear_records.is_empty() {
                let infer_linear_ty = |e: &Expr, lmap: &BTreeMap<String, String>| -> Option<String> {
                    match &e.kind {
                        ExprKind::RecordLit { name, .. } => Some(name.clone()),
                        ExprKind::RecordUpdate { base, .. } => {
                            let t = self.infer_expr_type(base, &var_types);
                            type_expr_to_linear_name(&t, &self.defs.linear_records)
                        }
                        ExprKind::Ident(v) => lmap.get(v).cloned().or_else(|| {
                            var_types
                                .get(v)
                                .and_then(|t| type_expr_to_linear_name(t, &self.defs.linear_records))
                        }),
                        ExprKind::Try(inner) => {
                            let base = match &inner.kind {
                                ExprKind::Ident(v) => lmap.get(v).cloned(),
                                _ => {
                                    let t = self.infer_expr_type(inner, &var_types);
                                    type_expr_to_linear_name(&t, &self.defs.linear_records)
                                }
                            }?;
                            unwrap_try_linear_ty(&base, &self.defs.linear_records)
                        }
                        ExprKind::Tuple(elems) => {
                            let mut has_lin = false;
                            let mut slots = Vec::with_capacity(elems.len());
                            for el in elems {
                                let t = self.infer_expr_type(el, &var_types);
                                if let Some(ln) = type_expr_to_linear_name(&t, &self.defs.linear_records)
                                    .filter(|s| is_linear_ty_name(s, &self.defs.linear_records))
                                {
                                    has_lin = true;
                                    slots.push(ln);
                                } else {
                                    slots.push("_".into());
                                }
                            }
                            if has_lin {
                                Some(format!("Tuple[{}]", slots.join(",")))
                            } else {
                                Some("Tuple[_]".to_string())
                            }
                        }
                        ExprKind::List(elems) => {
                            for el in elems {
                                let t = self.infer_expr_type(el, &var_types);
                                if let Some(ln) = type_expr_to_linear_name(&t, &self.defs.linear_records)
                                    .filter(|s| is_linear_ty_name(s, &self.defs.linear_records))
                                {
                                    return Some(format!("List[{}]", ln));
                                }
                            }
                            Some("List[_]".to_string())
                        }
                        ExprKind::Match { .. } | ExprKind::If { .. } | ExprKind::Block(_) => {
                            let t = self.infer_expr_type(e, &var_types);
                            type_expr_to_linear_name(&t, &self.defs.linear_records)
                        }
                        ExprKind::Call { callee, args } => {
                            match &callee.kind {
                                ExprKind::Ident(fnm) => {
                                    if (fnm == "Ok" || fnm == "Err" || fnm == "Some") && args.len() == 1 {
                                        let arg_t = self.infer_expr_type(&args[0].value, &var_types);
                                        if let Some(an) = type_expr_to_linear_name(&arg_t, &self.defs.linear_records) {
                                            if is_linear_ty_name(&an, &self.defs.linear_records) {
                                                return Some(match fnm.as_str() {
                                                    "Ok" => format!("Result[{},_]", an),
                                                    "Err" => format!("Result[_,{}]", an),
                                                    _ => format!("Option[{}]", an),
                                                });
                                            }
                                        }
                                    }
                                    if let ResolvedVariant::Found(vinfo) =
                                        self.resolve_enum_variant(fnm, None, callee.span)
                                    {
                                        if self.defs.linear_records.contains(&vinfo.enum_name) {
                                            return Some(vinfo.enum_name.clone());
                                        }
                                    }
                                    self.defs.all_fns.get(fnm).and_then(|fd| {
                                        match fd.ret_ty.as_ref() {
                                            Some(rt) => type_expr_to_linear_name(rt, &self.defs.linear_records),
                                            None => Some("Unit".to_string()),
                                        }
                                    })
                                }
                                ExprKind::Field { target, field } => {
                                    // Enum variant ctor `Result.Ok(tok)` / `Result.Err(tok)` / `Option.Some(tok)` / `TxStep.Fail(ft, err)`
                                    if (field == "Ok" || field == "Err" || field == "Some") && args.len() == 1 {
                                        let arg_t = self.infer_expr_type(&args[0].value, &var_types);
                                        if let Some(an) = type_expr_to_linear_name(&arg_t, &self.defs.linear_records) {
                                            if is_linear_ty_name(&an, &self.defs.linear_records) {
                                                return Some(match field.as_str() {
                                                    "Ok" => format!("Result[{},_]", an),
                                                    "Err" => format!("Result[_,{}]", an),
                                                    _ => format!("Option[{}]", an),
                                                });
                                            }
                                        }
                                    }
                                    if let ExprKind::Ident(ename) = &target.kind {
                                        let q = format!("{}.{}", ename, field);
                                        if let Some(vinfo) = self.defs.enum_variants.get(&q) {
                                            if self.defs.linear_records.contains(&vinfo.enum_name) {
                                                return Some(vinfo.enum_name.clone());
                                            }
                                        }
                                    }
                                    // Inherent method call `recv.method(...)` or assoc `Type.new(...)`
                                    let recv_name = match &target.kind {
                                        ExprKind::Ident(s) => lmap
                                            .get(s)
                                            .cloned()
                                            .or_else(|| {
                                                var_types.get(s).and_then(|t| {
                                                    type_expr_to_linear_name(t, &self.defs.linear_records)
                                                })
                                            })
                                            .or_else(|| Some(s.clone())),
                                        _ => {
                                            let rt = self.infer_expr_type(target, &var_types);
                                            type_expr_to_linear_name(&rt, &self.defs.linear_records)
                                        }
                                    };
                                    recv_name.and_then(|rty| {
                                        self.resolve_method_sig(&named_ty(&rty), field)
                                            .or_else(|| self.resolve_assoc_method_sig(&rty, field))
                                            .or_else(|| self.defs.all_fns.get(&format!("{}::{}", rty, field)).cloned())
                                            .or_else(|| self.defs.all_fns.get(&format!("{}.{}", rty, field)).cloned())
                                            .and_then(|fd| {
                                                match fd.ret_ty.as_ref() {
                                                    Some(rt) => type_expr_to_linear_name(rt, &self.defs.linear_records),
                                                    None => Some("Unit".to_string()),
                                                }
                                            })
                                    })
                                }
                                _ => None,
                            }
                        }
                        ExprKind::Field { .. }
                        | ExprKind::TupleIndex { .. }
                        | ExprKind::Index { .. } => {
                            let ft = self.infer_expr_type(e, &var_types);
                            type_expr_to_linear_name(&ft, &self.defs.linear_records)
                        }
                        _ => None,
                    }
                };
                let is_param_borrowing =
                    |call_expr: &Expr, param_idx: usize, lmap: &BTreeMap<String, String>| -> bool {
                        let ExprKind::Call { callee, args } = &call_expr.kind else {
                            return false;
                        };
                        let fd_opt: Option<FnDecl> = match &callee.kind {
                            ExprKind::Ident(fnm) => self
                                .defs.fn_overloads
                                .get(fnm)
                                .and_then(|cands| {
                                    self.select_overload(fnm, cands, false, &[], args, &var_types, Span::default()).ok()
                                })
                                .or_else(|| self.defs.all_fns.get(fnm).cloned()),
                            ExprKind::Field { target, field } => {
                                let rty = match &target.kind {
                                    ExprKind::Ident(s) => lmap
                                        .get(s)
                                        .cloned()
                                        .or_else(|| {
                                            var_types.get(s).and_then(|t| {
                                                type_expr_to_linear_name(t, &self.defs.linear_records)
                                            })
                                        })
                                        .or_else(|| Some(s.clone())),
                                    _ => {
                                        let rt = self.infer_expr_type(target, &var_types);
                                        type_expr_to_linear_name(&rt, &self.defs.linear_records)
                                    }
                                };
                                rty.and_then(|r| {
                                    self.resolve_method_overload_best(&named_ty(&r), field, &[], args, &var_types)
                                        .or_else(|| self.resolve_method_sig(&named_ty(&r), field))
                                        .or_else(|| self.resolve_assoc_method_sig(&r, field))
                                        .or_else(|| self.defs.all_fns.get(&format!("{}::{}", r, field)).cloned())
                                        .or_else(|| self.defs.all_fns.get(&format!("{}.{}", r, field)).cloned())
                                })
                            }
                            _ => None,
                        };
                        let Some(fd) = fd_opt else {
                            return false;
                        };
                        if fd.attrs.iter().any(|a| a.name == "mem.borrow") {
                            return true;
                        }
                        fd.params.get(param_idx).is_some_and(|p| p.is_inout)
                    };
                let lookup_callback_slot = |call_expr: &Expr, param_idx: usize| -> Option<(bool, Vec<TypeExpr>, Vec<bool>)> {
                    let ExprKind::Call { callee, .. } = &call_expr.kind else {
                        return None;
                    };
                    let ExprKind::Ident(fnm) = &callee.kind else {
                        return None;
                    };
                    let fd = self.defs.all_fns.get(fnm)?;
                    let p = fd.params.get(param_idx)?;
                    let resolved_pty = self.resolve_base_type(&p.ty);
                    let TypeExpr::Fn { params: fp, contract, .. } = resolved_pty else {
                        return None;
                    };
                    let is_single_shot = self
                        .defs
                        .single_shot_hof_params
                        .get(fnm)
                        .is_some_and(|s| s.contains(&param_idx));
                    let pinout = (0..fp.len())
                        .map(|i| {
                            contract
                                .as_deref()
                                .and_then(|c| c.param_inout.get(i).copied())
                                .unwrap_or(false)
                        })
                        .collect();
                    Some((is_single_shot, fp, pinout))
                };
                let lin_diags = verify_linear_tokens(
                    f,
                    &self.defs.linear_records,
                    &self.defs.records,
                    &var_types,
                    &self.fn_state.cur_let_record_rhs_tys,
                    &self.defs.linear_enum_payloads,
                    &self.defs.all_variants_linear_enums,
                    &infer_linear_ty,
                    &is_param_borrowing,
                    &lookup_callback_slot,
                );
                self.acc.diagnostics.extend(lin_diags);
            }
        if !f.is_ghost {
            if crate::gpu_graph::has_kernel_attr(&f.attrs) {
                for p in &f.params { self.check_kernel_precision(f, &p.ty, p.span); }
                if let Some(ret) = &f.ret_ty { self.check_kernel_precision(f, ret, f.span); }
                let inlined_f = crate::gpu_graph::inline_gpu_device_calls_in_fn(f, &self.defs.all_fns);
                let (k_diags, k_proofs) = crate::gpu_graph::verify_gpu_kernel_safety(&inlined_f);
                self.acc.diagnostics.extend(k_diags);
                self.acc.proofs.extend(k_proofs);
                if let Some(attr) = crate::gpu_writes::bounded_attribute(&inlined_f) {
                    let wgsl_f = crate::gpu_graph::fold_gpu_target_capabilities_in_fn(
                        &inlined_f, false, false, true,
                    );
                    let (w_diags, w_proofs) = crate::gpu_graph::verify_gpu_kernel_safety(&wgsl_f);
                    let contract = if w_diags.is_empty()
                        && w_proofs.iter().any(|p| p.obligation.starts_with("E0843 disjoint-write"))
                    {
                        crate::gpu_writes::dispatch_contract(&wgsl_f, attr)
                    } else {
                        Err("kernel lacks its bounded write proof".into())
                    };
                    self.acc.kernel_dispatch_contracts.insert(f.name.clone(), contract);
                }
            } else if crate::gpu_graph::has_device_attr(&f.attrs) {
                for p in &f.params { self.check_kernel_precision(f, &p.ty, p.span); }
                if let Some(ret) = &f.ret_ty { self.check_kernel_precision(f, ret, f.span); }
            }
            if crate::gpu_graph::has_gpu_graph_attr(&f.attrs) {
                let (plan, g_diags, g_proofs) =
                    crate::gpu_graph::analyze_gpu_graph_fn(f, &self.defs.all_fns);
                self.acc.diagnostics.extend(g_diags);
                self.acc.proofs.extend(g_proofs);
                self.acc.gpu_graphs.push(plan);
            }
        }
        self.flush_unresolved_dot_variants();
        }
        let fn_spacer_snapshots = std::mem::take(&mut self.fn_state.spacer_loop_snapshots);
        self.fn_state.cur_type_params = prev_tp;
        self.fn_state.cur_type_param_bounds = prev_bounds;
        self.fn_state.in_unsafe = prev_unsafe;
        self.fn_state.in_ghost = prev_ghost;
        self.fn_state.in_wrapping = prev_wrapping;
        self.fn_state.cur_revealed_fns = prev_revealed;
        self.fn_state.cur_ghost_view_sorts = prev_gv_sorts;
        self.fn_state.cur_float_sorts = prev_floats;
        self.fn_state.cur_bool_vars = prev_bools;
        self.fn_state.cur_uint64_vars = prev_uint64s;
        self.fn_state.cur_int_var_kinds = prev_int_kinds;
        self.fn_state.cur_elem_int_kinds = prev_elem_int_kinds;
        self.fn_state.cur_array_elem_sorts = prev_array_elem_sorts;
        self.fn_state.cur_map_vars = prev_map_vars;
        self.fn_state.cur_non_reflexive_eq_vars = prev_non_refl;
        self.fn_state.cur_shadowed_consts = prev_shadowed_consts;
        self.fn_state.cur_used_idents = prev_used_idents;
        self.fn_state.cur_call_ret_syms = prev_call_ret_syms;
        self.fn_state.cur_obligation_ordinals = prev_obligation_ordinals;
        self.fn_state.cur_abstract_call_spans = prev_abstract_call_spans;
        self.fn_state.cur_abstract_vars = prev_abstract_vars;
        self.fn_state.cur_old_roots = prev_old_roots;
        self.fn_state.cur_immutable_vars = prev_immutable_vars;
        self.fn_state.cur_old_arr_vars = prev_old_arr_vars;
        self.fn_state.cur_uses_list_view = prev_uses_list_view;
        self.fn_state.cur_resolved_calls = prev_resolved_calls;
        self.fn_state.cur_outer_mutable_vars = prev_outer_mutable_vars;
        self.fn_state.cur_closure_mutated_vars = prev_closure_mutated_vars;
        self.fn_state.cur_file_id = prev_file_id;
        self.fn_state.ssa_counter = prev_ssa_counter;
        self.fn_state.cur_fn_name = prev_fn_name;
        self.fn_state.cur_fn_span = prev_fn_span;
        self.fn_state.cur_adt_vars = prev_adt_vars;
        self.fn_state.cur_var_type_names = prev_var_type_names;
        self.fn_state.cur_adt_subterms = prev_adt_subterms;
        self.fn_state.cur_fn_decreases = prev_fn_decreases;
        self.fn_state.expr_abs_ints = prev_expr_abs_ints;
        self.fn_state.cur_expr_types = prev_expr_types;
        self.fn_state.cur_pending_dot_variants = prev_pending_dots;
        self.fn_state.cur_reported_dot_variants = prev_reported_dots;
        self.fn_state.spacer_loop_snapshots = prev_spacer_snapshots;

        // S2 Fallback: If verification failed ONLY on contract/safety obligations in a function
        // with pure-scalar `while` loops, query Z3 Spacer CHC as an UNTRUSTED invariant oracle
        // and re-verify the entire function (including Base Case + Inductive Step) in a fresh worker!
        if !self.smt.branch_audit_only
            && !self.fn_state.in_spacer_retry
            && !fn_spacer_snapshots.is_empty()
            && self.acc.diagnostics.len() > diag_start
            && self.acc.diagnostics[diag_start..]
                .iter()
                .all(|d| super::helpers_loops_spacer::is_spacer_retryable_diag_code(&d.code))
        {
            let inv_map = self.synthesize_spacer_invs_for_fn(f, &fn_spacer_snapshots);
            if !inv_map.is_empty() {
                let mut worker = self.fork_worker();
                worker.fn_state.cur_type_params = self.fn_state.cur_type_params.clone();
                worker.fn_state.cur_type_param_bounds = self.fn_state.cur_type_param_bounds.clone();
                worker.fn_state.cur_file_id = self.fn_state.cur_file_id;
                worker.fn_state.cur_proof_inst = self.fn_state.cur_proof_inst.clone();
                worker.fn_state.cur_allow_redundant_check = self.fn_state.cur_allow_redundant_check;
                worker.fn_state.cur_deny_wildcard_match = self.fn_state.cur_deny_wildcard_match;
                worker.fn_state.in_unsafe = self.fn_state.in_unsafe;
                worker.fn_state.in_ghost = self.fn_state.in_ghost;
                worker.fn_state.in_spacer_retry = true;
                worker.fn_state.spacer_loop_invs = inv_map;
                worker.check_fn(f);
                if worker.acc.diagnostics.is_empty() {
                    self.acc.diagnostics.truncate(diag_start);
                    self.acc.proofs.truncate(proof_start);
                    self.acc.warnings.truncate(warn_start);
                    self.acc.kernel_witnesses.truncate(kw_start);
                    self.acc.farkas_kernel_audited = farkas_start;
                    let delta = worker.take_delta();
                    self.apply_delta(delta);
                }
            }
        }
    }

    fn scan_fn_old_usage(f: &FnDecl) -> (bool, bool) {
        struct OldUsageScan {
            in_old: bool,
            has_old: bool,
            has_old_array: bool,
        }
        impl<'ast> AstVisitor<'ast> for OldUsageScan {
            fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
            fn visit_pattern(&mut self, _: &'ast Pattern) {}
            fn visit_expr(&mut self, expr: &'ast Expr) {
                match &expr.kind {
                    ExprKind::Old(inner) => {
                        self.has_old = true;
                        let prev = self.in_old;
                        self.in_old = true;
                        self.visit_expr(inner);
                        self.in_old = prev;
                    }
                    ExprKind::Index { target, index } => {
                        if self.in_old || matches!(target.kind, ExprKind::Old(_)) {
                            self.has_old = true;
                            self.has_old_array = true;
                        }
                        self.visit_expr(target);
                        self.visit_expr(index);
                    }
                    ExprKind::Quantifier { lo, hi, body, .. } => {
                        if self.in_old {
                            self.has_old_array = true;
                        }
                        self.visit_expr(lo);
                        self.visit_expr(hi);
                        self.visit_expr(body);
                    }
                    ExprKind::Call { callee, args } => {
                        if is_list_view_call_expr(callee, args.len())
                            && (self.in_old || matches!(args[0].value.kind, ExprKind::Old(_)))
                        {
                            self.has_old = true;
                            self.has_old_array = true;
                        }
                        if self.in_old {
                            if let ExprKind::Ident(fname) = &callee.kind
                                && matches!(
                                    fname.as_str(),
                                    "bytes_read_u16_le"
                                        | "bytes_read_u16_be"
                                        | "bytes_read_u32_le"
                                        | "bytes_read_u32_be"
                                        | "bytes_read_u64_le"
                                        | "bytes_read_u64_be"
                                        | "bytes_get"
                                )
                            {
                                self.has_old_array = true;
                            } else if let ExprKind::Field { field, .. } = &callee.kind
                                && matches!(
                                    field.as_str(),
                                    "get"
                                        | "read_u16_le"
                                        | "read_u16_be"
                                        | "read_u32_le"
                                        | "read_u32_be"
                                        | "read_u64_le"
                                        | "read_u64_be"
                                )
                            {
                                self.has_old_array = true;
                            }
                        }
                        walk_expr(self, expr);
                    }
                    ExprKind::QuoteExpr(_)
                    | ExprKind::QuoteItems(_)
                    | ExprKind::QuoteMatchArms(_) => {}
                    _ => walk_expr(self, expr),
                }
            }
        }
        let mut scan = OldUsageScan {
            in_old: false,
            has_old: false,
            has_old_array: false,
        };
        for ens in &f.ensures {
            scan.visit_expr(ens);
        }
        scan.visit_block(&f.body);
        (scan.has_old, scan.has_old_array)
    }

    #[allow(clippy::too_many_arguments)]
    fn seed_inout_old_snapshots(
        &mut self,
        dot_path: &str,
        flat_path: &str,
        ty: &TypeExpr,
        span: Span,
        depth: usize,
        fn_has_old: bool,
        fn_has_old_array: bool,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        let old_k = format!("old__{}", flat_path);
        self.fn_state.cur_used_idents.insert(old_k.clone());
        if let Some(tn) = self.fn_state.cur_var_type_names.get(dot_path).cloned() {
            self.fn_state.cur_var_type_names.insert(old_k.clone(), tn);
        }
        if let Some(esk) = self.container_elem_scalar_kind(ty) {
            self.fn_state.cur_elem_int_kinds.insert(old_k.clone(), esk);
        }
        if self.is_repr_int_ty(ty) {
            let cur_abs = env.get_int(dot_path);
            env.set_int(old_k.clone(), cur_abs);
            env.diffs.insert((dot_path.to_string(), old_k.clone()), 0);
            env.diffs.insert((old_k.clone(), dot_path.to_string()), 0);
            env.add_linear_var_eq(&old_k, dot_path);
            smt_int_vars.insert(old_k.clone());
            smt_premises.push((
                Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Eq,
                        left: Box::new(Expr {
                            kind: ExprKind::Ident(old_k.clone()),
                            span,
                            id: Default::default(),
                        }),
                        right: Box::new(Expr {
                            kind: ExprKind::Ident(dot_path.to_string()),
                            span,
                            id: Default::default(),
                        }),
                    },
                    span,
                    id: Default::default(),
                },
                BTreeMap::new(),
            ));
            self.propagate_int_var_kind(&old_k, dot_path, Some(ty));
            return;
        }
        if let Some(fsort) = self.float_sort_of_ty(ty) {
            if let Some((lo, hi)) = env.floats.get(dot_path).copied() {
                env.set_float(old_k.clone(), lo, hi);
            }
            self.fn_state.cur_float_sorts.insert(old_k.clone(), fsort);
            smt_premises.push((
                Self::make_bind_eq(
                    old_k,
                    Expr {
                        kind: ExprKind::Ident(dot_path.to_string()),
                        span,
                        id: Default::default(),
                    },
                    span,
                ),
                BTreeMap::new(),
            ));
            return;
        }
        if self.is_bool_ty(ty) {
            self.fn_state.cur_bool_vars.insert(old_k.clone());
            smt_premises.push((
                Self::make_bind_eq(
                    old_k,
                    Expr {
                        kind: ExprKind::Ident(dot_path.to_string()),
                        span,
                        id: Default::default(),
                    },
                    span,
                ),
                BTreeMap::new(),
            ));
            return;
        }
        if let Some(gvs) = self.ghost_view_sort_of_ty(ty) {
            self.fn_state.cur_ghost_view_sorts.insert(old_k.clone(), gvs);
            self.fn_state
                .cur_ghost_view_sorts
                .insert(dot_path.to_string(), gvs);
            smt_premises.push((
                Self::make_bind_eq(
                    old_k,
                    Expr {
                        kind: ExprKind::Ident(dot_path.to_string()),
                        span,
                        id: Default::default(),
                    },
                    span,
                ),
                BTreeMap::new(),
            ));
            return;
        }
        let base_ty = self.resolve_base_type(ty);
        let (is_seq, is_indexable) = match &base_ty {
            TypeExpr::Array { .. } => (true, true),
            TypeExpr::Named { name, .. } => match name.as_str() {
                "List" | "Bytes" | "BytesSlice" | "Span" | "MutSpan" => (true, true),
                "Text" => (true, false),
                _ => (false, false),
            },
            _ => (false, false),
        };
        if is_seq {
            if fn_has_old {
                let lk = format!("__len__{}", flat_path);
                let old_lk = format!("__len__old__{}", flat_path);
                self.fn_state.cur_used_idents.insert(old_lk.clone());
                let cur_len = env.get_int(&lk);
                env.set_int(old_lk.clone(), cur_len);
                env.diffs.insert((lk.clone(), old_lk.clone()), 0);
                env.diffs.insert((old_lk.clone(), lk.clone()), 0);
                env.add_linear_var_eq(&old_lk, &lk);
                smt_int_vars.insert(lk.clone());
                smt_int_vars.insert(old_lk.clone());
                smt_premises.push((
                    Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(Expr {
                                kind: ExprKind::Ident(old_lk),
                                span,
                                id: Default::default(),
                            }),
                            right: Box::new(Expr {
                                kind: ExprKind::Ident(lk),
                                span,
                                id: Default::default(),
                            }),
                        },
                        span,
                        id: Default::default(),
                    },
                    BTreeMap::new(),
                ));
                if fn_has_old_array && is_indexable {
                    let ak = format!("__arr__{}", flat_path);
                    let old_ak = format!("__arr__old__{}", flat_path);
                    let elem_sort = self.container_smt_array_elem_sort(ty);
                    if let Some(esort) = elem_sort.clone() {
                        self.fn_state
                            .cur_array_elem_sorts
                            .insert(ak.clone(), esort.clone());
                        self.fn_state
                            .cur_array_elem_sorts
                            .insert(old_ak.clone(), esort.clone());
                        if esort != crate::smt::SmtArrayElemSort::Unsupported {
                            self.fn_state.cur_used_idents.insert(old_ak.clone());
                            if esort == crate::smt::SmtArrayElemSort::Int {
                                self.fn_state.cur_old_arr_vars.insert(old_ak.clone());
                            }
                            if let Some(esk) = self.container_elem_scalar_kind(ty) {
                                self.fn_state.cur_elem_int_kinds.insert(old_ak.clone(), esk);
                            }
                            smt_premises.push((
                                Self::make_bind_eq(
                                    old_ak,
                                    Expr {
                                        kind: ExprKind::Ident(ak),
                                        span,
                                        id: Default::default(),
                                    },
                                    span,
                                ),
                                BTreeMap::new(),
                            ));
                        }
                    }
                    for (ef_name, ef_sort) in self.list_elem_record_soa_fields(ty) {
                        let fak = format!("__arr__{}__f_{}", flat_path, ef_name);
                        let old_fak = format!("__arr__old__{}__f_{}", flat_path, ef_name);
                        self.fn_state.cur_used_idents.insert(old_fak.clone());
                        self.fn_state
                            .cur_array_elem_sorts
                            .insert(fak.clone(), ef_sort.clone());
                        self.fn_state
                            .cur_array_elem_sorts
                            .insert(old_fak.clone(), ef_sort);
                        smt_premises.push((
                            Self::make_bind_eq(
                                old_fak,
                                Expr {
                                    kind: ExprKind::Ident(fak),
                                    span,
                                    id: Default::default(),
                                },
                                span,
                            ),
                            BTreeMap::new(),
                        ));
                    }
                    self.seed_list_view_old_snapshot(flat_path, ty, span, smt_premises);
                }
            }
            // Note: do NOT `return` early here! `Span` / `MutSpan` / `Bytes` are defined as
            // `record`s in `std/` with explicit fields (e.g. `MutSpan.len`), so we must also
            // descend into `self.defs.records` below to seed `old__self__<field>` snapshots.
        }
        if let TypeExpr::Named { name: tname, args, .. } = base_ty {
            if fn_has_old && self.smt.adt_registry.enums.contains_key(&tname) {
                self.fn_state.cur_adt_vars.insert(old_k.clone(), tname.clone());
                self.fn_state
                    .cur_adt_vars
                    .entry(dot_path.to_string())
                    .or_insert(tname);
                smt_premises.push((
                    Self::make_bind_eq(
                        old_k,
                        Expr {
                            kind: ExprKind::Ident(dot_path.to_string()),
                            span,
                            id: Default::default(),
                        },
                        span,
                    ),
                    BTreeMap::new(),
                ));
                return;
            }
            if depth < 3
                && let Some(rec) = self.defs.records.get(&tname).cloned()
            {
                let bindings = if rec.type_params.is_empty() {
                    BTreeMap::new()
                } else {
                    resolve_type_args(&rec.type_params, &rec.type_param_defaults, None, &args).0
                };
                for fld in &rec.fields {
                    let fty = if bindings.is_empty() {
                        fld.ty.clone()
                    } else {
                        instantiate_type_expr(&fld.ty, &bindings)
                    };
                    let fdot = format!("{}.{}", dot_path, fld.name);
                    let fflat = format!("{}__{}", flat_path, fld.name);
                    self.seed_inout_old_snapshots(
                        &fdot,
                        &fflat,
                        &fty,
                        span,
                        depth + 1,
                        fn_has_old,
                        fn_has_old_array,
                        env,
                        smt_int_vars,
                        smt_premises,
                    );
                }
            }
        }
    }
}
