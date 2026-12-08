use super::*;

impl CheckerCtx {
    pub(super) fn check_fn(&mut self, f: &FnDecl) {
        let diag_start = self.diagnostics.len();
        let named = graph_calls::named_graph_calls(f, |op| self.all_fns.get(op)
            .is_some_and(|d|d.is_pure && d.params.iter().all(|p|!p.is_inout)));
        if f.is_evolution_lens_fn() {
            return;
        }
        // Layer-3 `proof fn` / `proof { ... }` blocks are verified by the zero-dep De Bruijn LCF
        // kernel pass in `check_program_with_options` (gated behind `import std.proof`).
        let is_layer3_proof_fn = f.attrs.iter().any(|a| a.name == "proof.fn")
            || f.body
                .stmts
                .iter()
                .any(|s| matches!(s, Stmt::Ghost { proof_steps: Some(_), .. }));
        if is_layer3_proof_fn {
            return;
        }
        let f = named.as_ref().unwrap_or(f);
        let prev_tp = self.cur_type_params.clone();
        let prev_bounds = self.cur_type_param_bounds.clone();
        let prev_unsafe = self.in_unsafe;
        let prev_ghost = self.in_ghost;
        let prev_revealed = std::mem::take(&mut self.cur_revealed_fns);
        let prev_gv_sorts = std::mem::take(&mut self.cur_ghost_view_sorts);
        let prev_floats = std::mem::take(&mut self.cur_float_sorts);
        let prev_bools = std::mem::take(&mut self.cur_bool_vars);
        let prev_shadowed_consts = std::mem::take(&mut self.cur_shadowed_consts);
        let prev_used_idents = std::mem::take(&mut self.cur_used_idents);
        let prev_call_ret_syms = std::mem::take(&mut self.cur_call_ret_syms);
        let prev_resolved_calls = std::mem::take(&mut self.cur_resolved_calls);
        let prev_outer_mutable_vars = std::mem::take(&mut self.cur_outer_mutable_vars);
        let prev_closure_mutated_vars = std::mem::take(&mut self.cur_closure_mutated_vars);
        let prev_file_id = self.cur_file_id;
        let prev_ssa_counter = self.ssa_counter;
        let prev_fn_name = self.cur_fn_name.replace(f.name.clone());
        let prev_fn_span = self.cur_fn_span.replace(f.span);
        let prev_adt_vars = std::mem::take(&mut self.cur_adt_vars);
        let prev_adt_subterms = std::mem::take(&mut self.cur_adt_subterms);
        let prev_fn_decreases = std::mem::take(&mut self.cur_fn_decreases);
        self.ssa_counter = 0;
        self.in_unsafe = f.is_unsafe;
        self.in_ghost = f.is_ghost;
        if f.span.file_id != 0 {
            self.cur_file_id = f.span.file_id;
        }
        for tp in &f.type_params {
            self.cur_type_params.insert(tp.clone());
        }
        for (k, v) in &f.type_param_bounds {
            self.cur_type_param_bounds.insert(k.clone(), v.clone());
        }
        for p in &f.params {
            self.check_type_bounds(&p.ty, p.span);
        }
        if let Some(rt) = &f.ret_ty {
            self.check_type_bounds(rt, f.span);
        }

        // Pre-populate `cur_used_idents` BEFORE creating ANY verifier-synthesized symbols
        // (`old__*`, `__len__*`, `__arr__*`, `__up_*`, `__uc_*`, `__sh_*`, `__ssa_*`, `__call_ret_*`)!
        for p in &f.params {
            self.cur_used_idents.insert(p.name.clone());
            if let Some(pred) = &p.predicate {
                collect_all_idents_expr(pred, &mut self.cur_used_idents);
            }
        }
        for cname in self.consts.keys() {
            self.cur_used_idents.insert(cname.clone());
        }
        for (tp, pred) in &f.type_param_where {
            self.cur_used_idents.insert(tp.clone());
            collect_all_idents_expr(pred, &mut self.cur_used_idents);
        }
        for req in &f.requires {
            collect_all_idents_expr(req, &mut self.cur_used_idents);
        }
        for ens in &f.ensures {
            collect_all_idents_expr(ens, &mut self.cur_used_idents);
        }
        for dec in &f.decreases {
            collect_all_idents_expr(dec, &mut self.cur_used_idents);
        }
        collect_all_idents_block(&f.body, &mut self.cur_used_idents);

        let mut rec_cycle_fns: BTreeSet<String> = BTreeSet::new();
        if let Some(&cid) = self.recursive_sccs.get(&f.name) {
            for (fnm, &c) in self.recursive_sccs.iter() {
                if c == cid {
                    rec_cycle_fns.insert(fnm.clone());
                }
            }
        }
        let mut env = L0Env {
            pure_fns: self.pure_fns.clone(),
            pure_fn_overloads: self.pure_fn_overloads.clone(),
            type_aliases: self.type_aliases.clone(),
            rec_cycle_fns,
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
            .consts
            .iter()
            .map(|(k, (c, iv, fv))| (k.clone(), c.clone(), *iv, *fv))
            .collect();
        for (cname, cdecl, iv, fv) in const_entries {
            let def_pkg = self
                .file_packages
                .get(cdecl.span.file_id as usize)
                .copied()
                .unwrap_or(0);
            let reachable = self.is_symbol_visible_quiet(&cname, cdecl.span.file_id, Span::default())
                || self
                    .file_visibility
                    .get(self.cur_file_id as usize)
                    .is_some_and(|vis| vis.qualified_spans.values().any(|pkgs| pkgs.contains(&def_pkg)));
            if !reachable {
                continue;
            }
            if raw_param_names.contains(&cname) {
                self.cur_shadowed_consts.insert(cname);
                continue;
            }
            let eff_cname = if cname == "result" || cname.contains("__") {
                self.cur_shadowed_consts.insert(cname.clone());
                let fresh = self.fresh_internal_name("__uc");
                canon_map.insert(cname, fresh.clone());
                fresh
            } else {
                cname
            };
            let was_canonicalized = eff_cname.starts_with("__uc_");
            var_types.insert(eff_cname.clone(), cdecl.ty.clone());
            if let Some(n) = iv {
                env.set_int(&eff_cname, AbsInt::exact(n as i128));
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
                self.cur_float_sorts.insert(eff_cname.clone(), fsort);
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
                self.cur_bool_vars.insert(eff_cname.clone());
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
        collect_lambda_mutated_vars_block(&f_canon.body, &mut self.cur_closure_mutated_vars);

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
                    self.diagnostics.push(Diagnostic {
                        code: "E0202".into(),
                        message: format!(
                            "`inout` parameter `{}` of `{}` cannot have a default value",
                            p.name, f.name
                        ),
                        span: def.span,
                        notes: vec![],
                        counterexample: BTreeMap::new(),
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
                    let def_ty = self.infer_expr_type_expected(def, Some(&p.ty), &def_var_types);
                    if !self.types_compatible(&p.ty, &def_ty) {
                        self.diagnostics.push(Diagnostic {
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
                            counterexample: BTreeMap::new(),
                        });
                    }
                    self.check_expr_satisfies_type(
                        def,
                        &p.ty,
                        &def_env,
                        &def_smt_vars,
                        &def_smt_premises,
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
        for p in &f_canon.params {
            let eff_ty = p.effective_type();
            self.check_dyn_type_valid(&eff_ty, p.span);
            var_types.insert(p.name.clone(), eff_ty.clone());
            if p.is_inout {
                mutable_vars.insert(p.name.clone());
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
            // Snapshot entry state `old__p` (and `old__p__field`) for `inout` parameters so `ensures` can prove `old(...)`!
            if p.is_inout {
                let old_k = format!("old__{}", p.name);
                self.cur_used_idents.insert(old_k.clone());
                if self.is_int_type_name(&p.ty.display_name()) {
                    let cur_abs = env.get_int(&p.name);
                    env.set_int(old_k.clone(), cur_abs);
                    env.diffs.insert((p.name.clone(), old_k.clone()), 0);
                    env.diffs.insert((old_k.clone(), p.name.clone()), 0);
                    env.add_linear_var_eq(&old_k, &p.name);
                    smt_int_vars.insert(old_k.clone());
                    smt_premises.push((
                        Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Eq,
                                left: Box::new(Expr { kind: ExprKind::Ident(old_k), span: p.span , id: Default::default() }),
                                right: Box::new(Expr { kind: ExprKind::Ident(p.name.clone()), span: p.span , id: Default::default() }),
                            },
                            span: p.span,
                         id: Default::default() },
                        BTreeMap::new(),
                    ));
                } else if let Some(fsort) = self.float_sort_of_ty(&p.ty) {
                    if let Some((lo, hi)) = env.floats.get(&p.name).copied() {
                        env.set_float(old_k.clone(), lo, hi);
                    }
                    self.cur_float_sorts.insert(old_k.clone(), fsort);
                    smt_premises.push((
                        Self::make_bind_eq(
                            old_k,
                            Expr { kind: ExprKind::Ident(p.name.clone()), span: p.span , id: Default::default() },
                            p.span,
                        ),
                        BTreeMap::new(),
                    ));
                } else if self.is_bool_ty(&p.ty) {
                    self.cur_bool_vars.insert(old_k.clone());
                    smt_premises.push((
                        Self::make_bind_eq(
                            old_k,
                            Expr { kind: ExprKind::Ident(p.name.clone()), span: p.span , id: Default::default() },
                            p.span,
                        ),
                        BTreeMap::new(),
                    ));
                } else if let Some(gvs) = self.ghost_view_sort_of_ty(&p.ty) {
                    self.cur_ghost_view_sorts.insert(old_k.clone(), gvs);
                    self.cur_ghost_view_sorts.insert(p.name.clone(), gvs);
                    smt_premises.push((
                        Self::make_bind_eq(
                            old_k,
                            Expr { kind: ExprKind::Ident(p.name.clone()), span: p.span, id: Default::default() },
                            p.span,
                        ),
                        BTreeMap::new(),
                    ));
                } else if let TypeExpr::Named { name: rname, .. } = self.resolve_base_type(&p.ty) {
                    if let Some(rec) = self.records.get(&rname).cloned() {
                        for fld in &rec.fields {
                            let fk = format!("{}.{}", p.name, fld.name);
                            let ok = format!("old__{}__{}", p.name, fld.name);
                            self.cur_used_idents.insert(ok.clone());
                            if self.is_int_type_name(&fld.ty.display_name()) {
                                let cur_abs = env.get_int(&fk);
                                env.set_int(ok.clone(), cur_abs);
                                env.diffs.insert((fk.clone(), ok.clone()), 0);
                                env.diffs.insert((ok.clone(), fk.clone()), 0);
                                env.add_linear_var_eq(&ok, &fk);
                                smt_int_vars.insert(ok.clone());
                                smt_premises.push((
                                    Expr {
                                        kind: ExprKind::Binary {
                                            op: BinOp::Eq,
                                            left: Box::new(Expr { kind: ExprKind::Ident(ok), span: p.span , id: Default::default() }),
                                            right: Box::new(Expr { kind: ExprKind::Ident(fk), span: p.span , id: Default::default() }),
                                        },
                                        span: p.span,
                                     id: Default::default() },
                                    BTreeMap::new(),
                                ));
                            } else if let Some(gvs) = self.ghost_view_sort_of_ty(&fld.ty) {
                                self.cur_ghost_view_sorts.insert(ok.clone(), gvs);
                                self.cur_ghost_view_sorts.insert(fk.clone(), gvs);
                                smt_premises.push((
                                    Self::make_bind_eq(
                                        ok,
                                        Expr { kind: ExprKind::Ident(fk), span: p.span, id: Default::default() },
                                        p.span,
                                    ),
                                    BTreeMap::new(),
                                ));
                            }
                        }
                    }
                }
            }
        }
        if let Some(rt) = &f_canon.ret_ty {
            self.check_dyn_type_valid(rt, f_canon.span);
        }

        // 2. Assume function `requires`
        for req in &f_canon.requires {
            env.assume_expr(req, None);
            env.assume_float_expr(req, None);
            smt_premises.push((req.clone(), BTreeMap::new()));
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
            self.cur_fn_decreases.push((orig_d, snap));
        }

        // 3. Static Effect, Purity & Memory Contract Checks (`async`, `pure`, `@mem.no_heap`, `@mem.fip`, `@mem.arena`, Tier-2 Escape & Stack Promotion)
        let no_heap = f.attrs.iter().any(|a| a.name == "mem.no_heap");
        let is_fip = f.attrs.iter().any(|a| a.name == "mem.fip");
        let is_arena = f.attrs.iter().any(|a| a.name == "mem.arena");
        let non_esc = if f.is_ghost {
            BTreeSet::new()
        } else {
            analyze_function_escapes(f)
        };
        if !non_esc.is_empty() {
            self.non_escaping_vars.insert(f.name.clone(), non_esc.clone());
        }
        let scalar_only_records: BTreeSet<String> = self
            .records
            .iter()
            .filter(|(_, r)| {
                !r.attrs.iter().any(|a| a.name == "ffi.repr" || a.name == "ffi.packed")
                    && r.fields.iter().all(|fl| {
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
        let effective_ghost = f.is_ghost || self.inferred_ghost_fns.contains(&f.name);
        let stack_promo = if effective_ghost {
            BTreeSet::new()
        } else {
            compute_stack_promotable_vars(f, &non_esc, &scalar_only_records)
        };
        if !stack_promo.is_empty() {
            self.stack_promotable_vars
                .insert(f.name.clone(), stack_promo.clone());
        }
        let is_checkfree = f.attrs.iter().any(|a| a.name == "verify.checkfree");
        self.fn_summaries.insert(
            f.name.clone(),
            MirFnSummary {
                name: f.name.clone(),
                is_pure: f.is_pure || self.inferred_pure_fns.contains(&f.name),
                is_ghost: effective_ghost,
                is_fip,
                is_arena,
                is_no_heap_alloc: no_heap,
                is_checkfree,
                param_count: f.params.len(),
                non_escaping_locals: non_esc.into_iter().collect(),
                stack_promotable_locals: stack_promo.into_iter().collect(),
                inferred_ret_interval: None,
            },
        );
        if !effective_ghost {
            let prev_io_caps = self.cur_io_caps.clone();
            self.cur_io_caps = f.declared_io_caps();
            self.check_block_effects(&f.body, f.is_async, f.is_pure, no_heap, &f.name, false);
            self.cur_io_caps = prev_io_caps;
            if is_fip {
                let non_alloc_builtins: BTreeSet<&str> = BUILTIN_SIGS
                    .iter()
                    .filter(|b| !b.allocates)
                    .map(|b| b.name)
                    .collect();
                let fip_diags = verify_fip_function(f, &self.fip_fns, &self.no_heap_fns, &non_alloc_builtins);
                if fip_diags.is_empty() {
                    self.fip_verified_fns.insert(f.name.clone());
                    self.proofs.push(ProofRecord {
                        obligation: format!("@mem.fip zero-net-alloc proof for `{}`", f.name),
                        tier: ProofTier::L0Fast,
                        span: f.span,
                    });
                } else {
                    self.diagnostics.extend(fip_diags);
                }
            }
            if is_arena {
                let is_rc_ty = |t: &TypeExpr| -> bool {
                    let base = self.resolve_base_type(t);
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
                    self.arena_verified_fns.insert(f.name.clone());
                    self.proofs.push(ProofRecord {
                        obligation: format!("@mem.arena Tier-2 slab scope safety proof for `{}`", f.name),
                        tier: ProofTier::L0Fast,
                        span: f.span,
                    });
                } else {
                    self.diagnostics.extend(arena_diags);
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
        for cname in self.consts.keys() {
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
        let prev_auto_mutate = self.cur_auto_mutate_self.take();
        // Automatic `mutate` for `inout self` methods on invariant-bearing records (Milestone M1):
        // Allows ergonomic multi-field updates on `self` inside `impl T` methods without manual
        // `mutate self { ... }` wrapping, while strictly verifying `T`'s invariants on normal exit
        // and every early `return`.
        if f_canon
            .params
            .first()
            .is_some_and(|p| p.name == "self" && p.is_inout)
        {
            if let Some(self_ty) = var_types.get("self").cloned() {
                let rec_name = type_head_name(&self.resolve_base_type(&self_ty));
                if let Some(rec) = self.records.get(&rec_name).cloned() {
                    let has_inv = !rec.where_clauses.is_empty()
                        || rec.fields.iter().any(|fl| {
                            fl.predicate.is_some()
                                || self
                                    .type_aliases
                                    .get(&fl.ty.display_name())
                                    .is_some_and(|a| a.predicate.is_some())
                        });
                    if has_inv
                        && super::purity_ghost::block_mutates_target_field_outside_mutate(
                            &alpha_body,
                            "self",
                        )
                    {
                        active_mutate = Some("self".to_string());
                        self.cur_auto_mutate_self = Some((rec, smt_premises.clone()));
                    }
                }
            }
        }
        let prev_in_ghost = self.in_ghost;
        let prev_ghost_locals = self.cur_ghost_local_vars.clone();
        if effective_ghost {
            self.in_ghost = true;
        }
        let pre_body_env = env.clone();
        let pre_body_smt_vars = smt_int_vars.clone();
        let pre_body_premises = smt_premises.clone();
        let pre_body_var_types = var_types.clone();
        let pre_body_mut_vars = mutable_vars.clone();
        let pre_body_adt_vars = self.cur_adt_vars.clone();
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
        self.in_ghost = prev_in_ghost;
        self.cur_ghost_local_vars = prev_ghost_locals;
        let finished_auto_mutate =
            std::mem::replace(&mut self.cur_auto_mutate_self, prev_auto_mutate);
        if !saw_return {
            if let Some((rec, pre_premises)) = finished_auto_mutate {
                self.verify_record_invariants_after_mutate(
                    "self",
                    &rec,
                    &alpha_body,
                    &env,
                    &smt_int_vars,
                    &pre_premises,
                    &smt_premises,
                    f.span,
                );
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
                let actual_ty = self.infer_expr_type_expected(ret_expr, Some(ret_ty), &var_types);
                if !self.types_compatible(ret_ty, &actual_ty) {
                    self.diagnostics.push(Diagnostic {
                        code: "E0205".into(),
                        message: format!(
                            "return type mismatch in `{}`: expected `{}`, found `{}`",
                            f_canon.name,
                            ret_ty.display_name(),
                            actual_ty.display_name()
                        ),
                        span: ret_expr.span,
                        notes: vec![],
                        counterexample: BTreeMap::new(),
                    });
                }
                self.check_expr_satisfies_type(
                    ret_expr,
                    ret_ty,
                    &env,
                    &smt_int_vars,
                    &smt_premises,
                    &format!("return value of `{}`", f_canon.name),
                    ret_expr.span,
                );
            }
            let has_induct_attr = f.attrs.iter().any(|a| {
                let n = a.name.as_str();
                n == "verify.induct" || n == "induct" || n.ends_with(".induct")
            });
            for ens in &f_canon.ensures {
                self.check_ensures_with_auto_induction(
                    &f_canon,
                    ens,
                    Some(ret_expr),
                    &alpha_body,
                    has_induct_attr,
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
            // I4 + E1: Interprocedural Pure Return Summary Inference — automatically infer
            // `[lo, hi]` intervals, exact affine equalities, branch-relational bounds (min/max/abs/clamp),
            // and List/Text length summaries for unannotated `pure fn`s so callers discharge
            // bounds, refinement, and overflow proofs with ZERO annotations!
            if !saw_return && self.diagnostics.len() == diag_start && self.may_infer_pure_summary(f) {
                let mut inferred_ens = Vec::new();
                let mut inferred_interval: Option<(i64, i64)> = None;

                let is_int_ret = f
                    .ret_ty
                    .as_ref()
                    .is_some_and(|rt| self.is_int_type_name(&self.resolve_base_type(rt).display_name()));

                if is_int_ret {
                    let abs = eval_abs_int_branch_sensitive(&env, ret_expr);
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

                let rel_ens = self.infer_pure_relational_and_length_ensures(
                    f,
                    &f_canon,
                    ret_expr,
                    &env,
                    &smt_int_vars,
                    &smt_premises,
                    inferred_interval.map(|(lo, _)| lo),
                );
                inferred_ens.extend(rel_ens);

                if !inferred_ens.is_empty() {
                    if let Some(af) = Arc::make_mut(&mut self.all_fns).get_mut(&f.name) {
                        if af.span == f.span {
                            af.ensures.extend(inferred_ens.clone());
                        }
                    }
                    if let Some(ov) = Arc::make_mut(&mut self.fn_overloads).get_mut(&f.name) {
                        for cand in ov.iter_mut() {
                            if cand.span == f.span {
                                cand.ensures.extend(inferred_ens.clone());
                            }
                        }
                    }
                    // Drop `env` first so `Arc::strong_count == 1` and `Arc::make_mut` mutates in-place (zero clone!).
                    drop(env);
                    if let Some(pf) = Arc::make_mut(&mut self.pure_fns).get_mut(&f.name) {
                        if pf.span == f.span {
                            pf.ensures.extend(inferred_ens.clone());
                        }
                    }
                    if let Some(pov) = Arc::make_mut(&mut self.pure_fn_overloads).get_mut(&f.name) {
                        for cand in pov.iter_mut() {
                            if cand.span == f.span {
                                cand.ensures.extend(inferred_ens.clone());
                            }
                        }
                    }
                    if let Some((lo, hi)) = inferred_interval {
                        if let Some(sum) = self.fn_summaries.get_mut(&f.name) {
                            sum.inferred_ret_interval = Some((lo, hi));
                        }
                    }
                }
            }
        } else if !saw_return {
            let has_induct_attr = f.attrs.iter().any(|a| {
                let n = a.name.as_str();
                n == "verify.induct" || n == "induct" || n.ends_with(".induct")
            });
            for ens in &f_canon.ensures {
                self.check_ensures_with_auto_induction(
                    &f_canon,
                    ens,
                    None,
                    &alpha_body,
                    has_induct_attr,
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
                    &self.proved_safe_indices,
                    &self.proved_no_overflow,
                    &self.proved_nonzero_divs,
                    &self.infallible_casts,
                    &is_flt_expr,
                );
                if cf_diags.is_empty() {
                    self.checkfree_verified_fns.insert(f.name.clone());
                    self.proofs.push(ProofRecord {
                        obligation: format!("@verify.checkfree zero-runtime-checks proof for `{}`", f.name),
                        tier: ProofTier::L0Fast,
                        span: f.span,
                    });
                } else {
                    self.diagnostics.extend(cf_diags);
                }
            }
        }
        if !self.linear_records.is_empty() {
                let infer_linear_ty = |e: &Expr, lmap: &BTreeMap<String, String>| -> Option<String> {
                    match &e.kind {
                        ExprKind::RecordLit { name, .. } => Some(name.clone()),
                        ExprKind::Ident(v) => lmap.get(v).cloned().or_else(|| {
                            var_types
                                .get(v)
                                .and_then(|t| type_expr_to_linear_name(t, &self.linear_records))
                        }),
                        ExprKind::Try(inner) => {
                            let base = match &inner.kind {
                                ExprKind::Ident(v) => lmap.get(v).cloned(),
                                _ => {
                                    let t = self.infer_expr_type(inner, &var_types);
                                    type_expr_to_linear_name(&t, &self.linear_records)
                                }
                            }?;
                            unwrap_try_linear_ty(&base, &self.linear_records)
                        }
                        ExprKind::Tuple(elems) => {
                            let mut has_lin = false;
                            let mut slots = Vec::with_capacity(elems.len());
                            for el in elems {
                                let t = self.infer_expr_type(el, &var_types);
                                if let Some(ln) = type_expr_to_linear_name(&t, &self.linear_records)
                                    .filter(|s| is_linear_ty_name(s, &self.linear_records))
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
                                None
                            }
                        }
                        ExprKind::Match { .. } | ExprKind::If { .. } | ExprKind::Block(_) => {
                            let t = self.infer_expr_type(e, &var_types);
                            type_expr_to_linear_name(&t, &self.linear_records)
                        }
                        ExprKind::Call { callee, args } => {
                            match &callee.kind {
                                ExprKind::Ident(fnm) => {
                                    if (fnm == "Ok" || fnm == "Err" || fnm == "Some") && args.len() == 1 {
                                        let arg_t = self.infer_expr_type(&args[0].value, &var_types);
                                        if let Some(an) = type_expr_to_linear_name(&arg_t, &self.linear_records) {
                                            if is_linear_ty_name(&an, &self.linear_records) {
                                                return Some(match fnm.as_str() {
                                                    "Ok" => format!("Result[{},_]", an),
                                                    "Err" => format!("Result[_,{}]", an),
                                                    _ => format!("Option[{}]", an),
                                                });
                                            }
                                        }
                                    }
                                    if let Some(vinfo) = self.enum_variants.get(fnm) {
                                        if self.linear_records.contains(&vinfo.enum_name) {
                                            return Some(vinfo.enum_name.clone());
                                        }
                                    }
                                    self.all_fns.get(fnm).and_then(|fd| {
                                        fd.ret_ty
                                            .as_ref()
                                            .and_then(|rt| type_expr_to_linear_name(rt, &self.linear_records))
                                    })
                                }
                                ExprKind::Field { target, field } => {
                                    // Enum variant ctor `Result.Ok(tok)` / `Result.Err(tok)` / `Option.Some(tok)` / `TxStep.Fail(ft, err)`
                                    if (field == "Ok" || field == "Err" || field == "Some") && args.len() == 1 {
                                        let arg_t = self.infer_expr_type(&args[0].value, &var_types);
                                        if let Some(an) = type_expr_to_linear_name(&arg_t, &self.linear_records) {
                                            if is_linear_ty_name(&an, &self.linear_records) {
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
                                        if let Some(vinfo) = self.enum_variants.get(&q) {
                                            if self.linear_records.contains(&vinfo.enum_name) {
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
                                                    type_expr_to_linear_name(t, &self.linear_records)
                                                })
                                            })
                                            .or_else(|| Some(s.clone())),
                                        _ => {
                                            let rt = self.infer_expr_type(target, &var_types);
                                            type_expr_to_linear_name(&rt, &self.linear_records)
                                        }
                                    };
                                    recv_name.and_then(|rty| {
                                        self.resolve_method_sig(&named_ty(&rty), field)
                                            .or_else(|| self.resolve_assoc_method_sig(&rty, field))
                                            .or_else(|| self.all_fns.get(&format!("{}::{}", rty, field)).cloned())
                                            .or_else(|| self.all_fns.get(&format!("{}.{}", rty, field)).cloned())
                                            .and_then(|fd| {
                                                fd.ret_ty.as_ref().and_then(|rt| {
                                                    type_expr_to_linear_name(rt, &self.linear_records)
                                                })
                                            })
                                    })
                                }
                                _ => None,
                            }
                        }
                        _ => None,
                    }
                };
                let is_param_borrowing =
                    |call_expr: &Expr, param_idx: usize, lmap: &BTreeMap<String, String>| -> bool {
                        let ExprKind::Call { callee, .. } = &call_expr.kind else {
                            return false;
                        };
                        let fd_opt: Option<FnDecl> = match &callee.kind {
                            ExprKind::Ident(fnm) => self.all_fns.get(fnm).cloned(),
                            ExprKind::Field { target, field } => {
                                let rty = match &target.kind {
                                    ExprKind::Ident(s) => lmap
                                        .get(s)
                                        .cloned()
                                        .or_else(|| {
                                            var_types.get(s).and_then(|t| {
                                                type_expr_to_linear_name(t, &self.linear_records)
                                            })
                                        })
                                        .or_else(|| Some(s.clone())),
                                    _ => {
                                        let rt = self.infer_expr_type(target, &var_types);
                                        type_expr_to_linear_name(&rt, &self.linear_records)
                                    }
                                };
                                rty.and_then(|r| {
                                    self.resolve_method_sig(&named_ty(&r), field)
                                        .or_else(|| self.resolve_assoc_method_sig(&r, field))
                                        .or_else(|| self.all_fns.get(&format!("{}::{}", r, field)).cloned())
                                        .or_else(|| self.all_fns.get(&format!("{}.{}", r, field)).cloned())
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
                let lin_diags = verify_linear_tokens(
                    f,
                    &self.linear_records,
                    &self.linear_enum_payloads,
                    &self.all_variants_linear_enums,
                    &infer_linear_ty,
                    &is_param_borrowing,
                );
                self.diagnostics.extend(lin_diags);
            }
        if !f.is_ghost {
            if crate::gpu_graph::has_kernel_attr(&f.attrs) {
                for p in &f.params { self.check_kernel_precision(f, &p.ty, p.span); }
                if let Some(ret) = &f.ret_ty { self.check_kernel_precision(f, ret, f.span); }
                let inlined_f = crate::gpu_graph::inline_gpu_device_calls_in_fn(f, &self.all_fns);
                let (k_diags, k_proofs) = crate::gpu_graph::verify_gpu_kernel_safety(&inlined_f);
                self.diagnostics.extend(k_diags);
                self.proofs.extend(k_proofs);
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
                    self.kernel_dispatch_contracts.insert(f.name.clone(), contract);
                }
            } else if crate::gpu_graph::has_device_attr(&f.attrs) {
                for p in &f.params { self.check_kernel_precision(f, &p.ty, p.span); }
                if let Some(ret) = &f.ret_ty { self.check_kernel_precision(f, ret, f.span); }
            }
            if crate::gpu_graph::has_gpu_graph_attr(&f.attrs) {
                let (plan, g_diags, g_proofs) =
                    crate::gpu_graph::analyze_gpu_graph_fn(f, &self.all_fns);
                self.diagnostics.extend(g_diags);
                self.proofs.extend(g_proofs);
                self.gpu_graphs.push(plan);
            }
        }
        self.cur_type_params = prev_tp;
        self.cur_type_param_bounds = prev_bounds;
        self.in_unsafe = prev_unsafe;
        self.in_ghost = prev_ghost;
        self.cur_revealed_fns = prev_revealed;
        self.cur_ghost_view_sorts = prev_gv_sorts;
        self.cur_float_sorts = prev_floats;
        self.cur_bool_vars = prev_bools;
        self.cur_shadowed_consts = prev_shadowed_consts;
        self.cur_used_idents = prev_used_idents;
        self.cur_call_ret_syms = prev_call_ret_syms;
        self.cur_resolved_calls = prev_resolved_calls;
        self.cur_outer_mutable_vars = prev_outer_mutable_vars;
        self.cur_closure_mutated_vars = prev_closure_mutated_vars;
        self.cur_file_id = prev_file_id;
        self.ssa_counter = prev_ssa_counter;
        self.cur_fn_name = prev_fn_name;
        self.cur_fn_span = prev_fn_span;
        self.cur_adt_vars = prev_adt_vars;
        self.cur_adt_subterms = prev_adt_subterms;
        self.cur_fn_decreases = prev_fn_decreases;
    }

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
                        continue;
                    }

                    if let Some(clean_name) = unshadow_semantic_name(name) {
                        self.push_semantic_binding_def(blk.span, clean_name.clone(), *span);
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
                    let pre_abs = env.eval_abs_int(value, None);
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
                            let new_abs = env.eval_abs_int(&new_expr, None);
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

                            // Wipe stale L0 facts for `vname` (and `vname.*`) BEFORE writing post-assignment facts!
                            // Without this, `var x = 1.0; x = y` leaves `x` in `finite_floats` and `floats`!
                            env.remove_var_and_fields(vname);
                            env.linear_eqs = next_lin_env.linear_eqs;
                            if let Some(sk) = v_fsk {
                                env.float_precisions.insert(vname.clone(), sk);
                            }
                            env.set_int(vname.clone(), new_abs);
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
                                smt_premises.push((
                                    Self::make_bind_eq(vname.clone(), rhs_renamed.clone(), *span),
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
                                    let rec_name = type_head_name(&self.resolve_base_type(&ty));
                                    if let Some(rec) = self.records.get(&rec_name).cloned() {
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
                                        let field_decl = rec.fields.iter().find(|f| f.name == *field);
                                        if self.in_ghost
                                            && !cur_fn.is_ghost
                                            && !field_decl.is_some_and(|f| f.is_ghost)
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
                                        if let Some(fdecl) = field_decl {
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
                                        }
                                        if let Some(bop) = assign_op_to_binop(*op) {
                                            let f_is_float = field_decl.is_some_and(|f| self.is_float_ty(&f.ty));
                                            if !f_is_float {
                                                let target_sk = field_decl.and_then(|f| self.scalar_kind_of_ty(&f.ty));
                                                let ty_dep = field_decl
                                                    .is_some_and(|f| self.type_depends_on_active_tparam(&f.ty));
                                                if matches!(bop, BinOp::Add | BinOp::Sub | BinOp::Mul) {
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
                                }
                            }
                        }
                        ExprKind::Index {
                            target: list_expr,
                            index,
                        } => {
                            if !matches!(list_expr.kind, ExprKind::Ident(_)) {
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
                            if let TypeExpr::Named { name: ln, args: la, .. } = &list_ty {
                                let ln = ln.as_str();
                                if (ln == "List" || ln == "Bytes")
                                    && expr_simple_path(list_expr).is_some()
                                {
                                    let lpath = expr_simple_path(list_expr).unwrap();
                                    let idx_proved_in_bounds = if let Some(tier) = self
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
                                    if ln == "List"
                                        && self.is_int_ty(&store_val_ty)
                                        && self.expr_smt_encodable(index)
                                        && self.expr_smt_encodable(&eff_val)
                                    {
                                        let mut idx_ren = index.clone();
                                        let mut val_ren = eff_val;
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
                Stmt::Mutate { target, body, span } => {
                    let pre_mutate_premises = smt_premises.clone();
                    let prev = active_mutate.replace(target.clone());
                    let _ = self.check_block(
                        body,
                        cur_fn,
                        env,
                        smt_int_vars,
                        smt_premises,
                        var_types,
                        mutable_vars,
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
                    let _ = self.check_block(
                        body,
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
                    let auto_invariants = if cond_muts.is_empty() {
                        self.synthesize_canonical_loop_invariants(cond, body, &mutated, env)
                    } else {
                        Vec::new()
                    };

                    // 2. Soundly widen variables mutated inside cond & body BEFORE checking cond & body!
                    // Check `cond` in a cloned environment so any side effect in `cond` cannot
                    // re-establish a stale constant in post-loop `env` when `body` also mutates it!
                    self.widen_mutated_targets(&mutated, env, smt_int_vars, smt_premises, var_types);
                    let mut body_env = env.clone();
                    let mut body_vars = smt_int_vars.clone();
                    let mut body_premises = smt_premises.clone();
                    let mut body_types = var_types.clone();
                    let mut body_mut = mutable_vars.clone();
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

                    // 3. Inductive Hypothesis: inside body, assume `invariants`, sound `auto_invariants`, AND `cond`.
                    body_env.assume_expr(cond, None);
                    if self.expr_smt_encodable(cond) {
                        body_premises.push((cond.clone(), BTreeMap::new()));
                    }
                    for inv in invariants.iter().chain(auto_invariants.iter()) {
                        body_env.assume_expr(inv, None);
                        body_env.assume_float_expr(inv, None);
                        body_premises.push((inv.clone(), BTreeMap::new()));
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
                    if (!invariants.is_empty() || !auto_invariants.is_empty()) && !block_contains_break(body) {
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
                                    self.push_semantic_binding_def(blk.span, clean_name.clone(), *span);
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
                    let iter_ty = self.resolve_base_type(&self.infer_expr_type(iter, var_types));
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
                    // 2. Now soundly widen all targets mutated inside `body` for both loop entry and post-loop exit!
                    self.widen_mutated_targets(&mutated, env, smt_int_vars, smt_premises, var_types);
                    let mut body_env = env.clone();
                    let mut body_vars = smt_int_vars.clone();
                    let mut body_premises = smt_premises.clone();
                    let mut body_types = var_types.clone();
                    let mut body_mut = mutable_vars.clone();

                    match &iter_ty {
                        TypeExpr::Named { name, args, .. } if name == "Range" => match binding {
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

}
