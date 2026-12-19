//! Call Postcondition Instantiation, Termination Decreases & OOP Sequence Mutation Snapshots.
//! Split from `contracts.rs` (`H15`).

use super::*;

impl CheckerCtx {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_call_postconditions(
        &mut self,
        label: &str,
        fdecl: &FnDecl,
        ret_ty: Option<&TypeExpr>,
        arity_ok: bool,
        inout_param_names: &BTreeSet<String>,
        mutated_inout_targets: &[(String, TypeExpr)],
        param_arg_map: &BTreeMap<String, Expr>,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        caller_var_types: &BTreeMap<String, TypeExpr>,
        span: Span,
    ) {
        let caller_nc = non_callable_idents_from_type_map(caller_var_types);
        let fdecl_param_nc = non_callable_idents_from_params(&fdecl.params);
        // Explicit recursive `decreases` verification BEFORE widening `inout` targets so
        // pre-call argument values remain intact in `env` / `smt_premises`.
        let is_rec_call = self.is_in_same_rec_cycle(fdecl);
        let explicit_rec_ok = if arity_ok && is_rec_call && !self.fn_state.cur_fn_decreases.is_empty() {
            let is_direct_self = self.fn_state.cur_fn_name.as_deref() == Some(fdecl.name.as_str());
            let callee_measures: Option<Vec<Expr>> = if is_direct_self {
                Some(self.fn_state.cur_fn_decreases.iter().map(|(e, _)| e.clone()).collect())
            } else {
                let cm = Self::flatten_decreases(&fdecl.decreases);
                if cm.len() == self.fn_state.cur_fn_decreases.len() {
                    Some(cm)
                } else {
                    None
                }
            };
            if let Some(cmeasures) = callee_measures {
                let diag_before = self.acc.diagnostics.len();
                let mut call_measures = Vec::with_capacity(cmeasures.len());
                for m in &cmeasures {
                    let cm = substitute_expr_idents_with_non_callable_env(
                        m,
                        param_arg_map,
                        &fdecl_param_nc,
                        &caller_nc,
                    );
                    let ge0 = Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Ge,
                            left: Box::new(cm.clone()),
                            right: Box::new(Expr {
                                kind: ExprKind::Int(0),
                                span,
                                id: Default::default(),
                            }),
                        },
                        span,
                        id: Default::default(),
                    };
                    self.check_predicate_obligation(
                        &ge0,
                        None,
                        env,
                        smt_int_vars,
                        smt_premises,
                        &format!("recursive call to `{}` `decreases` measure >= 0", label),
                        "E0433",
                        "E0433",
                        span,
                    );
                    call_measures.push(cm);
                }
                // Build lexicographic strict-decrease predicate:
                // (c_0 < s_0) || (c_0 == s_0 && c_1 < s_1) || ...
                let mut lex_pred: Option<Expr> = None;
                for i in 0..call_measures.len() {
                    let lt_i = Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Lt,
                            left: Box::new(call_measures[i].clone()),
                            right: Box::new(Expr {
                                kind: ExprKind::Ident(self.fn_state.cur_fn_decreases[i].1.clone()),
                                span,
                                id: Default::default(),
                            }),
                        },
                        span,
                        id: Default::default(),
                    };
                    let mut clause = lt_i;
                    for j in (0..i).rev() {
                        let eq_j = Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Eq,
                                left: Box::new(call_measures[j].clone()),
                                right: Box::new(Expr {
                                    kind: ExprKind::Ident(self.fn_state.cur_fn_decreases[j].1.clone()),
                                    span,
                                    id: Default::default(),
                                }),
                            },
                            span,
                            id: Default::default(),
                        };
                        clause = Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::And,
                                left: Box::new(eq_j),
                                right: Box::new(clause),
                            },
                            span,
                            id: Default::default(),
                        };
                    }
                    lex_pred = Some(match lex_pred {
                        None => clause,
                        Some(acc) => Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Or,
                                left: Box::new(acc),
                                right: Box::new(clause),
                            },
                            span,
                            id: Default::default(),
                        },
                    });
                }
                if let Some(lp) = lex_pred {
                    self.check_predicate_obligation(
                        &lp,
                        None,
                        env,
                        smt_int_vars,
                        smt_premises,
                        &format!("recursive call to `{}` strictly decreases termination measure", label),
                        "E0433",
                        "E0433",
                        span,
                    );
                }
                Some(self.acc.diagnostics.len() == diag_before)
            } else {
                None
            }
        } else {
            None
        };

        let is_opaque_callee = fdecl.attrs.iter().any(|a| {
            let n = a.name.as_str();
            n == "verify.opaque" || n == "opaque" || n.ends_with(".opaque")
        }) && !self.fn_state.cur_revealed_fns.contains(&fdecl.name)
            && !self.fn_state.cur_revealed_fns.contains(label);

        let callee_uses_list_view = fdecl.ensures.iter().any(expr_mentions_list_view);
        if callee_uses_list_view {
            self.fn_state.cur_uses_list_view = true;
        }
        let mut inout_prev_map: BTreeMap<String, String> = BTreeMap::new();
        for (v, pty) in mutated_inout_targets {
            // Automatic precise `modifies` frame inference (F5): look up the conservatively
            // inferred mutated field set for this `inout` parameter so unmodified record fields
            // preserve BOTH L0 bounds and exact SMT frame equalities (`v.f == old(v.f)`)!
            let matching_param_name = param_arg_map.iter().find_map(|(pn, arg_e)| {
                if inout_param_names.contains(pn)
                    && expr_simple_path(arg_e).as_deref() == Some(v.as_str())
                {
                    Some(pn.clone())
                } else {
                    None
                }
            });
            let precise_mod_fields: Option<BTreeSet<String>> = matching_param_name.as_ref().and_then(|pn| {
                let fn_map = self
                    .defs.fn_modifies
                    .get(label)
                    .or_else(|| self.defs.fn_modifies.get(&fdecl.name))?;
                match fn_map.get(pn) {
                    Some(ParamModifies::Fields(fs)) => Some(fs.clone()),
                    _ => None,
                }
            });

            let is_scalar = self.is_int_ty(pty)
                || self.is_float_ty(pty)
                || self.is_bool_ty(pty)
                || self.ghost_view_sort_of_ty(pty).is_some();
            if is_scalar {
                env.widen_var_and_fields(v);
                let prev = self.fresh_internal_name(&format!("__ssa_{}", v.replace('.', "_")));
                if let Some(fsort) = self.float_sort_of_ty(pty) {
                    self.fn_state.cur_float_sorts.insert(prev.clone(), fsort);
                } else if self.is_bool_ty(pty) {
                    self.fn_state.cur_bool_vars.insert(prev.clone());
                } else if let Some(gvs) = self.ghost_view_sort_of_ty(pty) {
                    self.fn_state.cur_ghost_view_sorts.insert(prev.clone(), gvs);
                    self.fn_state.cur_ghost_view_sorts.insert(v.clone(), gvs);
                } else {
                    smt_int_vars.insert(prev.clone());
                    self.propagate_int_var_kind(&prev, v, Some(pty));
                }
                rename_ident_in_premises(smt_premises, v, &prev);
                inout_prev_map.insert(v.clone(), prev);
                if fdecl.ensures.is_empty() || is_opaque_callee {
                    self.record_abstract_var(
                        v.clone(),
                        AbstractCalleeInfo {
                            callee_name: label.to_string(),
                            reason: if is_opaque_callee {
                                AbstractCalleeReason::Opaque
                            } else {
                                AbstractCalleeReason::MissingEnsures
                            },
                            is_inout: true,
                        },
                    );
                } else {
                    self.clear_abstract_var(v);
                }
            } else {
                // For records, snapshot scalar & ghost-view field pre-states for `old(r.field)`.
                // When `precise_mod_fields` proves a field is NOT modified by the callee, keep its
                // L0 facts intact and emit an exact SMT frame preservation equality `v.fld == prev_fk`!
                let mut preserved_frame_eqs: Vec<(String, String)> = Vec::new();
                if let Some(ref mod_fs) = precise_mod_fields {
                    for mf in mod_fs {
                        env.widen_var_and_fields(&format!("{}.{}", v, mf));
                        if fdecl.ensures.is_empty() || is_opaque_callee {
                            self.record_abstract_var(
                                format!("{}.{}", v, mf),
                                AbstractCalleeInfo {
                                    callee_name: label.to_string(),
                                    reason: if is_opaque_callee {
                                        AbstractCalleeReason::Opaque
                                    } else {
                                        AbstractCalleeReason::MissingEnsures
                                    },
                                    is_inout: true,
                                },
                            );
                        } else {
                            self.clear_abstract_var(&format!("{}.{}", v, mf));
                        }
                    }
                } else {
                    env.widen_var_and_fields(v);
                    if fdecl.ensures.is_empty() || is_opaque_callee {
                        self.record_abstract_var(
                            v.clone(),
                            AbstractCalleeInfo {
                                callee_name: label.to_string(),
                                reason: if is_opaque_callee {
                                    AbstractCalleeReason::Opaque
                                } else {
                                    AbstractCalleeReason::MissingEnsures
                                },
                                is_inout: true,
                            },
                        );
                    } else {
                        self.clear_abstract_var(v);
                    }
                }
                if let TypeExpr::Named { name: rname, .. } = self.resolve_base_type(pty) {
                    if let Some(rec) = self.defs.records.get(&rname).cloned() {
                        let mut pre_refs = BTreeSet::new();
                        for (p, s) in smt_premises.iter() {
                            collect_expr_var_refs(p, s, &mut pre_refs);
                        }
                        let mut non_inout_refs = BTreeSet::new();
                        let empty_subst = BTreeMap::new();
                        for (pn, arg_e) in param_arg_map {
                            if !inout_param_names.contains(pn) {
                                collect_expr_var_refs(arg_e, &empty_subst, &mut non_inout_refs);
                            }
                        }
                        let (old_needs_all, old_refs) = matching_param_name
                            .as_deref()
                            .map(|pn| Self::collect_callee_old_refs_for_param(&fdecl.ensures, pn, v, span))
                            .unwrap_or((false, BTreeSet::new()));
                        let mut visited_recs = BTreeSet::new();
                        visited_recs.insert(rname.clone());
                        self.snapshot_record_fields_for_inout_call(
                            v,
                            "",
                            &rec,
                            &precise_mod_fields,
                            &pre_refs,
                            &non_inout_refs,
                            old_needs_all,
                            &old_refs,
                            &mut preserved_frame_eqs,
                            &mut inout_prev_map,
                            &mut visited_recs,
                            0,
                            span,
                            smt_int_vars,
                            smt_premises,
                        );
                    } else if matches!(
                        rname.as_str(),
                        "List" | "Bytes" | "BytesSlice" | "Text" | "Span" | "MutSpan"
                    ) {
                        let flat = v.replace('.', "__");
                        let lk = format!("__len__{}", flat);
                        let ak = format!("__arr__{}", flat);
                        let prev_lk = self.fresh_internal_name(&format!("__ssa_{}", lk));
                        let prev_ak = self.fresh_internal_name(&format!("__arr__ssa_{}", flat));
                        self.copy_elem_int_kind(&prev_ak, v);
                        self.copy_array_elem_sort(&prev_ak, &ak);
                        for (ef_name, ef_sort) in self.list_elem_record_soa_fields(pty) {
                            let fak = format!("__arr__{}__f_{}", flat, ef_name);
                            let prev_fak = self.fresh_internal_name(&format!(
                                "__arr__ssa_{}__f_{}",
                                flat, ef_name
                            ));
                            self.fn_state
                                .cur_array_elem_sorts
                                .insert(fak.clone(), ef_sort.clone());
                            self.fn_state
                                .cur_array_elem_sorts
                                .insert(prev_fak.clone(), ef_sort);
                            rename_ident_in_premises(smt_premises, &fak, &prev_fak);
                            inout_prev_map.insert(fak, prev_fak);
                        }
                        smt_int_vars.insert(lk.clone());
                        smt_int_vars.insert(prev_lk.clone());
                        rename_ident_in_premises(smt_premises, &ak, &prev_ak);
                        rename_ident_in_premises(smt_premises, &lk, &prev_lk);
                        for len_sym in [&lk, &prev_lk] {
                            smt_premises.push((
                                Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::Ge,
                                        left: Box::new(Expr { kind: ExprKind::Ident(len_sym.clone()), span, id: Default::default() }),
                                        right: Box::new(Expr { kind: ExprKind::Int(0), span, id: Default::default() }),
                                    },
                                    span,
                                    id: Default::default(),
                                },
                                BTreeMap::new(),
                            ));
                        }
                        inout_prev_map.insert(lk.clone(), prev_lk.clone());
                        inout_prev_map.insert(ak.clone(), prev_ak.clone());
                        if self.fn_state.cur_uses_list_view
                            && rname == "List"
                            && self.container_smt_array_elem_sort(pty)
                                == Some(crate::smt::SmtArrayElemSort::Int)
                        {
                            let vk = format!("__view__{}", flat);
                            let prev_vk = self.fresh_internal_name(&format!("__view__ssa_{}", flat));
                            let had_view = self.fn_state.cur_ghost_view_sorts.contains_key(&vk);
                            self.fn_state
                                .cur_ghost_view_sorts
                                .insert(vk.clone(), crate::smt::SmtSort::IntSeq);
                            self.fn_state
                                .cur_ghost_view_sorts
                                .insert(prev_vk.clone(), crate::smt::SmtSort::IntSeq);
                            rename_ident_in_premises(smt_premises, &vk, &prev_vk);
                            if !had_view {
                                self.seed_list_view_bridge_raw(
                                    &prev_vk,
                                    &prev_ak,
                                    &prev_lk,
                                    span,
                                    smt_int_vars,
                                    smt_premises,
                                );
                            }
                            inout_prev_map.insert(vk, prev_vk);
                        }
                    }
                }
                smt_premises.retain(|(p, s)| !premise_mentions_target(p, s, v));
                for (fk, prev_fk) in preserved_frame_eqs {
                    smt_premises.push((
                        Self::make_bind_eq(
                            fk,
                            Expr {
                                kind: ExprKind::Ident(prev_fk),
                                span,
                                id: Default::default(),
                            },
                            span,
                        ),
                        BTreeMap::new(),
                    ));
                }
                // Re-assert non-negativity of current sequence lengths after `v`-mentioning premises were cleared.
                for lk_cur in inout_prev_map.keys() {
                    if lk_cur.starts_with("__len__") {
                        smt_premises.push((
                            Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Ge,
                                    left: Box::new(Expr { kind: ExprKind::Ident(lk_cur.clone()), span, id: Default::default() }),
                                    right: Box::new(Expr { kind: ExprKind::Int(0), span, id: Default::default() }),
                                },
                                span,
                                id: Default::default(),
                            },
                            BTreeMap::new(),
                        ));
                    }
                }
            }
            if precise_mod_fields.is_none() || is_scalar {
                self.assume_type_facts(v, pty, env, smt_int_vars, smt_premises);
            }
        }
        // Unified single-point postcondition instantiation for ALL verified calls:
        // - Allocates an isolated fresh per-call return symbol `__call_ret_*`
        // - Binds `"result"` LAST so a callee parameter named `result` can NEVER overwrite it
        // - Rewrites `old(...)` to this call's pre-call SSA snapshots and drops any unresolved `old(...)`
        //   (so caller entry `old__x` is NEVER conflated with callee `old(x)`)!
        // Soundness gate for recursive / mutually-recursive calls:
        // A call inside a recursive cycle (`f -> f` or `f -> g -> f`) may assume `fdecl.ensures`
        // as an inductive hypothesis ONLY when well-founded termination (natural-number descent
        // `0 <= arg_p < p` OR strict ADT structural subterm descent) is statically proved!
        // Prevents circular unsound proofs like `fn bad(n Int) ensures false { bad(n) }`.
        // Layer-3 `proof fn` -> Layer-1/business-code soundness bridge:
        // 1. Fail-Closed gate: ONLY kernel-verified Layer-3 `proof fn` theorems (`res.ok == true`)
        //    may inject their `ensures` into Layer-0/1 callers.
        // 2. Peano Nat domain gate: Layer-3 `proof fn` encodes `Int`/`Int64` parameters as Peano
        //    `Nat` (`>= 0`), so every signed-integer argument at the call site MUST be proved `>= 0`
        //    (`E0752`) before the theorem's postcondition is instantiated!
        let f_decl_key = (fdecl.span.file_id, fdecl.span.start, fdecl.span.end);
        let is_layer3_proof_fn = super::purity_ghost::is_erased_layer3_proof_fn(fdecl)
            || self.defs.erased_layer3_proof_spans.contains(&f_decl_key);
        let layer3_bridge_ok = if is_layer3_proof_fn {
            if !self.defs.verified_layer3_proof_spans.contains(&f_decl_key) {
                false
            } else {
                let diag_before = self.acc.diagnostics.len();
                // Defense-in-depth: refuse bridging any Layer-3 contract (`requires` or `ensures`)
                // containing bounded `lo..hi` or signed-`Int` quantifiers whose Peano `Nat` domain
                // cannot match unrestricted signed L1 `Int`.
                for req in &fdecl.requires {
                    if Self::has_unsafe_peano_quantifier(req) {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0752".into(),
                            message: format!(
                                "cannot bridge Layer-3 Peano theorem `{}` containing signed/bounded quantifier in `requires`",
                                label
                            ),
                            span,
                            notes: vec![
                                "quantify over `Nat` or `UInt64` in Layer-3 `requires` so Peano and L1 domains match".into(),
                            ],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                }
                for ens in &fdecl.ensures {
                    if Self::has_unsafe_peano_quantifier(ens) {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0752".into(),
                            message: format!(
                                "cannot bridge Layer-3 Peano theorem `{}` containing signed/bounded quantifier into L1",
                                label
                            ),
                            span,
                            notes: vec![
                                "quantify over `Nat` or `UInt64` in Layer-3 `ensures` so Peano and L1 domains match".into(),
                            ],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                }
                for p in &fdecl.params {
                    let base = self.resolve_base_type(&p.ty);
                    let is_signed_int = matches!(
                        base,
                        TypeExpr::Named { ref name, .. }
                            if matches!(name.as_str(), "Int" | "Int64" | "Int32" | "Int16" | "Int8" | "ISize")
                    );
                    if is_signed_int {
                        if let Some(arg_e) = param_arg_map.get(&p.name) {
                            let ge0 = Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Ge,
                                    left: Box::new(arg_e.clone()),
                                    right: Box::new(Expr {
                                        kind: ExprKind::Int(0),
                                        span: arg_e.span,
                                        id: Default::default(),
                                    }),
                                },
                                span: arg_e.span,
                                id: Default::default(),
                            };
                            self.check_predicate_obligation(
                                &ge0,
                                None,
                                env,
                                smt_int_vars,
                                smt_premises,
                                &format!(
                                    "Layer-3 Peano Nat domain (`{} >= 0`) for theorem `{}`",
                                    p.name, label
                                ),
                                "E0752",
                                "E0752",
                                arg_e.span,
                            );
                        }
                    }
                }
                self.acc.diagnostics.len() == diag_before
            }
        } else {
            true
        };

        // Single Total/Partial Soundness Chokepoint (`E0433`):
        // Inside ANY erased `ghost` / `assert { ... }` / `assert ... by { ... }` proof context,
        // calling a potentially non-terminating (`Div`) function (one with an unguarded `while`,
        // unbounded `loop`, unguarded recursion, or transitive call to one) is strictly forbidden!
        // Prevents partial-correctness `while x >= 0 invariant x >= 0 { x = 0 }` from leaking
        // `ensures false` into an erased proof block and falsifying runtime `ensures`!
        let non_total_in_ghost = self.fn_state.in_ghost
            && !is_layer3_proof_fn
            && (self.defs.non_total_fns.contains(&fdecl.name)
                || block_has_unguarded_loop(&fdecl.body));
        if non_total_in_ghost {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0433".into(),
                message: format!(
                    "cannot call potentially non-terminating function `{}` inside `ghost`/proof context (total correctness required)",
                    label
                ),
                span,
                notes: vec![
                    "erased proof/ghost contexts require provably terminating (`Tot`) callees so partial correctness cannot leak `false` into runtime postconditions".into(),
                    format!("add explicit `decreases` clauses to all loops/recursion in `{}`", label),
                ],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }

        let ret_has_refinement = ret_ty.is_some_and(|rt| match rt {
            TypeExpr::Named { name, .. } => {
                self.defs.type_aliases
                    .get(name)
                    .is_some_and(|a| a.predicate.is_some())
                    || self.defs.records.get(name).is_some_and(|r| {
                        !r.where_clauses.is_empty() || r.fields.iter().any(|f| f.predicate.is_some())
                    })
            }
            _ => false,
        });
        let needs_post_injection = arity_ok && (!fdecl.ensures.is_empty() || ret_has_refinement);
        let allow_ensures_injection = if !needs_post_injection || non_total_in_ghost || !layer3_bridge_ok {
            false
        } else if !is_rec_call {
            true
        } else if let Some(ok) = explicit_rec_ok {
            ok
        } else {
            self.prove_recursive_call_decreases(fdecl, param_arg_map, env, smt_int_vars, smt_premises, span)
        };

        if allow_ensures_injection {
            let call_ret = self.fresh_internal_name("__call_ret");
            if let Some(rt) = ret_ty {
                self.assume_type_facts(&call_ret, rt, env, smt_int_vars, smt_premises);
            }
            let mut ens_map: BTreeMap<String, Expr> = BTreeMap::new();
            for (pname, arg_expr) in param_arg_map {
                // Proof-only ANF binding: replace nested contracted calls inside actual arguments
                // with their already-instantiated branch-local `__call_ret_*` symbols so callee
                // `ensures` compose cleanly (e.g. `min(max(n, 8), 32)` with `@verify.opaque`).
                let mut val = self.replace_call_ret_syms(arg_expr);
                if !inout_param_names.contains(pname) && !inout_prev_map.is_empty() {
                    for (mut_t, prev_sym) in &inout_prev_map {
                        let _ = rename_ident_in_expr_checked(&mut val, mut_t, prev_sym);
                    }
                }
                ens_map.insert(pname.clone(), val);
            }
            // Bridge the fresh ANF return symbol `__call_ret_*` to the pure SMT application
            // `f(anf_args...)` under the current branch path condition so callers preserve BOTH
            // callee `ensures` AND visible `define-fun` bodies (including overloaded pure fns
            // like `std.core.clamp_non_neg` and EUF congruence across calls).
            let smt_fn_name: Option<String> = if !is_rec_call
                && !fdecl.is_ghost
                && !is_layer3_proof_fn
                && inout_param_names.is_empty()
                && mutated_inout_targets.is_empty()
                && fdecl.type_params.is_empty()
            {
                self.smt.smt_pure_fns
                    .get(label)
                    .filter(|sf| sf.span == fdecl.span && sf.params.len() == fdecl.params.len())
                    .map(|_| label.to_string())
                    .or_else(|| {
                        self.smt
                            .smt_pure_span_to_key
                            .get(&fdecl.span)
                            .filter(|k| {
                                self.smt
                                    .smt_pure_fns
                                    .get(*k)
                                    .is_some_and(|sf| sf.params.len() == fdecl.params.len())
                            })
                            .cloned()
                    })
                    .or_else(|| {
                        self.smt.smt_pure_overloads.get(label).and_then(|cands| {
                            cands
                                .iter()
                                .find(|cand| {
                                    self.smt.smt_pure_fns.get(*cand).is_some_and(|sf| {
                                        sf.span == fdecl.span
                                            && sf.params.len() == fdecl.params.len()
                                    })
                                })
                                .cloned()
                        })
                    })
            } else {
                None
            };
            if let Some(smt_callee_name) = smt_fn_name {
                let mut anf_args = Vec::with_capacity(fdecl.params.len());
                let mut all_present = true;
                for p in &fdecl.params {
                    if let Some(av) = ens_map.get(&p.name) {
                        anf_args.push(CallArg {
                            name: None,
                            value: av.clone(),
                        });
                    } else {
                        all_present = false;
                        break;
                    }
                }
                if all_present {
                    let anf_call = Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident(smt_callee_name),
                                span,
                                id: Default::default(),
                            }),
                            args: anf_args,
                        },
                        span,
                        id: Default::default(),
                    };
                    if self.expr_smt_encodable(&anf_call) {
                        smt_premises.push((
                            Self::make_bind_eq(call_ret.clone(), anf_call, span),
                            BTreeMap::new(),
                        ));
                    }
                }
                // For small non-recursive, non-opaque pure scalar helpers (e.g. `step_inc(i)`,
                // `step_dec(i)`, `clamp(...)`), project L0-proved monotonicity / ordering facts
                // (`call_ret >= x`, `call_ret < x`, `call_ret <= x`) onto `call_ret` so callers and
                // recursive termination checks immediately know non-decreasing / decreasing order
                // in L0 without invoking Z3.
                if !is_rec_call
                    && !is_layer3_proof_fn
                    && fdecl.is_pure
                    && fdecl.type_params.is_empty()
                    && !fdecl.params.iter().any(|p| p.is_inout)
                    && !fdecl.attrs.iter().any(|a| {
                        let n = a.name.as_str();
                        n == "verify.opaque" || n == "opaque" || n.ends_with(".opaque")
                    })
                    && ret_ty.is_some_and(|rt| self.is_int_ty(rt))
                    && fdecl.body.stmts.is_empty()
                    && let Some(tail_e) = fdecl.body.tail.as_deref()
                    && Self::is_small_pure_scalar_expr(tail_e, &mut 40usize)
                {
                    let fdecl_nc_body = non_callable_idents_from_fn_decl(fdecl);
                    let inlined = substitute_expr_idents_with_non_callable_env(
                        tail_e,
                        &ens_map,
                        &fdecl_nc_body,
                        &caller_nc,
                    );
                    let iv = env.eval_abs_int(&inlined, None);
                    if !iv.interval.is_empty() {
                        let cur = env.get_int(&call_ret);
                        let merged_iv = cur.interval.intersect(iv.interval);
                        if !merged_iv.is_empty() {
                            let mut merged = taut_prove::l0::AbsInt::from_interval(merged_iv);
                            merged.non_zero = cur.non_zero || iv.non_zero || merged.non_zero;
                            env.set_int(&call_ret, merged);
                        }
                    }
                    for p in &fdecl.params {
                        if !self.is_int_ty(&p.ty) {
                            continue;
                        }
                        if let Some(arg_v) = ens_map.get(&p.name)
                            && let ExprKind::Ident(arg_name) = &arg_v.kind
                        {
                            let mk_cmp = |lhs: Expr, op: BinOp, rhs_name: &str| Expr {
                                kind: ExprKind::Binary {
                                    op,
                                    left: Box::new(lhs),
                                    right: Box::new(Expr {
                                        kind: ExprKind::Ident(rhs_name.to_string()),
                                        span,
                                        id: Default::default(),
                                    }),
                                },
                                span,
                                id: Default::default(),
                            };
                            let ret_id = Expr {
                                kind: ExprKind::Ident(call_ret.clone()),
                                span,
                                id: Default::default(),
                            };
                            if matches!(
                                env.check_predicate(&mk_cmp(inlined.clone(), BinOp::Ge, arg_name), None),
                                L0Result::Proved
                            ) {
                                env.assume_expr(&mk_cmp(ret_id.clone(), BinOp::Ge, arg_name), None);
                            } else if matches!(
                                env.check_predicate(&mk_cmp(inlined.clone(), BinOp::Lt, arg_name), None),
                                L0Result::Proved
                            ) {
                                env.assume_expr(&mk_cmp(ret_id.clone(), BinOp::Lt, arg_name), None);
                            } else if matches!(
                                env.check_predicate(&mk_cmp(inlined.clone(), BinOp::Le, arg_name), None),
                                L0Result::Proved
                            ) {
                                env.assume_expr(&mk_cmp(ret_id, BinOp::Le, arg_name), None);
                            }
                        }
                    }
                }
            }
            ens_map.insert(
                "result".to_string(),
                Expr {
                    kind: ExprKind::Ident(call_ret.clone()),
                    span,
                 id: Default::default() },
            );
            let fdecl_nc = non_callable_idents_from_fn_decl(fdecl);
            for ens in &fdecl.ensures {
                let norm_ens = if is_layer3_proof_fn {
                    Self::normalize_peano_expr_for_l1(ens)
                } else {
                    ens.clone()
                };
                // DEF-233: Record variant-conditional `ensures match result { Ok(v) => P, Err(_) => Q }`
                // hygienically (capture-avoiding on arm binders) for `?` and `match` unwrapping!
                if let Some(raw_arms) = Self::extract_result_match_ensures(&norm_ens, "result") {
                    let mut sub_arms = Vec::with_capacity(raw_arms.len());
                    for (tag, binder_opt, arm_body) in raw_arms {
                        let mut arm_map = ens_map.clone();
                        arm_map.remove("result");
                        if let Some(ref b) = binder_opt {
                            arm_map.remove(b);
                        }
                        let mut sub_body = substitute_expr_idents_with_non_callable_env(
                            &arm_body,
                            &arm_map,
                            &fdecl_nc,
                            &caller_nc,
                        );
                        if !inout_prev_map.is_empty() {
                            rewrite_old_to_prev_in_expr(&mut sub_body, &inout_prev_map);
                        }
                        if !expr_contains_old(&sub_body) {
                            sub_arms.push((tag, binder_opt, sub_body));
                        }
                    }
                    if !sub_arms.is_empty() {
                        self.fn_state
                            .cur_variant_ensures
                            .entry(call_ret.clone())
                            .or_default()
                            .extend(sub_arms);
                    }
                    // Also fall through to assert the instantiated `match` postcondition into
                    // `smt_premises` so callers returning the `Result`/`Option` directly (e.g.,
                    // `tx.commit()` in `std18_cwe404_linear_resource_safe.taut`) retain the
                    // Z3 ADT postcondition on `__call_ret_*`!
                }
                let mut inst = substitute_expr_idents_with_non_callable_env(
                    &norm_ens,
                    &ens_map,
                    &fdecl_nc,
                    &caller_nc,
                );
                if !inout_prev_map.is_empty() {
                    rewrite_old_to_prev_in_expr(&mut inst, &inout_prev_map);
                }
                if expr_contains_old(&inst) {
                    continue;
                }
                env.assume_expr(&inst, None);
                env.assume_float_expr(&inst, None);
                smt_premises.push((inst, BTreeMap::new()));
                if is_layer3_proof_fn {
                    let ob = format!("Layer-3 LCF theorem `{}` bridged into L0/L1", label);
                    let rule = taut_prove::proof_kernel::KernelRule::EqualSubst {
                        lhs: "theorem".into(),
                        rhs: label.to_string(),
                        template: "L3::theorem".into(),
                        substituted: format!("L3::{}", label),
                    };
                    if taut_prove::proof_kernel::verify_kernel_rule(&rule, None).is_ok() {
                        self.record_farkas_audit(ob.clone(), rule);
                    }
                    self.push_proof(
                        ObligationKind::FunctionalContract,
                        ObligationCategory::Postcondition,
                        ProofTier::L0Fast,
                        span,
                        ob,
                    );
                } else if fdecl.is_ghost {
                    let ob = format!("lemma `{}` postcondition applied", label);
                    let rule = taut_prove::proof_kernel::KernelRule::EqualSubst {
                        lhs: "lemma".into(),
                        rhs: label.to_string(),
                        template: "postcondition(lemma)".into(),
                        substituted: format!("postcondition({})", label),
                    };
                    if taut_prove::proof_kernel::verify_kernel_rule(&rule, None).is_ok() {
                        self.record_farkas_audit(ob.clone(), rule);
                    }
                    self.push_proof(
                        ObligationKind::FunctionalContract,
                        ObligationCategory::Postcondition,
                        ProofTier::L0Fast,
                        span,
                        ob,
                    );
                }
            }
            self.fn_state.cur_call_ret_syms
                .insert((span.start, span.end), call_ret);
        }

        // Phase 3A.2: Track unconstrained/opaque value-returning callees so Z3 counterexamples
        // depending on their arbitrary return value are cleanly labeled `Abstract` vs `Concrete`.
        // Skip Unit-returning callees (their `inout` effects are tracked field-precisely above).
        let returns_value = ret_ty.is_some_and(|rt| {
            !matches!(self.resolve_base_type(rt), TypeExpr::Named { name, .. } if name == "Unit")
        });
        let has_smt_def = !is_opaque_callee
            && !is_rec_call
            && !fdecl.is_ghost
            && !is_layer3_proof_fn
            && inout_param_names.is_empty()
            && mutated_inout_targets.is_empty()
            && (self.smt.smt_pure_span_to_key.contains_key(&fdecl.span)
                || self.smt.smt_pure_fns.contains_key(label)
                || self.smt.smt_pure_fns.contains_key(&fdecl.name));
        let is_builtin_modeled = label.ends_with(".len")
            || label.ends_with(".byte_len")
            || label.ends_with(".is_empty")
            || fdecl.name == "list_view";
        let abstract_reason = if !returns_value || is_builtin_modeled {
            None
        } else if is_opaque_callee {
            Some(AbstractCalleeReason::Opaque)
        } else if !has_smt_def && fdecl.ensures.is_empty() {
            Some(AbstractCalleeReason::MissingEnsures)
        } else {
            None
        };
        if let Some(reason) = abstract_reason {
            let call_ret_opt = self
                .fn_state
                .cur_call_ret_syms
                .get(&(span.start, span.end))
                .cloned();
            self.record_abstract_call(
                span,
                call_ret_opt.as_deref(),
                AbstractCalleeInfo {
                    callee_name: label.to_string(),
                    reason,
                    is_inout: false,
                },
            );
        }
    }

    /// Collects all SMT/field symbols referenced inside `old(...)` in `ensures` for an `inout`
    /// parameter `param_name` mapped to caller path `root_var`. Returns `(needs_all_fields, refs)`.
    fn collect_callee_old_refs_for_param(
        ensures: &[Expr],
        param_name: &str,
        root_var: &str,
        span: Span,
    ) -> (bool, BTreeSet<String>) {
        fn build_path_expr(path: &str, span: Span) -> Expr {
            let mut segs = path.split('.');
            let first = segs.next().unwrap_or(path);
            let mut cur = Expr {
                kind: ExprKind::Ident(first.to_string()),
                span,
                id: Default::default(),
            };
            for seg in segs {
                cur = Expr {
                    kind: ExprKind::Field {
                        target: Box::new(cur),
                        field: seg.to_string(),
                    },
                    span,
                    id: Default::default(),
                };
            }
            cur
        }
        fn has_bare_non_field_ident(e: &Expr, target: &str) -> bool {
            match &e.kind {
                ExprKind::Ident(s) => s == target,
                ExprKind::Field { target: t, .. } => {
                    if matches!(&t.kind, ExprKind::Ident(s) if s == target) {
                        false
                    } else {
                        has_bare_non_field_ident(t, target)
                    }
                }
                ExprKind::Unary { expr, .. }
                | ExprKind::Cast { expr, .. }
                | ExprKind::Old(expr)
                | ExprKind::Try(expr)
                | ExprKind::Await(expr) => has_bare_non_field_ident(expr, target),
                ExprKind::Binary { left, right, .. } => {
                    has_bare_non_field_ident(left, target) || has_bare_non_field_ident(right, target)
                }
                ExprKind::Index { target: t, index } => {
                    has_bare_non_field_ident(t, target) || has_bare_non_field_ident(index, target)
                }
                ExprKind::Call { callee, args } => {
                    let receiver_method_on_target = matches!(
                        &callee.kind,
                        ExprKind::Field { target: t, field }
                            if matches!(&t.kind, ExprKind::Ident(s) if s == target)
                                && !matches!(field.as_str(), "len" | "byte_len" | "is_empty")
                    );
                    receiver_method_on_target
                        || has_bare_non_field_ident(callee, target)
                        || args.iter().any(|a| has_bare_non_field_ident(&a.value, target))
                }
                ExprKind::If {
                    cond,
                    then_block,
                    else_branch,
                } => {
                    has_bare_non_field_ident(cond, target)
                        || then_block
                            .tail
                            .as_deref()
                            .is_some_and(|t| has_bare_non_field_ident(t, target))
                        || else_branch
                            .as_deref()
                            .is_some_and(|eb| has_bare_non_field_ident(eb, target))
                }
                _ => false,
            }
        }
        struct OldCollector<'a> {
            param_name: &'a str,
            root_expr: Expr,
            needs_all: bool,
            refs: BTreeSet<String>,
        }
        impl<'ast> AstVisitor<'ast> for OldCollector<'_> {
            fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
            fn visit_pattern(&mut self, _pat: &'ast Pattern) {}
            fn visit_expr(&mut self, e: &'ast Expr) {
                if self.needs_all {
                    return;
                }
                if let ExprKind::Old(inner) = &e.kind {
                    if has_bare_non_field_ident(inner, self.param_name) {
                        self.needs_all = true;
                        return;
                    }
                    let mut subst_map = BTreeMap::new();
                    subst_map.insert(self.param_name.to_string(), self.root_expr.clone());
                    let sub = substitute_expr_idents_with_non_callable(
                        inner,
                        &subst_map,
                        &BTreeSet::new(),
                    );
                    collect_expr_var_refs(&sub, &BTreeMap::new(), &mut self.refs);
                    return;
                }
                walk_expr(self, e);
            }
        }
        let mut c = OldCollector {
            param_name,
            root_expr: build_path_expr(root_var, span),
            needs_all: false,
            refs: BTreeSet::new(),
        };
        for ens in ensures {
            c.visit_expr(ens);
            if c.needs_all {
                break;
            }
        }
        (c.needs_all, c.refs)
    }

    /// Recursively snapshots record fields (including nested records and `List`/`Bytes` fields)
    /// across an `inout` call, emitting exact frame equalities `fk == prev_fk` whenever
    /// `precise_mod_fields` proves the relative dotted field path is untouched by the callee.
    /// Demand-driven against `pre_refs` / `old_refs` / `non_inout_refs` so large compiler/state
    /// structs never accumulate dead SSA premises or O(fields * premises) rename traversals.
    #[allow(clippy::too_many_arguments)]
    fn snapshot_record_fields_for_inout_call(
        &mut self,
        root_var: &str,
        rel_prefix: &str,
        rec: &RecordDecl,
        precise_mod_fields: &Option<BTreeSet<String>>,
        pre_refs: &BTreeSet<String>,
        non_inout_refs: &BTreeSet<String>,
        old_needs_all: bool,
        old_refs: &BTreeSet<String>,
        preserved_frame_eqs: &mut Vec<(String, String)>,
        inout_prev_map: &mut BTreeMap<String, String>,
        visited_recs: &mut BTreeSet<String>,
        depth: usize,
        span: Span,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        if depth > 4 {
            return;
        }
        for fld in &rec.fields {
            let rel = if rel_prefix.is_empty() {
                fld.name.clone()
            } else {
                format!("{}.{}", rel_prefix, fld.name)
            };
            let fk = format!("{}.{}", root_var, rel);
            let gv_sort = self.ghost_view_sort_of_ty(&fld.ty);
            if self.is_repr_int_ty(&fld.ty)
                || self.is_float_ty(&fld.ty)
                || self.is_bool_ty(&fld.ty)
                || gv_sort.is_some()
            {
                let in_pre = pre_refs.contains(&fk);
                if !in_pre
                    && !old_needs_all
                    && !old_refs.contains(&fk)
                    && !non_inout_refs.contains(&fk)
                {
                    continue;
                }
                let prev_fk = self.fresh_internal_name(&format!(
                    "__ssa_{}",
                    fk.replace('.', "_")
                ));
                if let Some(fsort) = self.float_sort_of_ty(&fld.ty) {
                    self.fn_state.cur_float_sorts.insert(prev_fk.clone(), fsort);
                } else if self.is_bool_ty(&fld.ty) {
                    self.fn_state.cur_bool_vars.insert(prev_fk.clone());
                } else if let Some(gvs) = gv_sort {
                    self.fn_state.cur_ghost_view_sorts.insert(prev_fk.clone(), gvs);
                    self.fn_state.cur_ghost_view_sorts.insert(fk.clone(), gvs);
                } else {
                    smt_int_vars.insert(prev_fk.clone());
                    self.propagate_int_var_kind(&prev_fk, &fk, Some(&fld.ty));
                }
                if in_pre {
                    rename_ident_in_premises(smt_premises, &fk, &prev_fk);
                }
                let is_unmodified = precise_mod_fields
                    .as_ref()
                    .is_some_and(|mfs| !field_path_is_modified(mfs, &rel));
                if is_unmodified {
                    preserved_frame_eqs.push((fk.clone(), prev_fk.clone()));
                }
                inout_prev_map.insert(fk, prev_fk);
            } else if let TypeExpr::Named { name: fty_name, .. } =
                self.resolve_base_type(&fld.ty)
            {
                if fty_name == "List" || fty_name == "Bytes" {
                    let flat = fk.replace('.', "__");
                    let lk = format!("__len__{}", flat);
                    let ak = format!("__arr__{}", flat);
                    let fk_old = old_needs_all || old_refs.contains(&fk);
                    let in_pre_lk = pre_refs.contains(&lk);
                    let in_pre_ak = pre_refs.contains(&ak);
                    let need_lk = in_pre_lk || fk_old || old_refs.contains(&lk) || non_inout_refs.contains(&lk);
                    let need_ak = in_pre_ak || fk_old || old_refs.contains(&ak) || non_inout_refs.contains(&ak);
                    let is_unmodified = precise_mod_fields
                        .as_ref()
                        .is_some_and(|mfs| !field_path_is_modified(mfs, &rel));
                    // Snapshot SoA field arrays `__arr__{flat}__f_{ef}` for `List[Record]` BEFORE
                    // renaming `ak` so `key_matches_var("__arr__x__f_f", "__arr__x")` never drops
                    // already-snapshotted SoA premises.
                    for (ef_name, ef_sort) in self.list_elem_record_soa_fields(&fld.ty) {
                        let fak = format!("__arr__{}__f_{}", flat, ef_name);
                        let in_pre_fak = pre_refs.contains(&fak);
                        if !in_pre_fak
                            && !fk_old
                            && !old_refs.contains(&fak)
                            && !non_inout_refs.contains(&fak)
                        {
                            continue;
                        }
                        let prev_fak = self.fresh_internal_name(&format!(
                            "__arr__ssa_{}__f_{}",
                            flat, ef_name
                        ));
                        self.fn_state
                            .cur_array_elem_sorts
                            .insert(fak.clone(), ef_sort.clone());
                        self.fn_state
                            .cur_array_elem_sorts
                            .insert(prev_fak.clone(), ef_sort);
                        if in_pre_fak {
                            rename_ident_in_premises(smt_premises, &fak, &prev_fak);
                        }
                        if is_unmodified {
                            preserved_frame_eqs.push((fak.clone(), prev_fak.clone()));
                        }
                        inout_prev_map.insert(fak, prev_fak);
                    }
                    if need_ak {
                        let prev_ak = self.fresh_internal_name(&format!("__arr__ssa_{}", flat));
                        self.copy_elem_int_kind(&prev_ak, &fk);
                        self.copy_array_elem_sort(&prev_ak, &ak);
                        if in_pre_ak {
                            rename_ident_in_premises(smt_premises, &ak, &prev_ak);
                        }
                        let ak_supported = !matches!(
                            self.container_smt_array_elem_sort(&fld.ty),
                            Some(crate::smt::SmtArrayElemSort::Unsupported)
                        );
                        if is_unmodified && ak_supported {
                            preserved_frame_eqs.push((ak.clone(), prev_ak.clone()));
                        }
                        inout_prev_map.insert(ak.clone(), prev_ak);
                    }
                    if need_lk {
                        let prev_lk = self.fresh_internal_name(&format!("__ssa_{}", lk));
                        smt_int_vars.insert(lk.clone());
                        smt_int_vars.insert(prev_lk.clone());
                        if in_pre_lk {
                            rename_ident_in_premises(smt_premises, &lk, &prev_lk);
                        }
                        smt_premises.push((
                            Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Ge,
                                    left: Box::new(Expr { kind: ExprKind::Ident(prev_lk.clone()), span, id: Default::default() }),
                                    right: Box::new(Expr { kind: ExprKind::Int(0), span, id: Default::default() }),
                                },
                                span,
                                id: Default::default(),
                            },
                            BTreeMap::new(),
                        ));
                        if is_unmodified {
                            preserved_frame_eqs.push((lk.clone(), prev_lk.clone()));
                        }
                        inout_prev_map.insert(lk.clone(), prev_lk.clone());
                    }
                    if self.fn_state.cur_uses_list_view
                        && fty_name == "List"
                        && self.container_smt_array_elem_sort(&fld.ty)
                            == Some(crate::smt::SmtArrayElemSort::Int)
                    {
                        let vk = format!("__view__{}", flat);
                        let prev_vk = self.fresh_internal_name(&format!("__view__ssa_{}", flat));
                        let had_view = self.fn_state.cur_ghost_view_sorts.contains_key(&vk);
                        self.fn_state
                            .cur_ghost_view_sorts
                            .insert(vk.clone(), crate::smt::SmtSort::IntSeq);
                        self.fn_state
                            .cur_ghost_view_sorts
                            .insert(prev_vk.clone(), crate::smt::SmtSort::IntSeq);
                        rename_ident_in_premises(smt_premises, &vk, &prev_vk);
                        if !had_view
                            && let (Some(prev_ak_ref), Some(prev_lk_ref)) =
                                (inout_prev_map.get(&ak).cloned(), inout_prev_map.get(&lk).cloned())
                        {
                            self.seed_list_view_bridge_raw(
                                &prev_vk,
                                &prev_ak_ref,
                                &prev_lk_ref,
                                span,
                                smt_int_vars,
                                smt_premises,
                            );
                        }
                        if is_unmodified {
                            preserved_frame_eqs.push((vk.clone(), prev_vk.clone()));
                        } else {
                            self.seed_list_view_bridge_raw(
                                &vk,
                                &ak,
                                &lk,
                                span,
                                smt_int_vars,
                                smt_premises,
                            );
                        }
                        inout_prev_map.insert(vk, prev_vk);
                    }
                } else if self.is_std_int_map_ty(&fld.ty) {
                    let flat = fk.replace('.', "__");
                    let sk = format!("__set__{}", flat);
                    let ak = format!("__arr__map__{}", flat);
                    let fk_old = old_needs_all || old_refs.contains(&fk);
                    let in_pre_sk = pre_refs.contains(&sk);
                    let in_pre_ak = pre_refs.contains(&ak);
                    let need_sk = in_pre_sk || fk_old || old_refs.contains(&sk) || non_inout_refs.contains(&sk);
                    let need_ak = in_pre_ak || fk_old || old_refs.contains(&ak) || non_inout_refs.contains(&ak);
                    let is_unmodified = precise_mod_fields
                        .as_ref()
                        .is_some_and(|mfs| !field_path_is_modified(mfs, &rel));
                    if need_sk {
                        let prev_sk = self.fresh_internal_name(&format!("__set__ssa_{}", flat));
                        if in_pre_sk {
                            rename_ident_in_premises(smt_premises, &sk, &prev_sk);
                        }
                        if is_unmodified {
                            preserved_frame_eqs.push((sk.clone(), prev_sk.clone()));
                        }
                        inout_prev_map.insert(sk, prev_sk);
                    }
                    if need_ak {
                        let prev_ak = self.fresh_internal_name(&format!("__arr__map__ssa_{}", flat));
                        if in_pre_ak {
                            rename_ident_in_premises(smt_premises, &ak, &prev_ak);
                        }
                        if is_unmodified {
                            preserved_frame_eqs.push((ak.clone(), prev_ak.clone()));
                        }
                        inout_prev_map.insert(ak, prev_ak);
                    }
                } else if let Some(sub_rec) = self.defs.records.get(&fty_name).cloned()
                    && visited_recs.insert(fty_name.clone())
                {
                    self.snapshot_record_fields_for_inout_call(
                        root_var,
                        &rel,
                        &sub_rec,
                        precise_mod_fields,
                        pre_refs,
                        non_inout_refs,
                        old_needs_all,
                        old_refs,
                        preserved_frame_eqs,
                        inout_prev_map,
                        visited_recs,
                        depth + 1,
                        span,
                        smt_int_vars,
                        smt_premises,
                    );
                    visited_recs.remove(&fty_name);
                }
            }
        }
    }

    /// Unpacks explicit `decreases` clauses into a flat lexicographic measure vector:
    /// both `decreases m, n` and `decreases (m, n)` produce `[m, n]`.
    pub(super) fn flatten_decreases(decs: &[Expr]) -> Vec<Expr> {
        if decs.len() == 1 {
            if let ExprKind::Tuple(elems) = &decs[0].kind {
                return elems.clone();
            }
        }
        decs.to_vec()
    }

    /// Proves that a recursive call strictly decreases a well-founded termination measure
    /// (either `0 <= arg_p < p` on an integer parameter, or strict ADT structural subterm descent).
    /// Strictly Fail-Closed: returns `false` if no decreasing measure is proved.
    fn prove_recursive_call_decreases(
        &self,
        callee: &FnDecl,
        param_arg_map: &BTreeMap<String, Expr>,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        span: Span,
    ) -> bool {
        let is_direct_self = self.fn_state.cur_fn_name.as_deref() == Some(callee.name.as_str());
        for p in &callee.params {
            let Some(arg_e) = param_arg_map.get(&p.name) else {
                continue;
            };
            // 1. Structural ADT subterm descent: `arg_e` is a strict subterm of `p` extracted in `match p { ... }`
            if self
                .smt.adt_registry
                .adt_name_for_type(&p.ty, &self.defs.type_aliases)
                .is_some()
            {
                if let ExprKind::Ident(arg_v) = &arg_e.kind {
                    if is_direct_self && self.is_strict_adt_subterm(arg_v, &p.name) {
                        return true;
                    }
                }
                continue;
            }
            // 2. Well-founded Nat descent: `0 <= arg_e && arg_e < p`
            if !self.is_int_ty(&p.ty) {
                continue;
            }
            if !is_direct_self && !smt_int_vars.contains(&p.name) {
                continue;
            }
            // Fast syntactic reject: passing `p` unchanged (`p < p`) can never decrease in any
            // reachable state.
            if matches!(&arg_e.kind, ExprKind::Ident(v) if v == &p.name) {
                continue;
            }
            let ge_zero = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Ge,
                    left: Box::new(arg_e.clone()),
                    right: Box::new(Expr {
                        kind: ExprKind::Int(0),
                        span,
                        id: Default::default(),
                    }),
                },
                span,
                id: Default::default(),
            };
            let lt_param = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Lt,
                    left: Box::new(arg_e.clone()),
                    right: Box::new(Expr {
                        kind: ExprKind::Ident(p.name.clone()),
                        span,
                        id: Default::default(),
                    }),
                },
                span,
                id: Default::default(),
            };
            let descent = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::And,
                    left: Box::new(ge_zero),
                    right: Box::new(lt_param),
                },
                span,
                id: Default::default(),
            };
            match env.check_predicate(&descent, None) {
                L0Result::Proved => return true,
                // Provably non-decreasing in reachable states (e.g. `step_inc(depth) >= depth`);
                // returning `false` on an IH injection gate is strictly sound (under-approximating).
                L0Result::Disproved(_) => continue,
                L0Result::Unknown => {}
            }
            let mut q = self.new_smt_query();
            q.need_model = false;
            q.speculative = true;
            self.declare_query_vars(&mut q, smt_int_vars);
            for (pr, s) in smt_premises {
                let _ = q.add_premise_expr(pr, s);
            }
            if q.set_goal_expr(&descent, &BTreeMap::new()).is_ok()
                && matches!(q.solve(), SmtOutcome::Proved)
            {
                return true;
            }
        }
        false
    }

    fn is_small_pure_scalar_expr(expr: &Expr, budget: &mut usize) -> bool {
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        match &expr.kind {
            ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Ident(_) => true,
            ExprKind::Unary { expr: inner, .. } => Self::is_small_pure_scalar_expr(inner, budget),
            ExprKind::Binary { left, right, .. } => {
                Self::is_small_pure_scalar_expr(left, budget)
                    && Self::is_small_pure_scalar_expr(right, budget)
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch: Some(eb),
            } => {
                then_block.stmts.is_empty()
                    && then_block
                        .tail
                        .as_deref()
                        .is_some_and(|t| Self::is_small_pure_scalar_expr(t, budget))
                    && Self::is_small_pure_scalar_expr(cond, budget)
                    && Self::is_small_pure_scalar_expr(eb, budget)
            }
            ExprKind::Block(b) => {
                b.stmts.is_empty()
                    && b.tail
                        .as_deref()
                        .is_some_and(|t| Self::is_small_pure_scalar_expr(t, budget))
            }
            _ => false,
        }
    }

    /// Replaces subexpressions whose span matches a recorded call return symbol in
    /// `self.cur_call_ret_syms` with `ExprKind::Ident(crs)` so `verify_ensures` can bind
    /// branch/control-flow tail expressions (e.g. `if ok { p.commit() } else { p.cancel() }`)
    /// directly to their already-constrained call return symbols.
    pub(super) fn replace_call_ret_syms(&self, expr: &Expr) -> Expr {
        struct CallRetSymReplacer<'a>(&'a CheckerCtx);
        impl AstMutVisitor for CallRetSymReplacer<'_> {
            fn visit_type_expr_mut(&mut self, _: &mut TypeExpr) {}
            fn visit_block_mut(&mut self, blk: &mut Block) {
                if let Some(tail) = &mut blk.tail {
                    self.visit_expr_mut(tail);
                }
            }
            fn visit_expr_mut(&mut self, expr: &mut Expr) {
                let is_preserved_smt_call = matches!(
                    &expr.kind,
                    ExprKind::Call { callee, args }
                        if (args.is_empty()
                            && matches!(
                                &callee.kind,
                                ExprKind::Field { field, .. }
                                    if matches!(
                                        field.as_str(),
                                        "min_value"
                                            | "max_value"
                                            | "shift_mask"
                                            | "zero"
                                            | "one"
                                            | "is_finite"
                                            | "is_nan"
                                            | "is_infinite"
                                    )
                            ))
                            || (args.len() == 5
                                && matches!(&callee.kind, ExprKind::Ident(n) if n == "bytes_eq_range"))
                            || (args.len() == 1
                                && matches!(&callee.kind, ExprKind::Ident(n) if n == "f64_to_bits" || n == "f32_to_bits"))
                            || ((!self.0.fn_state.cur_type_param_bounds.is_empty()
                                || !self.0.fn_state.cur_law_component_types.is_empty()
                                || self.0.fn_state.cur_var_type_names.values().any(|t| t.starts_with("__dyn_")))
                                && matches!(
                                    &callee.kind,
                                    ExprKind::Field { field, .. }
                                        if self.0.is_active_generic_trait_method(field)
                                ))
                );
                if !is_preserved_smt_call
                    && let Some(crs) = self
                        .0
                        .fn_state
                        .cur_call_ret_syms
                        .get(&(expr.span.start, expr.span.end))
                {
                    expr.kind = ExprKind::Ident(crs.clone());
                    return;
                }
                if expr.id.is_valid()
                    && let Some(dv) = self.0.acc.hir.dot_variants.get(&expr.id)
                {
                    let mk_ctor = || {
                        if matches!(dv.enum_name.as_str(), "Option" | "Result") {
                            Expr {
                                kind: ExprKind::Ident(dv.variant_name.clone()),
                                span: expr.span,
                                id: expr.id,
                            }
                        } else {
                            Expr {
                                kind: ExprKind::Field {
                                    target: Box::new(Expr {
                                        kind: ExprKind::Ident(dv.enum_name.clone()),
                                        span: expr.span,
                                        id: Default::default(),
                                    }),
                                    field: dv.variant_name.clone(),
                                },
                                span: expr.span,
                                id: expr.id,
                            }
                        }
                    };
                    match &mut expr.kind {
                        ExprKind::Ident(s) if s.starts_with('.') => {
                            *expr = mk_ctor();
                            return;
                        }
                        ExprKind::Call { callee, args }
                            if matches!(&callee.kind, ExprKind::Ident(s) if s.starts_with('.')) =>
                        {
                            *callee = Box::new(mk_ctor());
                            for a in args {
                                self.visit_expr_mut(&mut a.value);
                            }
                            return;
                        }
                        _ => {}
                    }
                }
                if matches!(
                    expr.kind,
                    ExprKind::If { .. }
                        | ExprKind::Block(_)
                        | ExprKind::Match { .. }
                        | ExprKind::Binary { .. }
                        | ExprKind::Unary { .. }
                        | ExprKind::Cast { .. }
                        | ExprKind::Field { .. }
                        | ExprKind::TupleIndex { .. }
                        | ExprKind::Index { .. }
                        | ExprKind::Call { .. }
                        | ExprKind::Tuple(_)
                        | ExprKind::List(_)
                        | ExprKind::RecordLit { .. }
                        | ExprKind::RecordUpdate { .. }
                ) {
                    walk_expr_mut(self, expr);
                }
            }
        }
        let mut out = expr.clone();
        CallRetSymReplacer(self).visit_expr_mut(&mut out);
        out
    }

}
