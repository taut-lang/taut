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
                        for fld in &rec.fields {
                            let fk = format!("{}.{}", v, fld.name);
                            let gv_sort = self.ghost_view_sort_of_ty(&fld.ty);
                            if self.is_repr_int_ty(&fld.ty)
                                || self.is_float_ty(&fld.ty)
                                || self.is_bool_ty(&fld.ty)
                                || gv_sort.is_some()
                            {
                                let prev_fk = self.fresh_internal_name(&format!(
                                    "__ssa_{}_{}",
                                    v.replace('.', "_"),
                                    fld.name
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
                                rename_ident_in_premises(smt_premises, &fk, &prev_fk);
                                let is_unmodified = precise_mod_fields
                                    .as_ref()
                                    .is_some_and(|mfs| !mfs.contains(&fld.name));
                                if is_unmodified {
                                    preserved_frame_eqs.push((fk.clone(), prev_fk.clone()));
                                }
                                inout_prev_map.insert(fk, prev_fk);
                            } else if matches!(
                                self.resolve_base_type(&fld.ty),
                                TypeExpr::Named { name, .. } if name == "List" || name == "Bytes"
                            ) {
                                // SoA Multi-List / Bytes field frame preservation: snapshot `__len__v__fld`
                                // and `__arr__v__fld` before wiping `v`, and emit exact frame equalities
                                // whenever `precise_mod_fields` proves this field is untouched by the callee!
                                let flat = format!("{}__{}", v.replace('.', "__"), fld.name);
                                let lk = format!("__len__{}", flat);
                                let ak = format!("__arr__{}", flat);
                                let prev_lk = self.fresh_internal_name(&format!("__ssa_{}", lk));
                                let prev_ak = self.fresh_internal_name(&format!("__arr__ssa_{}", flat));
                                self.copy_elem_int_kind(&prev_ak, &fk);
                                smt_int_vars.insert(lk.clone());
                                smt_int_vars.insert(prev_lk.clone());
                                rename_ident_in_premises(smt_premises, &ak, &prev_ak);
                                rename_ident_in_premises(smt_premises, &lk, &prev_lk);
                                let is_unmodified = precise_mod_fields
                                    .as_ref()
                                    .is_some_and(|mfs| !mfs.contains(&fld.name));
                                if is_unmodified {
                                    preserved_frame_eqs.push((lk.clone(), prev_lk.clone()));
                                    preserved_frame_eqs.push((ak.clone(), prev_ak.clone()));
                                }
                                inout_prev_map.insert(lk, prev_lk);
                                inout_prev_map.insert(ak, prev_ak);
                            }
                        }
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
                        smt_int_vars.insert(lk.clone());
                        smt_int_vars.insert(prev_lk.clone());
                        rename_ident_in_premises(smt_premises, &ak, &prev_ak);
                        rename_ident_in_premises(smt_premises, &lk, &prev_lk);
                        inout_prev_map.insert(lk, prev_lk);
                        inout_prev_map.insert(ak, prev_ak);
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
        let abstract_reason = if !returns_value {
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
                if let Some(crs) = self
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

    /// Snapshot pre-call length & array facts before an in-place OOP sequence/Bytes mutation
    /// (`xs.push`, `arena.ops.push`, `b.push_u{16,32,64}_{le,be}`, `b.write_u{16,32,64}_{le,be}`, `b.set`).
    pub(super) fn snapshot_oop_seq_mut(
        &self,
        expr: &Expr,
        env: &L0Env,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> Option<OopSeqMutSnap> {
        let ExprKind::Call { callee, args } = &expr.kind else {
            return None;
        };
        let ExprKind::Field { target, field } = &callee.kind else {
            return None;
        };
        if !args.iter().all(|a| a.name.is_none()) {
            return None;
        }
        let lpath = expr_simple_path(target)?;
        let recv_ty = self.resolve_base_type(&self.infer_expr_type(target, var_types));
        let is_bytes = matches!(&recv_ty, TypeExpr::Named { name, .. } if name == "Bytes");
        let is_list = matches!(&recv_ty, TypeExpr::Named { name, .. } if name == "List");
        if !is_list && !is_bytes {
            return None;
        }
        let kind = match (field.as_str(), args.len(), is_bytes) {
            ("push", 1, false) => OopSeqMutKind::ListPush(args[0].value.clone()),
            ("pop", 0, false) => OopSeqMutKind::ListPop,
            ("push", 1, true) => OopSeqMutKind::BytesPush {
                width: 1,
                helper: "__smt_bytes_push_u8",
                val: args[0].value.clone(),
            },
            ("push_u16_le", 1, true) => OopSeqMutKind::BytesPush { width: 2, helper: "__smt_bytes_push_u16_le", val: args[0].value.clone() },
            ("push_u16_be", 1, true) => OopSeqMutKind::BytesPush { width: 2, helper: "__smt_bytes_push_u16_be", val: args[0].value.clone() },
            ("push_u32_le", 1, true) => OopSeqMutKind::BytesPush { width: 4, helper: "__smt_bytes_push_u32_le", val: args[0].value.clone() },
            ("push_u32_be", 1, true) => OopSeqMutKind::BytesPush { width: 4, helper: "__smt_bytes_push_u32_be", val: args[0].value.clone() },
            ("push_u64_le", 1, true) => OopSeqMutKind::BytesPush { width: 8, helper: "__smt_bytes_push_u64_le", val: args[0].value.clone() },
            ("push_u64_be", 1, true) => OopSeqMutKind::BytesPush { width: 8, helper: "__smt_bytes_push_u64_be", val: args[0].value.clone() },
            ("write_u16_le", 2, true) => OopSeqMutKind::BytesWrite { helper: "__smt_bytes_write_u16_le", off: args[0].value.clone(), val: args[1].value.clone() },
            ("write_u16_be", 2, true) => OopSeqMutKind::BytesWrite { helper: "__smt_bytes_write_u16_be", off: args[0].value.clone(), val: args[1].value.clone() },
            ("write_u32_le", 2, true) => OopSeqMutKind::BytesWrite { helper: "__smt_bytes_write_u32_le", off: args[0].value.clone(), val: args[1].value.clone() },
            ("write_u32_be", 2, true) => OopSeqMutKind::BytesWrite { helper: "__smt_bytes_write_u32_be", off: args[0].value.clone(), val: args[1].value.clone() },
            ("write_u64_le", 2, true) => OopSeqMutKind::BytesWrite { helper: "__smt_bytes_write_u64_le", off: args[0].value.clone(), val: args[1].value.clone() },
            ("write_u64_be", 2, true) => OopSeqMutKind::BytesWrite { helper: "__smt_bytes_write_u64_be", off: args[0].value.clone(), val: args[1].value.clone() },
            ("set", 2, true) => OopSeqMutKind::BytesWrite { helper: "__smt_bytes_set_guarded", off: args[0].value.clone(), val: args[1].value.clone() },
            ("append", 1, true)
            | ("append_range", 3, true)
            | ("append_text", 1, true)
            | ("push_text", 1, true)
            | ("extend", 1, false) => OopSeqMutKind::SeqGrow,
            _ => return None,
        };
        let flat = lpath.replace('.', "__");
        let lk = format!("__len__{}", flat);
        let ak = format!("__arr__{}", flat);
        let saved_premises: Vec<(Expr, BTreeMap<String, String>)> = smt_premises
            .iter()
            .filter(|(p, s)| {
                premise_mentions_target(p, s, &lk)
                    || premise_mentions_target(p, s, &ak)
                    || premise_mentions_target(p, s, &lpath)
                    || expr_mentions_ident(p, &ak)
            })
            .cloned()
            .collect();
        let old_len_diffs: Vec<((String, String), i128)> = env
            .diffs
            .iter()
            .filter(|((a, b), _)| a == &lk || b == &lk)
            .map(|(k, &v)| (k.clone(), v))
            .collect();
        let old_bytes_writes = env.bytes_writes.get(&flat).cloned();
        let old_bytes_base = env.bytes_base.get(&flat).cloned();
        let elem_kind = self
            .fn_state
            .cur_elem_int_kinds
            .get(&lpath)
            .copied()
            .or_else(|| self.container_elem_scalar_kind(&recv_ty));
        Some(OopSeqMutSnap {
            flat,
            old_len: env.get_int(&lk),
            old_len_diffs,
            old_bytes_writes,
            old_bytes_base,
            elem_kind,
            kind,
            saved_premises,
        })
    }

    /// Apply exact SSA length & array update after an in-place OOP sequence/Bytes mutation,
    /// preserving all sibling SoA record fields and pre-mutation quantified invariants.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_oop_seq_mut(
        &mut self,
        snap: OopSeqMutSnap,
        span: Span,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
    ) {
        let OopSeqMutSnap {
            flat,
            old_len,
            old_len_diffs,
            old_bytes_writes,
            old_bytes_base,
            elem_kind,
            kind,
            mut saved_premises,
        } = snap;
        let lk = format!("__len__{}", flat);
        let ak = format!("__arr__{}", flat);
        let prev_ak = self.fresh_internal_name(&format!("__arr__ssa_{}", flat));
        if let Some(esk) = elem_kind {
            self.fn_state.cur_elem_int_kinds.insert(prev_ak.clone(), esk);
        }

        match kind {
            OopSeqMutKind::ListPush(push_val) => {
                env.set_int(
                    lk.clone(),
                    AbsInt::top().refine_interval(old_len.interval.add(Interval::exact(1))),
                );
                for ((a, b), dv) in old_len_diffs {
                    if b == lk {
                        if let Some(nd) = dv.checked_sub(1) {
                            env.diffs.entry((a, b)).and_modify(|cur| *cur = (*cur).min(nd)).or_insert(nd);
                        }
                    } else if a == lk {
                        if let Some(nd) = dv.checked_add(1) {
                            env.diffs.entry((a, b)).and_modify(|cur| *cur = (*cur).min(nd)).or_insert(nd);
                        }
                    }
                }
                let prev_l = self.fresh_internal_name(&format!("__ssa_{}", lk));
                smt_int_vars.insert(lk.clone());
                smt_int_vars.insert(prev_l.clone());
                rename_ident_in_premises(smt_premises, &ak, &prev_ak);
                rename_ident_in_premises(&mut saved_premises, &ak, &prev_ak);
                rename_ident_in_premises(smt_premises, &lk, &prev_l);
                rename_ident_in_premises(&mut saved_premises, &lk, &prev_l);
                smt_premises.extend(saved_premises);
                smt_premises.push((
                    Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(Expr { kind: ExprKind::Ident(lk.clone()), span, id: Default::default() }),
                            right: Box::new(Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Add,
                                    left: Box::new(Expr { kind: ExprKind::Ident(prev_l.clone()), span, id: Default::default() }),
                                    right: Box::new(Expr { kind: ExprKind::Int(1), span, id: Default::default() }),
                                },
                                span,
                                id: Default::default(),
                            }),
                        },
                        span,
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
                        Self::make_bind_eq(
                            ak,
                            Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr { kind: ExprKind::Ident("__smt_store".into()), span, id: Default::default() }),
                                    args: vec![
                                        CallArg { name: None, value: Expr { kind: ExprKind::Ident(prev_ak), span, id: Default::default() } },
                                        CallArg { name: None, value: Expr { kind: ExprKind::Ident(prev_l), span, id: Default::default() } },
                                        CallArg { name: None, value: val_ren },
                                    ],
                                },
                                span,
                                id: Default::default(),
                            },
                            span,
                        ),
                        BTreeMap::new(),
                    ));
                }
            }
            OopSeqMutKind::ListPop => {
                if old_len.interval.min >= 1 {
                    env.set_int(
                        lk.clone(),
                        AbsInt::top().refine_interval(old_len.interval.sub(Interval::exact(1))),
                    );
                    for ((a, b), dv) in old_len_diffs {
                        if b == lk {
                            if let Some(nd) = dv.checked_add(1) {
                                env.diffs.entry((a, b)).and_modify(|cur| *cur = (*cur).min(nd)).or_insert(nd);
                            }
                        } else if a == lk {
                            if let Some(nd) = dv.checked_sub(1) {
                                env.diffs.entry((a, b)).and_modify(|cur| *cur = (*cur).min(nd)).or_insert(nd);
                            }
                        }
                    }
                } else {
                    let lo = old_len.interval.min.saturating_sub(1).max(0);
                    let hi = old_len.interval.max.max(0);
                    env.set_int(
                        lk.clone(),
                        AbsInt::top().refine_interval(Interval { min: lo, max: hi }),
                    );
                    for ((a, b), dv) in old_len_diffs {
                        if a == lk {
                            env.diffs.entry((a, b)).and_modify(|cur| *cur = (*cur).min(dv)).or_insert(dv);
                        }
                    }
                }
                let prev_l = self.fresh_internal_name(&format!("__ssa_{}", lk));
                smt_int_vars.insert(lk.clone());
                smt_int_vars.insert(prev_l.clone());
                rename_ident_in_premises(smt_premises, &ak, &prev_ak);
                rename_ident_in_premises(&mut saved_premises, &ak, &prev_ak);
                rename_ident_in_premises(smt_premises, &lk, &prev_l);
                rename_ident_in_premises(&mut saved_premises, &lk, &prev_l);
                smt_premises.extend(saved_premises);
                // `lk >= 0` and `lk == (if prev_l > 0 { prev_l - 1 } else { 0 })`
                smt_premises.push((
                    Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Ge,
                            left: Box::new(Expr { kind: ExprKind::Ident(lk.clone()), span, id: Default::default() }),
                            right: Box::new(Expr { kind: ExprKind::Int(0), span, id: Default::default() }),
                        },
                        span,
                        id: Default::default(),
                    },
                    BTreeMap::new(),
                ));
                let eq_dec = Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Eq,
                        left: Box::new(Expr { kind: ExprKind::Ident(lk.clone()), span, id: Default::default() }),
                        right: Box::new(Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Sub,
                                left: Box::new(Expr { kind: ExprKind::Ident(prev_l.clone()), span, id: Default::default() }),
                                right: Box::new(Expr { kind: ExprKind::Int(1), span, id: Default::default() }),
                            },
                            span,
                            id: Default::default(),
                        }),
                    },
                    span,
                    id: Default::default(),
                };
                if old_len.interval.min >= 1 {
                    smt_premises.push((eq_dec, BTreeMap::new()));
                } else {
                    // `(prev_l <= 0 || lk == prev_l - 1) && (prev_l > 0 || lk == 0)`
                    smt_premises.push((
                        Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Or,
                                left: Box::new(Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::Le,
                                        left: Box::new(Expr { kind: ExprKind::Ident(prev_l.clone()), span, id: Default::default() }),
                                        right: Box::new(Expr { kind: ExprKind::Int(0), span, id: Default::default() }),
                                    },
                                    span,
                                    id: Default::default(),
                                }),
                                right: Box::new(eq_dec),
                            },
                            span,
                            id: Default::default(),
                        },
                        BTreeMap::new(),
                    ));
                    smt_premises.push((
                        Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Or,
                                left: Box::new(Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::Gt,
                                        left: Box::new(Expr { kind: ExprKind::Ident(prev_l), span, id: Default::default() }),
                                        right: Box::new(Expr { kind: ExprKind::Int(0), span, id: Default::default() }),
                                    },
                                    span,
                                    id: Default::default(),
                                }),
                                right: Box::new(Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::Eq,
                                        left: Box::new(Expr { kind: ExprKind::Ident(lk), span, id: Default::default() }),
                                        right: Box::new(Expr { kind: ExprKind::Int(0), span, id: Default::default() }),
                                    },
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
            OopSeqMutKind::BytesPush { width, helper, val } => {
                env.set_int(
                    lk.clone(),
                    AbsInt::top().refine_interval(old_len.interval.add(Interval::exact(width as i128))),
                );
                for ((a, b), dv) in old_len_diffs {
                    if b == lk {
                        if let Some(nd) = dv.checked_sub(width as i128) {
                            env.diffs.entry((a, b)).and_modify(|cur| *cur = (*cur).min(nd)).or_insert(nd);
                        }
                    } else if a == lk {
                        if let Some(nd) = dv.checked_add(width as i128) {
                            env.diffs.entry((a, b)).and_modify(|cur| *cur = (*cur).min(nd)).or_insert(nd);
                        }
                    }
                }
                let prev_l = self.fresh_internal_name(&format!("__ssa_{}", lk));
                smt_int_vars.insert(lk.clone());
                smt_int_vars.insert(prev_l.clone());
                rename_ident_in_premises(smt_premises, &ak, &prev_ak);
                rename_ident_in_premises(&mut saved_premises, &ak, &prev_ak);
                rename_ident_in_premises(smt_premises, &lk, &prev_l);
                rename_ident_in_premises(&mut saved_premises, &lk, &prev_l);
                smt_premises.extend(saved_premises);
                smt_premises.push((
                    Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(Expr { kind: ExprKind::Ident(lk.clone()), span, id: Default::default() }),
                            right: Box::new(Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Add,
                                    left: Box::new(Expr { kind: ExprKind::Ident(prev_l.clone()), span, id: Default::default() }),
                                    right: Box::new(Expr { kind: ExprKind::Int(width as i64), span, id: Default::default() }),
                                },
                                span,
                                id: Default::default(),
                            }),
                        },
                        span,
                        id: Default::default(),
                    },
                    BTreeMap::new(),
                ));
                if self.expr_smt_encodable(&val) {
                    let mut val_ren = val;
                    rename_ident_in_expr(&mut val_ren, &ak, &prev_ak);
                    rename_ident_in_expr(&mut val_ren, &lk, &prev_l);
                    smt_premises.push((
                        Self::make_bind_eq(
                            ak,
                            Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr { kind: ExprKind::Ident(helper.into()), span, id: Default::default() }),
                                    args: vec![
                                        CallArg { name: None, value: Expr { kind: ExprKind::Ident(prev_ak), span, id: Default::default() } },
                                        CallArg { name: None, value: Expr { kind: ExprKind::Ident(prev_l), span, id: Default::default() } },
                                        CallArg { name: None, value: val_ren },
                                    ],
                                },
                                span,
                                id: Default::default(),
                            },
                            span,
                        ),
                        BTreeMap::new(),
                    ));
                }
            }
            OopSeqMutKind::BytesWrite { helper, off, val } => {
                // Length-preserving in-place Bytes write: restore exact L0 length, length diffs,
                // and prior disjoint write history, then record the new write in `L0Env` + SMT.
                env.set_int(lk.clone(), old_len);
                for (dk, dv) in old_len_diffs {
                    env.diffs.entry(dk).and_modify(|cur| *cur = (*cur).min(dv)).or_insert(dv);
                }
                if let Some(prev_writes) = old_bytes_writes {
                    env.bytes_writes.insert(flat.clone(), prev_writes);
                }
                if let Some(prev_base) = old_bytes_base {
                    env.bytes_base.insert(flat.clone(), prev_base);
                }
                if let Some((width, is_le)) = taut_prove::l0::parse_bytes_write_op_name(helper) {
                    env.record_bytes_write(&flat, &off, width, is_le, &val, None);
                }
                smt_int_vars.insert(lk.clone());
                rename_ident_in_premises(smt_premises, &ak, &prev_ak);
                rename_ident_in_premises(&mut saved_premises, &ak, &prev_ak);
                smt_premises.extend(saved_premises);
                if self.expr_smt_encodable(&off) && self.expr_smt_encodable(&val) {
                    let mut off_ren = off;
                    let mut val_ren = val;
                    rename_ident_in_expr(&mut off_ren, &ak, &prev_ak);
                    rename_ident_in_expr(&mut val_ren, &ak, &prev_ak);
                    smt_premises.push((
                        Self::make_bind_eq(
                            ak,
                            Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr { kind: ExprKind::Ident(helper.into()), span, id: Default::default() }),
                                    args: vec![
                                        CallArg { name: None, value: Expr { kind: ExprKind::Ident(prev_ak), span, id: Default::default() } },
                                        CallArg { name: None, value: Expr { kind: ExprKind::Ident(lk), span, id: Default::default() } },
                                        CallArg { name: None, value: off_ren },
                                        CallArg { name: None, value: val_ren },
                                    ],
                                },
                                span,
                                id: Default::default(),
                            },
                            span,
                        ),
                        BTreeMap::new(),
                    ));
                }
            }
            OopSeqMutKind::SeqGrow => {
                let lo = old_len.interval.min.max(0);
                env.set_int(lk.clone(), AbsInt::top().refine_interval(Interval { min: lo, max: i128::MAX }));
                for ((a, b), dv) in old_len_diffs {
                    if b == lk {
                        env.diffs.entry((a, b)).and_modify(|cur| *cur = (*cur).min(dv)).or_insert(dv);
                    }
                }
                let prev_l = self.fresh_internal_name(&format!("__ssa_{}", lk));
                smt_int_vars.insert(lk.clone());
                smt_int_vars.insert(prev_l.clone());
                rename_ident_in_premises(smt_premises, &ak, &prev_ak);
                rename_ident_in_premises(&mut saved_premises, &ak, &prev_ak);
                rename_ident_in_premises(smt_premises, &lk, &prev_l);
                rename_ident_in_premises(&mut saved_premises, &lk, &prev_l);
                smt_premises.extend(saved_premises);
                smt_premises.push((
                    Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Ge,
                            left: Box::new(Expr { kind: ExprKind::Ident(lk.clone()), span, id: Default::default() }),
                            right: Box::new(Expr { kind: ExprKind::Ident(prev_l), span, id: Default::default() }),
                        },
                        span,
                        id: Default::default(),
                    },
                    BTreeMap::new(),
                ));
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn finish_oop_seq_mut_stmt(
        &mut self,
        prev_defer: bool,
        oop_seq_snap: Option<OopSeqMutSnap>,
        span: Span,
        active_mutate: &Option<String>,
        var_types: &BTreeMap<String, TypeExpr>,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        self.fn_state.cur_defer_field_inv_check = prev_defer;
        if let Some(snap) = oop_seq_snap {
            self.apply_oop_seq_mut(snap, span, env, smt_int_vars, smt_premises, var_types);
        }
        let pending = std::mem::take(&mut self.fn_state.pending_inout_field_inv_checks);
        for (fexpr, lbl) in pending {
            self.check_inout_field_parent_invariants(
                &fexpr,
                &lbl,
                active_mutate,
                var_types,
                env,
                smt_int_vars,
                smt_premises,
            );
        }
    }
}


pub(super) enum OopSeqMutKind {
    ListPush(Expr),
    ListPop,
    BytesPush { width: usize, helper: &'static str, val: Expr },
    BytesWrite { helper: &'static str, off: Expr, val: Expr },
    SeqGrow,
}

pub(super) struct OopSeqMutSnap {
    flat: String,
    old_len: AbsInt,
    old_len_diffs: Vec<((String, String), i128)>,
    old_bytes_writes: Option<Vec<taut_prove::l0::BytesWriteEntry>>,
    old_bytes_base: Option<String>,
    elem_kind: Option<ScalarKind>,
    kind: OopSeqMutKind,
    saved_premises: Vec<(Expr, BTreeMap<String, String>)>,
}
