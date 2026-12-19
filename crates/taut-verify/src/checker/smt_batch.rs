//! Per-function L1-Z3 conjunctive safety-obligation batching and `(push)/(pop)` session helpers.
//!
//! Soundness invariants:
//! - Every safety proof (`ProofKey { node_id, inst }`) is recorded ONLY when Z3 proves the
//!   corresponding obligation (`SmtOutcome::Proved`).
//! - When `taut_prove::smt::is_proof_recording()` (`--emit-proofs` / Alethe export) is active,
//!   deferred/conjunctive batching is bypassed so every standalone `.smt2` certificate is emitted
//!   individually and identically.
//! - Obligations are only batched together when their `SmtQuery` context (declarations, scalar
//!   kinds, premises, revealed/opaque sets, rlimit, and speculative flag) is structurally identical.

use super::*;
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};
use taut_prove::smt::{BatchSolveOpts, Z3BatchSession, is_proof_recording};

pub(super) enum PendingL1SafetyKind {
    SafeIndex {
        node_id: NodeId,
        mark_span_hir_safe: bool,
        pending_oob_diag: Option<Diagnostic>,
    },
    NoOverflow {
        node_id: NodeId,
        ty_dep: bool,
    },
}

pub(super) struct PendingL1SafetyObligation {
    pub(super) kind: PendingL1SafetyKind,
    pub(super) base_query: SmtQuery,
    pub(super) goal_smt: String,
    pub(super) quantified_fallback_premises: Vec<(Expr, BTreeMap<String, String>)>,
    pub(super) obligation: String,
    pub(super) span: Span,
    pub(super) group_key: u64,
}

fn compute_safety_group_key(q: &SmtQuery) -> u64 {
    let mut h = DefaultHasher::new();
    q.speculative.hash(&mut h);
    q.opt_only_prescreen.hash(&mut h);
    q.rlimit.hash(&mut h);
    q.premises.hash(&mut h);
    q.vars.len().hash(&mut h);
    for (k, v) in &q.vars {
        k.hash(&mut h);
        (*v as u8).hash(&mut h);
    }
    q.adt_vars.hash(&mut h);
    q.uint64_vars.hash(&mut h);
    q.int_var_kinds.len().hash(&mut h);
    for (k, v) in &q.int_var_kinds {
        k.hash(&mut h);
        (*v as u8).hash(&mut h);
    }
    q.elem_int_kinds.len().hash(&mut h);
    for (k, v) in &q.elem_int_kinds {
        k.hash(&mut h);
        (*v as u8).hash(&mut h);
    }
    q.map_vars.hash(&mut h);
    q.non_reflexive_eq_vars.hash(&mut h);
    q.ptr_width_bits.hash(&mut h);
    q.array_elem_sorts.hash(&mut h);
    q.revealed_fns.hash(&mut h);
    q.auto_opaque_fns.hash(&mut h);
    q.no_auto_opaque_fns.hash(&mut h);
    q.uninterpreted_rec_fns.hash(&mut h);
    h.finish()
}

fn queries_share_preamble(a: &SmtQuery, b: &SmtQuery) -> bool {
    a.speculative == b.speculative
        && a.opt_only_prescreen == b.opt_only_prescreen
        && a.rlimit == b.rlimit
        && a.premises == b.premises
        && a.vars == b.vars
        && a.adt_vars == b.adt_vars
        && a.uint64_vars == b.uint64_vars
        && a.int_var_kinds == b.int_var_kinds
        && a.elem_int_kinds == b.elem_int_kinds
        && a.map_vars == b.map_vars
        && a.non_reflexive_eq_vars == b.non_reflexive_eq_vars
        && a.ptr_width_bits == b.ptr_width_bits
        && a.array_elem_sorts == b.array_elem_sorts
        && a.revealed_fns == b.revealed_fns
        && a.auto_opaque_fns == b.auto_opaque_fns
        && a.no_auto_opaque_fns == b.no_auto_opaque_fns
        && a.uninterpreted_rec_fns == b.uninterpreted_rec_fns
}

impl CheckerCtx {
    pub(super) fn queue_or_solve_l1_safety(&mut self, ob: PendingL1SafetyObligation) {
        if is_proof_recording() {
            self.discharge_single_l1_safety(ob);
        } else {
            self.fn_state.pending_l1_safety.push(ob);
        }
    }

    pub(super) fn make_pending_l1_no_overflow(
        node_id: NodeId,
        ty_dep: bool,
        mut base_query: SmtQuery,
        goal_smt: String,
        obligation: String,
        span: Span,
    ) -> PendingL1SafetyObligation {
        base_query.need_model = false;
        let group_key = compute_safety_group_key(&base_query);
        PendingL1SafetyObligation {
            kind: PendingL1SafetyKind::NoOverflow { node_id, ty_dep },
            base_query,
            goal_smt,
            quantified_fallback_premises: Vec::new(),
            obligation,
            span,
            group_key,
        }
    }

    pub(super) fn make_pending_l1_safe_index(
        node_id: NodeId,
        mark_span_hir_safe: bool,
        pending_oob_diag: Option<Diagnostic>,
        mut base_query: SmtQuery,
        goal_smt: String,
        quantified_fallback_premises: Vec<(Expr, BTreeMap<String, String>)>,
        obligation: String,
        span: Span,
    ) -> PendingL1SafetyObligation {
        base_query.need_model = false;
        let group_key = compute_safety_group_key(&base_query);
        PendingL1SafetyObligation {
            kind: PendingL1SafetyKind::SafeIndex {
                node_id,
                mark_span_hir_safe,
                pending_oob_diag,
            },
            base_query,
            goal_smt,
            quantified_fallback_premises,
            obligation,
            span,
            group_key,
        }
    }

    fn apply_l1_safety_outcome(&mut self, mut ob: PendingL1SafetyObligation, mut proved: bool) {
        if !proved && !ob.quantified_fallback_premises.is_empty() {
            let query_reads_arr = ob.goal_smt.contains("__arr__")
                || ob.base_query.premises.iter().any(|p| p.contains("__arr__"));
            if query_reads_arr {
                for (p, s) in &ob.quantified_fallback_premises {
                    let _ = ob.base_query.add_premise_expr(p, s);
                }
                ob.base_query.goal = ob.goal_smt.clone();
                ob.base_query.clear_raw_goal();
                ob.base_query.need_model = false;
                if ob.base_query.solve() == SmtOutcome::Proved {
                    proved = true;
                }
            }
        }
        if proved {
            let safety_cat = match &ob.kind {
                PendingL1SafetyKind::SafeIndex { .. } => ObligationCategory::Bounds,
                PendingL1SafetyKind::NoOverflow { .. } => ObligationCategory::Overflow,
            };
            match ob.kind {
                PendingL1SafetyKind::SafeIndex {
                    node_id,
                    mark_span_hir_safe,
                    ..
                } => {
                    self.record_proved_safe_index(node_id);
                    if mark_span_hir_safe
                        && let Some(op) = self.acc.hir.index_ops.get_mut(&node_id)
                        && let IndexTargetKind::Span { proved_safe, .. } = &mut op.kind
                    {
                        *proved_safe = true;
                    }
                }
                PendingL1SafetyKind::NoOverflow { node_id, ty_dep } => {
                    self.record_proved_no_overflow(node_id, ty_dep);
                }
            }
            self.push_proof(
                ObligationKind::Safety,
                safety_cat,
                ProofTier::L1Smt,
                ob.span,
                ob.obligation,
            );
        } else if let PendingL1SafetyKind::SafeIndex {
            pending_oob_diag: Some(diag),
            ..
        } = ob.kind
        {
            self.acc.diagnostics.push(diag);
        }
    }

    fn discharge_single_l1_safety(&mut self, mut ob: PendingL1SafetyObligation) {
        ob.base_query.goal = ob.goal_smt.clone();
        ob.base_query.clear_raw_goal();
        ob.base_query.need_model = false;
        let proved = ob.base_query.solve() == SmtOutcome::Proved;
        self.apply_l1_safety_outcome(ob, proved);
    }

    /// Discharges all queued per-function L1 safety obligations (bounds-check elision and
    /// `@verify.checkfree` overflow/shift/div checks) grouped by exact shared SMT preamble via
    /// conjunctive `(push)/(pop)` batching before `@verify.checkfree` and pure-summary passes.
    pub(super) fn flush_pending_l1_safety_batch(&mut self) {
        let pending = std::mem::take(&mut self.fn_state.pending_l1_safety);
        if pending.is_empty() {
            return;
        }
        // Group structurally identical preambles while preserving deterministic emission order.
        let mut groups: Vec<Vec<PendingL1SafetyObligation>> = Vec::new();
        for ob in pending {
            if let Some(g) = groups.iter_mut().find(|g| {
                g[0].group_key == ob.group_key
                    && queries_share_preamble(&g[0].base_query, &ob.base_query)
            }) {
                g.push(ob);
            } else {
                groups.push(vec![ob]);
            }
        }
        for mut group in groups {
            if group.len() == 1 {
                self.discharge_single_l1_safety(group.pop().unwrap());
                continue;
            }
            let goals: Vec<String> = group.iter().map(|ob| ob.goal_smt.clone()).collect();
            let outcomes = group[0].base_query.solve_goals_batch(
                &goals,
                BatchSolveOpts {
                    conjunctive: true,
                    fetch_model: false,
                },
            );
            for (ob, out) in group.into_iter().zip(outcomes) {
                self.apply_l1_safety_outcome(ob, out == SmtOutcome::Proved);
            }
        }
    }

    /// Evaluates a two-check cast subsumption/disjointness query (`P_src => P_dst` and optionally
    /// `P_src => !P_dst`) reusing a single `(push 1)/(pop 1)` Z3 session when both checks are
    /// needed and skipping counterexample model fetching (`need_model = false`).
    pub(super) fn eval_cast_subsumption_smt_pair(
        &self,
        q: &mut SmtQuery,
        pred: &Expr,
        neg_pred: &Expr,
        subst: &BTreeMap<String, String>,
        check_disjoint: bool,
    ) -> (bool, bool) {
        q.need_model = false;
        let Ok(()) = q.set_goal_expr(pred, subst) else {
            return (false, false);
        };
        let pred_smt = q.goal.clone();
        if !check_disjoint || is_proof_recording() {
            if q.solve() == SmtOutcome::Proved {
                return (true, false);
            }
            if check_disjoint && q.set_goal_expr(neg_pred, subst).is_ok() {
                return (false, q.solve() == SmtOutcome::Proved);
            }
            return (false, false);
        }

        let neg_smt = {
            let mut q_neg = q.clone();
            if q_neg.set_goal_expr(neg_pred, subst).is_ok() {
                Some(q_neg.goal)
            } else {
                None
            }
        };
        let Some(neg_smt) = neg_smt else {
            return (q.solve() == SmtOutcome::Proved, false);
        };

        // Fast incremental path: load shared preamble ONCE and check `pred` then `neg_pred`
        // via `(push 1)/(pop 1)` when neither uses special theories (`int2bv`/`fp`).
        let special = pred_smt.contains("int2bv")
            || neg_smt.contains("int2bv")
            || pred_smt.contains("fp.")
            || q.uses_ieee_fp()
            || q.premises.iter().any(|p| p.contains("int2bv"));
        if !special
            && q.premises.len() < 8
            && let Ok(preamble) = q.render_smtlib_preamble_for_goals(&[&pred_smt, &neg_smt])
            && let Ok(mut session) = Z3BatchSession::new(preamble)
        {
            match session.check_goal(&pred_smt, &q.vars, false, false) {
                Ok(SmtOutcome::Proved) => return (true, false),
                Ok(SmtOutcome::Counterexample(_)) => {
                    match session.check_goal(&neg_smt, &q.vars, false, false) {
                        Ok(SmtOutcome::Proved) => return (false, true),
                        Ok(SmtOutcome::Counterexample(_)) => return (false, false),
                        _ => {}
                    }
                }
                _ => {}
            }
        }

        // Exact fallback (COI / Auto-Opaque / QF_BV / tactics).
        if q.solve() == SmtOutcome::Proved {
            return (true, false);
        }
        let mut q_neg = q.clone();
        q_neg.need_model = false;
        let disjoint = q_neg.set_goal_expr(neg_pred, subst).is_ok()
            && q_neg.solve() == SmtOutcome::Proved;
        (false, disjoint)
    }

    /// Conjunctively batches multiple mandatory predicate obligations (`while` invariants or call
    /// `requires`) sharing identical `(env, smt_int_vars, smt_premises)`:
    /// - Runs L0 fast path first for every predicate so L0 proofs and kernel audits stay verbatim.
    /// - When `>= 2` L0-unknown predicates remain (and proof recording is off), discharges them in
    ///   1 conjunctive Z3 call, falling back to `check_predicate_obligation` for any non-proved
    ///   predicate so exact counterexamples, diagnostics, and error codes are 100% preserved.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_predicate_obligations_batched(
        &mut self,
        items: &[(Expr, String, Span)],
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        fail_code: &str,
        unknown_code: &str,
    ) {
        if items.len() <= 1 || is_proof_recording() {
            for (pred, context, span) in items {
                self.check_predicate_obligation(
                    pred,
                    None,
                    env,
                    smt_int_vars,
                    smt_premises,
                    context,
                    fail_code,
                    unknown_code,
                    *span,
                );
            }
            return;
        }

        // Pass 1: Separate L0-resolved items from L0-unknown candidates.
        let mut l1_candidates: Vec<(usize, Expr, String)> = Vec::new();
        let mut deferred_direct: Vec<usize> = Vec::new();
        let mut base_q: Option<SmtQuery> = None;

        for (idx, (pred, context, span)) in items.iter().enumerate() {
            let pred_anf = self.replace_call_ret_syms(pred);
            let mut check_env = env.clone();
            check_env.revealed_fns = self.fn_state.cur_revealed_fns.clone();
            if !matches!(check_env.check_predicate(&pred_anf, None), L0Result::Unknown) {
                self.check_predicate_obligation(
                    pred,
                    None,
                    env,
                    smt_int_vars,
                    smt_premises,
                    context,
                    fail_code,
                    unknown_code,
                    *span,
                );
                continue;
            }
            let q = base_q.get_or_insert_with(|| {
                let mut q = self.new_smt_query();
                q.need_model = false;
                self.declare_query_vars(&mut q, smt_int_vars);
                for (p, s) in smt_premises {
                    let _ = q.add_premise_expr(p, s);
                }
                q
            });
            let mut q_enc = q.clone();
            if q_enc.set_goal_expr(&pred_anf, &BTreeMap::new()).is_ok() {
                l1_candidates.push((idx, pred_anf, q_enc.goal));
            } else {
                deferred_direct.push(idx);
            }
        }

        if l1_candidates.len() >= 2
            && let Some(ref bq) = base_q
        {
            let goals: Vec<String> = l1_candidates.iter().map(|(_, _, g)| g.clone()).collect();
            let outcomes = bq.solve_goals_batch(
                &goals,
                BatchSolveOpts {
                    conjunctive: true,
                    fetch_model: false,
                },
            );
            let mut check_env = env.clone();
            check_env.revealed_fns = self.fn_state.cur_revealed_fns.clone();
            for ((idx, pred_anf, _), outcome) in l1_candidates.into_iter().zip(outcomes) {
                let (pred, context, span) = &items[idx];
                if outcome == SmtOutcome::Proved {
                    if let Some(euf_rule) = self.try_audit_euf_congruence_kernel(
                        &pred_anf,
                        None,
                        &check_env,
                        smt_premises,
                    ) {
                        self.record_farkas_audit(format!("EUF congruence: {}", context), euf_rule);
                    } else if let Some(rup_rule) =
                        self.try_audit_resolution_rup_kernel(&pred_anf, None, smt_premises)
                    {
                        self.record_farkas_audit(
                            format!("SAT/RUP resolution: {}", context),
                            rup_rule,
                        );
                    }
                    let (kind, cat) = obligation_kind_from_diag_code(fail_code, pred);
                    self.push_proof(kind, cat, ProofTier::L1Smt, *span, context.clone());
                } else {
                    self.check_predicate_obligation(
                        pred,
                        None,
                        env,
                        smt_int_vars,
                        smt_premises,
                        context,
                        fail_code,
                        unknown_code,
                        *span,
                    );
                }
            }
        } else {
            for (idx, _, _) in l1_candidates {
                let (pred, context, span) = &items[idx];
                self.check_predicate_obligation(
                    pred,
                    None,
                    env,
                    smt_int_vars,
                    smt_premises,
                    context,
                    fail_code,
                    unknown_code,
                    *span,
                );
            }
        }

        for idx in deferred_direct {
            let (pred, context, span) = &items[idx];
            self.check_predicate_obligation(
                pred,
                None,
                env,
                smt_int_vars,
                smt_premises,
                context,
                fail_code,
                unknown_code,
                *span,
            );
        }
    }
}
