//! Incremental Z3 `(push 1)` / `(pop 1)` Context Reuse & Conjunctive Safety-Obligation Batching.
//!
//! Soundness invariants:
//! 1. **Conjunctive batching**: `UNSAT(Γ' ∧ ¬(g_1 ∧ ... ∧ g_k)) ⟺ ∀i. UNSAT(Γ' ∧ ¬g_i)`.
//!    Combined with monotonicity (`Γ' ⊆ Γ`), a single `unsat` answer proves ALL `k` obligations
//!    simultaneously in 1 Z3 `(check-sat)` call.
//! 2. **Binary-split bisection & exact fallback**: Whenever a conjunctive batch returns `sat` or
//!    `unknown`, the batch is recursively bisected in the same `(push)/(pop)` session to isolate
//!    the failing goal(s), and any goal requiring full unsliced premises, exact `QF_BV`, tactics,
//!    or shrunk counterexample models is re-verified via individual `SmtQuery::solve()`.
//! 3. **Fail-Closed & Proof-Recording Fidelity**: When `is_proof_recording()` (`--emit-proofs` /
//!    Alethe export) is active, conjunctive merging is bypassed so every individual standalone
//!    `.smt2` proof certificate is recorded verbatim. Any Z3 error or EOF discards the daemon
//!    immediately and falls back to fresh per-goal checks.

use super::*;

/// Controls conjunctive batching and counterexample model fetching for [`check_smt_batch`].
#[derive(Debug, Clone, Copy)]
pub struct BatchSolveOpts {
    /// When `true`, attempt `(assert (not (and g_1 ... g_k)))` with binary-split bisection on
    /// `sat`/`unknown`. Best when most or all goals are expected to be valid (safety obligations,
    /// contract clauses, Houdini fixpoint round).
    /// When `false`, evaluate each goal individually inside the shared `(push 1)/(pop 1)` session
    /// (1 `(reset)` total, zero bisection overhead when many goals are expected to fail).
    pub conjunctive: bool,
    /// When `true`, any `Counterexample` outcome is returned with a full shrunk model (falling
    /// back to individual `SmtQuery::solve()`). When `false`, callers only distinguish `Proved`
    /// vs non-`Proved` and skip `(get-model)` + shrinking.
    pub fetch_model: bool,
}

impl Default for BatchSolveOpts {
    fn default() -> Self {
        Self {
            conjunctive: true,
            fetch_model: false,
        }
    }
}

/// Incremental Z3 session backed by a checked-out `PersistentZ3` daemon.
/// Loads a shared preamble ONCE (`(reset)` + decls + premises), then evaluates arbitrarily many
/// goals via balanced `(push 1)` / `(pop 1)` frames without re-parsing declarations or axioms.
#[cfg(not(target_arch = "wasm32"))]
pub struct Z3BatchSession {
    checkout: Option<Z3Checkout>,
    preamble: String,
    poisoned: bool,
    try_taut_lean_first: bool,
}

#[cfg(not(target_arch = "wasm32"))]
impl Z3BatchSession {
    /// Creates a batch session against `preamble`.
    /// - Under `TAUT_SMT_ENGINE=z3`: eagerly checks out a persistent Z3 daemon and loads `preamble`.
    /// - Under `auto` / `taut-lean` / `both`: defers Z3 checkout lazily so goals discharged by
    ///   persistent `taut-lean worker` (`M5.3c`) spawn ZERO Z3 processes.
    pub fn new(preamble: String) -> Result<Self, String> {
        if taut_lean_smt::active_smt_engine() == taut_lean_smt::SmtEngineMode::Z3 {
            return Self::new_z3_only(preamble);
        }
        Ok(Self {
            checkout: None,
            preamble,
            poisoned: false,
            try_taut_lean_first: true,
        })
    }

    /// Eagerly checks out a persistent Z3 daemon from `Z3_POOL` and loads `preamble` once,
    /// bypassing the `taut-lean` fast-path on subsequent `check_goal` calls (used for residual
    /// `z3_todo` batches after `taut-lean` pre-pass).
    pub(super) fn new_z3_only(preamble: String) -> Result<Self, String> {
        let checkout = Self::checkout_and_load(&preamble)?;
        Ok(Self {
            checkout: Some(checkout),
            preamble,
            poisoned: false,
            try_taut_lean_first: false,
        })
    }

    fn checkout_and_load(preamble: &str) -> Result<Z3Checkout, String> {
        let mut checkout = Z3Checkout::checkout()?;
        if let Err(err) = checkout.load_context(preamble) {
            let was_pooled = checkout.from_pool;
            checkout.discard();
            if was_pooled {
                let mut fresh = Z3Checkout::spawn_fresh()?;
                if let Err(err2) = fresh.load_context(preamble) {
                    fresh.discard();
                    return Err(err2);
                }
                return Ok(fresh);
            }
            return Err(err);
        }
        Ok(checkout)
    }

    fn ensure_z3(&mut self) -> Result<&mut Z3Checkout, String> {
        if self.checkout.is_none() {
            let z = Self::checkout_and_load(&self.preamble)?;
            self.checkout = Some(z);
        }
        self.checkout
            .as_mut()
            .ok_or_else(|| "z3 batch session missing checkout".to_string())
    }

    /// Appends incremental declarations or assertions at stack depth 0 without resetting Z3.
    pub fn assert_incremental(&mut self, stmts: &str) -> Result<(), String> {
        if self.poisoned {
            return Err("z3 batch session poisoned".into());
        }
        if let Some(checkout) = self.checkout.as_mut() {
            if let Err(e) = checkout.assert_incremental(stmts) {
                self.poisoned = true;
                checkout.discard();
                self.checkout = None;
                return Err(e);
            }
        }
        self.preamble.push_str(stmts);
        if !stmts.ends_with('\n') {
            self.preamble.push('\n');
        }
        Ok(())
    }

    /// Checks `(assert (not <goal_smt>))`, trying `taut-lean` first when enabled and eligible,
    /// and lazily falling back to `(push 1) ... (pop 1)` on Z3 otherwise.
    pub fn check_goal(
        &mut self,
        goal_smt: &str,
        vars: &BTreeMap<String, SmtSort>,
        fetch_model: bool,
        shrink: bool,
    ) -> Result<SmtOutcome, String> {
        if self.poisoned {
            return Err("z3 batch session poisoned".into());
        }
        let mode = taut_lean_smt::active_smt_engine();
        let mut tl_attempt: Option<taut_lean_smt::TautLeanAttempt> = None;
        let mut skip_reason = "forced_z3";
        if self.try_taut_lean_first {
            match mode {
                taut_lean_smt::SmtEngineMode::TautLean => {
                    let script =
                        format!("{}(assert (not {}))\n(check-sat)\n", self.preamble, goal_smt);
                    return Ok(taut_lean_smt::solve_smt_script_with_ctx(
                        &script,
                        vars,
                        fetch_model,
                        shrink,
                        false,
                        false,
                        telemetry::TelemetryQueryCtx::new("session_goal", false, fetch_model, 0),
                    ));
                }
                taut_lean_smt::SmtEngineMode::Auto => {
                    if !taut_lean_smt::is_preamble_eligible_for_taut_lean(&self.preamble) {
                        skip_reason =
                            taut_lean_smt::classify_preamble_ineligibility_reason(&self.preamble);
                    } else if !taut_lean_smt::is_goal_eligible_for_taut_lean(goal_smt) {
                        skip_reason = taut_lean_smt::classify_goal_ineligibility_reason(goal_smt);
                    } else if !taut_lean_smt::taut_lean_smt_available() {
                        skip_reason = "taut_lean_unavailable";
                    } else {
                        let script = format!(
                            "{}(assert (not {}))\n(check-sat)\n",
                            self.preamble, goal_smt
                        );
                        let attempt = taut_lean_smt::try_solve_script_with_taut_lean_detailed(
                            &script,
                            vars,
                            fetch_model,
                            shrink,
                            false,
                            false,
                        );
                        if let Some(out) = attempt.outcome.clone() {
                            taut_lean_smt::record_attempt_telemetry(
                                &script,
                                telemetry::TelemetryQueryCtx::new(
                                    "session_goal",
                                    false,
                                    fetch_model,
                                    0,
                                ),
                                &attempt,
                                0,
                                0,
                                &out,
                                Some("taut_lean"),
                            );
                            return Ok(out);
                        }
                        skip_reason = attempt.prefilter_reason;
                        tl_attempt = Some(attempt);
                    }
                }
                taut_lean_smt::SmtEngineMode::Z3 => {
                    skip_reason = "forced_z3";
                }
                taut_lean_smt::SmtEngineMode::Both => {
                    skip_reason = "both_mode";
                }
            }
        }

        let (outcome, z3_ipc_us, z3_solve_us) =
            self.check_goal_z3_timed(goal_smt, vars, fetch_model, shrink)?;
        if telemetry::is_telemetry_enabled() && self.try_taut_lean_first {
            let script = format!("{}(assert (not {}))\n(check-sat)\n", self.preamble, goal_smt);
            if let Some(ref attempt) = tl_attempt {
                taut_lean_smt::record_attempt_telemetry(
                    &script,
                    telemetry::TelemetryQueryCtx::new("session_goal", false, fetch_model, 0),
                    attempt,
                    z3_ipc_us,
                    z3_solve_us,
                    &outcome,
                    None,
                );
            } else {
                taut_lean_smt::record_direct_z3_telemetry(
                    &script,
                    "session_goal",
                    false,
                    fetch_model,
                    skip_reason,
                    0,
                    z3_ipc_us,
                    z3_solve_us,
                    &outcome,
                );
            }
        }
        if self.try_taut_lean_first && mode == taut_lean_smt::SmtEngineMode::Both {
            let script = format!("{}(assert (not {}))\n(check-sat)\n", self.preamble, goal_smt);
            taut_lean_smt::cross_check_script_with_taut_lean_both(&script, &outcome);
        }
        Ok(outcome)
    }

    pub(super) fn check_goal_z3_timed(
        &mut self,
        goal_smt: &str,
        vars: &BTreeMap<String, SmtSort>,
        fetch_model: bool,
        shrink: bool,
    ) -> Result<(SmtOutcome, u64, u64), String> {
        if self.poisoned {
            return Err("z3 batch session poisoned".into());
        }
        let t_chk = telemetry::start_timer_if_enabled();
        if let Err(e) = self.ensure_z3() {
            self.poisoned = true;
            return Err(e);
        }
        let z3_ipc_us = telemetry::elapsed_us(t_chk);
        taut_lean_smt::record_z3_call();
        let t_q = telemetry::start_timer_if_enabled();
        let res = {
            let checkout = self.checkout.as_mut().expect("checkout ensured above");
            checkout.check_scoped_goal(&self.preamble, goal_smt, vars, fetch_model, shrink)
        };
        let z3_solve_us = telemetry::elapsed_us(t_q);
        match res {
            Ok(outcome) => Ok((outcome, z3_ipc_us, z3_solve_us)),
            Err(e) => {
                self.poisoned = true;
                if let Some(mut c) = self.checkout.take() {
                    c.discard();
                }
                Err(e)
            }
        }
    }
}

#[cfg(target_arch = "wasm32")]
pub struct Z3BatchSession;

#[cfg(target_arch = "wasm32")]
impl Z3BatchSession {
    pub fn new(_preamble: String) -> Result<Self, String> {
        Err("L1 SMT solver (z3) is unavailable in browser WASM (Fail-Closed)".into())
    }

    pub fn assert_incremental(&mut self, _stmts: &str) -> Result<(), String> {
        Err("L1 SMT solver (z3) is unavailable in browser WASM (Fail-Closed)".into())
    }

    pub fn check_goal(
        &mut self,
        _goal_smt: &str,
        _vars: &BTreeMap<String, SmtSort>,
        _fetch_model: bool,
        _shrink: bool,
    ) -> Result<SmtOutcome, String> {
        Err("L1 SMT solver (z3) is unavailable in browser WASM (Fail-Closed)".into())
    }
}

fn solve_individual_goal(base: &SmtQuery, goal_smt: &str, fetch_model: bool) -> SmtOutcome {
    let mut q = base.clone();
    q.goal = goal_smt.to_string();
    q.raw_goal = None;
    q.need_model = fetch_model;
    q.solve()
}

fn goal_is_special_theory(goal: &str) -> bool {
    goal.contains("int2bv")
        || goal.contains("fp.")
        || goal.contains("(fp ")
        || goal.contains("to_fp")
        || goal.contains("abs_f")
}

fn goal_vc_hash(preamble: &str, goal: &str) -> String {
    let mut hasher = Sha256::new();
    hasher.update(preamble.as_bytes());
    hasher.update(b"(assert (not ");
    hasher.update(goal.as_bytes());
    hasher.update(b"))\n(check-sat)\n");
    format!("{:x}", hasher.finalize())
}

#[cfg(not(target_arch = "wasm32"))]
struct ConjCtx<'a> {
    goals: &'a [String],
    hashes: &'a [String],
    vars: &'a BTreeMap<String, SmtSort>,
    speculative: bool,
    accept_sat_directly: bool,
    accept_unknown_directly: bool,
    results: &'a mut [Option<SmtOutcome>],
    needs_fallback: &'a mut Vec<usize>,
    tl_misses: &'a mut [Option<taut_lean_smt::TautLeanAttempt>],
    skip_reasons: &'a [&'static str],
    pending_session_load_us: u64,
}

#[cfg(not(target_arch = "wasm32"))]
fn emit_batch_z3_goal_telemetry(
    preamble: &str,
    goal_smt: &str,
    kind: &'static str,
    speculative: bool,
    attempt_opt: Option<taut_lean_smt::TautLeanAttempt>,
    skip_reason: &'static str,
    z3_ipc_us: u64,
    z3_solve_us: u64,
    outcome: &SmtOutcome,
) {
    if !telemetry::is_telemetry_enabled() {
        return;
    }
    let script = format!("{}(assert (not {}))\n(check-sat)\n", preamble, goal_smt);
    if let Some(attempt) = attempt_opt {
        taut_lean_smt::record_attempt_telemetry(
            &script,
            telemetry::TelemetryQueryCtx::new(kind, speculative, false, 0),
            &attempt,
            z3_ipc_us,
            z3_solve_us,
            outcome,
            None,
        );
    } else {
        taut_lean_smt::record_direct_z3_telemetry(
            &script,
            kind,
            speculative,
            false,
            skip_reason,
            0,
            z3_ipc_us,
            z3_solve_us,
            outcome,
        );
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn solve_conj_slice(
    session: &mut Z3BatchSession,
    ctx: &mut ConjCtx<'_>,
    slice: &[usize],
) -> bool {
    if slice.is_empty() {
        return true;
    }
    if slice.len() == 1 {
        let g_idx = slice[0];
        let load_us = std::mem::take(&mut ctx.pending_session_load_us);
        match session.check_goal_z3_timed(&ctx.goals[g_idx], ctx.vars, false, false) {
            Ok((out, ipc_us, z3_us)) => {
                let attempt = ctx.tl_misses.get_mut(g_idx).and_then(Option::take);
                let skip_r = ctx.skip_reasons.get(g_idx).copied().unwrap_or("batch_z3");
                emit_batch_z3_goal_telemetry(
                    &session.preamble,
                    &ctx.goals[g_idx],
                    "batch_goal",
                    ctx.speculative,
                    attempt,
                    skip_r,
                    ipc_us.saturating_add(load_us),
                    z3_us,
                    &out,
                );
                match out {
                    SmtOutcome::Proved => {
                        ctx.results[g_idx] = Some(SmtOutcome::Proved);
                        insert_vc_cache(ctx.hashes[g_idx].clone(), SmtOutcome::Proved);
                        return true;
                    }
                    SmtOutcome::Counterexample(_) if ctx.accept_sat_directly => {
                        let ce = SmtOutcome::Counterexample(BTreeMap::new());
                        ctx.results[g_idx] = Some(ce.clone());
                        insert_vc_cache(format!("nm:{}", ctx.hashes[g_idx]), ce);
                        return true;
                    }
                    SmtOutcome::Unknown(msg) if ctx.accept_unknown_directly => {
                        ctx.results[g_idx] = Some(SmtOutcome::Unknown(msg));
                        return true;
                    }
                    _ => {
                        ctx.needs_fallback.push(g_idx);
                        return true;
                    }
                }
            }
            Err(_) => {
                ctx.needs_fallback.push(g_idx);
                return false;
            }
        }
    }

    let mut conj = String::with_capacity(slice.len() * 24 + 8);
    conj.push_str("(and");
    for &g_idx in slice {
        conj.push(' ');
        conj.push_str(&ctx.goals[g_idx]);
    }
    conj.push(')');

    let load_us = std::mem::take(&mut ctx.pending_session_load_us);
    match session.check_goal_z3_timed(&conj, ctx.vars, false, false) {
        Ok((SmtOutcome::Proved, ipc_us, z3_us)) => {
            Z3_BATCH_CONJ_PROVED.fetch_add(slice.len(), std::sync::atomic::Ordering::Relaxed);
            let n = slice.len() as u64;
            let per_z3 = z3_us / n;
            let rem_z3 = z3_us % n;
            let total_ipc = ipc_us.saturating_add(load_us);
            let per_ipc = total_ipc / n;
            let rem_ipc = total_ipc % n;
            for (pos, &g_idx) in slice.iter().enumerate() {
                let attempt = ctx.tl_misses.get_mut(g_idx).and_then(Option::take);
                let skip_r = ctx.skip_reasons.get(g_idx).copied().unwrap_or("batch_z3");
                emit_batch_z3_goal_telemetry(
                    &session.preamble,
                    &ctx.goals[g_idx],
                    "batch_conj",
                    ctx.speculative,
                    attempt,
                    skip_r,
                    per_ipc + if pos == 0 { rem_ipc } else { 0 },
                    per_z3 + if pos == 0 { rem_z3 } else { 0 },
                    &SmtOutcome::Proved,
                );
                ctx.results[g_idx] = Some(SmtOutcome::Proved);
                insert_vc_cache(ctx.hashes[g_idx].clone(), SmtOutcome::Proved);
            }
            true
        }
        Ok((out @ (SmtOutcome::Counterexample(_) | SmtOutcome::Unknown(_)), ipc_us, z3_us)) => {
            if telemetry::is_telemetry_enabled() {
                let script = format!("{}(assert (not {}))\n(check-sat)\n", session.preamble, conj);
                taut_lean_smt::record_direct_z3_telemetry(
                    &script,
                    "batch_conj_split",
                    ctx.speculative,
                    false,
                    "conj_bisect",
                    0,
                    ipc_us.saturating_add(load_us),
                    z3_us,
                    &out,
                );
            }
            let mid = slice.len() / 2;
            if !solve_conj_slice(session, ctx, &slice[..mid]) {
                ctx.needs_fallback.extend_from_slice(&slice[mid..]);
                return false;
            }
            solve_conj_slice(session, ctx, &slice[mid..])
        }
        Err(_) => {
            ctx.needs_fallback.extend_from_slice(slice);
            false
        }
    }
}

/// Evaluates multiple independent `goals` against a shared `base` query using a single incremental
/// Z3 `(push 1)` / `(pop 1)` session and (optionally) conjunctive batching with binary-split
/// bisection.
///
/// Always returns a `Vec<SmtOutcome>` of length `goals.len()` matching `goals` in order.
pub fn check_smt_batch(
    base: &SmtQuery,
    goals: &[String],
    opts: BatchSolveOpts,
) -> Vec<SmtOutcome> {
    if goals.is_empty() {
        return Vec::new();
    }
    // Preserve exact individual standalone `.smt2` certificates during proof recording / Alethe export.
    if goals.len() == 1 || is_proof_recording() || cfg!(target_arch = "wasm32") {
        return goals
            .iter()
            .map(|g| solve_individual_goal(base, g, opts.fetch_model))
            .collect();
    }

    let mut fast_indices = Vec::with_capacity(goals.len());
    let mut special_indices = Vec::new();
    let mut prescreened_results: Vec<Option<SmtOutcome>> = vec![None; goals.len()];
    let mut active_count = 0usize;
    for (i, g) in goals.iter().enumerate() {
        if slice::opt_only_goal_has_unconstrained_int_symbol(base, g) {
            taut_lean_smt::record_opt_prescreen_skip();
            prescreened_results[i] = Some(SmtOutcome::Unknown(
                "opt-only pre-screen: goal depends on unconstrained Int symbol".to_string(),
            ));
            continue;
        }
        active_count += 1;
        if goal_is_special_theory(g) {
            special_indices.push(i);
        } else {
            fast_indices.push(i);
        }
    }

    if active_count == 0 {
        return prescreened_results
            .into_iter()
            .map(|r| r.unwrap())
            .collect();
    }

    if fast_indices.len() < 2 {
        for (i, g) in goals.iter().enumerate() {
            if prescreened_results[i].is_none() {
                prescreened_results[i] =
                    Some(solve_individual_goal(base, g, opts.fetch_model));
            }
        }
        return prescreened_results
            .into_iter()
            .map(|r| r.unwrap())
            .collect();
    }

    let uses_fp = base.uses_ieee_fp();
    let fp_syms = if uses_fp {
        base.collect_fp_symbols()
    } else {
        BTreeSet::new()
    };

    // If `base.premises` contains `int2bv`, partition `fast_indices` so linear goals whose own COI
    // never touches `int2bv` discharge in a pure `QF_LIA` batch without being dragged into `ALL`
    // by sibling bitwise goals (e.g. Houdini `i < blocks` vs `v0..v3` in SipHash)!
    let mut bv_speculative_indices: Vec<usize> = Vec::new();
    if base.premises.iter().any(|p| p.contains("int2bv")) {
        let mut linear_indices = Vec::with_capacity(fast_indices.len());
        for i in fast_indices {
            let g_coi = slice::cone_of_influence_premises_for_goals(
                base,
                &[goals[i].as_str()],
                uses_fp,
                &fp_syms,
            );
            if g_coi.iter().any(|p| p.contains("int2bv")) {
                if base.speculative {
                    bv_speculative_indices.push(i);
                } else {
                    special_indices.push(i);
                }
            } else {
                linear_indices.push(i);
            }
        }
        fast_indices = linear_indices;
    }

    let mut results: Vec<Option<SmtOutcome>> = prescreened_results;
    for group in [&fast_indices, &bv_speculative_indices] {
        if group.is_empty() {
            continue;
        }
        if group.len() == 1 {
            special_indices.push(group[0]);
            continue;
        }
        run_sliced_batch_group(
            base,
            goals,
            group,
            opts,
            uses_fp,
            &fp_syms,
            &mut results,
            &mut special_indices,
        );
    }

    for g_idx in special_indices {
        if results[g_idx].is_none() {
            results[g_idx] = Some(solve_individual_goal(base, &goals[g_idx], opts.fetch_model));
        }
    }

    results
        .into_iter()
        .map(|r| r.unwrap_or_else(|| SmtOutcome::Unknown("batch slot unfilled (Fail-Closed)".into())))
        .collect()
}

#[allow(clippy::too_many_arguments)]
fn run_sliced_batch_group(
    base: &SmtQuery,
    goals: &[String],
    group_indices: &[usize],
    opts: BatchSolveOpts,
    uses_fp: bool,
    fp_syms: &BTreeSet<String>,
    results: &mut [Option<SmtOutcome>],
    special_indices: &mut Vec<usize>,
) {
    let group_goal_strs: Vec<&str> = group_indices.iter().map(|&i| goals[i].as_str()).collect();

    // Union Cone-of-Influence slicing over this homogeneous group: strictly sound subset `Γ' ⊆ Γ`.
    let coi = if base.premises.len() >= 2 {
        slice::cone_of_influence_premises_for_goals_ex(base, &group_goal_strs, uses_fp, fp_syms)
    } else {
        slice::CoiSliceResult {
            premises: base.premises.clone(),
            weakened: false,
            lossy_connected: false,
        }
    };
    let mut sliced_premises = coi.premises;

    // If all batched goals are quantifier-free, drop quantified premises from the fast batch
    // session (strictly sound by monotonicity); any goal needing quantifiers falls back cleanly.
    let all_qf = group_goal_strs
        .iter()
        .all(|g| !g.contains("(forall ") && !g.contains("(exists "));
    let pre_qf_len = sliced_premises.len();
    if all_qf {
        sliced_premises.retain(|p| !p.contains("(forall ") && !p.contains("(exists "));
    }

    let sliced_has_int2bv = sliced_premises.iter().any(|p| p.contains("int2bv"));
    if sliced_has_int2bv && !base.speculative {
        special_indices.extend_from_slice(group_indices);
        return;
    }

    let dropped_quant = sliced_premises.len() < pre_qf_len;
    let dropped_any_premise = coi.weakened
        || dropped_quant
        || sliced_premises.len() < base.premises.len();
    let mut sliced_base = base.clone();
    sliced_base.premises = sliced_premises;
    sliced_base.allow_concrete_probe = false;
    sliced_base.need_model = false;
    sliced_base.raw_goal = None;

    // Apply Stage-1 Auto-Opaque summary abstraction across the union of batched goals when
    // available. DEF-196: for speculative Houdini batches that already contain `int2bv`, skip
    // auto-opaque summary synthesis so we never mix `int2bv` + `(forall ...)` inside
    // `(set-logic ALL)` (which explodes on Z3 4.8.12 and disables direct acceptance).
    if sliced_base.auto_opaque_fns.is_empty() && !(base.speculative && sliced_has_int2bv) {
        let mut union_goal = String::new();
        for g in &group_goal_strs {
            union_goal.push_str(g);
            union_goal.push(' ');
        }
        sliced_base.goal = union_goal;
        let (summary_opaque, _) = sliced_base.collect_auto_opaque_candidates();
        if !summary_opaque.is_empty() {
            sliced_base.auto_opaque_fns = summary_opaque;
        }
    }
    let abstracted = !sliced_base.auto_opaque_fns.is_empty();

    let t_enc = telemetry::start_timer_if_enabled();
    let Ok(preamble) = sliced_base.render_smtlib_preamble_for_goals(&group_goal_strs) else {
        special_indices.extend_from_slice(group_indices);
        return;
    };
    let preamble_enc_us = telemetry::elapsed_us(t_enc);

    let mut hashes: Vec<String> = vec![String::new(); goals.len()];
    let mut todo: Vec<usize> = Vec::with_capacity(group_indices.len());
    let accept_sat_directly = !opts.fetch_model
        && !abstracted
        && (!dropped_any_premise || (base.speculative && !coi.lossy_connected && !dropped_quant));
    // DEF-196: If a speculative query already returned `Unknown` (even under auto-opaque
    // summary abstraction), unfolding more bodies in `needs_fallback` can only slow Z3 down.
    let accept_unknown_directly = base.speculative
        && !opts.fetch_model
        && !coi.lossy_connected
        && !dropped_quant;

    let engine_mode = taut_lean_smt::active_smt_engine();

    // 1. Check VC cache (and post-COI opt-only pre-screen) for each goal before touching any solver.
    {
        let guard = cache().lock().unwrap();
        for &g_idx in group_indices {
            if sliced_base.opt_only_prescreen
                && sliced_base.speculative
                && !opts.fetch_model
                && !coi.lossy_connected
                && !dropped_quant
                && slice::opt_only_goal_has_unconstrained_int_symbol(&sliced_base, &goals[g_idx])
            {
                taut_lean_smt::record_opt_prescreen_skip();
                results[g_idx] = Some(SmtOutcome::Unknown(
                    "opt-only pre-screen (post-COI batch): goal depends on unconstrained Int symbol"
                        .to_string(),
                ));
                continue;
            }
            let base_h = goal_vc_hash(&preamble, &goals[g_idx]);
            let ck = taut_lean_smt::vc_cache_key_for_mode(&base_h, engine_mode);
            let nm_h = ck
                .as_ref()
                .filter(|_| !opts.fetch_model)
                .map(|k| format!("nm:{}", k));
            let hit = ck.as_ref().and_then(|k| {
                guard
                    .get(k)
                    .cloned()
                    .or_else(|| nm_h.as_ref().and_then(|nk| guard.get(nk).cloned()))
            });
            hashes[g_idx] = ck.unwrap_or(base_h);
            match hit {
                Some(SmtOutcome::Proved) => {
                    results[g_idx] = Some(SmtOutcome::Proved);
                }
                Some(SmtOutcome::Counterexample(m)) if accept_sat_directly => {
                    results[g_idx] = Some(SmtOutcome::Counterexample(m));
                }
                _ => {
                    todo.push(g_idx);
                }
            }
        }
    }

    let mut needs_fallback: Vec<usize> = Vec::new();
    #[cfg(not(target_arch = "wasm32"))]
    if todo.len() == 1 {
        needs_fallback.push(todo[0]);
    } else if todo.len() >= 2 {
        // 2. Zero-Z3 Certified LIA/BV/UFLIA pre-pass via persistent `taut-lean worker` (`M5.3c`):
        //    Discharge each eligible goal individually (`~0.04ms` each, avoiding conjunctive CDCL(T)
        //    clause-splitting blowup) BEFORE opening a Z3 batch session. If all goals discharge on
        //    `taut-lean`, ZERO Z3 processes are spawned or queried!
        let mut z3_todo: Vec<usize> = Vec::new();
        let telem_on = telemetry::is_telemetry_enabled();
        let mut tl_misses: Vec<Option<taut_lean_smt::TautLeanAttempt>> = if telem_on {
            (0..goals.len()).map(|_| None).collect()
        } else {
            Vec::new()
        };
        let mut skip_reasons: Vec<&'static str> = if telem_on {
            vec!["batch_z3"; goals.len()]
        } else {
            Vec::new()
        };
        let mut pending_enc_us = preamble_enc_us;
        match engine_mode {
            taut_lean_smt::SmtEngineMode::Z3 | taut_lean_smt::SmtEngineMode::Both => {
                if telem_on {
                    let r = if engine_mode == taut_lean_smt::SmtEngineMode::Z3 {
                        "forced_z3"
                    } else {
                        "both_mode"
                    };
                    for &g_idx in &todo {
                        skip_reasons[g_idx] = r;
                    }
                }
                z3_todo = todo;
            }
            taut_lean_smt::SmtEngineMode::TautLean => {
                let preamble_ok = taut_lean_smt::is_preamble_eligible_for_taut_lean(&preamble);
                for g_idx in todo {
                    let script =
                        format!("{}(assert (not {}))\n(check-sat)\n", preamble, goals[g_idx]);
                    let enc_us = std::mem::take(&mut pending_enc_us);
                    let solved = if preamble_ok
                        && taut_lean_smt::is_goal_eligible_for_taut_lean(&goals[g_idx])
                    {
                        let attempt = taut_lean_smt::try_solve_script_with_taut_lean_detailed(
                            &script,
                            &sliced_base.vars,
                            false,
                            false,
                            base.speculative,
                            false,
                        );
                        if let Some(ref out) = attempt.outcome {
                            taut_lean_smt::record_attempt_telemetry(
                                &script,
                                telemetry::TelemetryQueryCtx::new(
                                    "batch_goal",
                                    base.speculative,
                                    false,
                                    enc_us,
                                ),
                                &attempt,
                                0,
                                0,
                                out,
                                Some("taut_lean"),
                            );
                        } else if telem_on {
                            let unk = SmtOutcome::Unknown(
                                attempt
                                    .fallback_reason
                                    .clone()
                                    .unwrap_or_else(|| "unknown".into()),
                            );
                            taut_lean_smt::record_attempt_telemetry(
                                &script,
                                telemetry::TelemetryQueryCtx::new(
                                    "batch_goal",
                                    base.speculative,
                                    false,
                                    enc_us,
                                ),
                                &attempt,
                                0,
                                0,
                                &unk,
                                Some("taut_lean"),
                            );
                        }
                        attempt.outcome
                    } else {
                        None
                    };
                    match solved {
                        Some(SmtOutcome::Proved) => {
                            results[g_idx] = Some(SmtOutcome::Proved);
                            insert_vc_cache(hashes[g_idx].clone(), SmtOutcome::Proved);
                        }
                        Some(SmtOutcome::Counterexample(_)) if accept_sat_directly => {
                            let ce = SmtOutcome::Counterexample(BTreeMap::new());
                            results[g_idx] = Some(ce.clone());
                            insert_vc_cache(format!("nm:{}", hashes[g_idx]), ce);
                        }
                        Some(SmtOutcome::Counterexample(_)) => {
                            needs_fallback.push(g_idx);
                        }
                        _ if accept_unknown_directly => {
                            results[g_idx] = Some(SmtOutcome::Unknown(
                                "`taut-lean` did not discharge batched goal (`TAUT_SMT_ENGINE=taut-lean`, no Z3 fallback)".into(),
                            ));
                        }
                        _ => {
                            needs_fallback.push(g_idx);
                        }
                    }
                }
            }
            taut_lean_smt::SmtEngineMode::Auto => {
                // Speculative array batches with >8 goals or >2KiB preambles benefit from Z3's
                // single-reset `(push 1)/(pop 1)` + conjunctive batching instead of repeating full
                // preamble NDJSON serialization & O(N^2) array axiom instantiation per goal.
                let skip_spec_array_batch = base.speculative
                    && preamble.contains("(Array ")
                    && (todo.len() > 8 || preamble.len() > 2_048);
                if skip_spec_array_batch {
                    if telem_on {
                        for &g_idx in &todo {
                            skip_reasons[g_idx] = "speculative_batch";
                        }
                    }
                    z3_todo = todo;
                } else if taut_lean_smt::is_preamble_eligible_for_taut_lean(&preamble)
                    && taut_lean_smt::taut_lean_smt_available()
                {
                    const BATCH_AUTO_TL_TIME_BUDGET_US: u64 = 40_000;
                    let mut tl_hits = 0usize;
                    let mut tl_consecutive_misses = 0usize;
                    let mut tl_total_misses = 0usize;
                    let mut batch_tl_us = 0u64;
                    for (pos, &g_idx) in todo.iter().enumerate() {
                        // Circuit breaker: hand remaining goals straight to 1-reset Z3 batching
                        // if `taut-lean` misses repeatedly OR exceeds the per-batch 40ms budget!
                        if (tl_hits == 0 && tl_consecutive_misses >= 2)
                            || tl_consecutive_misses >= 3
                            || tl_total_misses >= 4
                            || batch_tl_us >= BATCH_AUTO_TL_TIME_BUDGET_US
                        {
                            if telem_on {
                                let r = if batch_tl_us >= BATCH_AUTO_TL_TIME_BUDGET_US {
                                    "budget_exceeded"
                                } else {
                                    "batch_circuit_breaker"
                                };
                                for &rem_idx in &todo[pos..] {
                                    skip_reasons[rem_idx] = r;
                                }
                            }
                            z3_todo.extend_from_slice(&todo[pos..]);
                            break;
                        }
                        if !taut_lean_smt::is_goal_eligible_for_taut_lean(&goals[g_idx]) {
                            if telem_on {
                                skip_reasons[g_idx] =
                                    taut_lean_smt::classify_goal_ineligibility_reason(&goals[g_idx]);
                            }
                            z3_todo.push(g_idx);
                            continue;
                        }
                        let script =
                            format!("{}(assert (not {}))\n(check-sat)\n", preamble, goals[g_idx]);
                        let enc_us = std::mem::take(&mut pending_enc_us);
                        let attempt = taut_lean_smt::try_solve_script_with_taut_lean_detailed(
                            &script,
                            &sliced_base.vars,
                            false,
                            false,
                            base.speculative,
                            false,
                        );
                        batch_tl_us = batch_tl_us
                            .saturating_add(attempt.solve_us)
                            .saturating_add(attempt.cert_us)
                            .saturating_add(attempt.ipc_wait_us);
                        match attempt.outcome.clone() {
                            Some(SmtOutcome::Proved) => {
                                tl_hits += 1;
                                tl_consecutive_misses = 0;
                                taut_lean_smt::record_attempt_telemetry(
                                    &script,
                                    telemetry::TelemetryQueryCtx::new(
                                        "batch_goal",
                                        base.speculative,
                                        false,
                                        enc_us,
                                    ),
                                    &attempt,
                                    0,
                                    0,
                                    &SmtOutcome::Proved,
                                    Some("taut_lean"),
                                );
                                results[g_idx] = Some(SmtOutcome::Proved);
                                insert_vc_cache(hashes[g_idx].clone(), SmtOutcome::Proved);
                            }
                            Some(SmtOutcome::Counterexample(_)) if accept_sat_directly => {
                                tl_hits += 1;
                                tl_consecutive_misses = 0;
                                let ce = SmtOutcome::Counterexample(BTreeMap::new());
                                taut_lean_smt::record_attempt_telemetry(
                                    &script,
                                    telemetry::TelemetryQueryCtx::new(
                                        "batch_goal",
                                        base.speculative,
                                        false,
                                        enc_us,
                                    ),
                                    &attempt,
                                    0,
                                    0,
                                    &ce,
                                    Some("taut_lean"),
                                );
                                results[g_idx] = Some(ce.clone());
                                insert_vc_cache(format!("nm:{}", hashes[g_idx]), ce);
                            }
                            Some(SmtOutcome::Counterexample(_)) => {
                                tl_hits += 1;
                                tl_consecutive_misses = 0;
                                let ce = SmtOutcome::Counterexample(BTreeMap::new());
                                taut_lean_smt::record_attempt_telemetry(
                                    &script,
                                    telemetry::TelemetryQueryCtx::new(
                                        "batch_goal",
                                        base.speculative,
                                        false,
                                        enc_us,
                                    ),
                                    &attempt,
                                    0,
                                    0,
                                    &ce,
                                    Some("taut_lean"),
                                );
                                // Needs full unsliced premises or shrunk counterexample model.
                                needs_fallback.push(g_idx);
                            }
                            _ => {
                                tl_consecutive_misses += 1;
                                tl_total_misses += 1;
                                if telem_on {
                                    skip_reasons[g_idx] = attempt.prefilter_reason;
                                    tl_misses[g_idx] = Some(attempt);
                                }
                                z3_todo.push(g_idx);
                            }
                        }
                    }
                } else {
                    if telem_on {
                        let r = if !taut_lean_smt::is_preamble_eligible_for_taut_lean(&preamble) {
                            taut_lean_smt::classify_preamble_ineligibility_reason(&preamble)
                        } else {
                            "taut_lean_unavailable"
                        };
                        for &g_idx in &todo {
                            skip_reasons[g_idx] = r;
                        }
                    }
                    z3_todo = todo;
                }
            }
        }

        if z3_todo.len() == 1 {
            needs_fallback.push(z3_todo[0]);
        } else if z3_todo.len() >= 2 {
            let preamble_for_both = (engine_mode == taut_lean_smt::SmtEngineMode::Both)
                .then(|| preamble.clone());
            let t_load = telemetry::start_timer_if_enabled();
            match Z3BatchSession::new_z3_only(preamble.clone()) {
                Ok(mut session) => {
                    let mut load_us = telemetry::elapsed_us(t_load)
                        .saturating_add(std::mem::take(&mut pending_enc_us));
                    if opts.conjunctive {
                        let mut ctx = ConjCtx {
                            goals,
                            hashes: &hashes,
                            vars: &sliced_base.vars,
                            speculative: base.speculative,
                            accept_sat_directly,
                            accept_unknown_directly,
                            results,
                            needs_fallback: &mut needs_fallback,
                            tl_misses: &mut tl_misses,
                            skip_reasons: &skip_reasons,
                            pending_session_load_us: load_us,
                        };
                        solve_conj_slice(&mut session, &mut ctx, &z3_todo);
                    } else {
                        for (pos, &g_idx) in z3_todo.iter().enumerate() {
                            let l_us = std::mem::take(&mut load_us);
                            match session.check_goal_z3_timed(
                                &goals[g_idx],
                                &sliced_base.vars,
                                false,
                                false,
                            ) {
                                Ok((out, ipc_us, z3_us)) => {
                                    let attempt = tl_misses.get_mut(g_idx).and_then(Option::take);
                                    let skip_r =
                                        skip_reasons.get(g_idx).copied().unwrap_or("batch_z3");
                                    emit_batch_z3_goal_telemetry(
                                        &session.preamble,
                                        &goals[g_idx],
                                        "batch_goal",
                                        base.speculative,
                                        attempt,
                                        skip_r,
                                        ipc_us.saturating_add(l_us),
                                        z3_us,
                                        &out,
                                    );
                                    match out {
                                        SmtOutcome::Proved => {
                                            results[g_idx] = Some(SmtOutcome::Proved);
                                            insert_vc_cache(
                                                hashes[g_idx].clone(),
                                                SmtOutcome::Proved,
                                            );
                                        }
                                        SmtOutcome::Counterexample(_) if accept_sat_directly => {
                                            let ce = SmtOutcome::Counterexample(BTreeMap::new());
                                            results[g_idx] = Some(ce.clone());
                                            insert_vc_cache(format!("nm:{}", hashes[g_idx]), ce);
                                        }
                                        SmtOutcome::Unknown(msg) if accept_unknown_directly => {
                                            results[g_idx] = Some(SmtOutcome::Unknown(msg));
                                        }
                                        _ => {
                                            needs_fallback.push(g_idx);
                                        }
                                    }
                                }
                                Err(_) => {
                                    needs_fallback.extend_from_slice(&z3_todo[pos..]);
                                    break;
                                }
                            }
                        }
                    }
                    // Drop `session` BEFORE fallback calls so the healthy daemon returns to `Z3_POOL`.
                    drop(session);
                    if let Some(ref pre) = preamble_for_both {
                        for &g_idx in &z3_todo {
                            if let Some(ref z3_out) = results[g_idx] {
                                let script = format!(
                                    "{}(assert (not {}))\n(check-sat)\n",
                                    pre, goals[g_idx]
                                );
                                taut_lean_smt::cross_check_script_with_taut_lean_both(
                                    &script, z3_out,
                                );
                            }
                        }
                    }
                }
                Err(_) => {
                    needs_fallback.extend(z3_todo);
                }
            }
        }
        if telem_on {
            for (g_idx, miss_slot) in tl_misses.into_iter().enumerate() {
                if let Some(attempt) = miss_slot
                    && attempt.attempted
                {
                    let script =
                        format!("{}(assert (not {}))\n(check-sat)\n", preamble, goals[g_idx]);
                    let unk = SmtOutcome::Unknown(
                        attempt
                            .fallback_reason
                            .clone()
                            .unwrap_or_else(|| "batch_prepass_miss".into()),
                    );
                    taut_lean_smt::record_attempt_telemetry(
                        &script,
                        telemetry::TelemetryQueryCtx::new(
                            "batch_prepass_miss",
                            base.speculative,
                            false,
                            0,
                        ),
                        &attempt,
                        0,
                        0,
                        &unk,
                        Some("taut_lean_fallback_z3"),
                    );
                }
            }
        }
    }

    special_indices.extend(needs_fallback);
}

impl SmtQuery {
    /// Evaluates multiple independent SMT-LIB2 `goals` sharing `self`'s declarations and premises
    /// via [`check_smt_batch`].
    pub fn solve_goals_batch(
        &self,
        goals: &[String],
        opts: BatchSolveOpts,
    ) -> Vec<SmtOutcome> {
        check_smt_batch(self, goals, opts)
    }
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use super::*;

    #[test]
    fn conjunctive_batch_proves_eight_goals_in_one_reset_and_one_check_sat() {
        let mut base = SmtQuery::new(BTreeMap::new());
        base.declare_int("x_batch_all_ok");
        base.declare_int("n_batch_all_ok");
        base.premises.push("(>= x_batch_all_ok 0)".into());
        base.premises.push("(< x_batch_all_ok n_batch_all_ok)".into());
        base.premises.push("(<= n_batch_all_ok 10000)".into());
        let goals: Vec<String> = (1..=8)
            .map(|k| format!("(and (>= (+ x_batch_all_ok {}) {}) (< (+ x_batch_all_ok {}) (+ n_batch_all_ok {})))", k, k, k, k))
            .collect();

        let (r0, c0, p0, b0) = z3_query_stats();
        let outcomes = base.solve_goals_batch(
            &goals,
            BatchSolveOpts {
                conjunctive: true,
                fetch_model: false,
            },
        );
        let (r1, c1, p1, b1) = z3_query_stats();

        assert_eq!(outcomes.len(), 8);
        assert!(outcomes.iter().all(|o| *o == SmtOutcome::Proved));
        assert!(
            r1 - r0 <= 1,
            "expected <= 1 Z3 reset for 8 conjunctive goals, got {}",
            r1 - r0
        );
        assert!(
            c1 - c0 <= 1 && p1 - p0 <= 1,
            "expected <= 1 check-sat & push for 8 valid conjunctive goals, got checks={} pushes={}",
            c1 - c0,
            p1 - p0
        );
        // Either solved fresh in 1 conjunctive check (+8) or hit warm VC cache (+0).
        assert!((b1 - b0) == 8 || (c1 - c0) == 0);
    }

    #[test]
    fn conjunctive_batch_bisects_mixed_valid_and_invalid_goals_soundly() {
        let mut base = SmtQuery::new(BTreeMap::new());
        base.declare_int("x_mix_bisect");
        base.declare_int("n_mix_bisect");
        base.premises.push("(>= x_mix_bisect 0)".into());
        base.premises.push("(< x_mix_bisect n_mix_bisect)".into());
        let goals = vec![
            "(>= x_mix_bisect 0)".to_string(),
            "(< x_mix_bisect n_mix_bisect)".to_string(),
            "(>= (+ x_mix_bisect 1) 1)".to_string(),
            "(> x_mix_bisect 50)".to_string(), // INVALID!
            "(> n_mix_bisect 0)".to_string(),
            "(>= (+ n_mix_bisect 2) 3)".to_string(),
        ];

        let outcomes = base.solve_goals_batch(
            &goals,
            BatchSolveOpts {
                conjunctive: true,
                fetch_model: true,
            },
        );
        assert_eq!(outcomes[0], SmtOutcome::Proved);
        assert_eq!(outcomes[1], SmtOutcome::Proved);
        assert_eq!(outcomes[2], SmtOutcome::Proved);
        assert!(
            matches!(&outcomes[3], SmtOutcome::Counterexample(m) if !m.is_empty()),
            "failing goal must return concrete counterexample model, got {:?}",
            outcomes[3]
        );
        assert_eq!(outcomes[4], SmtOutcome::Proved);
        assert_eq!(outcomes[5], SmtOutcome::Proved);
    }

    #[test]
    fn proof_recording_mode_bypasses_conjunctive_merge_and_emits_individual_certs() {
        let mut base = SmtQuery::new(BTreeMap::new());
        base.declare_int("x_rec_cert");
        base.premises.push("(>= x_rec_cert 10)".into());
        let goals = vec![
            "(>= x_rec_cert 1)".to_string(),
            "(>= x_rec_cert 2)".to_string(),
            "(>= x_rec_cert 3)".to_string(),
        ];

        begin_proof_recording();
        let outcomes = base.solve_goals_batch(
            &goals,
            BatchSolveOpts {
                conjunctive: true,
                fetch_model: false,
            },
        );
        let certs = end_proof_recording();

        assert!(outcomes.iter().all(|o| *o == SmtOutcome::Proved));
        assert_eq!(
            certs.len(),
            3,
            "proof recording must emit 1 standalone certificate per proved obligation"
        );
        assert!(certs.iter().all(|c| c.smtlib2.contains("(set-logic QF_LIA)")));
    }

    #[test]
    fn batch_never_turns_unknown_into_proved_and_handles_contradictory_sliced_premises() {
        // Disconnected contradictory premises `y == 1 && y == 2` must still prove `x > 999`
        // when `speculative == false` (COI retries full unsliced premises on SAT)!
        let mut base = SmtQuery::new(BTreeMap::new());
        base.declare_int("x_vac_batch");
        base.declare_int("y_vac_batch");
        base.premises.push("(= y_vac_batch 1)".into());
        base.premises.push("(= y_vac_batch 2)".into());
        let goals = vec![
            "(> x_vac_batch 999)".to_string(),
            "(< x_vac_batch (- 999))".to_string(),
        ];
        let outcomes = base.solve_goals_batch(
            &goals,
            BatchSolveOpts {
                conjunctive: true,
                fetch_model: true,
            },
        );
        assert_eq!(outcomes[0], SmtOutcome::Proved);
        assert_eq!(outcomes[1], SmtOutcome::Proved);
    }

    #[test]
    fn def196_speculative_timeout_int2bv_no_auto_opaque_and_unknown_skips_stage2() {
        use taut_syntax::parse;

        // 1. Rendered SMT-LIB2 preamble emits conservative `:timeout` circuit breaker
        //    (1500ms speculative, 15000ms non-speculative).
        let mut q_non_spec = SmtQuery::new(BTreeMap::new());
        q_non_spec.declare_int("x_def196");
        q_non_spec.goal = "(>= x_def196 0)".into();
        let non_spec_smt = q_non_spec.render_smtlib().expect("render non-speculative");
        assert!(
            non_spec_smt.contains("(set-option :timeout 15000)"),
            "expected 15000ms non-speculative timeout, got:\n{}",
            non_spec_smt
        );

        let mut q_spec = q_non_spec.clone();
        q_spec.speculative = true;
        let spec_smt = q_spec.render_smtlib().expect("render speculative");
        assert!(
            spec_smt.contains("(set-option :timeout 1500)"),
            "expected 1500ms speculative timeout, got:\n{}",
            spec_smt
        );

        // 2. Build a pure helper eligible for auto-opaque abstraction (`clamp_nonneg_len`).
        let prog = parse(
            r#"
pure fn clamp_nonneg_len(n Int) Int
    ensures result >= 0
{
    if n < 0 { 0 } else { n }
}
"#,
        )
        .expect("parse helper");
        let helper = prog
            .items
            .into_iter()
            .find_map(|it| match it {
                taut_syntax::Item::Fn(f) if f.name == "clamp_nonneg_len" => Some(f),
                _ => None,
            })
            .expect("helper fn");
        let mut pure_fns = BTreeMap::new();
        pure_fns.insert("clamp_nonneg_len".to_string(), helper);

        // 2a. Speculative `int2bv` batch stays quantifier-free (no auto-opaque `(forall ...)`).
        let mut bv_batch = SmtQuery::new(pure_fns.clone());
        bv_batch.speculative = true;
        bv_batch.rlimit = 60_000;
        bv_batch.declare_int("n_bv196");
        bv_batch.declare_int("k_bv196");
        bv_batch
            .premises
            .push("(= k_bv196 (bv2int (bvand ((_ int2bv 64) n_bv196) #x00000000000000ff)))".into());
        bv_batch
            .premises
            .push("(>= (clamp_nonneg_len n_bv196) 0)".into());
        let bv_goals = vec![
            "(>= k_bv196 0)".to_string(),
            "(= k_bv196 42)".to_string(),
        ];
        let (r0, _) = z3_driver::thread_z3_query_stats();
        let bv_outcomes = bv_batch.solve_goals_batch(
            &bv_goals,
            BatchSolveOpts {
                conjunctive: false,
                fetch_model: false,
            },
        );
        let (r1, _) = z3_driver::thread_z3_query_stats();
        assert_eq!(bv_outcomes.len(), 2);
        assert_eq!(bv_outcomes[0], SmtOutcome::Proved);
        assert!(
            !matches!(bv_outcomes[1], SmtOutcome::Proved),
            "false speculative goal must not prove: {:?}",
            bv_outcomes[1]
        );
        assert!(
            r1 - r0 <= 1,
            "DEF-196: speculative int2bv batch must not trigger auto-opaque per-goal fallback resets (resets={})",
            r1 - r0
        );

        // 2b. Speculative `Unknown` in Stage 1 skips Stage-2 body unfolding (`<= 1` check-sat).
        // Use linear terms (no `(* `) so `simplified_z3_check` does not add an extra retry.
        let mut unk_q = SmtQuery::new(pure_fns);
        unk_q.speculative = true;
        unk_q.rlimit = 1; // deterministic immediate Unknown in Stage 1
        unk_q.declare_int("a_u196");
        unk_q.declare_int("b_u196");
        unk_q
            .premises
            .push("(= b_u196 (+ (clamp_nonneg_len a_u196) 17))".into());
        unk_q.goal = "(= (clamp_nonneg_len a_u196) (+ a_u196 b_u196))".into();
        let (_, c0) = z3_driver::thread_z3_query_stats();
        let res = unk_q.solve_with_auto_opaque();
        let (_, c1) = z3_driver::thread_z3_query_stats();
        assert!(
            matches!(res, SmtOutcome::Unknown(_)),
            "expected Unknown at rlimit=1, got {:?}",
            res
        );
        assert!(
            c1 - c0 <= 1,
            "DEF-196: speculative Stage-1 Unknown must skip Stage-2 unfolding (check_sats={})",
            c1 - c0
        );
    }
}
