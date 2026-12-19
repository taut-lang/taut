use super::*;

impl SmtQuery {
    /// Checks whether the conjunction of `self.premises` alone is unsatisfiable (`UNSAT`),
    /// proving that a function's `requires` + parameter `where` preconditions are vacuous.
    ///
    /// - Strictly check-sat-only (never calls `(get-model)` on the common `sat` case,
    ///   never pollutes exported proof certificates).
    /// - Fail-safe on `unknown` / timeout (`false`): only returns `true` when Z3 proves
    ///   the premises are strictly `unsat`.
    pub fn check_premises_unsat(&self) -> bool {
        if self.premises.is_empty() {
            return false;
        }
        let mut q = self.clone();
        q.goal = "false".to_string();
        q.allow_concrete_probe = false;
        q.speculative = true;
        q.rlimit = q.rlimit.min(100_000);
        let t_enc = telemetry::start_timer_if_enabled();
        let Ok(script) = q.render_smtlib() else {
            return false;
        };
        let enc_us = telemetry::elapsed_us(t_enc);
        let mut hasher = Sha256::new();
        hasher.update(b"vacuity:");
        hasher.update(script.as_bytes());
        let hash = format!("{:x}", hasher.finalize());
        let mode = taut_lean_smt::active_smt_engine();
        let cache_key = taut_lean_smt::vc_cache_key_for_mode(&hash, mode);

        if let Some(ref ck) = cache_key
            && let Some(hit) = cache().lock().unwrap().get(ck).cloned()
        {
            return hit == SmtOutcome::Proved;
        }
        let outcome = taut_lean_smt::solve_smt_script_with_ctx(
            &script,
            &BTreeMap::new(),
            false,
            false,
            true,
            false,
            telemetry::TelemetryQueryCtx::new("vacuity", true, false, enc_us),
        );
        let is_deterministic_unknown = matches!(
            &outcome,
            SmtOutcome::Unknown(msg) if msg == "z3 returned `unknown` (Fail-Closed)"
        );
        if let Some(ck) = cache_key
            && (matches!(outcome, SmtOutcome::Proved | SmtOutcome::Counterexample(_))
                || is_deterministic_unknown)
        {
            insert_vc_cache(ck, outcome.clone());
        }
        outcome == SmtOutcome::Proved
    }

    /// Checks whether `self.premises` (either directly or together with Stage-1 auto-opaque
    /// contract axioms, or under exact `QF_BV` when applicable) are vacuously unsatisfiable.
    /// Used by speculative pure-summary inference (`DEF-185`) so a contradictory premise set can
    /// NEVER vacuously prove false relational postconditions like `result < param`.
    pub fn check_premises_unsat_any_stage(&self) -> bool {
        if self.check_premises_unsat() {
            return true;
        }
        let (summary_opaque, _) = self.collect_auto_opaque_candidates();
        if !summary_opaque.is_empty() {
            let mut q_ao = self.clone();
            q_ao.auto_opaque_fns = summary_opaque;
            if q_ao.check_premises_unsat() {
                return true;
            }
        }
        if self.premises.iter().any(|p| p.contains("int2bv")) || bv::query_prefers_qfbv(self) {
            let mut q_bv = self.clone();
            q_bv.goal = "false".to_string();
            q_bv.raw_goal = Some((
                Expr::new(ExprKind::Bool(false), Span::default()),
                BTreeMap::new(),
            ));
            q_bv.need_model = false;
            q_bv.allow_concrete_probe = false;
            q_bv.speculative = true;
            q_bv.rlimit = q_bv.rlimit.min(100_000);
            if bv::try_solve_exact_qfbv(&q_bv) == Some(SmtOutcome::Proved) {
                return true;
            }
        }
        false
    }
}
