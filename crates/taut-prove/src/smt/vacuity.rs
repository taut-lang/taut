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
        let Ok(script) = q.render_smtlib() else {
            return false;
        };
        let mut hasher = Sha256::new();
        hasher.update(b"vacuity:");
        hasher.update(script.as_bytes());
        let hash = format!("{:x}", hasher.finalize());

        if let Some(hit) = cache().lock().unwrap().get(&hash).cloned() {
            return hit == SmtOutcome::Proved;
        }
        let outcome = run_z3_check_sat_only(&script);
        let is_deterministic_unknown = matches!(
            &outcome,
            SmtOutcome::Unknown(msg) if msg == "z3 returned `unknown` (Fail-Closed)"
        );
        if matches!(outcome, SmtOutcome::Proved | SmtOutcome::Counterexample(_))
            || is_deterministic_unknown
        {
            insert_vc_cache(hash, outcome.clone());
        }
        outcome == SmtOutcome::Proved
    }
}
