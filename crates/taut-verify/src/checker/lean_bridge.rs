//! `@verify.lean(...)` Verification Integration & Reverse-Feedback Bridge (`taut-verify`).
//!
//! Discharges `@verify.lean(by = "...")` and `@verify.lean(proof = "...", theorem = "...")`
//! postconditions automatically during `taut check` / `taut build` / `taut test` via
//! `taut_prove::lean4::verify_fn_with_lean4_bridge` with 0 ms content-addressed disk caching
//! and zero-cost reverse feedback of verified `ensures` into `L0Fast` / `L1-Z3` callers.

use super::*;
use taut_prove::lean4::{
    VerifyLeanSpec, has_verify_lean_attr, parse_verify_lean_attr, verify_fn_with_lean4_bridge,
};

impl CheckerCtx {
    /// Checks whether `f` carries `@verify.lean(...)`. If so, validates the safety boundary and
    /// verifies `f`'s postconditions via Lean 4 (with persistent `lean_certs` caching).
    /// Returns `true` if `@verify.lean` handled `f`'s `ensures` (either certified or failed closed),
    /// or `false` if `f` does not carry `@verify.lean`.
    pub(super) fn try_verify_fn_via_lean4(&mut self, f: &FnDecl) -> bool {
        if !has_verify_lean_attr(f) {
            return false;
        }
        let spec = match parse_verify_lean_attr(f) {
            Ok(Some(s)) => s,
            Ok(None) => return false,
            Err((msg, span)) => {
                self.diagnostics.push(Diagnostic {
                    code: "E0752".into(),
                    message: msg,
                    span,
                    notes: vec![
                        "use `@verify.lean(by = \"<tactic>\")` or `@verify.lean(proof = \"proofs/lemmas.lean\", theorem = \"<name>\")`".into(),
                    ],
                    counterexample: BTreeMap::new(),
                });
                return true;
            }
        };

        let attr_span = match &spec {
            VerifyLeanSpec::Inline { span, .. } | VerifyLeanSpec::External { span, .. } => *span,
        };

        // Fail-closed safety boundary: reject `unsafe fn`, `unsafe { ... }`, `inout`, or impure fns.
        if f.is_unsafe {
            self.diagnostics.push(Diagnostic {
                code: "E0752".into(),
                message: format!(
                    "`@verify.lean` cannot verify `unsafe fn {}` (fail-closed safety boundary)",
                    f.name
                ),
                span: attr_span,
                notes: vec![
                    "extract the pure mathematical core into a safe `pure fn` and verify that with `@verify.lean`".into(),
                ],
                counterexample: BTreeMap::new(),
            });
            return true;
        }
        if !(f.is_pure || self.inferred_pure_fns.contains(&f.name)) {
            self.diagnostics.push(Diagnostic {
                code: "E0752".into(),
                message: format!(
                    "`@verify.lean` on `{}` requires a side-effect-free `pure fn`",
                    f.name
                ),
                span: attr_span,
                notes: vec![
                    "mark the function `pure fn` and remove any I/O, mutable globals, or `unsafe` blocks".into(),
                ],
                counterexample: BTreeMap::new(),
            });
            return true;
        }

        let Some(prog_arc) = self.lean_bridge_program.as_ref().map(Arc::clone) else {
            self.diagnostics.push(Diagnostic {
                code: "E0752".into(),
                message: format!(
                    "`@verify.lean` internal error on `{}`: missing program snapshot",
                    f.name
                ),
                span: attr_span,
                notes: vec![],
                counterexample: BTreeMap::new(),
            });
            return true;
        };

        match verify_fn_with_lean4_bridge(&prog_arc, f, &spec) {
            Ok(outcome) => {
                let mode = if outcome.cached { "cached" } else { "fresh" };
                for ens in &f.ensures {
                    self.proofs.push(ProofRecord {
                        obligation: format!(
                            "Lean4 certified ({}): ensures on `{}` [{}]",
                            mode, f.name, outcome.proof_target
                        ),
                        tier: ProofTier::L1Smt,
                        span: ens.span,
                    });
                }
            }
            Err(err_msg) => {
                let mut notes = vec![err_msg];
                if let VerifyLeanSpec::External {
                    proof_path,
                    theorem,
                    ..
                } = &spec
                {
                    let thm_hint = theorem
                        .as_deref()
                        .unwrap_or("<fn>_ensures");
                    notes.push(format!(
                        "external proof target: `{}` (theorem `{}`); run `taut prove --lean` to scaffold/refresh `.taut/lean/*/TautSpec.lean`",
                        proof_path, thm_hint
                    ));
                }
                self.diagnostics.push(Diagnostic {
                    code: "E0752".into(),
                    message: format!("`@verify.lean` Lean 4 verification failed on `{}`", f.name),
                    span: attr_span,
                    notes,
                    counterexample: BTreeMap::new(),
                });
            }
        }
        true
    }
}
