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
                self.acc.diagnostics.push(Diagnostic {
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
            self.acc.diagnostics.push(Diagnostic {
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
        if !(f.is_pure || self.defs.inferred_pure_fns.contains(&f.name)) {
            self.acc.diagnostics.push(Diagnostic {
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

        let Some(prog_arc) = self.defs.lean_bridge_program.as_ref().map(Arc::clone) else {
            self.acc.diagnostics.push(Diagnostic {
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
                    self.acc.proofs.push(ProofRecord {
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
                self.acc.diagnostics.push(Diagnostic {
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

/// Inspects the content-addressed `<cache_root>/lean_certs/<vc_key>.json` certificate cache
/// for a `@verify.lean(...)` function WITHOUT spawning `lean` (except memoized `lean --version`).
/// Returns `Some((theorem_name, is_valid_cached_cert))` when the function is exportable.
pub fn check_cached_verify_lean_cert(
    program: &Program,
    f: &FnDecl,
    spec: &VerifyLeanSpec,
) -> Option<(String, bool)> {
    use sha2::{Digest, Sha256};
    use taut_prove::lean4::{
        LEAN4_BRIDGE_CERT_FORMAT, Lean4BridgeCert, compute_lean_vc_key,
        contains_unsound_bridge_token, export_verify_lean_bridge_spec, lean_version_tag,
        module_ident_for_program_file, resolve_lean_proof_path,
    };

    const ALLOWED_AXIOMS: &[&str] = &["propext", "Classical.choice", "Quot.sound"];

    fn sha256_hex(input: &str) -> String {
        let mut h = Sha256::new();
        h.update(input.as_bytes());
        format!("{:x}", h.finalize())
    }

    fn cert_seal(cert: &Lean4BridgeCert) -> String {
        let mut h = Sha256::new();
        h.update(cert.format.as_bytes());
        h.update(b"|");
        h.update(cert.vc_key.as_bytes());
        h.update(b"|");
        h.update(cert.fn_name.as_bytes());
        h.update(b"|");
        h.update(cert.lean_version.as_bytes());
        h.update(b"|");
        h.update(cert.spec_sha256.as_bytes());
        h.update(b"|");
        h.update(cert.proof_sha256.as_bytes());
        h.update(b"|");
        h.update(cert.axioms.join(",").as_bytes());
        format!("{:x}", h.finalize())
    }

    let mod_name = module_ident_for_program_file(program, f.span.file_id);
    let mut target_set = BTreeSet::new();
    target_set.insert(f.name.clone());
    let spec_out = export_verify_lean_bridge_spec(program, &mod_name, Some(&target_set));
    let info = spec_out.fn_obligations.get(&f.name)?;
    if !info.emitted_def || info.has_unsafe_or_extern_dep {
        return Some((info.combined_prop_name.clone(), false));
    }

    let (proof_payload, thm_name) = match spec {
        VerifyLeanSpec::Inline { tactic, .. } => {
            if contains_unsound_bridge_token(tactic).is_some() {
                return Some((info.combined_prop_name.clone(), false));
            }
            (format!("inline::{}", tactic), info.combined_prop_name.clone())
        }
        VerifyLeanSpec::External {
            proof_path,
            theorem,
            ..
        } => {
            let thm = theorem
                .clone()
                .unwrap_or_else(|| info.combined_prop_name.clone());
            let resolved = resolve_lean_proof_path(program, f.span.file_id, proof_path);
            let Ok(raw) = std::fs::read_to_string(&resolved) else {
                return Some((thm, false));
            };
            if contains_unsound_bridge_token(&raw).is_some() {
                return Some((thm, false));
            }
            (format!("external::{}::{}", thm, raw), thm)
        }
    };

    if taut_syntax::cache::disk_cache_disabled() {
        return Some((thm_name, false));
    }

    let lean_ver = lean_version_tag();
    let spec_sha = sha256_hex(&spec_out.spec_lean);
    let proof_sha = sha256_hex(&proof_payload);
    let vc_key = compute_lean_vc_key(&spec_out.spec_lean, &lean_ver, &proof_payload, &thm_name);
    let cert_path = taut_syntax::cache::cache_root()
        .join("lean_certs")
        .join(format!("{}.json", vc_key));
    let Ok(raw_cert) = std::fs::read_to_string(&cert_path) else {
        return Some((thm_name, false));
    };
    let Ok(cert) = serde_json::from_str::<Lean4BridgeCert>(&raw_cert) else {
        return Some((thm_name, false));
    };
    let valid = cert.format == LEAN4_BRIDGE_CERT_FORMAT
        && cert.vc_key == vc_key
        && cert.fn_name == f.name
        && cert.lean_version == lean_ver
        && cert.spec_sha256 == spec_sha
        && cert.proof_sha256 == proof_sha
        && cert
            .axioms
            .iter()
            .all(|a| ALLOWED_AXIOMS.contains(&a.as_str()))
        && cert_seal(&cert) == cert.cert_sha256;
    Some((thm_name, valid))
}
