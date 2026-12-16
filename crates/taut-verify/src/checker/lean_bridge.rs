//! Bidirectional `@verify.lean(...)` & `@verify.pin("...lean#...")` Verification Bridge (`taut-verify`).
//!
//! Discharges `ensures` postconditions via the Lean 4 kernel (`ProofTier::Lean4Verified` / `[OK:Lean4]`):
//! 1. **Cryptographic Receipt Path (`.taut/lean4_receipt.json`, `"taut-lean4-receipt-v1"`)**:
//!    - Consumed live by `@verify.lean("path/to/File.lean#thm")`, `@verify.lean(proof = ..., theorem = ...)`,
//!      and `@verify.pin("path/to/File.lean#thm")` with zero `lean` subprocess overhead and live re-hashing
//!      of the Taut fn+contract, exported spec cone, on-disk `.lean` file, and `TautSpecDefs.lean`
//!      (zero TOCTOU, zero staleness, zero tampering).
//!    - Fails closed with `E0766` whenever a receipt is stale, drifted, tampered, or missing on a
//!      Lean-annotated obligation that L0/L1 cannot discharge.
//! 2. **Live Incremental Bridge Path (`<cache_root>/lean_certs/`)**:
//!    - Preserves 100% backwards-compatibility for `@verify.lean(by = "...")` and named
//!      `@verify.lean(proof = "...", theorem = "...")` when `.taut/lean4_receipt.json` is not in use.
//! 3. **Reverse Feedback**:
//!    - Every `ProofTier::Lean4Verified` function feeds its verified `ensures` into `L0Fast` and `L1-Z3`
//!      at all call sites with zero extra assumptions or receipt taint.

use super::*;
use taut_prove::lean4::{
    Lean4ReceiptVerdict, VerifyLeanSpec, has_verify_lean_attr, parse_verify_lean_attr,
    parse_verify_pin_lean_spec, verify_fn_against_lean4_receipt, verify_fn_with_lean4_bridge,
};

pub(super) enum LeanVerifyAction {
    /// Function does not carry `@verify.lean` or a `.lean`-targeting `@verify.pin`.
    NotAnnotated,
    /// `ensures` were already discharged as `ProofTier::Lean4Verified` or failed closed (`E0766`/`E0752`).
    Handled,
    /// Try standard L0/L1 `ensures` verification first; if L0/L1 fails/returns `Unknown`,
    /// fail closed with `E0766` explaining the receipt status and suggesting `taut lean sync`.
    FallbackAfterL0L1 {
        attr_span: Span,
        proof_path: String,
        theorem: Option<String>,
        is_pin: bool,
        receipt_reason: String,
    },
}

impl CheckerCtx {
    fn emit_e0766_receipt_failure(
        &mut self,
        fn_name: &str,
        span: Span,
        proof_path: &str,
        theorem: Option<&str>,
        reason: &str,
        extra_note: Option<String>,
    ) {
        let target = match theorem {
            Some(thm) if !thm.trim().is_empty() => format!("{}#{}", proof_path, thm.trim()),
            _ => proof_path.to_string(),
        };
        let mut notes = vec![
            format!("pinned Lean 4 target: `{}`", target),
            "run `taut lean sync` to verify the proof in the Lean 4 kernel and update `.taut/lean4_receipt.json`".into(),
        ];
        if let Some(ex) = extra_note {
            notes.push(ex);
        }
        self.acc.diagnostics.push(Diagnostic {
            code: "E0766".into(),
            message: format!(
                "Lean 4 proof receipt check failed for `{}`: {}",
                fn_name, reason
            ),
            span,
            notes,
            counterexample: BTreeMap::new(),
        });
    }

    fn record_lean4_verified_ensures(&mut self, f: &FnDecl, mode: &str, target: &str) {
        for ens in &f.ensures {
            self.acc.proofs.push(ProofRecord {
                obligation: format!(
                    "Lean4 certified ({}): ensures on `{}` [{}]",
                    mode, f.name, target
                ),
                tier: ProofTier::Lean4Verified,
                span: ens.span,
            });
        }
    }

    /// Evaluates `@verify.lean(...)` and `.lean`-targeting `@verify.pin(...)` obligations.
    pub(super) fn try_verify_fn_via_lean4(&mut self, f: &FnDecl) -> LeanVerifyAction {
        let has_lean = has_verify_lean_attr(f);
        let pin_spec = if !has_lean {
            parse_verify_pin_lean_spec(f)
        } else {
            None
        };

        if !has_lean && pin_spec.is_none() {
            return LeanVerifyAction::NotAnnotated;
        }

        // Case A: `@verify.pin("path/to/File.lean#thm")` — opt-in receipt discharge when pure & safe;
        // 100% backwards-compatible fallback to L0/L1 when no receipt is active!
        if let Some(VerifyLeanSpec::External {
            proof_path,
            theorem,
            span,
            ..
        }) = pin_spec
        {
            if f.ensures.is_empty()
                || f.is_unsafe
                || !(f.is_pure || self.defs.inferred_pure_fns.contains(&f.name))
                || f.params.iter().any(|p| p.is_inout)
            {
                return LeanVerifyAction::NotAnnotated;
            }
            let Some(prog_arc) = self.defs.lean_bridge_program.as_ref().map(Arc::clone) else {
                return LeanVerifyAction::NotAnnotated;
            };
            return match verify_fn_against_lean4_receipt(
                &prog_arc,
                f,
                &proof_path,
                theorem.as_deref(),
            ) {
                Lean4ReceiptVerdict::Verified { entry, .. } => {
                    let target = format!("{}#{}", entry.lean_file, entry.theorem);
                    self.record_lean4_verified_ensures(f, "receipt", &target);
                    LeanVerifyAction::Handled
                }
                Lean4ReceiptVerdict::Drifted { reason, .. } => {
                    LeanVerifyAction::FallbackAfterL0L1 {
                        attr_span: span,
                        proof_path,
                        theorem,
                        is_pin: true,
                        receipt_reason: reason,
                    }
                }
                Lean4ReceiptVerdict::MissingReceipt { receipt_path } => {
                    let hint = receipt_path
                        .map(|p| format!("Lean 4 receipt `{}` is missing", p.display()))
                        .unwrap_or_else(|| "Lean 4 receipt `.taut/lean4_receipt.json` is missing".into());
                    LeanVerifyAction::FallbackAfterL0L1 {
                        attr_span: span,
                        proof_path,
                        theorem,
                        is_pin: true,
                        receipt_reason: hint,
                    }
                }
                Lean4ReceiptVerdict::UncoveredFn { receipt_path } => {
                    LeanVerifyAction::FallbackAfterL0L1 {
                        attr_span: span,
                        proof_path,
                        theorem,
                        is_pin: true,
                        receipt_reason: format!(
                            "`{}` is not certified in `{}`",
                            f.name,
                            receipt_path.display()
                        ),
                    }
                }
            };
        }

        // Case B: `@verify.lean(...)`
        let spec = match parse_verify_lean_attr(f) {
            Ok(Some(s)) => s,
            Ok(None) => return LeanVerifyAction::NotAnnotated,
            Err((msg, span)) => {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0752".into(),
                    message: msg,
                    span,
                    notes: vec![
                        "use `@verify.lean(\"proofs/lean4/Foo.lean#thm\")`, `@verify.lean(by = \"<tactic>\")`, or `@verify.lean(proof = \"proofs/lemmas.lean\", theorem = \"<name>\")`".into(),
                    ],
                    counterexample: BTreeMap::new(),
                });
                return LeanVerifyAction::Handled;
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
            return LeanVerifyAction::Handled;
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
            return LeanVerifyAction::Handled;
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
            return LeanVerifyAction::Handled;
        };

        if let VerifyLeanSpec::External {
            ref proof_path,
            ref theorem,
            span,
            positional,
        } = spec
        {
            if f.ensures.is_empty() {
                self.emit_e0766_receipt_failure(
                    &f.name,
                    span,
                    proof_path,
                    theorem.as_deref(),
                    "`@verify.lean` requires at least one `ensures` postcondition to prove",
                    None,
                );
                return LeanVerifyAction::Handled;
            }
            if f.params.iter().any(|p| p.is_inout) {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0752".into(),
                    message: format!(
                        "`@verify.lean` on `{}` does not support `inout` parameters; extract a pure kernel helper",
                        f.name
                    ),
                    span,
                    notes: vec![],
                    counterexample: BTreeMap::new(),
                });
                return LeanVerifyAction::Handled;
            }

            // Always check `.taut/lean4_receipt.json` live first!
            match verify_fn_against_lean4_receipt(&prog_arc, f, proof_path, theorem.as_deref()) {
                Lean4ReceiptVerdict::Verified { entry, .. } => {
                    let target = format!("{}#{}", entry.lean_file, entry.theorem);
                    self.record_lean4_verified_ensures(f, "receipt", &target);
                    return LeanVerifyAction::Handled;
                }
                Lean4ReceiptVerdict::Drifted { reason, .. } => {
                    // Fail closed immediately with E0766 whenever an active receipt drifted/tampered!
                    self.emit_e0766_receipt_failure(
                        &f.name,
                        span,
                        proof_path,
                        theorem.as_deref(),
                        &reason,
                        None,
                    );
                    return LeanVerifyAction::Handled;
                }
                Lean4ReceiptVerdict::MissingReceipt { receipt_path } if positional => {
                    let reason = receipt_path
                        .map(|p| format!("receipt `{}` is missing", p.display()))
                        .unwrap_or_else(|| "receipt `.taut/lean4_receipt.json` is missing".into());
                    return LeanVerifyAction::FallbackAfterL0L1 {
                        attr_span: span,
                        proof_path: proof_path.clone(),
                        theorem: theorem.clone(),
                        is_pin: false,
                        receipt_reason: reason,
                    };
                }
                Lean4ReceiptVerdict::UncoveredFn { receipt_path } if positional => {
                    return LeanVerifyAction::FallbackAfterL0L1 {
                        attr_span: span,
                        proof_path: proof_path.clone(),
                        theorem: theorem.clone(),
                        is_pin: false,
                        receipt_reason: format!(
                            "function `{}` is not certified in `{}`",
                            f.name,
                            receipt_path.display()
                        ),
                    };
                }
                Lean4ReceiptVerdict::MissingReceipt { .. }
                | Lean4ReceiptVerdict::UncoveredFn { .. } => {
                    // Named `@verify.lean(proof = "...", theorem = "...")` without `.taut/lean4_receipt.json`:
                    // preserve 100% backwards-compatible D-46 live bridge (`<cache_root>/lean_certs/`).
                }
            }
        }

        match verify_fn_with_lean4_bridge(&prog_arc, f, &spec) {
            Ok(outcome) => {
                let mode = if outcome.cached { "cached" } else { "fresh" };
                self.record_lean4_verified_ensures(f, mode, &outcome.proof_target);
            }
            Err(err_msg) => {
                let mut notes = vec![err_msg];
                if let VerifyLeanSpec::External {
                    proof_path,
                    theorem,
                    ..
                } = &spec
                {
                    let thm_hint = theorem.as_deref().unwrap_or("<fn>_ensures");
                    notes.push(format!(
                        "external proof target: `{}` (theorem `{}`); run `taut lean sync` or `taut prove --lean`",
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
        LeanVerifyAction::Handled
    }

    /// Invoked after L0/L1 `ensures` checking (covering BOTH early `return`s and tail expressions)
    /// when a Lean-annotated function fell back to L0/L1 and L0/L1 failed to discharge `ensures` ->
    /// replaces/augments failure with fail-closed `E0766`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn finalize_lean4_fallback_failure(
        &mut self,
        f: &FnDecl,
        early_return_diags: Vec<Diagnostic>,
        diag_before_tail: usize,
        attr_span: Span,
        proof_path: &str,
        theorem: Option<&str>,
        is_pin: bool,
        receipt_reason: &str,
    ) {
        let has_tail_diags = self.acc.diagnostics.len() > diag_before_tail;
        if early_return_diags.is_empty() && !has_tail_diags {
            return;
        }
        let mut all_diags = early_return_diags.clone();
        if has_tail_diags {
            all_diags.extend(self.acc.diagnostics[diag_before_tail..].iter().cloned());
        }
        let has_concrete_ce = all_diags.iter().any(|d| !d.counterexample.is_empty());
        // Preserve concrete refutations on `@verify.pin` (backwards-compatible when Z3 actually disproves a bug),
        // while ALWAYS emitting fail-closed `E0766` for `@verify.lean("...")` and for any `Unknown` / drifted pin.
        if is_pin
            && has_concrete_ce
            && !receipt_reason.contains("drifted")
            && !receipt_reason.contains("modified")
        {
            // Restore drained early-return refutations alongside any tail diagnostics.
            if !early_return_diags.is_empty() {
                self.acc.diagnostics.extend(early_return_diags);
            }
            return;
        }
        let l0_summary = all_diags
            .first()
            .map(|d| format!("L0/L1 solver could not discharge ensures ([{}] {})", d.code, d.message));
        let ce = all_diags
            .into_iter()
            .find_map(|d| (!d.counterexample.is_empty()).then_some(d.counterexample))
            .unwrap_or_default();
        self.acc.diagnostics.truncate(diag_before_tail);
        self.emit_e0766_receipt_failure(
            &f.name,
            attr_span,
            proof_path,
            theorem,
            receipt_reason,
            l0_summary,
        );
        if !ce.is_empty()
            && let Some(last) = self.acc.diagnostics.last_mut()
        {
            last.counterexample = ce;
        }
    }
}

/// Inspects `.taut/lean4_receipt.json` AND the content-addressed `<cache_root>/lean_certs/<vc_key>.json`
/// certificate cache for a `@verify.lean(...)` / `@verify.pin("...lean#...")` function WITHOUT spawning
/// `lean` (except memoized `lean --version`).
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

    if let VerifyLeanSpec::External {
        proof_path,
        theorem,
        ..
    } = spec
    {
        if let Lean4ReceiptVerdict::Verified { entry, .. } =
            verify_fn_against_lean4_receipt(program, f, proof_path, theorem.as_deref())
        {
            return Some((entry.theorem, true));
        }
    }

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
