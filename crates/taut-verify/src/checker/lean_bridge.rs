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
            counterexample: BTreeMap::new(), counterexample_kind: None,
        });
    }

    fn record_lean4_verified_ensures(&mut self, f: &FnDecl, mode: &str, target: &str) {
        for ens in &f.ensures {
            let kind = if expr_contains_old(ens) || f.params.iter().any(|p| p.is_inout) {
                ObligationKind::StateTransition
            } else {
                ObligationKind::FunctionalContract
            };
            self.push_proof_for_fn(
                f.name.clone(),
                kind,
                ObligationCategory::Postcondition,
                ProofTier::Lean4Verified,
                ens.span,
                format!(
                    "Lean4 certified ({}): ensures on `{}` [{}]",
                    mode, f.name, target
                ),
            );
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
                    counterexample: BTreeMap::new(), counterexample_kind: None,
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
                counterexample: BTreeMap::new(), counterexample_kind: None,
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
                counterexample: BTreeMap::new(), counterexample_kind: None,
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
                counterexample: BTreeMap::new(), counterexample_kind: None,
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
                // Positional `@verify.lean("path/to/File.lean#thm")` on a function with 0 local
                // `ensures` acts as an external Lean 4 domain-theorem pin (full parity with
                // `@verify.pin("path/to/File.lean#thm")`), audited by `taut verify-proofs --pins`
                // and D-67 reachability.
                if positional {
                    return LeanVerifyAction::NotAnnotated;
                }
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
                    counterexample: BTreeMap::new(), counterexample_kind: None,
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
                    counterexample: BTreeMap::new(), counterexample_kind: None,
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

/// Classifies a single function's honest, fail-closed `LeanReceiptState` (`NotGenerated`,
/// `Unsupported`, `Pending`, `Verified`, `ExternalAssumptions`) without conflating `@verify.pin`
/// domain theorems with local `@verify.lean` `ensures` contract receipts (`Phase 3A.2`).
pub fn classify_fn_lean_receipt_state(
    program: &Program,
    f: &FnDecl,
    report: Option<&CheckReport>,
) -> taut_prove::LeanFunctionReceiptStatus {
    use taut_prove::lean4::audit::{
        contains_forbidden_lean_interpolator_or_meta_import,
        contains_forbidden_lean_syntax_command, contains_unsound_lean_token_in_stripped,
        lean_source_declares_theorem_name, strip_lean_comments_ex,
    };
    use taut_prove::lean4::{
        has_lean_verify_pin_attr, has_verify_lean_attr, parse_verify_lean_attr,
        parse_verify_pin_lean_spec, resolve_lean_proof_path,
    };
    use taut_prove::{LeanFunctionReceiptStatus, LeanReceiptState};

    let has_lean = has_verify_lean_attr(f);
    let has_pin = !has_lean && has_lean_verify_pin_attr(f);
    if !has_lean && !has_pin {
        return LeanFunctionReceiptStatus {
            fn_name: f.name.clone(),
            binding_kind: "none".into(),
            state: LeanReceiptState::NotGenerated,
            lean_file: None,
            theorem: None,
            axioms_used: Vec::new(),
            extra_axioms: Vec::new(),
            detail: None,
        };
    }

    let binding_kind = if has_lean {
        "local_contract".to_string()
    } else {
        "domain_theorem_pin".to_string()
    };

    // Local `@verify.lean` contract discharge requires pure safe functions with >= 1 `ensures`.
    if has_lean {
        if f.ensures.is_empty() {
            return LeanFunctionReceiptStatus {
                fn_name: f.name.clone(),
                binding_kind,
                state: LeanReceiptState::NotGenerated,
                lean_file: None,
                theorem: None,
                axioms_used: Vec::new(),
                extra_axioms: Vec::new(),
                detail: Some("0 ensures obligations exported".into()),
            };
        }
        if f.is_unsafe || f.params.iter().any(|p| p.is_inout) {
            return LeanFunctionReceiptStatus {
                fn_name: f.name.clone(),
                binding_kind,
                state: LeanReceiptState::Unsupported,
                lean_file: None,
                theorem: None,
                axioms_used: Vec::new(),
                extra_axioms: Vec::new(),
                detail: Some(
                    "function uses `unsafe` or `inout` outside pure Lean 4 modelable subset".into(),
                ),
            };
        }
    }

    let spec = if has_lean {
        match parse_verify_lean_attr(f) {
            Ok(Some(s)) => s,
            Ok(None) => {
                return LeanFunctionReceiptStatus {
                    fn_name: f.name.clone(),
                    binding_kind,
                    state: LeanReceiptState::NotGenerated,
                    lean_file: None,
                    theorem: None,
                    axioms_used: Vec::new(),
                    extra_axioms: Vec::new(),
                    detail: None,
                };
            }
            Err((msg, _)) => {
                return LeanFunctionReceiptStatus {
                    fn_name: f.name.clone(),
                    binding_kind,
                    state: LeanReceiptState::Unsupported,
                    lean_file: None,
                    theorem: None,
                    axioms_used: Vec::new(),
                    extra_axioms: Vec::new(),
                    detail: Some(msg),
                };
            }
        }
    } else {
        match parse_verify_pin_lean_spec(f) {
            Some(s) => s,
            None => {
                return LeanFunctionReceiptStatus {
                    fn_name: f.name.clone(),
                    binding_kind,
                    state: LeanReceiptState::NotGenerated,
                    lean_file: None,
                    theorem: None,
                    axioms_used: Vec::new(),
                    extra_axioms: Vec::new(),
                    detail: Some("non-Lean pin target".into()),
                };
            }
        }
    };

    let report_proved_local_lean = report.is_some_and(|rep| {
        let fn_start = f.span.start;
        let fn_end = f.body.span.end.max(f.span.end);
        let fn_has_err = rep.diagnostics.iter().any(|d| {
            !d.code.starts_with('W')
                && d.span.file_id == f.span.file_id
                && d.span.start >= fn_start
                && d.span.start <= fn_end
        });
        !fn_has_err
            && rep.proofs.iter().any(|p| {
                p.span.file_id == f.span.file_id
                    && p.span.start >= fn_start
                    && p.span.start <= fn_end
                    && p.tier == ProofTier::Lean4Verified
                    && p.kind != ObligationKind::DomainTheorem
            })
    });

    match spec {
        VerifyLeanSpec::Inline { ref tactic, .. } => {
            let clean = strip_lean_comments_ex(tactic, true);
            if let Some(bad) = contains_unsound_lean_token_in_stripped(&clean) {
                let state = if matches!(bad, "sorry" | "admit" | "sorryAx") {
                    LeanReceiptState::Pending
                } else {
                    LeanReceiptState::ExternalAssumptions
                };
                return LeanFunctionReceiptStatus {
                    fn_name: f.name.clone(),
                    binding_kind,
                    state,
                    lean_file: None,
                    theorem: None,
                    axioms_used: Vec::new(),
                    extra_axioms: vec![bad.to_string()],
                    detail: Some(format!("inline Lean tactic contains `{}`", bad)),
                };
            }
            let cached_ok = check_cached_verify_lean_cert(program, f, &spec).is_some_and(|(_, ok)| ok);
            let state = if report_proved_local_lean || cached_ok {
                LeanReceiptState::Verified
            } else {
                LeanReceiptState::Pending
            };
            LeanFunctionReceiptStatus {
                fn_name: f.name.clone(),
                binding_kind,
                state,
                lean_file: None,
                theorem: None,
                axioms_used: Vec::new(),
                extra_axioms: Vec::new(),
                detail: if state == LeanReceiptState::Pending {
                    Some("inline Lean tactic awaiting kernel verification".into())
                } else {
                    None
                },
            }
        }
        VerifyLeanSpec::External {
            ref proof_path,
            ref theorem,
            ..
        } => {
            let resolved = resolve_lean_proof_path(program, f.span.file_id, proof_path);
            let mut file_exists = false;
            if let Ok(raw_lean) = std::fs::read_to_string(&resolved) {
                file_exists = true;
                let clean = strip_lean_comments_ex(&raw_lean, true);
                if let Some(bad) = contains_unsound_lean_token_in_stripped(&clean) {
                    let is_sorry = matches!(bad, "sorry" | "admit" | "sorryAx");
                    return LeanFunctionReceiptStatus {
                        fn_name: f.name.clone(),
                        binding_kind,
                        state: if is_sorry {
                            LeanReceiptState::Pending
                        } else {
                            LeanReceiptState::ExternalAssumptions
                        },
                        lean_file: Some(proof_path.clone()),
                        theorem: theorem.clone(),
                        axioms_used: Vec::new(),
                        extra_axioms: vec![bad.to_string()],
                        detail: Some(format!(
                            "Lean proof file `{}` contains forbidden token `{}`",
                            proof_path, bad
                        )),
                    };
                }
                if let Some(bad) = contains_forbidden_lean_interpolator_or_meta_import(&clean)
                    .or_else(|| contains_forbidden_lean_syntax_command(&clean))
                {
                    return LeanFunctionReceiptStatus {
                        fn_name: f.name.clone(),
                        binding_kind,
                        state: LeanReceiptState::ExternalAssumptions,
                        lean_file: Some(proof_path.clone()),
                        theorem: theorem.clone(),
                        axioms_used: Vec::new(),
                        extra_axioms: vec![bad.to_string()],
                        detail: Some(format!(
                            "Lean proof file `{}` contains forbidden meta/syntax construct `{}`",
                            proof_path, bad
                        )),
                    };
                }
                if let Some(thm) = theorem
                    && !lean_source_declares_theorem_name(&clean, thm)
                {
                    return LeanFunctionReceiptStatus {
                        fn_name: f.name.clone(),
                        binding_kind,
                        state: LeanReceiptState::Pending,
                        lean_file: Some(proof_path.clone()),
                        theorem: theorem.clone(),
                        axioms_used: Vec::new(),
                        extra_axioms: Vec::new(),
                        detail: Some(format!(
                            "theorem `{}` not yet declared in `{}`",
                            thm, proof_path
                        )),
                    };
                }
            }

            if !file_exists {
                return LeanFunctionReceiptStatus {
                    fn_name: f.name.clone(),
                    binding_kind,
                    state: LeanReceiptState::NotGenerated,
                    lean_file: Some(proof_path.clone()),
                    theorem: theorem.clone(),
                    axioms_used: Vec::new(),
                    extra_axioms: Vec::new(),
                    detail: Some(format!(
                        "Lean proof file `{}` has not been generated yet",
                        proof_path
                    )),
                };
            }

            // Domain theorem pins without local `ensures` never count as local `ensures`
            // contracts; unless a valid kernel receipt exists, they remain honestly `Pending`.
            if f.ensures.is_empty() {
                return LeanFunctionReceiptStatus {
                    fn_name: f.name.clone(),
                    binding_kind,
                    state: LeanReceiptState::Pending,
                    lean_file: Some(proof_path.clone()),
                    theorem: theorem.clone(),
                    axioms_used: Vec::new(),
                    extra_axioms: Vec::new(),
                    detail: Some(
                        "domain theorem pin present on disk; run `taut verify-proofs --pins` / Lean kernel audit to certify"
                            .into(),
                    ),
                };
            }

            match verify_fn_against_lean4_receipt(program, f, proof_path, theorem.as_deref()) {
                Lean4ReceiptVerdict::Verified { entry, .. } => LeanFunctionReceiptStatus {
                    fn_name: f.name.clone(),
                    binding_kind,
                    state: LeanReceiptState::Verified,
                    lean_file: Some(entry.lean_file),
                    theorem: Some(entry.theorem),
                    axioms_used: entry.axioms_used,
                    extra_axioms: entry.extra_axioms,
                    detail: None,
                },
                Lean4ReceiptVerdict::Drifted { reason, .. } => {
                    let state = if reason.contains("external_assumptions")
                        || reason.contains("axiom cleanliness")
                    {
                        LeanReceiptState::ExternalAssumptions
                    } else if reason.contains("cannot be modeled purely")
                        || reason.contains("safety boundary")
                    {
                        LeanReceiptState::Unsupported
                    } else {
                        LeanReceiptState::Pending
                    };
                    LeanFunctionReceiptStatus {
                        fn_name: f.name.clone(),
                        binding_kind,
                        state,
                        lean_file: Some(proof_path.clone()),
                        theorem: theorem.clone(),
                        axioms_used: Vec::new(),
                        extra_axioms: Vec::new(),
                        detail: Some(reason),
                    }
                }
                Lean4ReceiptVerdict::MissingReceipt { .. }
                | Lean4ReceiptVerdict::UncoveredFn { .. } => {
                    if report_proved_local_lean {
                        LeanFunctionReceiptStatus {
                            fn_name: f.name.clone(),
                            binding_kind,
                            state: LeanReceiptState::Verified,
                            lean_file: Some(proof_path.clone()),
                            theorem: theorem.clone(),
                            axioms_used: Vec::new(),
                            extra_axioms: Vec::new(),
                            detail: None,
                        }
                    } else {
                        LeanFunctionReceiptStatus {
                            fn_name: f.name.clone(),
                            binding_kind,
                            state: LeanReceiptState::Pending,
                            lean_file: Some(proof_path.clone()),
                            theorem: theorem.clone(),
                            axioms_used: Vec::new(),
                            extra_axioms: Vec::new(),
                            detail: Some(
                                "missing or uncertified `.taut/lean4_receipt.json` (run `taut lean sync`)"
                                    .into(),
                            ),
                        }
                    }
                }
            }
        }
    }
}

/// Collects honest per-function `LeanFunctionReceiptStatus` entries and aggregated
/// `LeanReceiptStateCounts` for all in-scope non-ghost functions in `program`.
pub fn collect_program_lean_receipt_statuses(
    program: &Program,
    report: Option<&CheckReport>,
    include_std: bool,
    include_tests: bool,
) -> (
    taut_prove::LeanReceiptStateCounts,
    Vec<taut_prove::LeanFunctionReceiptStatus>,
) {
    use taut_prove::LeanReceiptStateCounts;
    let mut counts = LeanReceiptStateCounts::default();
    let mut statuses = Vec::new();
    let is_std = |fid: u32| {
        program
            .source_files
            .get(fid as usize)
            .is_some_and(|p| crate::db::canonical_std_rel_path(p).is_some())
    };
    let is_test_f = |fid: u32| {
        program.source_files.get(fid as usize).is_some_and(|p| {
            let norm = p.replace('\\', "/");
            let name = norm.rsplit('/').next().unwrap_or(&norm);
            name.ends_with("_test.taut") || name.ends_with("_test.taut.md")
        })
    };
    let mut inspect = |f: &FnDecl| {
        if (!include_std && is_std(f.span.file_id))
            || (!include_tests && (is_test_f(f.span.file_id) || f.attrs.iter().any(|a| a.name == "test")))
            || f.is_ghost
        {
            return;
        }
        let st = classify_fn_lean_receipt_state(program, f, report);
        counts.increment(st.state);
        if st.binding_kind != "none" {
            statuses.push(st);
        }
    };
    for item in &program.items {
        match item {
            Item::Fn(f) => inspect(f),
            Item::Impl(imp) => {
                for m in &imp.methods {
                    inspect(m);
                }
            }
            _ => {}
        }
    }
    (counts, statuses)
}
