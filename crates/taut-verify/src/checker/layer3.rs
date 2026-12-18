//! Layer-3 Complete Formal Verification & Iris Separation-Logic Orchestration.
//!
//! Unifies Layer-3 (`import std.proof` isolation, zero-dep De Bruijn LCF tactic proofs,
//! and Iris-style PCM / atomic-invariant-mask / linear-prophecy checks) onto `VerifiedHir`
//! so `VerifiedHir` stays the single semantic source of truth across lowering, codegen, and LSP.

use super::{Diagnostic, ProofRecord, ProofTier};
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

/// Verified Layer-3 theorem output used both to gate Layer-3 -> Layer-1 theorem bridging
/// (strictly Fail-Closed: only kernel-verified `proof fn`s may inject `ensures`) and to
/// register guaranteed 0-byte runtime erasure in `VerifiedHir.ghost_plan`.
#[derive(Debug, Default)]
pub struct Layer3CheckOutput {
    /// Unique `(file_id, start, end)` declaration spans of kernel-verified erased Layer-3
    /// proof functions/methods (never keyed by raw name, preventing overload aliasing!).
    pub verified_proof_fn_spans: BTreeSet<(u32, usize, usize)>,
    pub erased_spec_fns: BTreeSet<String>,
    pub kernel_witnesses: Vec<(String, taut_prove::proof_kernel::KernelRule)>,
    /// Complete zero-Z3 De Bruijn dependent-type certificate bundle (`dep_kernel_proofs.json`)
    /// captured when Layer-3 proof scripts / `@proof.inductive` declarations succeed.
    pub dep_kernel_bundle: Option<taut_prove::dep_kernel::DepKernelCertBundle>,
}

/// Runs Layer-3 verification passes (Iris separation logic + De Bruijn LCF tactic engine)
/// and returns verified theorem names + erasure plan entries.
pub(super) fn run_layer3_verification(
    program: &Program,
    diagnostics: &mut Vec<Diagnostic>,
    proofs: &mut Vec<ProofRecord>,
) -> Layer3CheckOutput {
    let mut out = Layer3CheckOutput::default();
    // 1. Iris-style Concurrent Separation Logic PCM / Atomic-Invariant Mask / Prophecy pass:
    let (sep_diags, sep_proofs) = crate::sep_logic::check_program_sep_logic(program);
    diagnostics.extend(sep_diags);
    proofs.extend(sep_proofs);

    // 2. Layer-3 De Bruijn LCF Tactic Engine (`proof fn`, `proof { ... }`, `by { ... }`):
    // Strictly isolated behind `import std.proof` (or inside `std/proof/*.taut` itself) so Layer 0–1
    // code incurs zero complexity or syntax pollution.
    let mut layer3_proof_spans: Vec<(String, Span)> = Vec::new();
    let mut erased_layer3_fns: BTreeSet<String> = BTreeSet::new();
    let mut erased_layer3_decls: BTreeMap<(u32, usize, usize), (String, Span)> = BTreeMap::new();
    let mut layer3_inductive_spans: Vec<(String, Span)> = Vec::new();
    for item in &program.items {
        match item {
            Item::Fn(f) => {
                let is_erased_proof = super::purity_ghost::is_erased_layer3_proof_fn(f);
                let has_proof_block = super::purity_ghost::block_contains_tactic_proof(&f.body);
                if is_erased_proof || has_proof_block {
                    layer3_proof_spans.push((f.name.clone(), f.span));
                }
                if is_erased_proof {
                    erased_layer3_fns.insert(f.name.clone());
                    erased_layer3_decls.insert(
                        (f.span.file_id, f.span.start, f.span.end),
                        (f.name.clone(), f.span),
                    );
                }
            }
            Item::Impl(imp) => {
                for m in &imp.methods {
                    let is_erased_proof = super::purity_ghost::is_erased_layer3_proof_fn(m);
                    let has_proof_block = super::purity_ghost::block_contains_tactic_proof(&m.body);
                    if is_erased_proof || has_proof_block {
                        let mkey = format!("{}.{}", imp.target_ty.display_name(), m.name);
                        layer3_proof_spans.push((mkey.clone(), m.span));
                        if is_erased_proof {
                            erased_layer3_fns.insert(mkey.clone());
                            erased_layer3_decls.insert(
                                (m.span.file_id, m.span.start, m.span.end),
                                (mkey, m.span),
                            );
                        }
                    }
                }
            }
            Item::Enum(ed) => {
                if ed.attrs.iter().any(|a| a.name == "proof.inductive") {
                    layer3_inductive_spans.push((ed.name.clone(), ed.span));
                }
            }
            _ => {}
        }
    }
    if layer3_proof_spans.is_empty() && layer3_inductive_spans.is_empty() {
        return out;
    }

    let imports_std_proof = program.items.iter().any(|it| match it {
        Item::Import { path, kind, .. } => {
            let norm_path = path.replace('\\', "/");
            norm_path.contains("std/proof")
                || path == "std.proof"
                || path.starts_with("std.proof.")
                || match kind {
                    Some(ImportKind::Package(segs)) => {
                        segs.first().map(|s| s.as_str()) == Some("std")
                            && segs.get(1).map(|s| s.as_str()) == Some("proof")
                    }
                    Some(ImportKind::FilePath(p)) => p.replace('\\', "/").contains("std/proof"),
                    _ => false,
                }
        }
        Item::AttrDecl(a) => {
            a.span.file_id > 0
                && (a.canonical().starts_with("proof.")
                    || a.canonical().starts_with("std.proof."))
        }
        _ => false,
    }) || program.source_files.iter().any(|sf| {
        let norm = sf.replace('\\', "/");
        norm.contains("std/proof/")
            || norm.ends_with("std/proof.taut")
            || norm.contains("std.proof")
    });

    if !imports_std_proof {
        for (fname, sp) in layer3_proof_spans.iter().chain(layer3_inductive_spans.iter()) {
            diagnostics.push(Diagnostic {
                code: "E0750".into(),
                message: format!(
                    "Layer-3 proof syntax in `{}` requires explicit `import std.proof`",
                    fname
                ),
                span: *sp,
                notes: vec![
                    "add `import std.proof` at the top of the file to opt into Layer-3 dependent proofs"
                        .into(),
                ],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }
        return out;
    }

    // Record ONLY pure Layer-3 proof functions (`proof fn` or pure tactic-only bodies) for
    // guaranteed 0-byte runtime erasure. Ordinary runtime functions that embed an inline
    // `proof { ... }` statement MUST NOT be erased — only the individual `Stmt::Ghost` block
    // inside them is erased during Pass-5 lowering.
    for fname in &erased_layer3_fns {
        out.erased_spec_fns.insert(fname.clone());
    }

    let mut decl_block_status: BTreeMap<(u32, usize, usize), (usize, bool)> = BTreeMap::new();
    let (results, dep_bundle) = crate::tactic::evaluate_program_proof_scripts_with_bundle(program);
    let mut all_scripts_ok = true;
    for (fn_name, decl_span, block_span, res) in results {
        let dkey = (decl_span.file_id, decl_span.start, decl_span.end);
        let entry = decl_block_status.entry(dkey).or_insert((0, true));
        entry.0 += 1;
        if res.ok {
            let ob = format!(
                "dep-kernel LCF proof `{}`: {}",
                fn_name, res.goal_type_pretty
            );
            let rule = taut_prove::proof_kernel::KernelRule::EqualSubst {
                lhs: "goal".into(),
                rhs: res.goal_type_pretty.clone(),
                template: format!("dep_kernel({}): goal", fn_name),
                substituted: format!("dep_kernel({}): {}", fn_name, res.goal_type_pretty),
            };
            if taut_prove::proof_kernel::verify_kernel_rule(&rule, None).is_ok() {
                out.kernel_witnesses.push((ob.clone(), rule));
            }
            proofs.push(ProofRecord::new(
                ob,
                ProofTier::L0Fast,
                block_span,
                taut_prove::ObligationKind::FunctionalContract,
                taut_prove::ObligationCategory::Postcondition,
                fn_name.to_string(),
                0,
            ));
        } else {
            entry.1 = false;
            all_scripts_ok = false;
            let fail_span = res
                .trace
                .iter()
                .rev()
                .find(|t| t.error.is_some())
                .map(|t| t.span)
                .unwrap_or(block_span);
            let mut notes = Vec::new();
            for g in &res.remaining_goals {
                let hyps_s: Vec<String> = g
                    .hyps
                    .iter()
                    .map(|h| format!("{} : {}", h.name, h.ty))
                    .collect();
                notes.push(format!(
                    "open goal #{}: [{}] ⊢ {}",
                    g.id,
                    hyps_s.join(", "),
                    g.target
                ));
            }
            diagnostics.push(Diagnostic {
                code: "E0751".into(),
                message: format!(
                    "proof script in `{}` failed: {}",
                    fn_name,
                    res.error.unwrap_or_else(|| "incomplete proof".into())
                ),
                span: fail_span,
                notes,
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }
    }
    // Every erased Layer-3 proof declaration MUST have at least one verified `proof { ... }`
    // block keyed by its own declaration span — empty `proof fn` bodies MUST fail `E0751`
    // and can NEVER inherit verification status from a same-named overload!
    let mut missing_proof_block = false;
    for (dkey, (fname, dspan)) in erased_layer3_decls {
        match decl_block_status.get(&dkey).copied() {
            Some((count, true)) if count > 0 => {
                out.verified_proof_fn_spans.insert(dkey);
            }
            Some(_) => {}
            None => {
                missing_proof_block = true;
                diagnostics.push(Diagnostic {
                    code: "E0751".into(),
                    message: format!(
                        "Layer-3 proof function `{}` has no `proof {{ ... }}` tactic block",
                        fname
                    ),
                    span: dspan,
                    notes: vec![
                        "add a `proof { ... }` tactic block discharging the theorem goal".into(),
                    ],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
        }
    }
    if all_scripts_ok && !missing_proof_block {
        out.dep_kernel_bundle = dep_bundle;
    }
    out
}
