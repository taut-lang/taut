//! Unified per-layer Proof & Endpoint Coverage schema and fail-closed gates (`Phase 4.3 P0-1`).
//!
//! Sealed directly inside [`crate::receipt::VerificationReceipt`] via `layer_coverage_sha256` and
//! `receipt_sha256` so silent coverage gaps (`0` exported obligations, `non_scalar` TV skips,
//! `BudgetExhausted` timeouts, or disallowed transitive axioms) can never masquerade as `Covered`.

use crate::checker::CheckReport;
use crate::receipt::VerificationReceipt;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::path::Path;
use taut_syntax::ast::*;

pub const DEFAULT_APPROVED_AXIOMS: &[&str] = &["propext", "Classical.choice", "Quot.sound"];

/// Proof endpoint reached by a verification layer (ordered from frontend HIR to live process).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ProofEndpoint {
    Hir,
    Mir,
    Kir,
    Object,
    LinkedImage,
    Process,
}

impl ProofEndpoint {
    pub fn parse(s: &str) -> Option<Self> {
        match s.trim().to_ascii_lowercase().as_str() {
            "hir" => Some(Self::Hir),
            "mir" => Some(Self::Mir),
            "kir" => Some(Self::Kir),
            "object" | "obj" => Some(Self::Object),
            "linked_image" | "linked-image" | "image" => Some(Self::LinkedImage),
            "process" => Some(Self::Process),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Hir => "hir",
            Self::Mir => "mir",
            Self::Kir => "kir",
            Self::Object => "object",
            Self::LinkedImage => "linked_image",
            Self::Process => "process",
        }
    }
}

/// Fail-closed per-layer coverage verdict (`NoObligations` and `BudgetExhausted` are strictly
/// distinct from `Covered`, `Uncovered`, and `Failed` — `0/0` obligations NEVER report `Covered`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum CoverageVerdict {
    Covered,
    NoObligations,
    Uncovered,
    BudgetExhausted,
    Failed,
}

/// Orthogonal axiom policy compliance status for formal/Lean layers.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum AxiomPolicyStatus {
    Compliant,
    DisallowedAxiom,
    #[default]
    Unchecked,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SkippedObligationEntry {
    pub fn_name: String,
    pub property: String,
    pub reason: String,
}

/// Separate 3-metric Lean/formal breakdown (never conflating synthesis, replay, and axiom policy).
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct LeanFormalMetrics {
    pub source_tactic_auto_proved: usize,
    pub source_tactic_open_goals: usize,
    pub proof_term_replayed_roots: usize,
    pub proof_term_total_roots: usize,
    pub axiom_policy_compliance: AxiomPolicyStatus,
}

/// Per-layer proof & obligation coverage record sealed into `VerificationReceipt`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LayerCoverageEntry {
    pub layer: String,
    pub endpoint: ProofEndpoint,
    pub expected_obligations: usize,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub expected_summaries: Vec<String>,
    pub generated_obligations: usize,
    pub verified_obligations: usize,
    #[serde(default)]
    pub budget_exhausted: usize,
    #[serde(default)]
    pub failed_obligations: usize,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub skipped: Vec<SkippedObligationEntry>,
    /// Public non-test/non-ghost functions in scope lacking any functional `ensures` postcondition.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unspec_pub_fns: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub root_id: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub artifact_digest: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub transitive_axioms: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub approved_axiom_policy: Vec<String>,
    #[serde(default)]
    pub axiom_policy_status: AxiomPolicyStatus,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lean_metrics: Option<LeanFormalMetrics>,
    pub verdict: CoverageVerdict,
}

impl LayerCoverageEntry {
    /// Deterministic fail-closed verdict computed solely from obligation counts and skips.
    /// Zero expected obligations (`0/0`) ALWAYS yields `NoObligations` — NEVER `Covered`.
    pub fn expected_verdict(&self) -> CoverageVerdict {
        if self.failed_obligations > 0 {
            CoverageVerdict::Failed
        } else if self.budget_exhausted > 0 {
            CoverageVerdict::BudgetExhausted
        } else if !self.skipped.is_empty() {
            CoverageVerdict::Uncovered
        } else if self.expected_obligations == 0 {
            CoverageVerdict::NoObligations
        } else if self.layer == "lean4_export" {
            if self.generated_obligations == 0
                || self.generated_obligations < self.expected_obligations
            {
                CoverageVerdict::Uncovered
            } else {
                CoverageVerdict::Covered
            }
        } else if self.generated_obligations == 0
            || self.verified_obligations < self.expected_obligations
        {
            CoverageVerdict::Uncovered
        } else {
            CoverageVerdict::Covered
        }
    }

    /// Returns `true` for backend lowering / translation-validation layers (`kova_mir_kir_tv`,
    /// `llvm_mir_ir_tv`, etc.) as opposed to functional specification (`ensures`) proof layers.
    pub fn is_lowering_layer(&self) -> bool {
        matches!(self.layer.as_str(), "kova_mir_kir_tv" | "llvm_mir_ir_tv")
            || self.layer.ends_with("_tv")
            || self.layer.ends_with("_lowering")
    }

    /// Returns `true` for layers that prove functional specification (`ensures`) obligations.
    pub fn is_functional_spec_layer(&self) -> bool {
        matches!(
            self.layer.as_str(),
            "frontend_smt" | "lean4_replay" | "dep_kernel_replay"
        )
    }

    /// Returns `true` when this layer establishes safety or lowering verification at `self.endpoint`.
    /// Note: `frontend_smt` with `NoObligations` (0 `ensures`, 0 errors/timeouts/skips) still
    /// establishes safety verification at `Hir`/`Mir`, while NEVER inflating `functional_spec_endpoint`.
    pub fn proves_safety_or_lowering(&self) -> bool {
        match self.verdict {
            CoverageVerdict::Covered => self.layer != "lean4_export",
            CoverageVerdict::NoObligations => {
                self.layer == "frontend_smt"
                    && self.failed_obligations == 0
                    && self.budget_exhausted == 0
                    && self.skipped.is_empty()
            }
            CoverageVerdict::Uncovered
            | CoverageVerdict::BudgetExhausted
            | CoverageVerdict::Failed => false,
        }
    }

    /// Returns `true` ONLY when a functional-specification layer actually proved `>= 1`
    /// `ensures` obligation(s) with verdict `Covered` (never `NoObligations` or lowering-only TV).
    pub fn proves_functional_spec(&self) -> bool {
        self.is_functional_spec_layer()
            && self.expected_obligations > 0
            && match self.verdict {
                CoverageVerdict::Covered => true,
                CoverageVerdict::NoObligations
                | CoverageVerdict::Uncovered
                | CoverageVerdict::BudgetExhausted
                | CoverageVerdict::Failed => false,
            }
    }
}

#[derive(Debug, Clone, Default)]
pub struct ReceiptGateOptions {
    pub require_covered: bool,
    pub require_endpoint: Option<ProofEndpoint>,
    pub approved_axioms: Option<Vec<String>>,
}

fn sha256_hex(bytes: &[u8]) -> String {
    let mut h = Sha256::new();
    h.update(bytes);
    format!("{:x}", h.finalize())
}

fn is_std_file(prog: &Program, file_id: u32) -> bool {
    prog.source_files
        .get(file_id as usize)
        .is_some_and(|p| crate::db::canonical_std_rel_path(p).is_some())
}

fn is_scalar_ast_type(ty: &TypeExpr) -> bool {
    matches!(
        ty,
        TypeExpr::Named { name, args, .. }
            if args.is_empty()
                && matches!(
                    name.as_str(),
                    "Int" | "Int8" | "Int16" | "Int32" | "Int64"
                        | "UInt" | "UInt8" | "UInt16" | "UInt32" | "UInt64"
                        | "Float" | "Float32" | "Float64" | "Bool" | "Char" | "Unit"
                )
    )
}

fn fn_has_non_scalar_or_inout(f: &FnDecl) -> bool {
    f.params
        .iter()
        .any(|p| p.is_inout || !is_scalar_ast_type(&p.ty))
        || f.ret_ty.as_ref().is_some_and(|rt| !is_scalar_ast_type(rt))
}

fn lean4_skip_reason_hint(f: &FnDecl) -> &'static str {
    if f.params
        .iter()
        .any(|p| p.is_inout && matches!(&p.ty, TypeExpr::Named { name, .. } if name == "List"))
    {
        "inout_list_not_exported"
    } else if f.params.iter().any(|p| p.is_inout) {
        "inout_not_exported"
    } else if fn_has_non_scalar_or_inout(f) {
        "non_scalar_not_exported"
    } else {
        "not_exported_to_lean4"
    }
}

fn collect_in_scope_user_fns<'a>(
    program: &'a Program,
    include_std: bool,
) -> Vec<(String, &'a FnDecl)> {
    let mut out = Vec::new();
    for item in &program.items {
        match item {
            Item::Fn(f) => {
                if !f.is_comptime && (include_std || !is_std_file(program, f.span.file_id)) {
                    out.push((f.name.clone(), f));
                }
            }
            Item::Impl(imp) => {
                let tn = imp.target_ty.display_name();
                for m in &imp.methods {
                    if !m.is_comptime && (include_std || !is_std_file(program, m.span.file_id)) {
                        out.push((format!("{}::{}", tn, m.name), m));
                    }
                }
            }
            Item::Import { .. }
            | Item::Macro(_)
            | Item::AttrDecl(_)
            | Item::ComptimeBlock(_)
            | Item::MacroCall { .. }
            | Item::TypeAlias(_)
            | Item::Record(_)
            | Item::Enum(_)
            | Item::Interface(_)
            | Item::ExternFn(_)
            | Item::Bitfield(_)
            | Item::Union(_)
            | Item::Const(_) => {}
        }
    }
    out.sort_by(|a, b| a.0.cmp(&b.0));
    out
}

/// Collects sorted symbol names of all in-scope `pub` non-test, non-ghost functions/methods
/// that lack any functional `ensures` postcondition.
pub(crate) fn collect_unspec_pub_fns(program: &Program, include_std: bool) -> Vec<String> {
    let fns = collect_in_scope_user_fns(program, include_std);
    let mut out: Vec<String> = fns
        .into_iter()
        .filter(|(_, f)| f.is_pub && !f.is_test && !f.is_ghost && f.ensures.is_empty())
        .map(|(sym, _)| sym)
        .collect();
    out.sort();
    out.dedup();
    out
}

pub fn compute_layer_coverage_sha256(entries: &[LayerCoverageEntry]) -> String {
    sha256_hex(
        serde_json::to_string(entries)
            .unwrap_or_default()
            .as_bytes(),
    )
}

pub fn evaluate_axiom_policy(
    transitive_axioms: &[String],
    approved_policy: &[String],
) -> (AxiomPolicyStatus, Vec<String>) {
    let disallowed: Vec<String> = transitive_axioms
        .iter()
        .filter(|ax| !approved_policy.iter().any(|ok| ok == *ax))
        .cloned()
        .collect();
    if disallowed.is_empty() {
        (AxiomPolicyStatus::Compliant, Vec::new())
    } else {
        (AxiomPolicyStatus::DisallowedAxiom, disallowed)
    }
}

pub(crate) fn build_frontend_smt_coverage(
    program: &Program,
    report: &CheckReport,
    include_std: bool,
    mir_verify_enabled: bool,
    spec_surface_sha256: &str,
) -> LayerCoverageEntry {
    let fns = collect_in_scope_user_fns(program, include_std);
    let mut expected_obligations = 0usize;
    let mut expected_summaries = Vec::new();
    let mut generated_obligations = 0usize;
    let mut verified_obligations = 0usize;
    let mut budget_exhausted = 0usize;
    let mut failed_obligations = 0usize;
    let is_budget_diag = |d: &crate::checker::Diagnostic| {
        matches!(d.code.as_str(), "V1005" | "E0411" | "E0441" | "E0443")
            || d.message.to_ascii_lowercase().contains("budget")
            || d.message.to_ascii_lowercase().contains("timeout")
    };
    for (sym, f) in &fns {
        let ens_n = f.ensures.len();
        if ens_n == 0 {
            continue;
        }
        expected_obligations += ens_n;
        for idx in 0..ens_n {
            expected_summaries.push(format!("{}::ensures[{}]", sym, idx));
        }
        let mut fn_budget = 0usize;
        let mut fn_failed = 0usize;
        for d in &report.diagnostics {
            if d.span.file_id == f.span.file_id
                && d.span.start >= f.span.start
                && d.span.end <= f.span.end
            {
                if is_budget_diag(d) {
                    fn_budget += 1;
                } else {
                    fn_failed += 1;
                }
            }
        }
        budget_exhausted += fn_budget;
        failed_obligations += fn_failed;
        generated_obligations += ens_n;
        if report.ok && fn_failed == 0 && fn_budget == 0 {
            verified_obligations += ens_n;
        } else {
            let post_proved = report
                .proofs
                .iter()
                .filter(|p| {
                    p.span.file_id == f.span.file_id
                        && p.span.start >= f.span.start
                        && p.span.end <= f.span.end
                        && p.category == taut_prove::ObligationCategory::Postcondition
                })
                .count();
            verified_obligations += post_proved.min(ens_n);
        }
    }
    if expected_obligations == 0 {
        for d in &report.diagnostics {
            if include_std || !is_std_file(program, d.span.file_id) {
                if is_budget_diag(d) {
                    budget_exhausted += 1;
                } else {
                    failed_obligations += 1;
                }
            }
        }
        let in_scope_proofs = report
            .proofs
            .iter()
            .filter(|p| include_std || !is_std_file(program, p.span.file_id))
            .count();
        generated_obligations = in_scope_proofs;
        verified_obligations = in_scope_proofs;
    }
    let unspec_pub_fns = collect_unspec_pub_fns(program, include_std);
    let mut entry = LayerCoverageEntry {
        layer: "frontend_smt".into(),
        endpoint: if mir_verify_enabled {
            ProofEndpoint::Mir
        } else {
            ProofEndpoint::Hir
        },
        expected_obligations,
        expected_summaries,
        generated_obligations,
        verified_obligations,
        budget_exhausted,
        failed_obligations,
        skipped: Vec::new(),
        unspec_pub_fns,
        root_id: if fns.len() == 1 {
            Some(fns[0].0.clone())
        } else {
            None
        },
        artifact_digest: Some(spec_surface_sha256.to_string()),
        transitive_axioms: Vec::new(),
        approved_axiom_policy: Vec::new(),
        axiom_policy_status: AxiomPolicyStatus::Unchecked,
        lean_metrics: None,
        verdict: CoverageVerdict::NoObligations,
    };
    entry.verdict = entry.expected_verdict();
    entry
}

/// Builds an honest `lean4_export` coverage entry comparing expected `ensures` against `manifest.obligations`.
pub fn build_lean4_export_coverage(
    program: &Program,
    include_std: bool,
    manifest: &taut_prove::lean4::Lean4Manifest,
    lean_dir: &Path,
) -> LayerCoverageEntry {
    let fns = collect_in_scope_user_fns(program, include_std);
    let mut gen_by_fn: BTreeMap<&str, usize> = BTreeMap::new();
    for obl in &manifest.obligations {
        *gen_by_fn.entry(obl.fn_name.as_str()).or_default() += 1;
    }
    let mut expected_obligations = 0usize;
    let mut expected_summaries = Vec::new();
    let mut skipped = Vec::new();
    for (sym, f) in &fns {
        let ens_n = f.ensures.len();
        if ens_n == 0 {
            continue;
        }
        expected_obligations += ens_n;
        for idx in 0..ens_n {
            expected_summaries.push(format!("{}::ensures[{}]", sym, idx));
        }
        let gen_count = *gen_by_fn.get(sym.as_str()).unwrap_or(&0);
        if gen_count < ens_n {
            skipped.push(SkippedObligationEntry {
                fn_name: sym.clone(),
                property: format!("ensures ({}/{} exported)", gen_count, ens_n),
                reason: lean4_skip_reason_hint(f).into(),
            });
        }
    }
    let generated_obligations = manifest.obligations.len();
    let root_id = if manifest.obligations.len() == 1 {
        Some(manifest.obligations[0].lean_theorem_name.clone())
    } else if !manifest.obligations.is_empty() {
        Some(format!(
            "{} ({} roots)",
            manifest.module_name,
            manifest.obligations.len()
        ))
    } else {
        None
    };
    let mut digest_h = Sha256::new();
    let mut has_artifact = false;
    for fname in ["lean4_manifest.json", manifest.spec_file.as_str()] {
        if let Ok(bytes) = std::fs::read(lean_dir.join(fname)) {
            digest_h.update(fname.as_bytes());
            digest_h.update(b"\x00");
            digest_h.update(&bytes);
            has_artifact = true;
        }
    }
    let artifact_digest = if has_artifact {
        Some(format!("{:x}", digest_h.finalize()))
    } else {
        None
    };
    let unspec_pub_fns = collect_unspec_pub_fns(program, include_std);
    let mut entry = LayerCoverageEntry {
        layer: "lean4_export".into(),
        endpoint: ProofEndpoint::Hir,
        expected_obligations,
        expected_summaries,
        generated_obligations,
        verified_obligations: 0,
        budget_exhausted: 0,
        failed_obligations: 0,
        skipped,
        unspec_pub_fns,
        root_id,
        artifact_digest,
        transitive_axioms: Vec::new(),
        approved_axiom_policy: DEFAULT_APPROVED_AXIOMS
            .iter()
            .map(|s| (*s).to_string())
            .collect(),
        axiom_policy_status: AxiomPolicyStatus::Unchecked,
        lean_metrics: Some(LeanFormalMetrics {
            source_tactic_auto_proved: 0,
            source_tactic_open_goals: 0,
            proof_term_replayed_roots: 0,
            proof_term_total_roots: generated_obligations,
            axiom_policy_compliance: AxiomPolicyStatus::Unchecked,
        }),
        verdict: CoverageVerdict::NoObligations,
    };
    entry.verdict = entry.expected_verdict();
    entry
}

/// Builds a fail-closed `lean4_export` coverage entry when Lean 4 export itself returned an error.
pub fn build_lean4_export_failed_coverage(
    program: &Program,
    include_std: bool,
    error_reason: &str,
) -> LayerCoverageEntry {
    let fns = collect_in_scope_user_fns(program, include_std);
    let expected_obligations: usize = fns.iter().map(|(_, f)| f.ensures.len()).sum();
    let unspec_pub_fns = collect_unspec_pub_fns(program, include_std);
    let mut entry = LayerCoverageEntry {
        layer: "lean4_export".into(),
        endpoint: ProofEndpoint::Hir,
        expected_obligations,
        expected_summaries: Vec::new(),
        generated_obligations: 0,
        verified_obligations: 0,
        budget_exhausted: 0,
        failed_obligations: expected_obligations.max(1),
        skipped: vec![SkippedObligationEntry {
            fn_name: "<module>".into(),
            property: "lean4_export".into(),
            reason: error_reason.into(),
        }],
        unspec_pub_fns,
        root_id: None,
        artifact_digest: None,
        transitive_axioms: Vec::new(),
        approved_axiom_policy: DEFAULT_APPROVED_AXIOMS
            .iter()
            .map(|s| (*s).to_string())
            .collect(),
        axiom_policy_status: AxiomPolicyStatus::Unchecked,
        lean_metrics: None,
        verdict: CoverageVerdict::Failed,
    };
    entry.verdict = entry.expected_verdict();
    entry
}

/// Pre-extracts `(all_user_fns, non_scalar_or_inout_user_fns)` before AOT drops `Program`.
pub fn collect_tv_fn_metadata(program: &Program, include_std: bool) -> (Vec<String>, Vec<String>) {
    let fns = collect_in_scope_user_fns(program, include_std);
    let all = fns.iter().map(|(s, _)| s.clone()).collect();
    let non_scalar = fns
        .iter()
        .filter(|(_, f)| fn_has_non_scalar_or_inout(f))
        .map(|(s, _)| s.clone())
        .collect();
    (all, non_scalar)
}

/// Builds a `kova_mir_kir_tv` coverage entry from Kova MIR->KIR translation-validation totals.
#[allow(clippy::too_many_arguments)]
pub fn build_kova_tv_coverage(
    recognized: usize,
    proved: usize,
    skipped_total: usize,
    not_emitted: usize,
    non_scalar_sig: usize,
    unsupported_ir: usize,
    user_fns: &[String],
    non_scalar_user_fns: &[String],
    module_name: &str,
    artifact_path: &Path,
) -> LayerCoverageEntry {
    let mut skipped = Vec::new();
    for idx in 0..non_scalar_sig {
        let fn_name = non_scalar_user_fns
            .get(idx)
            .cloned()
            .unwrap_or_else(|| format!("<non_scalar_fn_{}>", idx));
        skipped.push(SkippedObligationEntry {
            fn_name,
            property: "mir_kir_equiv".into(),
            reason: "non_scalar".into(),
        });
    }
    for idx in 0..unsupported_ir {
        skipped.push(SkippedObligationEntry {
            fn_name: format!("<unsupported_ir_fn_{}>", idx),
            property: "mir_kir_equiv".into(),
            reason: "unsupported_ir".into(),
        });
    }
    for idx in 0..not_emitted {
        skipped.push(SkippedObligationEntry {
            fn_name: format!("<not_emitted_fn_{}>", idx),
            property: "mir_kir_equiv".into(),
            reason: "not_emitted".into(),
        });
    }
    while skipped.len() < skipped_total {
        skipped.push(SkippedObligationEntry {
            fn_name: format!("<skipped_fn_{}>", skipped.len()),
            property: "mir_kir_equiv".into(),
            reason: "skipped".into(),
        });
    }
    let expected_obligations = recognized.max(proved + skipped_total);
    let artifact_digest = std::fs::read(artifact_path).ok().map(|b| sha256_hex(&b));
    let root_id = if user_fns.len() == 1 {
        Some(user_fns[0].clone())
    } else {
        Some(module_name.to_string())
    };
    let mut entry = LayerCoverageEntry {
        layer: "kova_mir_kir_tv".into(),
        endpoint: ProofEndpoint::Kir,
        expected_obligations,
        expected_summaries: user_fns
            .iter()
            .map(|f| format!("{}::mir_kir_equiv", f))
            .collect(),
        generated_obligations: proved,
        verified_obligations: proved,
        budget_exhausted: 0,
        failed_obligations: 0,
        skipped,
        unspec_pub_fns: Vec::new(),
        root_id,
        artifact_digest,
        transitive_axioms: Vec::new(),
        approved_axiom_policy: Vec::new(),
        axiom_policy_status: AxiomPolicyStatus::Unchecked,
        lean_metrics: None,
        verdict: CoverageVerdict::NoObligations,
    };
    entry.verdict = entry.expected_verdict();
    entry
}

/// Validates internal consistency of `layer_coverage` and split proof endpoints inside
/// `verify_receipt_integrity`.
pub(crate) fn verify_layer_coverage_integrity(receipt: &VerificationReceipt) -> Result<(), String> {
    if receipt.layer_coverage.is_empty() && receipt.layer_coverage_sha256.is_empty() {
        if receipt.safety_lowering_endpoint.is_some()
            || receipt.functional_spec_endpoint.is_some()
        {
            return Err(
                "invalid receipt: endpoint claimed without any sealed layer_coverage entries".into(),
            );
        }
        return Ok(());
    }
    let exp_cov = compute_layer_coverage_sha256(&receipt.layer_coverage);
    if receipt.layer_coverage_sha256 != exp_cov {
        return Err("receipt layer_coverage_sha256 does not match layer_coverage entries".into());
    }
    for entry in &receipt.layer_coverage {
        let exp_v = entry.expected_verdict();
        if entry.verdict != exp_v {
            return Err(format!(
                "invalid layer_coverage `{}`: verdict {:?} contradicts expected {:?}",
                entry.layer, entry.verdict, exp_v
            ));
        }
        match entry.axiom_policy_status {
            AxiomPolicyStatus::Compliant => {
                let (_, bad) =
                    evaluate_axiom_policy(&entry.transitive_axioms, &entry.approved_axiom_policy);
                if !bad.is_empty() {
                    return Err(format!(
                        "invalid layer_coverage `{}`: COMPLIANT status contradicts disallowed axiom(s) [{}]",
                        entry.layer,
                        bad.join(", ")
                    ));
                }
            }
            AxiomPolicyStatus::DisallowedAxiom | AxiomPolicyStatus::Unchecked => {}
        }
        if let Some(ref lm) = entry.lean_metrics {
            if lm.axiom_policy_compliance != entry.axiom_policy_status {
                return Err(format!(
                    "invalid layer_coverage `{}`: lean_metrics axiom_policy_compliance mismatch",
                    entry.layer
                ));
            }
            if lm.proof_term_replayed_roots > lm.proof_term_total_roots {
                return Err(format!(
                    "invalid layer_coverage `{}`: proof_term_replayed_roots exceeds total_roots",
                    entry.layer
                ));
            }
        }
    }
    let exp_sl = receipt.compute_safety_lowering_endpoint();
    if receipt.safety_lowering_endpoint.is_some() && receipt.safety_lowering_endpoint != exp_sl {
        return Err(format!(
            "invalid receipt: safety_lowering_endpoint {:?} contradicts layer_coverage {:?}",
            receipt.safety_lowering_endpoint, exp_sl
        ));
    }
    let exp_fs = receipt.compute_functional_spec_endpoint();
    if receipt.functional_spec_endpoint.is_some() && receipt.functional_spec_endpoint != exp_fs {
        return Err(format!(
            "invalid receipt: functional_spec_endpoint {:?} contradicts layer_coverage {:?}",
            receipt.functional_spec_endpoint, exp_fs
        ));
    }
    Ok(())
}

/// Evaluates fail-closed coverage, endpoint, and axiom policy gates against a sealed receipt.
pub fn evaluate_receipt_gates(
    receipt: &VerificationReceipt,
    gate: &ReceiptGateOptions,
) -> Vec<String> {
    let mut violations = Vec::new();
    let default_policy: Vec<String> = DEFAULT_APPROVED_AXIOMS
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    for entry in &receipt.layer_coverage {
        let policy = match gate.approved_axioms {
            Some(ref explicit) => explicit.as_slice(),
            None if !entry.approved_axiom_policy.is_empty() => entry.approved_axiom_policy.as_slice(),
            None => default_policy.as_slice(),
        };
        if gate.approved_axioms.is_some()
            || entry.axiom_policy_status == AxiomPolicyStatus::DisallowedAxiom
            || !entry.transitive_axioms.is_empty()
        {
            let (_, bad) = evaluate_axiom_policy(&entry.transitive_axioms, policy);
            if !bad.is_empty() {
                violations.push(format!(
                    "AXIOM_POLICY [layer={}]: disallowed transitive axiom(s) [{}] (approved: [{}])",
                    entry.layer,
                    bad.join(", "),
                    policy.join(", ")
                ));
            } else if entry.axiom_policy_status == AxiomPolicyStatus::DisallowedAxiom
                && gate.approved_axioms.is_none()
            {
                violations.push(format!(
                    "AXIOM_POLICY [layer={}]: axiom_policy_status is DISALLOWED_AXIOM",
                    entry.layer
                ));
            }
        }
    }
    if gate.require_covered {
        if receipt.layer_coverage.is_empty() {
            violations.push("UNCOVERED: receipt has 0 layer_coverage entries".into());
        }
        for entry in &receipt.layer_coverage {
            match entry.verdict {
                CoverageVerdict::Covered => {}
                CoverageVerdict::NoObligations => {
                    violations.push(format!(
                        "NO_OBLIGATIONS [layer={} endpoint={}]: expected=0 obligations (NOT covered; unspec_pub_fns=[{}])",
                        entry.layer,
                        entry.endpoint.as_str(),
                        entry.unspec_pub_fns.join(", ")
                    ));
                }
                CoverageVerdict::Uncovered => {
                    let skips = entry
                        .skipped
                        .iter()
                        .map(|s| format!("{} ({}): {}", s.fn_name, s.property, s.reason))
                        .collect::<Vec<_>>()
                        .join("; ");
                    violations.push(format!(
                        "UNCOVERED [layer={} endpoint={}]: expected={}, generated={}, verified={}, skipped=[{}]",
                        entry.layer,
                        entry.endpoint.as_str(),
                        entry.expected_obligations,
                        entry.generated_obligations,
                        entry.verified_obligations,
                        skips
                    ));
                }
                CoverageVerdict::BudgetExhausted => {
                    violations.push(format!(
                        "BUDGET_EXHAUSTED [layer={} endpoint={}]: budget_exhausted={} (NOT covered; expected={}, verified={})",
                        entry.layer,
                        entry.endpoint.as_str(),
                        entry.budget_exhausted,
                        entry.expected_obligations,
                        entry.verified_obligations
                    ));
                }
                CoverageVerdict::Failed => {
                    violations.push(format!(
                        "FAILED [layer={} endpoint={}]: failed={} obligation(s)",
                        entry.layer,
                        entry.endpoint.as_str(),
                        entry.failed_obligations
                    ));
                }
            }
        }
    }
    if let Some(req_ep) = gate.require_endpoint {
        let achieved = receipt.achieved_endpoint();
        if achieved.is_none_or(|ep| ep < req_ep) {
            violations.push(format!(
                "UNCOVERED [endpoint]: required endpoint `{}` not achieved (highest covered endpoint: `{}`)",
                req_ep.as_str(),
                achieved.map_or("none", ProofEndpoint::as_str)
            ));
        }
    }
    violations
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::receipt::{ReceiptBuildOptions, build_verification_receipt, verify_receipt_integrity};
    use taut_syntax::parse;

    #[test]
    fn layer_coverage_legacy_compat_and_antitheatre_invariants() {
        let src = r#"
pub pure fn max_u8(x UInt8, y UInt8) UInt8
    ensures result >= x && result >= y && (result == x || result == y)
{
    if x < y { y } else { x }
}
"#;
        let prog = parse(src).expect("parse max_u8");
        let rep = crate::check_program(&prog);
        let mut r = build_verification_receipt(
            &prog,
            &rep,
            &ReceiptBuildOptions {
                target: "max_u8.taut".into(),
                compiler_version: "0.6.1".into(),
                ..Default::default()
            },
        );
        verify_receipt_integrity(&r).expect("fresh receipt valid");
        assert_eq!(r.layer_coverage.len(), 1);
        assert_eq!(r.layer_coverage[0].verdict, CoverageVerdict::Covered);
        assert_eq!(r.achieved_endpoint(), Some(ProofEndpoint::Hir));

        // Legacy JSON without `layer_coverage` / `layer_coverage_sha256` still deserializes cleanly.
        let mut legacy = serde_json::to_value(&r).unwrap();
        legacy.as_object_mut().unwrap().remove("layer_coverage");
        legacy
            .as_object_mut()
            .unwrap()
            .remove("layer_coverage_sha256");
        let decoded: VerificationReceipt = serde_json::from_value(legacy).unwrap();
        assert!(decoded.layer_coverage.is_empty());
        assert!(decoded.layer_coverage_sha256.is_empty());

        // Re-sealed forgery claiming `Compliant` while listing `Taut.CertifiedOmega` MUST fail!
        r.append_layer_coverage(LayerCoverageEntry {
            layer: "lean4_replay".into(),
            endpoint: ProofEndpoint::Hir,
            expected_obligations: 1,
            expected_summaries: vec!["max_u8::ensures[0]".into()],
            generated_obligations: 1,
            verified_obligations: 1,
            budget_exhausted: 0,
            failed_obligations: 0,
            skipped: Vec::new(),
            unspec_pub_fns: Vec::new(),
            root_id: Some("Max.taut_obl_max_u8_ensures_0".into()),
            artifact_digest: None,
            transitive_axioms: vec!["propext".into(), "Taut.CertifiedOmega".into()],
            approved_axiom_policy: vec![
                "propext".into(),
                "Classical.choice".into(),
                "Quot.sound".into(),
            ],
            axiom_policy_status: AxiomPolicyStatus::Compliant,
            lean_metrics: None,
            verdict: CoverageVerdict::Covered,
        });
        assert!(
            verify_receipt_integrity(&r).is_err(),
            "re-sealed COMPLIANT receipt with disallowed axiom MUST fail integrity check"
        );
    }

    #[test]
    fn zero_obligations_yields_no_obligations_and_separates_safety_vs_functional_endpoints() {
        let src = r#"
pub pure fn safety_only_api(xs List[Int]) Int
    requires len(xs) > 0
{
    xs[0]
}

pure fn private_helper(x Int) Int {
    x
}
"#;
        let prog = parse(src).expect("parse safety_only_api");
        let rep = crate::check_program(&prog);
        assert!(rep.ok, "diags: {:?}", rep.diagnostics);

        let r = build_verification_receipt(
            &prog,
            &rep,
            &ReceiptBuildOptions {
                target: "safety_only.taut".into(),
                compiler_version: "0.6.1".into(),
                ..Default::default()
            },
        );
        verify_receipt_integrity(&r).expect("safety-only receipt valid");
        assert_eq!(r.layer_coverage.len(), 1);
        assert_eq!(r.layer_coverage[0].expected_obligations, 0);
        assert_eq!(r.layer_coverage[0].verdict, CoverageVerdict::NoObligations);
        // Only `pub` functions without `ensures` appear in `unspec_pub_fns` (not private helpers).
        assert_eq!(r.unspec_pub_fns, vec!["safety_only_api".to_string()]);
        assert_eq!(
            r.layer_coverage[0].unspec_pub_fns,
            vec!["safety_only_api".to_string()]
        );
        assert_eq!(r.safety_lowering_endpoint(), Some(ProofEndpoint::Hir));
        assert_eq!(r.functional_spec_endpoint(), None);
        assert_eq!(r.achieved_endpoint(), None);

        // Gate check under `require_covered` MUST fail closed on `NoObligations`!
        let violations = evaluate_receipt_gates(
            &r,
            &ReceiptGateOptions {
                require_covered: true,
                ..Default::default()
            },
        );
        assert!(
            violations.iter().any(|v| v.contains("NO_OBLIGATIONS")),
            "expected NO_OBLIGATIONS violation, got: {:?}",
            violations
        );

        // Forging 0/0 verdict as `Covered` MUST fail integrity check even after resealing!
        let mut forged_verdict = r.clone();
        forged_verdict.layer_coverage[0].verdict = CoverageVerdict::Covered;
        forged_verdict.reseal();
        assert!(
            verify_receipt_integrity(&forged_verdict).is_err(),
            "forged 0/0 verdict=Covered MUST fail integrity check"
        );

        // Forging `functional_spec_endpoint = Some(Hir)` on 0-ensures receipt MUST fail integrity check!
        let mut forged_ep = r.clone();
        forged_ep.functional_spec_endpoint = Some(ProofEndpoint::Hir);
        forged_ep.receipt_sha256 = crate::receipt::compute_receipt_sha256(&forged_ep);
        assert!(
            verify_receipt_integrity(&forged_ep).is_err(),
            "forged functional_spec_endpoint on 0-ensures receipt MUST fail integrity check"
        );

        // Mixed module: 1 specified pub fn + 1 unspecified pub fn -> `Covered` on specified obligation
        // AND `unspec_pub_fns` explicitly flags the unspecified public API!
        let mixed_src = r#"
pub pure fn spec_api(x UInt8, y UInt8) UInt8
    ensures result >= x && result >= y
{
    if x < y { y } else { x }
}

pub pure fn unspec_api(x Int) Int {
    x
}
"#;
        let mprog = parse(mixed_src).expect("parse mixed");
        let mrep = crate::check_program(&mprog);
        assert!(mrep.ok, "diags: {:?}", mrep.diagnostics);
        let mut mr = build_verification_receipt(
            &mprog,
            &mrep,
            &ReceiptBuildOptions {
                target: "mixed.taut".into(),
                compiler_version: "0.6.1".into(),
                mir_verify_enabled: true,
                ..Default::default()
            },
        );
        verify_receipt_integrity(&mr).expect("mixed receipt valid");
        assert_eq!(mr.layer_coverage[0].verdict, CoverageVerdict::Covered);
        assert_eq!(mr.unspec_pub_fns, vec!["unspec_api".to_string()]);
        assert_eq!(mr.safety_lowering_endpoint(), Some(ProofEndpoint::Mir));
        assert_eq!(mr.functional_spec_endpoint(), Some(ProofEndpoint::Mir));

        // Appending covered Kova TV advances `safety_lowering_endpoint` to `Kir`, while
        // `functional_spec_endpoint` stays honestly at `Mir`.
        mr.append_layer_coverage(build_kova_tv_coverage(
            2,
            2,
            0,
            0,
            0,
            0,
            &["spec_api".into(), "unspec_api".into()],
            &[],
            "mixed",
            Path::new("nonexistent.o"),
        ));
        verify_receipt_integrity(&mr).expect("mixed + TV receipt valid");
        assert_eq!(mr.safety_lowering_endpoint(), Some(ProofEndpoint::Kir));
        assert_eq!(mr.functional_spec_endpoint(), Some(ProofEndpoint::Mir));

        // 0/0 Kova TV entry MUST yield `NoObligations` (NEVER `Covered`)!
        let empty_tv = build_kova_tv_coverage(
            0,
            0,
            0,
            0,
            0,
            0,
            &[],
            &[],
            "empty",
            Path::new("nonexistent.o"),
        );
        assert_eq!(empty_tv.verdict, CoverageVerdict::NoObligations);
    }
}

