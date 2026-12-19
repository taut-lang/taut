//! Phase 4.1b / 4.3 D0 · Strictly Read-Only Optimality Audit (`taut check --audit-optimality`).
//!
//! Never rewrites user source code, ASTs, MIR, or lowering output.
//! 1. Runs Spec Sufficiency Hard Pre-Gate (`run_spec_audit` with `require_unique_or_spec: true`).
//! 2. Consumes production lowering's real `AsyncCfg` layout & witness directly from
//!    `taut-lower::async_frame_opt` (zero disconnected liveness recomputation, zero `.min(...)`
//!    lower-bound clipping!) and pure MIR metrics from `taut-mir` (leaving unmeasured
//!    `CostVector` dimensions strictly `None` — never fabricated as `0`).
//! 3. Runs independent fail-closed verification (`verify_async_optimality_receipt`) proving
//!    layout feasibility of `U`, unclipped `L_raw <= U` consistency (failing closed on any
//!    contradiction), and witness-backed lower-bound certification before rendering or attaching
//!    to `VerificationReceipt`.

use std::collections::{BTreeMap, BTreeSet};
use taut_lower::async_cfg::build_async_cfg_preempt_all_loops;
use taut_lower::async_frame_opt::{
    ASYNC_COST_MODEL, ASYNC_FRAME_ALIGN_BYTES, ASYNC_FRAME_UNIT, ASYNC_GC_PARTITION_MODEL,
    ASYNC_HEADER_BYTES, ASYNC_HEADER_SLOTS, ASYNC_LB_ENGINE_L0_KERNEL, ASYNC_LB_ENGINE_NONE,
    ASYNC_SEARCH_SPACE, ASYNC_SLOT_BYTES, AsyncFrameLayoutWitness, AsyncPackedSlotWitness,
    extract_async_frame_witness,
};
use taut_mir::rc_analysis::{BuiltinRcReturn, classify_common_builtin_rc_return, is_consuming_cow_builtin};
use taut_mir::{MirFunction, MirInst};
use taut_syntax::{FnDecl, Item, LayoutEngine, Program, TypeExpr};
use taut_verify::{
    CalibrationTuple, CheckReport, CostVector, LeanReceiptState, OptimalityAuditSection,
    OptimalityObligationReceipt, OptimalityState, PROOF_ENGINE_L0_KERNEL, PROOF_ENGINE_NONE,
    REASON_SPEC_PRE_GATE_FAILED, SPEC_GATE_BEHAVIORAL_CONTRACT, SPEC_GATE_INSUFFICIENT,
    SPEC_GATE_SEMANTIC_EQUIV_BODY, SPEC_GATE_UNIQUE_RESULT, SpecAuditKind, SpecAuditOptions,
    SpecAuditReport, canonical_fn_body_sha256, canonical_std_rel_path, collect_spec_cone_ids,
    has_unique_result_attr, run_spec_audit, validate_optimality_section,
};

pub(crate) struct OptimalityAuditCliOptions {
    pub target: String,
    pub target_arch: String,
    pub include_std: bool,
    pub include_tests: bool,
}

pub(crate) struct OptimalityAuditOutput {
    pub section: OptimalityAuditSection,
    pub spec_audit: SpecAuditReport,
    pub async_receipts: Vec<AsyncOptimalityReceipt>,
}

impl OptimalityAuditOutput {
    /// Serializes the optimality audit section enriched with calibrated D0 async frame receipts
    /// and witness metadata (preserving 100% `OptimalityAuditSection` deserialization compatibility).
    pub(crate) fn to_json_value(&self) -> serde_json::Value {
        let mut root = serde_json::to_value(&self.section).unwrap_or_else(|_| serde_json::json!({}));
        if self.async_receipts.is_empty() {
            return root;
        }
        let by_sym: BTreeMap<&str, &AsyncOptimalityReceipt> = self
            .async_receipts
            .iter()
            .map(|r| (r.symbol.as_str(), r))
            .collect();
        if let Some(obls) = root.get_mut("obligations").and_then(|v| v.as_array_mut()) {
            for obl in obls.iter_mut() {
                let sym = obl
                    .get("symbol")
                    .and_then(|s| s.as_str())
                    .unwrap_or_default()
                    .to_string();
                if let Some(&ar) = by_sym.get(sym.as_str())
                    && let Some(map) = obl.as_object_mut()
                {
                    map.insert(
                        "raw_lower_bound_l".into(),
                        serde_json::to_value(ar.raw_lower_bound_l).unwrap(),
                    );
                    map.insert(
                        "raw_relaxed_lower_bound_l".into(),
                        serde_json::to_value(ar.raw_relaxed_lower_bound_l).unwrap(),
                    );
                    map.insert("naive_baseline_bytes".into(), serde_json::json!(ar.naive_baseline_bytes));
                    map.insert("header_bytes".into(), serde_json::json!(ar.header_bytes));
                    map.insert("unit".into(), serde_json::json!(ar.unit));
                    map.insert("alignment_bytes".into(), serde_json::json!(ar.alignment_bytes));
                    map.insert(
                        "gc_partition_model".into(),
                        serde_json::json!(ar.gc_partition_model),
                    );
                    map.insert("ptrdata_bytes".into(), serde_json::json!(ar.ptrdata_bytes));
                    map.insert("search_space".into(), serde_json::json!(ar.search_space));
                    map.insert("used_fallback".into(), serde_json::json!(ar.used_fallback));
                    map.insert(
                        "witness_verified".into(),
                        serde_json::json!(ar.witness_verified),
                    );
                    map.insert(
                        "feasibility_verified".into(),
                        serde_json::json!(ar.feasibility_verified),
                    );
                    if let Some(ref fb) = ar.fallback_reason {
                        map.insert("fallback_reason".into(), serde_json::json!(fb));
                    }
                    map.insert("async_frame_evidence".into(), ar.evidence_json_value());
                }
            }
        }
        if let Some(obj) = root.as_object_mut() {
            let receipts_json: Vec<serde_json::Value> = self
                .async_receipts
                .iter()
                .map(AsyncOptimalityReceipt::to_json_value)
                .collect();
            obj.insert(
                "async_frame_receipts".into(),
                serde_json::Value::Array(receipts_json),
            );
        }
        root
    }
}

fn is_std_file(prog: &Program, file_id: u32) -> bool {
    prog.source_files
        .get(file_id as usize)
        .is_some_and(|p| canonical_std_rel_path(p).is_some())
}

fn is_test_file(prog: &Program, file_id: u32) -> bool {
    prog.source_files.get(file_id as usize).is_some_and(|p| {
        let norm = p.replace('\\', "/");
        let fname = norm.rsplit('/').next().unwrap_or(&norm);
        fname.ends_with("_test.taut") || fname.ends_with("_test.taut.md")
    })
}

fn display_file(prog: &Program, file_id: u32) -> String {
    prog.source_files
        .get(file_id as usize)
        .map(|p| {
            if let Some(rel) = canonical_std_rel_path(p) {
                rel
            } else {
                std::path::Path::new(p)
                    .file_name()
                    .map(|n| n.to_string_lossy().into_owned())
                    .unwrap_or_else(|| p.clone())
            }
        })
        .unwrap_or_else(|| "<input>".to_string())
}

fn should_skip_fn(prog: &Program, f: &FnDecl, include_std: bool, include_tests: bool) -> bool {
    if f.is_ghost
        || f.is_comptime
        || f.is_evolution_lens_fn()
        || f.attrs
            .iter()
            .any(|a| matches!(a.name.as_str(), "proof.fn" | "verify.model_check"))
    {
        return true;
    }
    if !include_std && is_std_file(prog, f.span.file_id) {
        return true;
    }
    if !include_tests
        && (f.is_test
            || f.attrs.iter().any(|a| a.name == "test")
            || is_test_file(prog, f.span.file_id))
    {
        return true;
    }
    false
}

/// Read-only extraction of frontend MIR metrics (`heap_alloc_count`, `rc_cow_ops`,
/// and strictly read-only `atomic_fence_ops`). Never fakes missing metrics as `0`.
fn extract_pure_mir_cost(mf_opt: Option<&MirFunction>, verified_no_heap: bool) -> CostVector {
    let mut cv = CostVector::default();
    if verified_no_heap {
        cv.heap_alloc_count = Some(0);
    }
    let Some(mf) = mf_opt else {
        return cv;
    };
    if taut_mir::has_unsupported_inst(mf) {
        // Outside modeled MIR subset: keep unmeasured dimensions strictly `None`.
        return cv;
    }
    let mut heap_allocs: u64 = 0;
    let mut rc_cow_ops: u64 = 0;
    let mut atomic_ops: u64 = 0;
    for bb in &mf.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::AllocRecord {
                    stack_promoted,
                    reuse_from,
                    ..
                } => {
                    if !*stack_promoted && reuse_from.is_none() {
                        heap_allocs += 1;
                    }
                }
                MirInst::AllocList { .. } | MirInst::AllocTuple { .. } => {
                    heap_allocs += 1;
                }
                MirInst::AllocEnum { fields, .. } => {
                    if !fields.is_empty() {
                        heap_allocs += 1;
                    }
                }
                MirInst::DropLocal { .. } => {
                    rc_cow_ops += 1;
                }
                MirInst::StoreIndex { .. } => {
                    if !mf.is_no_cow {
                        rc_cow_ops += 1;
                    }
                }
                MirInst::Call { callee, .. } => {
                    if callee == "atomic_fence" || callee.starts_with("atomic_") {
                        // Read-only observation only (Phase 4.0 §1.1.5 Sync Safety Guardrail).
                        atomic_ops += 1;
                    }
                    if is_consuming_cow_builtin(callee)
                        || matches!(callee.as_str(), "push" | "list_push" | "list_pop_shrink")
                    {
                        rc_cow_ops += 1;
                    }
                    if matches!(
                        classify_common_builtin_rc_return(callee),
                        Some(BuiltinRcReturn::FreshOwned)
                    ) {
                        heap_allocs += 1;
                    }
                }
                _ => {}
            }
        }
    }
    cv.heap_alloc_count = Some(if verified_no_heap || mf.is_no_heap_alloc {
        0
    } else {
        heap_allocs
    });
    cv.rc_cow_ops = Some(rc_cow_ops);
    cv.atomic_fence_ops = Some(atomic_ops);
    cv
}

/// Independent exact clique lower-bound proof enabling verified classification on a fallback layout.
///
/// Sequential fallback conservatively over-approximates `live_at_state`, so a fallback layout
/// MUST remain `Unknown` unless independent evidence supplies valid distinct RC / NonRC cliques
/// simultaneously live on the exact fallback layout.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct IndependentFallbackLowerBoundProof {
    pub proof_engine: String,
    pub rc_clique_vars: Vec<String>,
    pub nonrc_clique_vars: Vec<String>,
    pub rc_witness_state_id: Option<usize>,
    pub nonrc_witness_state_id: Option<usize>,
}

/// Fail-closed optimality classification for async coroutine frame receipts (Phase 4.3 D0).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum AsyncOptimalityState {
    /// Independently verified `raw_lower_bound_l == candidate_u` (`epsilon_abs == 0`) with feasible
    /// layout `U` and search-space lower-bound witness `L`.
    OptimalWithin {
        epsilon_abs: u64,
        epsilon_bps: u64,
    },
    /// Independently verified feasible layout `U` and lower bound `L < U`.
    /// `gap_upper_bound == candidate_u - raw_lower_bound_l` is strictly an upper bound on any
    /// possible optimality gap, NOT proof that `U` is suboptimal without a cheaper feasible witness.
    BoundedGap {
        gap_upper_bound: u64,
    },
    /// Fail-closed: missing lower-bound witness, unverified sequential fallback, or failed spec pre-gate.
    Unknown {
        reason: String,
    },
    /// Fail-closed soundness contradiction (`raw_lower_bound_l > candidate_u`, infeasible layout `U`,
    /// or forged/inconsistent witness). NEVER clamped and NEVER promoted to `OptimalWithin`.
    Contradiction {
        raw_lower_bound_l: Option<u64>,
        candidate_u: u64,
        reason: String,
    },
}

impl AsyncOptimalityState {
    pub(crate) fn to_json_value(&self) -> serde_json::Value {
        match self {
            Self::OptimalWithin {
                epsilon_abs,
                epsilon_bps,
            } => serde_json::json!({
                "state": "optimal_within",
                "epsilon_abs": epsilon_abs,
                "epsilon_bps": epsilon_bps,
            }),
            Self::BoundedGap { gap_upper_bound } => serde_json::json!({
                "state": "bounded_gap",
                "gap_upper_bound": gap_upper_bound,
            }),
            Self::Unknown { reason } => serde_json::json!({
                "state": "unknown",
                "reason": reason,
            }),
            Self::Contradiction {
                raw_lower_bound_l,
                candidate_u,
                reason,
            } => serde_json::json!({
                "state": "contradiction",
                "raw_lower_bound_l": raw_lower_bound_l,
                "candidate_u": candidate_u,
                "reason": reason,
            }),
        }
    }
}

/// Optional contextual calibration parameters for [`verify_async_optimality_receipt_with_options`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct AsyncReceiptVerifyOptions<'a> {
    pub symbol: &'a str,
    pub file: &'a str,
    pub spec_id: &'a str,
    pub spec_gate: &'a str,
    pub target_arch: &'a str,
    pub spec_gate_passed: bool,
    pub spec_gate_failure_reason: &'a str,
    pub lower_bound_proof_engine: &'a str,
    pub independent_fallback_proof: Option<&'a IndependentFallbackLowerBoundProof>,
}

impl Default for AsyncReceiptVerifyOptions<'static> {
    fn default() -> Self {
        Self {
            symbol: "<async_fn>",
            file: "<input>",
            spec_id: "",
            spec_gate: SPEC_GATE_SEMANTIC_EQUIV_BODY,
            target_arch: "",
            spec_gate_passed: true,
            spec_gate_failure_reason: REASON_SPEC_PRE_GATE_FAILED,
            lower_bound_proof_engine: ASYNC_LB_ENGINE_L0_KERNEL,
            independent_fallback_proof: None,
        }
    }
}

/// Complete calibrated, independently audited async coroutine frame cost receipt (Phase 4.3 D0).
///
/// Field terminology aligns with `taut-kit/coro_kit/packer.taut` (`header_bytes`, `ptrdata_bytes`,
/// `naive_baseline_bytes`, `search_space`, `cost_model`, witness state IDs, `used_fallback`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct AsyncOptimalityReceipt {
    pub symbol: String,
    pub file: String,
    pub spec_id: String,
    pub spec_gate: String,
    pub target_arch: String,
    pub search_space: String,
    pub cost_model: String,
    pub unit: String,
    pub header_bytes: u64,
    pub alignment_bytes: u64,
    pub gc_partition_model: String,
    pub ptrdata_bytes: u64,
    pub raw_lower_bound_l: Option<u64>,
    pub raw_relaxed_lower_bound_l: Option<u64>,
    pub candidate_u: u64,
    pub baseline_c0: u64,
    pub naive_baseline_bytes: u64,
    pub max_live_state_bytes: Option<u64>,
    pub rc_slot_count: u64,
    pub nonrc_slot_count: u64,
    pub rc_witness_state_id: Option<usize>,
    pub nonrc_witness_state_id: Option<usize>,
    pub relaxed_witness_state_id: Option<usize>,
    pub spilled_var_count: usize,
    pub stack_only_var_count: usize,
    pub suspend_state_count: usize,
    pub conflict_edge_count: usize,
    pub used_fallback: bool,
    pub fallback_reason: Option<String>,
    pub feasibility_verified: bool,
    pub witness_verified: bool,
    pub lower_bound_proof_engine: String,
    pub state: AsyncOptimalityState,
    pub packed_slots: Vec<AsyncPackedSlotWitness>,
}

impl AsyncOptimalityReceipt {
    pub(crate) fn evidence_json_value(&self) -> serde_json::Value {
        let slots: Vec<serde_json::Value> = self
            .packed_slots
            .iter()
            .map(|s| {
                serde_json::json!({
                    "var_name": s.var_name,
                    "slot_index": s.slot_index,
                    "offset_bytes": s.offset_bytes,
                    "size_bytes": s.size_bytes,
                    "align_bytes": s.align_bytes,
                    "is_rc": s.is_rc,
                    "live_states": s.live_states,
                })
            })
            .collect();
        serde_json::json!({
            "rc_slot_count": self.rc_slot_count,
            "nonrc_slot_count": self.nonrc_slot_count,
            "rc_witness_state_id": self.rc_witness_state_id,
            "nonrc_witness_state_id": self.nonrc_witness_state_id,
            "relaxed_witness_state_id": self.relaxed_witness_state_id,
            "spilled_var_count": self.spilled_var_count,
            "stack_only_var_count": self.stack_only_var_count,
            "suspend_state_count": self.suspend_state_count,
            "conflict_edge_count": self.conflict_edge_count,
            "packed_slots": slots,
        })
    }

    pub(crate) fn to_json_value(&self) -> serde_json::Value {
        serde_json::json!({
            "symbol": self.symbol,
            "file": self.file,
            "spec_id": self.spec_id,
            "spec_gate": self.spec_gate,
            "target_arch": self.target_arch,
            "search_space": self.search_space,
            "cost_model": self.cost_model,
            "unit": self.unit,
            "header_bytes": self.header_bytes,
            "alignment_bytes": self.alignment_bytes,
            "gc_partition_model": self.gc_partition_model,
            "ptrdata_bytes": self.ptrdata_bytes,
            "raw_lower_bound_l": self.raw_lower_bound_l,
            "raw_relaxed_lower_bound_l": self.raw_relaxed_lower_bound_l,
            "candidate_u": self.candidate_u,
            "baseline_c0": self.baseline_c0,
            "naive_baseline_bytes": self.naive_baseline_bytes,
            "max_live_state_bytes": self.max_live_state_bytes,
            "used_fallback": self.used_fallback,
            "fallback_reason": self.fallback_reason,
            "feasibility_verified": self.feasibility_verified,
            "witness_verified": self.witness_verified,
            "lower_bound_proof_engine": self.lower_bound_proof_engine,
            "state": self.state.to_json_value(),
            "async_frame_evidence": self.evidence_json_value(),
        })
    }

    /// Converts a verified async receipt into a 5-state `OptimalityObligationReceipt`.
    ///
    /// **FAIL CLOSED**: Any `AsyncOptimalityState::Contradiction` returns `Err(...)` so CLI
    /// auditing exits non-zero and NEVER clamps or emits `OptimalWithin`.
    pub(crate) fn to_obligation_receipt(
        &self,
        lean_theorem: Option<String>,
        lean_state: LeanReceiptState,
        unreachable_branches: u64,
    ) -> Result<OptimalityObligationReceipt, String> {
        let (lower_bound_l, state, lb_engine) = match &self.state {
            AsyncOptimalityState::Contradiction {
                raw_lower_bound_l,
                candidate_u,
                reason,
            } => {
                return Err(format!(
                    "async optimality contradiction on `{}` (raw_lower_bound_l={:?}, candidate_u={}): {}",
                    self.symbol, raw_lower_bound_l, candidate_u, reason
                ));
            }
            AsyncOptimalityState::OptimalWithin {
                epsilon_abs,
                epsilon_bps,
            } => (
                self.raw_lower_bound_l,
                OptimalityState::OptimalWithin {
                    epsilon_abs: *epsilon_abs,
                    epsilon_bps: *epsilon_bps,
                },
                self.lower_bound_proof_engine.clone(),
            ),
            AsyncOptimalityState::BoundedGap { gap_upper_bound } => (
                self.raw_lower_bound_l,
                OptimalityState::BoundedGap {
                    gap_upper_bound: *gap_upper_bound,
                },
                self.lower_bound_proof_engine.clone(),
            ),
            AsyncOptimalityState::Unknown { reason } => (
                None,
                OptimalityState::Unknown {
                    reason: reason.clone(),
                },
                PROOF_ENGINE_NONE.to_string(),
            ),
        };
        let mut baseline_cost = CostVector::default();
        baseline_cost.frame_bytes = Some(self.baseline_c0);
        baseline_cost.max_live_state_bytes = self.max_live_state_bytes;
        Ok(OptimalityObligationReceipt {
            symbol: self.symbol.clone(),
            file: self.file.clone(),
            calibration: CalibrationTuple {
                spec_id: self.spec_id.clone(),
                spec_gate: self.spec_gate.clone(),
                search_space: self.search_space.clone(),
                cost_model: self.cost_model.clone(),
                target_arch: self.target_arch.clone(),
            },
            primary_metric: self.unit.clone(),
            baseline_c0: self.baseline_c0,
            candidate_u: self.candidate_u,
            lower_bound_l,
            state,
            baseline_cost,
            candidate_cost: None,
            equiv_proof_engine: PROOF_ENGINE_NONE.into(),
            lower_bound_proof_engine: lb_engine,
            lean_theorem,
            lean_state,
            unreachable_branches: Some(unreachable_branches),
        })
    }
}

/// Independent fail-closed verifier checking feasibility of candidate layout `U` within
/// `[header_bytes .. candidate_u)` under the `rc_vs_non_rc_disjoint` partition model.
fn verify_layout_feasibility(
    candidate_u: u64,
    baseline_c0: u64,
    used_fallback: bool,
    w: &AsyncFrameLayoutWitness,
) -> Result<(), String> {
    if w.slot_bytes != ASYNC_SLOT_BYTES {
        return Err(format!(
            "invalid slot_bytes {} (expected {})",
            w.slot_bytes, ASYNC_SLOT_BYTES
        ));
    }
    if w.alignment_bytes == 0
        || !w.alignment_bytes.is_power_of_two()
        || w.alignment_bytes != ASYNC_FRAME_ALIGN_BYTES
    {
        return Err(format!(
            "invalid alignment_bytes {} (expected {})",
            w.alignment_bytes, ASYNC_FRAME_ALIGN_BYTES
        ));
    }
    if w.header_bytes != ASYNC_HEADER_BYTES || !w.header_bytes.is_multiple_of(w.alignment_bytes) {
        return Err(format!(
            "invalid header_bytes {} (expected {})",
            w.header_bytes, ASYNC_HEADER_BYTES
        ));
    }
    if candidate_u < w.header_bytes {
        return Err(format!(
            "candidate_u ({candidate_u}) < header_bytes ({})",
            w.header_bytes
        ));
    }
    if !candidate_u.is_multiple_of(w.alignment_bytes) {
        return Err(format!(
            "candidate_u ({candidate_u}) is not aligned to alignment_bytes ({})",
            w.alignment_bytes
        ));
    }
    if candidate_u > baseline_c0 {
        return Err(format!(
            "candidate_u ({candidate_u}) > baseline_c0 ({baseline_c0})"
        ));
    }
    let expected_ptrdata = w
        .header_bytes
        .checked_add(
            w.rc_slot_count
                .checked_mul(w.slot_bytes)
                .ok_or_else(|| "rc_slot_count byte overflow".to_string())?,
        )
        .ok_or_else(|| "ptrdata_bytes overflow".to_string())?;
    let expected_total = expected_ptrdata
        .checked_add(
            w.nonrc_slot_count
                .checked_mul(w.slot_bytes)
                .ok_or_else(|| "nonrc_slot_count byte overflow".to_string())?,
        )
        .ok_or_else(|| "total frame bytes overflow".to_string())?;
    if w.ptrdata_bytes != expected_ptrdata {
        return Err(format!(
            "ptrdata_bytes ({}) != header_bytes + rc_slot_count * slot_bytes ({expected_ptrdata})",
            w.ptrdata_bytes
        ));
    }
    if expected_total != candidate_u {
        return Err(format!(
            "header + RC + NonRC bytes ({expected_total}) != candidate_u ({candidate_u})"
        ));
    }

    // 1. Validate every packed slot: uniqueness, alignment, bounds, and RC vs NonRC partition.
    let mut slot_by_var: BTreeMap<&str, &AsyncPackedSlotWitness> = BTreeMap::new();
    for sl in &w.packed_slots {
        if slot_by_var.insert(sl.var_name.as_str(), sl).is_some() {
            return Err(format!("duplicate packed slot entry for `{}`", sl.var_name));
        }
        if sl.size_bytes != w.slot_bytes {
            return Err(format!(
                "slot `{}` size_bytes {} != {}",
                sl.var_name, sl.size_bytes, w.slot_bytes
            ));
        }
        if sl.align_bytes == 0
            || !sl.align_bytes.is_power_of_two()
            || sl.align_bytes < w.alignment_bytes
        {
            return Err(format!(
                "slot `{}` invalid align_bytes {}",
                sl.var_name, sl.align_bytes
            ));
        }
        if !sl.offset_bytes.is_multiple_of(sl.align_bytes) {
            return Err(format!(
                "slot `{}` offset_bytes {} not aligned to {}",
                sl.var_name, sl.offset_bytes, sl.align_bytes
            ));
        }
        let end_off = sl
            .offset_bytes
            .checked_add(sl.size_bytes)
            .ok_or_else(|| format!("slot `{}` offset overflow", sl.var_name))?;
        if sl.offset_bytes < w.header_bytes || end_off > candidate_u {
            return Err(format!(
                "slot `{}` [{}, {}) outside [header={}, candidate_u={})",
                sl.var_name, sl.offset_bytes, end_off, w.header_bytes, candidate_u
            ));
        }
        if sl.slot_index < ASYNC_HEADER_SLOTS
            || (sl.slot_index as u64).checked_mul(w.slot_bytes) != Some(sl.offset_bytes)
        {
            return Err(format!(
                "slot `{}` slot_index {} inconsistent with offset_bytes {}",
                sl.var_name, sl.slot_index, sl.offset_bytes
            ));
        }
        let expected_rc = w.rc_vars.contains(&sl.var_name);
        if sl.is_rc != expected_rc {
            return Err(format!(
                "slot `{}` is_rc={} disagrees with rc_vars membership ({expected_rc})",
                sl.var_name, sl.is_rc
            ));
        }
        if sl.is_rc {
            if end_off > w.ptrdata_bytes {
                return Err(format!(
                    "RC slot `{}` [{}, {}) exceeds RC partition ptrdata_bytes {}",
                    sl.var_name, sl.offset_bytes, end_off, w.ptrdata_bytes
                ));
            }
        } else if sl.offset_bytes < w.ptrdata_bytes {
            return Err(format!(
                "NonRC slot `{}` offset {} intrudes into RC partition [{}..{})",
                sl.var_name, sl.offset_bytes, w.header_bytes, w.ptrdata_bytes
            ));
        }
    }

    // 2. Verify bidirectional live-state consistency and zero byte-interval overlaps across all states.
    let mut expected_var_states: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (sid, live_vars) in w.live_at_state.iter().enumerate() {
        let mut seen_vars: BTreeSet<&str> = BTreeSet::new();
        let mut intervals: Vec<(u64, u64, &str)> = Vec::with_capacity(live_vars.len());
        for vname in live_vars {
            if !seen_vars.insert(vname.as_str()) {
                return Err(format!("duplicate live var `{vname}` in live_at_state[{sid}]"));
            }
            let Some(&sl) = slot_by_var.get(vname.as_str()) else {
                return Err(format!(
                    "live variable `{vname}` at state {sid} has no packed frame slot"
                ));
            };
            expected_var_states
                .entry(vname.as_str())
                .or_default()
                .push(sid);
            intervals.push((sl.offset_bytes, sl.offset_bytes + sl.size_bytes, vname.as_str()));
        }
        intervals.sort_by_key(|&(start, end, _)| (start, end));
        for pair in intervals.windows(2) {
            let (s0, e0, v0) = pair[0];
            let (s1, e1, v1) = pair[1];
            if e0 > s1 {
                return Err(format!(
                    "infeasible overlapping live slots at state {sid}: `{v0}` [{s0}, {e0}) overlaps `{v1}` [{s1}, {e1})"
                ));
            }
        }
    }
    for sl in &w.packed_slots {
        let mut claimed = sl.live_states.clone();
        claimed.sort_unstable();
        claimed.dedup();
        if claimed.len() != sl.live_states.len() {
            return Err(format!(
                "slot `{}` has duplicate entries in live_states",
                sl.var_name
            ));
        }
        let expected = expected_var_states
            .get(sl.var_name.as_str())
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        if claimed.as_slice() != expected {
            return Err(format!(
                "slot `{}` live_states {:?} disagrees with live_at_state {:?}",
                sl.var_name, claimed, expected
            ));
        }
    }

    // 3. In fallback mode, enforce strict total byte-disjointness across ALL slots (no sharing).
    if used_fallback {
        let mut all_intervals: Vec<(u64, u64, &str)> = w
            .packed_slots
            .iter()
            .map(|sl| (sl.offset_bytes, sl.offset_bytes + sl.size_bytes, sl.var_name.as_str()))
            .collect();
        all_intervals.sort_by_key(|&(start, end, _)| (start, end));
        for pair in all_intervals.windows(2) {
            let (s0, e0, v0) = pair[0];
            let (s1, e1, v1) = pair[1];
            if e0 > s1 {
                return Err(format!(
                    "infeasible fallback overlap: `{v0}` [{s0}, {e0}) overlaps `{v1}` [{s1}, {e1})"
                ));
            }
        }
    }

    // 4. Verify no Await state includes its own `bind_var`.
    for (&pstate, bname) in &w.await_state_bind_vars {
        let Some(live_vars) = w.live_at_state.get(pstate) else {
            return Err(format!(
                "await state {pstate} out of bounds for live_at_state (len {})",
                w.live_at_state.len()
            ));
        };
        if live_vars.iter().any(|v| v == bname) {
            return Err(format!(
                "await state {pstate} must not include its own bind_var `{bname}`"
            ));
        }
    }

    // 5. Verify Perceus `rc_mask` / `rc_mask_words` matches `{3} ∪ [4 .. 4 + rc_slot_count)`.
    let total_slots = candidate_u / w.slot_bytes;
    let rc_end_slot = (ASYNC_HEADER_SLOTS as u64) + w.rc_slot_count;
    let bit_is_set = |idx: usize| -> bool {
        if w.rc_mask_words.is_empty() {
            idx < 64 && ((w.rc_mask >> idx) & 1) != 0
        } else {
            w.rc_mask_words
                .get(idx >> 6)
                .is_some_and(|&word| ((word >> (idx & 63)) & 1) != 0)
        }
    };
    if !bit_is_set(3) {
        return Err("active_child_frame slot 3 missing from rc_mask".to_string());
    }
    for s in (ASYNC_HEADER_SLOTS as u64)..total_slots {
        let expected_rc = s < rc_end_slot;
        if bit_is_set(s as usize) != expected_rc {
            return Err(format!(
                "rc_mask bit mismatch at slot {s}: expected_rc={expected_rc}"
            ));
        }
    }
    Ok(())
}

fn verify_fallback_clique_proof(
    l_raw: u64,
    candidate_u: u64,
    w: &AsyncFrameLayoutWitness,
    indep: &IndependentFallbackLowerBoundProof,
) -> Result<(String, Option<usize>, Option<usize>), AsyncOptimalityState> {
    if indep.proof_engine.trim().is_empty() || indep.proof_engine == ASYNC_LB_ENGINE_NONE {
        return Err(AsyncOptimalityState::Unknown {
            reason: "fallback_independent_proof_missing_engine".to_string(),
        });
    }
    let slot_map: BTreeMap<&str, &AsyncPackedSlotWitness> = w
        .packed_slots
        .iter()
        .map(|s| (s.var_name.as_str(), s))
        .collect();
    let check_part = |vars: &[String], expect_rc: bool, label: &str| -> Result<usize, AsyncOptimalityState> {
        let mut seen = BTreeSet::new();
        for v in vars {
            let Some(&sl) = slot_map.get(v.as_str()) else {
                return Err(AsyncOptimalityState::Contradiction {
                    raw_lower_bound_l: Some(l_raw),
                    candidate_u,
                    reason: format!("independent fallback {label} witness var `{v}` not in packed_slots"),
                });
            };
            if sl.is_rc != expect_rc || !seen.insert(v.as_str()) {
                return Err(AsyncOptimalityState::Contradiction {
                    raw_lower_bound_l: Some(l_raw),
                    candidate_u,
                    reason: format!("independent fallback {label} witness var `{v}` duplicate or wrong partition"),
                });
            }
        }
        Ok(seen.len())
    };
    let rc_n = check_part(&indep.rc_clique_vars, true, "RC")?;
    let nonrc_n = check_part(&indep.nonrc_clique_vars, false, "NonRC")?;
    let verified_lb = w
        .header_bytes
        .saturating_add(((rc_n + nonrc_n) as u64).saturating_mul(w.slot_bytes));
    if verified_lb != l_raw {
        return Err(AsyncOptimalityState::Contradiction {
            raw_lower_bound_l: Some(l_raw),
            candidate_u,
            reason: format!(
                "independent fallback witness derives lower bound {verified_lb}, contradicting claimed raw_lower_bound_l {l_raw}"
            ),
        });
    }
    Ok((indep.proof_engine.clone(), indep.rc_witness_state_id, indep.nonrc_witness_state_id))
}

fn verify_exact_witness_lower_bound(
    l_raw: u64,
    candidate_u: u64,
    w: &AsyncFrameLayoutWitness,
    lb_engine: &str,
) -> Result<(usize, usize, Option<usize>), AsyncOptimalityState> {
    if lb_engine.trim().is_empty() || lb_engine == ASYNC_LB_ENGINE_NONE {
        return Err(AsyncOptimalityState::Unknown {
            reason: "missing_lower_bound_proof_engine".to_string(),
        });
    }
    let (Some(rc_w), Some(nonrc_w)) = (w.rc_witness_state_id, w.nonrc_witness_state_id) else {
        return Err(AsyncOptimalityState::Unknown {
            reason: "missing_lower_bound_witness".to_string(),
        });
    };
    let count_at = |sid: usize| -> Result<(u64, u64), AsyncOptimalityState> {
        let Some(live) = w.live_at_state.get(sid) else {
            return Err(AsyncOptimalityState::Contradiction {
                raw_lower_bound_l: Some(l_raw),
                candidate_u,
                reason: format!(
                    "lower-bound witness state {sid} out of bounds (suspend states = {})",
                    w.live_at_state.len()
                ),
            });
        };
        let mut rc_c = 0u64;
        let mut nonrc_c = 0u64;
        for v in live {
            if w.rc_vars.contains(v) {
                rc_c += 1;
            } else {
                nonrc_c += 1;
            }
        }
        Ok((rc_c, nonrc_c))
    };
    let (rc_clique, _) = count_at(rc_w)?;
    let (_, nonrc_clique) = count_at(nonrc_w)?;
    let verified_lb = w
        .header_bytes
        .saturating_add((rc_clique + nonrc_clique).saturating_mul(w.slot_bytes));
    if verified_lb != l_raw {
        return Err(AsyncOptimalityState::Contradiction {
            raw_lower_bound_l: Some(l_raw),
            candidate_u,
            reason: format!(
                "witness states (rc={rc_w} -> {rc_clique}, nonrc={nonrc_w} -> {nonrc_clique}) derive lower bound {verified_lb}, contradicting claimed raw_lower_bound_l {l_raw}"
            ),
        });
    }
    if let (Some(rel_w), Some(claimed_rel)) =
        (w.relaxed_witness_state_id, w.raw_relaxed_lower_bound_bytes)
    {
        let (r_rc, r_nonrc) = count_at(rel_w)?;
        let verified_rel = w
            .header_bytes
            .saturating_add((r_rc + r_nonrc).saturating_mul(w.slot_bytes));
        if verified_rel != claimed_rel || verified_rel > verified_lb {
            return Err(AsyncOptimalityState::Contradiction {
                raw_lower_bound_l: Some(l_raw),
                candidate_u,
                reason: format!(
                    "relaxed witness state {rel_w} derives {verified_rel}, inconsistent with claimed relaxed lower bound {claimed_rel} / partitioned {verified_lb}"
                ),
            });
        }
    }
    Ok((rc_w, nonrc_w, w.relaxed_witness_state_id))
}

/// Independent fail-closed verifier for async coroutine frame optimality receipts (Phase 4.3 D0).
///
/// Takes unclipped `(raw_lower_bound_l, candidate_u, baseline_c0, used_fallback, layout_witness)`
/// and independently checks:
/// 1. Feasibility of `U` (non-overlapping aligned slots in `[header_bytes..candidate_u)` under
///    the `rc_vs_non_rc_disjoint` partition model + `rc_mask` parity + await `bind_var` exclusion).
/// 2. Lower-bound consistency `L_raw <= U` — **NEVER clamps**; `L_raw > U` fails closed as
///    `AsyncOptimalityState::Contradiction`.
/// 3. Independent witness re-derivation & fallback gating — refuses to upgrade missing-witness or
///    unverified-fallback layouts to `OptimalWithin`.
#[allow(dead_code)]
pub(crate) fn verify_async_optimality_receipt(
    raw_lower_bound_l: Option<u64>,
    candidate_u: u64,
    baseline_c0: u64,
    used_fallback: bool,
    layout_witness: &AsyncFrameLayoutWitness,
) -> AsyncOptimalityReceipt {
    verify_async_optimality_receipt_with_options(
        raw_lower_bound_l,
        candidate_u,
        baseline_c0,
        used_fallback,
        layout_witness,
        &AsyncReceiptVerifyOptions::default(),
    )
}

/// Contextual version of [`verify_async_optimality_receipt`] binding calibration metadata,
/// spec-sufficiency pre-gate outcome, and optional independent fallback proof evidence.
pub(crate) fn verify_async_optimality_receipt_with_options(
    raw_lower_bound_l: Option<u64>,
    candidate_u: u64,
    baseline_c0: u64,
    used_fallback: bool,
    layout_witness: &AsyncFrameLayoutWitness,
    opts: &AsyncReceiptVerifyOptions<'_>,
) -> AsyncOptimalityReceipt {
    let mut receipt = AsyncOptimalityReceipt {
        symbol: opts.symbol.to_string(),
        file: opts.file.to_string(),
        spec_id: opts.spec_id.to_string(),
        spec_gate: opts.spec_gate.to_string(),
        target_arch: opts.target_arch.to_string(),
        search_space: ASYNC_SEARCH_SPACE.to_string(),
        cost_model: ASYNC_COST_MODEL.to_string(),
        unit: ASYNC_FRAME_UNIT.to_string(),
        header_bytes: layout_witness.header_bytes,
        alignment_bytes: layout_witness.alignment_bytes,
        gc_partition_model: ASYNC_GC_PARTITION_MODEL.to_string(),
        ptrdata_bytes: layout_witness.ptrdata_bytes,
        raw_lower_bound_l,
        raw_relaxed_lower_bound_l: layout_witness.raw_relaxed_lower_bound_bytes,
        candidate_u,
        baseline_c0,
        naive_baseline_bytes: layout_witness.naive_baseline_bytes,
        max_live_state_bytes: layout_witness.max_live_state_bytes,
        rc_slot_count: layout_witness.rc_slot_count,
        nonrc_slot_count: layout_witness.nonrc_slot_count,
        rc_witness_state_id: layout_witness.rc_witness_state_id,
        nonrc_witness_state_id: layout_witness.nonrc_witness_state_id,
        relaxed_witness_state_id: layout_witness.relaxed_witness_state_id,
        spilled_var_count: layout_witness.spilled_var_count,
        stack_only_var_count: layout_witness.stack_only_var_count,
        suspend_state_count: layout_witness.suspend_state_count,
        conflict_edge_count: layout_witness.conflict_edge_count,
        used_fallback,
        fallback_reason: layout_witness.fallback_reason.clone(),
        feasibility_verified: false,
        witness_verified: false,
        lower_bound_proof_engine: ASYNC_LB_ENGINE_NONE.to_string(),
        state: AsyncOptimalityState::Unknown {
            reason: "unverified".to_string(),
        },
        packed_slots: layout_witness.packed_slots.clone(),
    };

    // Step 1: Independent feasibility audit of candidate layout `U`.
    if let Err(reason) =
        verify_layout_feasibility(candidate_u, baseline_c0, used_fallback, layout_witness)
    {
        receipt.state = AsyncOptimalityState::Contradiction {
            raw_lower_bound_l,
            candidate_u,
            reason,
        };
        return receipt;
    }
    receipt.feasibility_verified = true;

    // Step 2: Unclipped raw lower-bound consistency check (`L_raw <= U`) — NEVER clamp!
    if let Some(l_raw) = raw_lower_bound_l {
        let bad_reason = if l_raw > candidate_u {
            Some(format!(
                "contradictory raw lower bound: raw_lower_bound_l ({l_raw}) > candidate_u ({candidate_u}); clamping is prohibited"
            ))
        } else if l_raw < layout_witness.header_bytes {
            Some(format!(
                "invalid raw_lower_bound_l ({l_raw}) < header_bytes ({})",
                layout_witness.header_bytes
            ))
        } else if !l_raw.is_multiple_of(layout_witness.alignment_bytes) {
            Some(format!(
                "invalid raw_lower_bound_l ({l_raw}) not aligned to alignment_bytes ({})",
                layout_witness.alignment_bytes
            ))
        } else {
            None
        };
        if let Some(reason) = bad_reason {
            receipt.state = AsyncOptimalityState::Contradiction {
                raw_lower_bound_l: Some(l_raw),
                candidate_u,
                reason,
            };
            return receipt;
        }
    }

    // Step 3: Spec sufficiency pre-gate.
    if !opts.spec_gate_passed {
        receipt.state = AsyncOptimalityState::Unknown {
            reason: opts.spec_gate_failure_reason.to_string(),
        };
        return receipt;
    }

    // Step 4: Missing lower-bound / fallback / independent witness verification.
    let Some(l_raw) = raw_lower_bound_l else {
        receipt.rc_witness_state_id = None;
        receipt.nonrc_witness_state_id = None;
        receipt.relaxed_witness_state_id = None;
        receipt.state = AsyncOptimalityState::Unknown {
            reason: if used_fallback {
                layout_witness
                    .fallback_reason
                    .clone()
                    .unwrap_or_else(|| "sequential_fallback_no_exact_lower_bound".to_string())
            } else {
                "missing_lower_bound_witness".to_string()
            },
        };
        return receipt;
    };

    let lb_engine = if used_fallback {
        let Some(indep) = opts.independent_fallback_proof else {
            receipt.rc_witness_state_id = None;
            receipt.nonrc_witness_state_id = None;
            receipt.relaxed_witness_state_id = None;
            receipt.state = AsyncOptimalityState::Unknown {
                reason: "fallback_without_independent_lower_bound_witness".to_string(),
            };
            return receipt;
        };
        match verify_fallback_clique_proof(l_raw, candidate_u, layout_witness, indep) {
            Ok((eng, rc_w, nonrc_w)) => {
                receipt.rc_witness_state_id = rc_w;
                receipt.nonrc_witness_state_id = nonrc_w;
                receipt.relaxed_witness_state_id = None;
                eng
            }
            Err(fail_state) => {
                receipt.rc_witness_state_id = indep.rc_witness_state_id;
                receipt.nonrc_witness_state_id = indep.nonrc_witness_state_id;
                receipt.relaxed_witness_state_id = None;
                receipt.state = fail_state;
                return receipt;
            }
        }
    } else {
        match verify_exact_witness_lower_bound(
            l_raw,
            candidate_u,
            layout_witness,
            opts.lower_bound_proof_engine,
        ) {
            Ok((rc_w, nonrc_w, rel_w)) => {
                receipt.rc_witness_state_id = Some(rc_w);
                receipt.nonrc_witness_state_id = Some(nonrc_w);
                receipt.relaxed_witness_state_id = rel_w;
                opts.lower_bound_proof_engine.to_string()
            }
            Err(fail_state) => {
                receipt.state = fail_state;
                return receipt;
            }
        }
    };

    // Step 5: Exact verified classification (strictly `L_raw <= U`).
    receipt.witness_verified = true;
    receipt.lower_bound_proof_engine = lb_engine;
    let gap = candidate_u - l_raw;
    receipt.state = if gap == 0 {
        AsyncOptimalityState::OptimalWithin {
            epsilon_abs: 0,
            epsilon_bps: 0,
        }
    } else {
        AsyncOptimalityState::BoundedGap {
            gap_upper_bound: gap,
        }
    };
    receipt
}

struct AsyncTypeTables {
    alias_bases: BTreeMap<String, TypeExpr>,
    record_names: BTreeSet<String>,
    enum_names: BTreeSet<String>,
    enum_tags: BTreeMap<String, i64>,
    fn_ret_tys: BTreeMap<String, Option<TypeExpr>>,
    layout_engine: LayoutEngine,
}

impl AsyncTypeTables {
    fn from_program(prog: &Program) -> Self {
        let mut alias_bases = BTreeMap::new();
        let mut record_names = BTreeSet::new();
        let mut enum_names = BTreeSet::new();
        let mut enum_tags = BTreeMap::new();
        let mut fn_ret_tys = BTreeMap::new();
        for item in &prog.items {
            match item {
                Item::TypeAlias(ta) => {
                    alias_bases.insert(ta.name.clone(), ta.base.clone());
                }
                Item::Record(r) => {
                    record_names.insert(r.name.clone());
                }
                Item::Enum(e) => {
                    enum_names.insert(e.name.clone());
                    for (idx, v) in e.variants.iter().enumerate() {
                        enum_tags.insert(format!("{}::{}", e.name, v.name), idx as i64);
                    }
                }
                Item::Fn(f) if !f.is_comptime => {
                    fn_ret_tys.insert(f.name.clone(), f.ret_ty.clone());
                }
                Item::ExternFn(ef) => {
                    fn_ret_tys.insert(ef.name.clone(), ef.ret_ty.clone());
                }
                _ => {}
            }
        }
        Self {
            alias_bases,
            record_names,
            enum_names,
            enum_tags,
            fn_ret_tys,
            layout_engine: LayoutEngine::from_program(prog),
        }
    }
}

/// Runs the strictly read-only Phase 4.1b optimality audit over a checked program.
pub(crate) fn run_optimality_audit(
    prog: &Program,
    report: &CheckReport,
    opts: &OptimalityAuditCliOptions,
) -> Result<OptimalityAuditOutput, String> {
    // Step 1: Spec Sufficiency Hard Pre-Gate (`--require-unique-or-spec`).
    let spec_audit = run_spec_audit(
        prog,
        Some(report),
        &SpecAuditOptions {
            target: opts.target.clone(),
            include_std: opts.include_std,
            include_tests: opts.include_tests,
            require_unique_or_spec: true,
            probe_degenerate: false,
        },
    );

    let proved_unique: BTreeSet<&str> = spec_audit
        .proved_unique_fns
        .iter()
        .map(|s| s.as_str())
        .collect();
    let mut failed_spec_gate: BTreeSet<&str> = BTreeSet::new();
    let mut failed_unsat_or_unreal: BTreeSet<&str> = BTreeSet::new();
    let mut unreachable_branch_counts: BTreeMap<&str, u64> = BTreeMap::new();
    for finding in &spec_audit.findings {
        match finding.kind {
            SpecAuditKind::UnsatPrecondition | SpecAuditKind::UnrealizablePostcondition => {
                failed_spec_gate.insert(finding.fn_name.as_str());
                failed_unsat_or_unreal.insert(finding.fn_name.as_str());
            }
            SpecAuditKind::NonUniqueResult
            | SpecAuditKind::UnderSpecifiedResult
            | SpecAuditKind::Unknown => {
                failed_spec_gate.insert(finding.fn_name.as_str());
            }
            SpecAuditKind::UnreachableBranch => {
                *unreachable_branch_counts
                    .entry(finding.fn_name.as_str())
                    .or_insert(0) += 1;
            }
            SpecAuditKind::RedundantClause | SpecAuditKind::DegenerateAllowed => {}
        }
    }

    let spec_cone_ids = collect_spec_cone_ids(prog, opts.include_std);
    let (_, lean_statuses) = taut_verify::collect_program_lean_receipt_statuses(
        prog,
        Some(report),
        opts.include_std,
        opts.include_tests,
    );
    let mut lean_by_fn: BTreeMap<String, (LeanReceiptState, Option<String>)> = BTreeMap::new();
    for st in lean_statuses {
        lean_by_fn.insert(st.fn_name, (st.state, st.theorem));
    }

    // Step 2: Lower read-only SSA MIR & prepare lazy AsyncCfg type tables.
    let hints = report.mir.to_mir_hints();
    let mir_prog = taut_mir::lower_program_to_ssa_mir(prog, &hints);
    let mir_fns: BTreeMap<&str, &MirFunction> = mir_prog
        .functions
        .iter()
        .map(|mf| (mf.name.as_str(), mf))
        .collect();
    let has_any_async = prog.items.iter().any(|item| match item {
        Item::Fn(f) => f.is_async,
        Item::Impl(imp) => imp.methods.iter().any(|m| m.is_async),
        _ => false,
    });
    let async_tables = has_any_async.then(|| AsyncTypeTables::from_program(prog));

    // Step 3: Collect candidate functions (free `fn` and `impl` methods) in deterministic order.
    let mut candidates: Vec<(String, &FnDecl)> = Vec::new();
    for item in &prog.items {
        match item {
            Item::Fn(f) => {
                if !should_skip_fn(prog, f, opts.include_std, opts.include_tests) {
                    candidates.push((f.name.clone(), f));
                }
            }
            Item::Impl(imp) => {
                let tn = imp.target_ty.display_name();
                for m in &imp.methods {
                    if !should_skip_fn(prog, m, opts.include_std, opts.include_tests) {
                        candidates.push((format!("{}::{}", tn, m.name), m));
                    }
                }
            }
            _ => {}
        }
    }

    let mut obligations: Vec<OptimalityObligationReceipt> = Vec::new();
    let mut async_receipts: Vec<AsyncOptimalityReceipt> = Vec::new();
    for (sym, f) in candidates {
        let file = display_file(prog, f.span.file_id);
        let (lean_state, lean_theorem) = lean_by_fn
            .get(&sym)
            .cloned()
            .unwrap_or((LeanReceiptState::NotGenerated, None));
        let unreach = *unreachable_branch_counts.get(sym.as_str()).unwrap_or(&0);

        if f.is_async {
            let spec_gate_passed = !failed_unsat_or_unreal.contains(sym.as_str());
            let (spec_gate, spec_id) = if !spec_gate_passed {
                (
                    SPEC_GATE_INSUFFICIENT.to_string(),
                    spec_cone_ids
                        .get(&sym)
                        .cloned()
                        .unwrap_or_else(|| canonical_fn_body_sha256(f)),
                )
            } else if !f.ensures.is_empty() || lean_state == LeanReceiptState::Verified {
                (
                    SPEC_GATE_BEHAVIORAL_CONTRACT.to_string(),
                    spec_cone_ids
                        .get(&sym)
                        .cloned()
                        .unwrap_or_else(|| canonical_fn_body_sha256(f)),
                )
            } else {
                (
                    SPEC_GATE_SEMANTIC_EQUIV_BODY.to_string(),
                    format!("semantic_equiv:{}", canonical_fn_body_sha256(f)),
                )
            };

            if !f.type_params.is_empty() {
                let receipt = AsyncOptimalityReceipt {
                    symbol: sym.clone(),
                    file: file.clone(),
                    spec_id: spec_id.clone(),
                    spec_gate: spec_gate.clone(),
                    target_arch: opts.target_arch.clone(),
                    search_space: ASYNC_SEARCH_SPACE.to_string(),
                    cost_model: ASYNC_COST_MODEL.to_string(),
                    unit: ASYNC_FRAME_UNIT.to_string(),
                    header_bytes: ASYNC_HEADER_BYTES,
                    alignment_bytes: ASYNC_FRAME_ALIGN_BYTES,
                    gc_partition_model: ASYNC_GC_PARTITION_MODEL.to_string(),
                    ptrdata_bytes: ASYNC_HEADER_BYTES,
                    raw_lower_bound_l: None,
                    raw_relaxed_lower_bound_l: None,
                    candidate_u: ASYNC_HEADER_BYTES,
                    baseline_c0: ASYNC_HEADER_BYTES,
                    naive_baseline_bytes: ASYNC_HEADER_BYTES,
                    max_live_state_bytes: None,
                    rc_slot_count: 0,
                    nonrc_slot_count: 0,
                    rc_witness_state_id: None,
                    nonrc_witness_state_id: None,
                    relaxed_witness_state_id: None,
                    spilled_var_count: 0,
                    stack_only_var_count: 0,
                    suspend_state_count: 0,
                    conflict_edge_count: 0,
                    used_fallback: false,
                    fallback_reason: None,
                    feasibility_verified: false,
                    witness_verified: false,
                    lower_bound_proof_engine: PROOF_ENGINE_NONE.to_string(),
                    state: AsyncOptimalityState::Unknown {
                        reason: "generic_async_fn_unmonomorphized".to_string(),
                    },
                    packed_slots: Vec::new(),
                };
                obligations.push(receipt.to_obligation_receipt(lean_theorem, lean_state, unreach)?);
                async_receipts.push(receipt);
                continue;
            }

            let Some(ref tables) = async_tables else {
                continue;
            };
            // Run the exact production lowering CFG + `optimize_async_frame` pipeline and extract
            // its real layout & liveness witness (ZERO disconnected recomputation, ZERO clamping!).
            let cfg = build_async_cfg_preempt_all_loops(
                f,
                &tables.alias_bases,
                &tables.record_names,
                &tables.enum_names,
                &tables.enum_tags,
                &tables.fn_ret_tys,
                Some(&tables.layout_engine),
                report.verified_hir(),
            );
            let witness = extract_async_frame_witness(&cfg);
            let receipt = verify_async_optimality_receipt_with_options(
                witness.raw_lower_bound_bytes,
                witness.candidate_u_bytes,
                witness.candidate_u_bytes, // read-only audit of current production layout: C0 == U
                witness.used_fallback,
                &witness,
                &AsyncReceiptVerifyOptions {
                    symbol: &sym,
                    file: &file,
                    spec_id: &spec_id,
                    spec_gate: &spec_gate,
                    target_arch: &opts.target_arch,
                    spec_gate_passed,
                    spec_gate_failure_reason: REASON_SPEC_PRE_GATE_FAILED,
                    lower_bound_proof_engine: PROOF_ENGINE_L0_KERNEL,
                    independent_fallback_proof: None,
                },
            );
            obligations.push(receipt.to_obligation_receipt(lean_theorem, lean_state, unreach)?);
            async_receipts.push(receipt);
            continue;
        }

        // Synchronous functions: audit pure functions and any function with explicit contracts / `@verify.unique_result`.
        let fn_sum = report.mir.fn_summaries.get(&sym);
        let is_pure = f.is_pure || fn_sum.is_some_and(|s| s.is_pure);
        if !is_pure && f.ensures.is_empty() && !has_unique_result_attr(&f.attrs) {
            continue;
        }

        let verified_no_heap = fn_sum.is_some_and(|s| s.is_no_heap_alloc)
            || f.attrs.iter().any(|a| a.name == "mem.no_heap");
        let baseline_cost = extract_pure_mir_cost(mir_fns.get(sym.as_str()).copied(), verified_no_heap);
        let spec_id = spec_cone_ids
            .get(&sym)
            .cloned()
            .unwrap_or_else(|| canonical_fn_body_sha256(f));

        let spec_gate = if !f.ensures.is_empty()
            && !failed_spec_gate.contains(sym.as_str())
            && proved_unique.contains(sym.as_str())
        {
            SPEC_GATE_UNIQUE_RESULT
        } else if !f.ensures.is_empty()
            && !failed_spec_gate.contains(sym.as_str())
            && lean_state == LeanReceiptState::Verified
        {
            SPEC_GATE_BEHAVIORAL_CONTRACT
        } else {
            SPEC_GATE_INSUFFICIENT
        };

        let (baseline_c0, lower_bound_l, state, lb_engine) =
            if spec_gate == SPEC_GATE_INSUFFICIENT {
                (
                    baseline_cost.heap_alloc_count.unwrap_or(0),
                    None,
                    OptimalityState::Unknown {
                        reason: REASON_SPEC_PRE_GATE_FAILED.to_string(),
                    },
                    PROOF_ENGINE_NONE.to_string(),
                )
            } else {
                match baseline_cost.heap_alloc_count {
                    Some(0) => (
                        0,
                        Some(0),
                        OptimalityState::OptimalWithin {
                            epsilon_abs: 0,
                            epsilon_bps: 0,
                        },
                        PROOF_ENGINE_L0_KERNEL.to_string(),
                    ),
                    Some(n) => (
                        n,
                        Some(0),
                        OptimalityState::BoundedGap { gap_upper_bound: n },
                        PROOF_ENGINE_L0_KERNEL.to_string(),
                    ),
                    None => (
                        0,
                        None,
                        OptimalityState::Unknown {
                            reason: "outside_modeled_mir_subset".to_string(),
                        },
                        PROOF_ENGINE_NONE.to_string(),
                    ),
                }
            };

        obligations.push(OptimalityObligationReceipt {
            symbol: sym,
            file,
            calibration: CalibrationTuple {
                spec_id,
                spec_gate: spec_gate.to_string(),
                search_space: "frontend_ir:heap_alloc_v1".into(),
                cost_model: "cost-v1:heap_alloc_count".into(),
                target_arch: opts.target_arch.clone(),
            },
            primary_metric: "heap_alloc_count".into(),
            baseline_c0,
            candidate_u: baseline_c0,
            lower_bound_l,
            state,
            baseline_cost,
            candidate_cost: None,
            equiv_proof_engine: PROOF_ENGINE_NONE.into(),
            lower_bound_proof_engine: lb_engine,
            lean_theorem,
            lean_state,
            unreachable_branches: Some(unreach),
        });
    }

    let section = OptimalityAuditSection::new(true, obligations);
    validate_optimality_section(&section)?;
    Ok(OptimalityAuditOutput {
        section,
        spec_audit,
        async_receipts,
    })
}

/// Renders a clean, non-conflating (`D-53`) 5-state human-readable table for `--audit-optimality`.
pub(crate) fn render_optimality_table(target: &str, output: &OptimalityAuditOutput) -> String {
    let section = &output.section;
    let async_by_sym: BTreeMap<&str, &AsyncOptimalityReceipt> = output
        .async_receipts
        .iter()
        .map(|r| (r.symbol.as_str(), r))
        .collect();
    let mut out = String::new();
    out.push_str(&format!(
        "=== Read-Only Optimality Audit (`{}`) [schema v{}, read_only={}] ===\n",
        target, section.schema_version, section.read_only_audit
    ));
    out.push_str(&format!(
        "  5-state counts (D-53 non-mixed): optimal_within={}, proven_improvement={}, bounded_gap={}, locally_irreducible={}, unknown={}\n",
        section.state_counts.optimal_within,
        section.state_counts.proven_improvement,
        section.state_counts.bounded_gap,
        section.state_counts.locally_irreducible,
        section.state_counts.unknown
    ));
    if section.obligations.is_empty() {
        out.push_str("  (no eligible pure or async functions audited)\n");
        return out;
    }
    out.push_str(&format!(
        "  {:<32} {:<20} {:<16} {:>6} {:>6} {:>6}  {}\n",
        "Symbol", "State", "Metric", "C0", "U", "L", "SpecGate / Detail"
    ));
    for o in &section.obligations {
        let l_str = o
            .lower_bound_l
            .map(|v| v.to_string())
            .unwrap_or_else(|| "-".into());
        let mut detail = format!("gate={}", o.calibration.spec_gate);
        match &o.state {
            OptimalityState::OptimalWithin { epsilon_abs, .. } => {
                detail.push_str(&format!(" (eps={})", epsilon_abs));
            }
            OptimalityState::ProvenImprovement {
                proven_savings,
                remaining_gap_upper_bound,
            } => {
                detail.push_str(&format!(
                    " (saved={}, gap<={})",
                    proven_savings, remaining_gap_upper_bound
                ));
            }
            OptimalityState::BoundedGap { gap_upper_bound } => {
                detail.push_str(&format!(" (gap<={})", gap_upper_bound));
            }
            OptimalityState::LocallyIrreducible {
                neighborhood,
                gap_upper_bound,
            } => {
                detail.push_str(&format!(" (nbhd={}, gap<={})", neighborhood, gap_upper_bound));
            }
            OptimalityState::Unknown { reason } => {
                detail.push_str(&format!(" (reason={})", reason));
            }
        }
        if let Some(&ar) = async_by_sym.get(o.symbol.as_str()) {
            detail.push_str(&format!(
                " [hdr={}B align={}B rc/nonrc={}/{} fallback={} witness_verified={}]",
                ar.header_bytes,
                ar.alignment_bytes,
                ar.rc_slot_count,
                ar.nonrc_slot_count,
                ar.used_fallback,
                ar.witness_verified
            ));
        }
        if let Some(ub) = o.unreachable_branches
            && ub > 0
        {
            detail.push_str(&format!(" [W0463 dead_branches={}]", ub));
        }
        if let Some(ao) = o.baseline_cost.atomic_fence_ops
            && ao > 0
        {
            detail.push_str(&format!(" [read-only atomic_ops={}]", ao));
        }
        out.push_str(&format!(
            "  {:<32} {:<20} {:<16} {:>6} {:>6} {:>6}  {}\n",
            o.symbol,
            o.state.tag_name(),
            o.primary_metric,
            o.baseline_c0,
            o.candidate_u,
            l_str,
            detail
        ));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use taut_lower::async_frame_opt::ASYNC_FALLBACK_REASON_STATE_LIMIT;

    fn witness_for_async_fn(src: &str, fn_name: &str) -> AsyncFrameLayoutWitness {
        let mut prog = taut_syntax::parse(src).expect("parse async test");
        taut_syntax::assign_node_ids(&mut prog);
        let tables = AsyncTypeTables::from_program(&prog);
        let f = prog
            .items
            .iter()
            .find_map(|it| match it {
                Item::Fn(decl) if decl.name == fn_name => Some(decl),
                _ => None,
            })
            .expect("target async fn");
        let cfg = build_async_cfg_preempt_all_loops(
            f,
            &tables.alias_bases,
            &tables.record_names,
            &tables.enum_names,
            &tables.enum_tags,
            &tables.fn_ret_tys,
            Some(&tables.layout_engine),
            None,
        );
        extract_async_frame_witness(&cfg)
    }

    #[test]
    fn d0_negative_control_l_raw_40_vs_u_32_fails_closed_never_optimal_within() {
        // Exact `evidence/bound-negative.smt2` scenario on a real U=32 async coroutine witness:
        // Sound `L_raw = 32` -> `OptimalWithin(0)`, contradictory `L_raw = 40` -> `Contradiction` + Err!
        let w = witness_for_async_fn("pub async fn empty_async() Int { 42 }\n", "empty_async");
        assert_eq!(w.candidate_u_bytes, 32);
        assert_eq!(w.raw_lower_bound_bytes, Some(32));

        let ok_rec = verify_async_optimality_receipt(Some(32), 32, 32, false, &w);
        assert!(ok_rec.feasibility_verified);
        assert!(ok_rec.witness_verified);
        assert_eq!(ok_rec.raw_lower_bound_l, Some(32));
        assert_eq!(ok_rec.candidate_u, 32);
        assert_eq!(
            ok_rec.state,
            AsyncOptimalityState::OptimalWithin {
                epsilon_abs: 0,
                epsilon_bps: 0,
            }
        );
        ok_rec
            .to_obligation_receipt(None, LeanReceiptState::NotGenerated, 0)
            .expect("sound L=32 vs U=32 must convert cleanly");

        let bad_rec = verify_async_optimality_receipt(Some(40), 32, 32, false, &w);
        assert!(bad_rec.feasibility_verified);
        assert!(!bad_rec.witness_verified);
        assert_eq!(
            bad_rec.raw_lower_bound_l,
            Some(40),
            "raw_lower_bound_l must NEVER be clipped to 32!"
        );
        assert_eq!(bad_rec.candidate_u, 32);
        assert_eq!(bad_rec.lower_bound_proof_engine, PROOF_ENGINE_NONE);
        match &bad_rec.state {
            AsyncOptimalityState::Contradiction {
                raw_lower_bound_l,
                candidate_u,
                reason,
            } => {
                assert_eq!(*raw_lower_bound_l, Some(40));
                assert_eq!(*candidate_u, 32);
                assert!(reason.contains("40") && reason.contains("32"), "reason={reason}");
            }
            other => panic!("expected Contradiction for L_raw=40 vs U=32, got {other:?}"),
        }
        assert_ne!(ok_rec.to_json_value(), bad_rec.to_json_value());
        let err = bad_rec
            .to_obligation_receipt(None, LeanReceiptState::NotGenerated, 0)
            .expect_err("Contradiction MUST fail closed in CLI obligation conversion");
        assert!(err.contains("contradiction"), "err={err}");
    }

    #[test]
    fn d0_negative_control_infeasible_overlapping_and_partition_violating_u_rejected() {
        let src = r#"
pub async fn step(x Int) Int { x + 1 }
pub async fn two_live(a Int, b Text) Int {
    let r = step(a).await
    r + a + len(b)
}
"#;
        let base_w = witness_for_async_fn(src, "two_live");
        assert_eq!(base_w.candidate_u_bytes, 48); // 32B header + 1 RC (`b`) + 1 NonRC (`a`)
        let ok = verify_async_optimality_receipt(
            base_w.raw_lower_bound_bytes,
            base_w.candidate_u_bytes,
            base_w.candidate_u_bytes,
            false,
            &base_w,
        );
        assert!(ok.feasibility_verified && ok.witness_verified);

        // 1. Overlapping slots: force both `a` and `b` to offset 32 (plus adjust partition).
        let mut overlap_w = base_w.clone();
        for sl in &mut overlap_w.packed_slots {
            sl.slot_index = 4;
            sl.offset_bytes = 32;
        }
        let ov_rec = verify_async_optimality_receipt(Some(48), 48, 48, false, &overlap_w);
        assert!(!ov_rec.feasibility_verified);
        assert!(!ov_rec.witness_verified);
        assert!(matches!(ov_rec.state, AsyncOptimalityState::Contradiction { .. }));

        // 2. Two NonRC live vars colliding on the same NonRC slot offset!
        let src_nonrc = r#"
pub async fn step(x Int) Int { x + 1 }
pub async fn two_ints(a Int, b Int) Int {
    let r = step(a).await
    r + a + b
}
"#;
        let mut int_w = witness_for_async_fn(src_nonrc, "two_ints");
        assert_eq!(int_w.candidate_u_bytes, 48);
        for sl in &mut int_w.packed_slots {
            sl.slot_index = 4;
            sl.offset_bytes = 32;
        }
        let int_ov = verify_async_optimality_receipt(Some(48), 48, 48, false, &int_w);
        assert!(!int_ov.feasibility_verified);
        match &int_ov.state {
            AsyncOptimalityState::Contradiction { reason, .. } => {
                assert!(reason.contains("overlapping live slots"), "reason={reason}");
            }
            other => panic!("expected overlapping-slot Contradiction, got {other:?}"),
        }

        // 3. Out-of-bounds slot (inside header) & misaligned offset rejected!
        let mut hdr_w = base_w.clone();
        hdr_w.packed_slots[0].slot_index = 3;
        hdr_w.packed_slots[0].offset_bytes = 24;
        let hdr_rec = verify_async_optimality_receipt(Some(48), 48, 48, false, &hdr_w);
        assert!(!hdr_rec.feasibility_verified);
        assert!(matches!(hdr_rec.state, AsyncOptimalityState::Contradiction { .. }));

        // 4. RC/NonRC partition swap rejected!
        let mut swap_w = base_w.clone();
        for sl in &mut swap_w.packed_slots {
            if sl.is_rc {
                sl.slot_index = 5;
                sl.offset_bytes = 40;
            } else {
                sl.slot_index = 4;
                sl.offset_bytes = 32;
            }
        }
        let swap_rec = verify_async_optimality_receipt(Some(48), 48, 48, false, &swap_w);
        assert!(!swap_rec.feasibility_verified);
        assert!(matches!(swap_rec.state, AsyncOptimalityState::Contradiction { .. }));
    }

    #[test]
    fn d0_negative_control_missing_witness_and_unverified_fallback_emit_unknown_never_optimal() {
        let src = r#"
pub async fn step(x Int) Int { x + 1 }
pub async fn single_var(a Int) Int {
    let r = step(a).await
    r + a
}
"#;
        let base_w = witness_for_async_fn(src, "single_var");
        assert_eq!(base_w.candidate_u_bytes, 40);

        // 1. Missing raw_lower_bound_l -> Unknown (never OptimalWithin).
        let no_lb = verify_async_optimality_receipt(None, 40, 40, false, &base_w);
        assert!(no_lb.feasibility_verified);
        assert!(!no_lb.witness_verified);
        assert_eq!(no_lb.lower_bound_proof_engine, PROOF_ENGINE_NONE);
        assert!(matches!(no_lb.state, AsyncOptimalityState::Unknown { .. }));

        // 2. Claimed L=40 == U=40 but missing witness state IDs -> Unknown (never OptimalWithin).
        let mut no_wit_w = base_w.clone();
        no_wit_w.rc_witness_state_id = None;
        no_wit_w.nonrc_witness_state_id = None;
        let no_wit = verify_async_optimality_receipt(Some(40), 40, 40, false, &no_wit_w);
        assert!(no_wit.feasibility_verified);
        assert!(!no_wit.witness_verified);
        assert!(matches!(no_wit.state, AsyncOptimalityState::Unknown { .. }));

        // 3. Production fallback without independent proof -> Unknown (both with None and smuggled Some(40)).
        let mut fb_w = base_w.clone();
        fb_w.used_fallback = true;
        fb_w.fallback_reason = Some(ASYNC_FALLBACK_REASON_STATE_LIMIT.to_string());
        fb_w.raw_lower_bound_bytes = None;
        fb_w.raw_relaxed_lower_bound_bytes = None;
        fb_w.rc_witness_state_id = None;
        fb_w.nonrc_witness_state_id = None;
        fb_w.relaxed_witness_state_id = None;

        let fb_none = verify_async_optimality_receipt(None, 40, 40, true, &fb_w);
        assert!(fb_none.used_fallback);
        assert!(fb_none.feasibility_verified);
        assert!(!fb_none.witness_verified);
        assert!(matches!(fb_none.state, AsyncOptimalityState::Unknown { .. }));

        let fb_smuggle = verify_async_optimality_receipt(Some(40), 40, 40, true, &fb_w);
        assert!(fb_smuggle.used_fallback);
        assert!(!fb_smuggle.witness_verified);
        assert!(
            matches!(fb_smuggle.state, AsyncOptimalityState::Unknown { .. }),
            "fallback without independent proof MUST NOT upgrade to OptimalWithin: {:?}",
            fb_smuggle.state
        );

        // 4. Fallback with contradictory L_raw=48 > U=40 -> STILL Contradiction!
        let fb_contra = verify_async_optimality_receipt(Some(48), 40, 40, true, &fb_w);
        assert!(matches!(fb_contra.state, AsyncOptimalityState::Contradiction { .. }));

        // 5. Fallback WITH valid independent proof proving L_raw == U -> allowed to certify OptimalWithin
        //    while explicitly recording `used_fallback: true` and `witness_verified: true`.
        let indep = IndependentFallbackLowerBoundProof {
            proof_engine: "z3_qf_bv".to_string(),
            rc_clique_vars: vec![],
            nonrc_clique_vars: vec!["a".to_string()],
            rc_witness_state_id: Some(0),
            nonrc_witness_state_id: Some(0),
        };
        let fb_proved = verify_async_optimality_receipt_with_options(
            Some(40),
            40,
            40,
            true,
            &fb_w,
            &AsyncReceiptVerifyOptions {
                independent_fallback_proof: Some(&indep),
                ..AsyncReceiptVerifyOptions::default()
            },
        );
        assert!(fb_proved.used_fallback);
        assert!(fb_proved.witness_verified);
        assert_eq!(fb_proved.lower_bound_proof_engine, "z3_qf_bv");
        assert_eq!(
            fb_proved.state,
            AsyncOptimalityState::OptimalWithin {
                epsilon_abs: 0,
                epsilon_bps: 0,
            }
        );
    }

    #[test]
    fn d0_positive_control_odd_cycle_bounded_gap_and_receipt_json_calibration_schema() {
        let src = r#"
pub async fn leaf_step(x Int) Int { x + 1 }
pub async fn odd_cycle_c5(seed Int, branch Int) Int {
    let v0 = seed + 1
    let v1 = seed + 2
    let v2 = seed + 3
    let v3 = seed + 4
    let v4 = seed + 5
    if branch == 0 {
        let r = leaf_step(v0).await
        r + v0 + v1
    } else if branch == 1 {
        let r = leaf_step(v1).await
        r + v1 + v2
    } else if branch == 2 {
        let r = leaf_step(v2).await
        r + v2 + v3
    } else if branch == 3 {
        let r = leaf_step(v3).await
        r + v3 + v4
    } else {
        let r = leaf_step(v4).await
        r + v4 + v0
    }
}
"#;
        let w = witness_for_async_fn(src, "odd_cycle_c5");
        let rec = verify_async_optimality_receipt(
            w.raw_lower_bound_bytes,
            w.candidate_u_bytes,
            w.candidate_u_bytes,
            w.used_fallback,
            &w,
        );
        assert!(rec.feasibility_verified && rec.witness_verified);
        assert_eq!(rec.raw_lower_bound_l, Some(48));
        assert_eq!(rec.candidate_u, 56);
        assert_eq!(
            rec.state,
            AsyncOptimalityState::BoundedGap { gap_upper_bound: 8 }
        );
        let j = rec.to_json_value();
        for key in [
            "raw_lower_bound_l",
            "candidate_u",
            "baseline_c0",
            "header_bytes",
            "unit",
            "alignment_bytes",
            "gc_partition_model",
            "search_space",
            "used_fallback",
            "witness_verified",
            "lower_bound_proof_engine",
            "state",
        ] {
            assert!(j.get(key).is_some(), "missing required JSON receipt key `{key}`: {j}");
        }
        assert_eq!(j["header_bytes"], 32);
        assert_eq!(j["unit"], "frame_bytes");
        assert_eq!(j["alignment_bytes"], 8);
        assert_eq!(j["gc_partition_model"], "rc_vs_non_rc_disjoint");
        assert_eq!(j["search_space"], "coro_frame:static_rc_mask_partition");
        assert_eq!(j["used_fallback"], false);
        assert_eq!(j["witness_verified"], true);
        assert_eq!(j["lower_bound_proof_engine"], "l0_kernel");
        assert_eq!(j["state"]["state"], "bounded_gap");
        assert_eq!(j["state"]["gap_upper_bound"], 8);
    }

    #[test]
    fn d0_negative_control_forged_witness_mask_bind_var_and_fallback_proof_rejected() {
        let src = r#"
pub async fn step(x Int) Int { x + 1 }
pub async fn one_rc_one_int(s Text, n Int) Int {
    let r = step(n).await
    r + n + len(s)
}
"#;
        let base_w = witness_for_async_fn(src, "one_rc_one_int");
        assert_eq!(base_w.candidate_u_bytes, 48);

        // 1. Forged witness: claim L_raw = 40 when witness states prove 48 (or out-of-bounds state).
        let wrong_lb = verify_async_optimality_receipt(Some(40), 48, 48, false, &base_w);
        assert!(matches!(wrong_lb.state, AsyncOptimalityState::Contradiction { .. }));
        assert!(!wrong_lb.witness_verified);

        let mut oob_w = base_w.clone();
        oob_w.rc_witness_state_id = Some(99);
        let oob_rec = verify_async_optimality_receipt(Some(48), 48, 48, false, &oob_w);
        assert!(matches!(oob_rec.state, AsyncOptimalityState::Contradiction { .. }));

        // 2. Missing packed slot for a live variable -> infeasible U (Contradiction).
        let mut missing_slot_w = base_w.clone();
        missing_slot_w.packed_slots.pop();
        let miss_rec = verify_async_optimality_receipt(Some(48), 48, 48, false, &missing_slot_w);
        assert!(!miss_rec.feasibility_verified);
        assert!(matches!(miss_rec.state, AsyncOptimalityState::Contradiction { .. }));

        // 3. Tampered rc_mask (clearing bit 3 or RC slot 4) -> infeasible U (Contradiction).
        let mut bad_mask_w = base_w.clone();
        bad_mask_w.rc_mask &= !(1u64 << 4);
        let mask_rec = verify_async_optimality_receipt(Some(48), 48, 48, false, &bad_mask_w);
        assert!(!mask_rec.feasibility_verified);
        assert!(matches!(mask_rec.state, AsyncOptimalityState::Contradiction { .. }));

        // 4. U > C0 upper clamping violation -> infeasible U (Contradiction).
        let gt_c0 = verify_async_optimality_receipt(Some(48), 48, 40, false, &base_w);
        assert!(!gt_c0.feasibility_verified);
        assert!(matches!(gt_c0.state, AsyncOptimalityState::Contradiction { .. }));

        // 5. Forged independent fallback proof putting NonRC var into `rc_clique_vars` -> Contradiction.
        let mut fb_w = base_w.clone();
        fb_w.used_fallback = true;
        fb_w.raw_lower_bound_bytes = None;
        let bad_indep = IndependentFallbackLowerBoundProof {
            proof_engine: "z3_qf_bv".to_string(),
            rc_clique_vars: vec!["n".to_string()], // `n` is Int (NonRC), not RC!
            nonrc_clique_vars: vec!["s".to_string()],
            rc_witness_state_id: Some(0),
            nonrc_witness_state_id: Some(0),
        };
        let bad_fb = verify_async_optimality_receipt_with_options(
            Some(48),
            48,
            48,
            true,
            &fb_w,
            &AsyncReceiptVerifyOptions {
                independent_fallback_proof: Some(&bad_indep),
                ..AsyncReceiptVerifyOptions::default()
            },
        );
        assert!(!bad_fb.witness_verified);
        assert!(matches!(bad_fb.state, AsyncOptimalityState::Contradiction { .. }));
    }
}
