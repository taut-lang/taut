//! Phase 4.0/4.1 · Unified Orthogonal `CostVector`, Calibration Tuple, and Five-State
//! Provable Optimality Certificates (`OptimalityAuditSection`).
//!
//! Zero external dependencies beyond `serde` (100% `wasm32-unknown-unknown` compatible).
//!
//! ## Frozen Mathematical Laws (Phase 4.0 §1.1)
//! 1. **Two-Sided Clamping Law**: `lower_bound_l <= OPT <= candidate_u <= baseline_c0` for every
//!    non-`Unknown` optimality certificate.
//! 2. **Calibration Tuple Binding**: Every certificate binds `(spec_id, spec_gate, search_space,
//!    cost_model, target_arch)`; uncalibrated optimality claims are rejected fail-closed.
//! 3. **Spec Sufficiency Hard Pre-Gate**: Whenever `calibration.spec_gate == "insufficient"`,
//!    `state` MUST be `OptimalityState::Unknown { .. }` (structurally preventing under-specified
//!    degenerate pseudo-optimizations such as `return 1` on `ring_batch_take`).
//! 4. **Non-Mixing (`D-53`)**: The 5 state buckets in `OptimalityStateCounts` are strictly
//!    separate and never conflated with correctness `verdict` or across proof engines.
//! 5. **Sync Safety Guardrail**: `CostVector::atomic_fence_ops` is strictly read-only observation
//!    and MUST NEVER drive automatic atomic memory-order weakening or fence removal.

use crate::diag::LeanReceiptState;
use serde::{Deserialize, Serialize};

pub const OPTIMALITY_AUDIT_SCHEMA_VERSION: u32 = 1;

pub const SPEC_GATE_UNIQUE_RESULT: &str = "unique_result";
pub const SPEC_GATE_BEHAVIORAL_CONTRACT: &str = "behavioral_contract";
pub const SPEC_GATE_SEMANTIC_EQUIV_BODY: &str = "semantic_equiv_body";
pub const SPEC_GATE_INSUFFICIENT: &str = "insufficient";

pub const PROOF_ENGINE_LEAN4_KERNEL: &str = "lean4_kernel";
pub const PROOF_ENGINE_TAUT_LEAN_CERT: &str = "taut_lean_cert";
pub const PROOF_ENGINE_Z3_QF_BV: &str = "z3_qf_bv";
pub const PROOF_ENGINE_L0_KERNEL: &str = "l0_kernel";
pub const PROOF_ENGINE_NONE: &str = "none";

pub const REASON_SPEC_PRE_GATE_FAILED: &str = "spec_sufficiency_pre_gate_failed";

fn is_valid_spec_gate(gate: &str) -> bool {
    matches!(
        gate,
        SPEC_GATE_UNIQUE_RESULT
            | SPEC_GATE_BEHAVIORAL_CONTRACT
            | SPEC_GATE_SEMANTIC_EQUIV_BODY
            | SPEC_GATE_INSUFFICIENT
    )
}

fn is_valid_proof_engine(engine: &str) -> bool {
    matches!(
        engine,
        PROOF_ENGINE_LEAN4_KERNEL
            | PROOF_ENGINE_TAUT_LEAN_CERT
            | PROOF_ENGINE_Z3_QF_BV
            | PROOF_ENGINE_L0_KERNEL
            | PROOF_ENGINE_NONE
    )
}

/// Immutable calibration tuple `(Spec, SearchSpace, CostModel, TargetArch)` anchoring every
/// optimality claim (Phase 4.0 §1.1.2 & §1.3).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CalibrationTuple {
    /// Links to `SpecSurfaceEntry::spec_cone_sha256` (or `semantic_equiv:<digest>`).
    pub spec_id: String,
    /// Spec sufficiency pre-gate result:
    /// `"unique_result" | "behavioral_contract" | "semantic_equiv_body" | "insufficient"`.
    pub spec_gate: String,
    /// Search-space identifier (e.g. `"coro_frame:static_rc_mask_partition"`,
    /// `"frontend_ir:heap_alloc_v1"`, `"aarch64_alu_branchless"`, `"internal_cc:ctx_perm_v1"`).
    pub search_space: String,
    /// Cost-model version and primary objective key (e.g. `"cost-v1:frame_bytes"`,
    /// `"cost-v1:active_instructions"`, `"cost-v1:heap_alloc_count"`).
    pub cost_model: String,
    /// Target architecture triple/name (reuses `VerificationReceipt.target`, e.g. `"aarch64-macos"`).
    pub target_arch: String,
}

/// Orthogonal scalar cost vector (Phase 4.0 §1.2).
///
/// Missing metrics MUST remain `None` — NEVER fabricate `Some(0)` for an unmeasured dimension!
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct CostVector {
    /// Active target machine instructions (excluding alignment `nop`s).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub instructions: Option<u64>,
    /// Alignment padding `nop` instructions emitted in `.text`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub nop_pad_insns: Option<u64>,
    /// Register-to-register `MOV` instructions.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reg_moves: Option<u64>,
    /// Stack spill reloads / coroutine frame slot loads.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub stack_loads: Option<u64>,
    /// Stack spill saves / coroutine frame slot stores.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub stack_stores: Option<u64>,
    /// Native stack frame or stackless coroutine frame total payload bytes (header + alignment).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub frame_bytes: Option<u64>,
    /// Static upper bound / per-call-path heap allocation count (`@mem.no_heap` proves `Some(0)`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub heap_alloc_count: Option<u64>,
    /// Static upper bound / per-call-path heap allocation bytes.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub heap_alloc_bytes: Option<u64>,
    /// Static count of Perceus `rc_inc` / `rc_dec` / `ensure_unique` (CoW) operations.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rc_cow_ops: Option<u64>,
    /// **STRICTLY READ-ONLY OBSERVATION**: atomic RMW/CAS/Load-Acq/Store-Rel and explicit
    /// memory barriers (`dmb`/`fence`). Per Phase 4.0 §1.1.5 Sync Safety Guardrail, this metric
    /// MUST NEVER drive automatic atomic memory-order weakening or fence elimination based on
    /// bounded SC/DPOR model checking.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub atomic_fence_ops: Option<u64>,
    /// Maximum simultaneously live state bytes across coroutine suspension points.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_live_state_bytes: Option<u64>,
    /// Target machine `.text` bytes.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub text_bytes: Option<u64>,
    /// Parallel DAG total work `W`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub work_ops: Option<u64>,
    /// Parallel DAG critical-path span `D` (or worst-case sequential latency cycles).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub critical_path_span: Option<u64>,
    /// Maximum relative online scheduling regret upper bound in basis points (`bps`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub scheduling_regret_bps: Option<u64>,
}

impl CostVector {
    /// Looks up the exact scalar value for a canonical `CostVector` field name, if measured.
    pub fn metric_value(&self, metric: &str) -> Option<u64> {
        match metric {
            "instructions" => self.instructions,
            "nop_pad_insns" => self.nop_pad_insns,
            "reg_moves" => self.reg_moves,
            "stack_loads" => self.stack_loads,
            "stack_stores" => self.stack_stores,
            "frame_bytes" => self.frame_bytes,
            "heap_alloc_count" => self.heap_alloc_count,
            "heap_alloc_bytes" => self.heap_alloc_bytes,
            "rc_cow_ops" => self.rc_cow_ops,
            "atomic_fence_ops" => self.atomic_fence_ops,
            "max_live_state_bytes" => self.max_live_state_bytes,
            "text_bytes" => self.text_bytes,
            "work_ops" => self.work_ops,
            "critical_path_span" => self.critical_path_span,
            "scheduling_regret_bps" => self.scheduling_regret_bps,
            _ => None,
        }
    }
}

/// Strictly five-state provable optimality classification (frozen in Phase 4.0 §1.3).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "state", rename_all = "snake_case")]
pub enum OptimalityState {
    /// Proved `candidate_u - lower_bound_l <= epsilon_abs` (`epsilon_abs == 0` is exact optimum).
    OptimalWithin {
        epsilon_abs: u64,
        epsilon_bps: u64,
    },
    /// Constructed a strictly better, equivalence-proved candidate `candidate_u < baseline_c0`
    /// with `proven_savings == baseline_c0 - candidate_u` and
    /// `remaining_gap_upper_bound == candidate_u - lower_bound_l`.
    ProvenImprovement {
        proven_savings: u64,
        remaining_gap_upper_bound: u64,
    },
    /// No strictly better candidate yet (`candidate_u == baseline_c0`); only the theoretical gap
    /// upper bound `candidate_u - lower_bound_l` is known. NEVER label `C0 > L` as "waste"!
    BoundedGap {
        gap_upper_bound: u64,
    },
    /// Proved locally irreducible within `neighborhood`, while global lower bound `L <= U`.
    LocallyIrreducible {
        neighborhood: String,
        gap_upper_bound: u64,
    },
    /// Fail-closed: insufficient specification, solver fuel/timeout, or outside modeled subset.
    Unknown {
        reason: String,
    },
}

impl OptimalityState {
    pub fn tag_name(&self) -> &'static str {
        match self {
            Self::OptimalWithin { .. } => "optimal_within",
            Self::ProvenImprovement { .. } => "proven_improvement",
            Self::BoundedGap { .. } => "bounded_gap",
            Self::LocallyIrreducible { .. } => "locally_irreducible",
            Self::Unknown { .. } => "unknown",
        }
    }
}

/// Five strictly independent, non-mixed optimality state buckets (`D-53` non-conflation).
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct OptimalityStateCounts {
    pub optimal_within: usize,
    pub proven_improvement: usize,
    pub bounded_gap: usize,
    pub locally_irreducible: usize,
    pub unknown: usize,
}

impl OptimalityStateCounts {
    pub fn increment(&mut self, state: &OptimalityState) {
        match state {
            OptimalityState::OptimalWithin { .. } => self.optimal_within += 1,
            OptimalityState::ProvenImprovement { .. } => self.proven_improvement += 1,
            OptimalityState::BoundedGap { .. } => self.bounded_gap += 1,
            OptimalityState::LocallyIrreducible { .. } => self.locally_irreducible += 1,
            OptimalityState::Unknown { .. } => self.unknown += 1,
        }
    }

    pub fn from_obligations(obligations: &[OptimalityObligationReceipt]) -> Self {
        let mut counts = Self::default();
        for o in obligations {
            counts.increment(&o.state);
        }
        counts
    }

    pub fn total(&self) -> usize {
        self.optimal_within
            + self.proven_improvement
            + self.bounded_gap
            + self.locally_irreducible
            + self.unknown
    }
}

/// Single provable optimality obligation receipt obeying `L <= OPT <= U <= C0`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OptimalityObligationReceipt {
    pub symbol: String,
    pub file: String,
    pub calibration: CalibrationTuple,
    pub primary_metric: String,
    pub baseline_c0: u64,
    pub candidate_u: u64,
    /// Proven lower bound `L`. `None` is ONLY permitted when `state` is `OptimalityState::Unknown`.
    pub lower_bound_l: Option<u64>,
    pub state: OptimalityState,
    pub baseline_cost: CostVector,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub candidate_cost: Option<CostVector>,
    /// Equivalence proof engine (`lean4_kernel | taut_lean_cert | z3_qf_bv | l0_kernel | none`).
    pub equiv_proof_engine: String,
    /// Lower-bound proof engine (`lean4_kernel | taut_lean_cert | z3_qf_bv | l0_kernel | none`).
    pub lower_bound_proof_engine: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lean_theorem: Option<String>,
    pub lean_state: LeanReceiptState,
    /// Optional read-only count of provably unreachable branches observed by `--audit-specs` (`W0463`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub unreachable_branches: Option<u64>,
}

/// Read-only optimality audit section attached to `VerificationReceipt.optimality`
/// (strictly isolated from correctness `verdict` per `D-53`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OptimalityAuditSection {
    pub schema_version: u32,
    pub read_only_audit: bool,
    pub state_counts: OptimalityStateCounts,
    pub obligations: Vec<OptimalityObligationReceipt>,
}

impl Default for OptimalityAuditSection {
    fn default() -> Self {
        Self {
            schema_version: OPTIMALITY_AUDIT_SCHEMA_VERSION,
            read_only_audit: true,
            state_counts: OptimalityStateCounts::default(),
            obligations: Vec::new(),
        }
    }
}

impl OptimalityAuditSection {
    pub fn new(read_only_audit: bool, obligations: Vec<OptimalityObligationReceipt>) -> Self {
        let state_counts = OptimalityStateCounts::from_obligations(&obligations);
        Self {
            schema_version: OPTIMALITY_AUDIT_SCHEMA_VERSION,
            read_only_audit,
            state_counts,
            obligations,
        }
    }
}

/// Fail-closed mathematical clamping and anti-theatre validator for a single
/// [`OptimalityObligationReceipt`].
pub fn validate_obligation(obl: &OptimalityObligationReceipt) -> Result<(), String> {
    if obl.symbol.trim().is_empty() {
        return Err("optimality obligation has empty `symbol`".into());
    }
    if obl.primary_metric.trim().is_empty() {
        return Err(format!(
            "optimality obligation `{}` has empty `primary_metric`",
            obl.symbol
        ));
    }
    if obl.calibration.spec_id.trim().is_empty()
        || obl.calibration.search_space.trim().is_empty()
        || obl.calibration.cost_model.trim().is_empty()
        || obl.calibration.target_arch.trim().is_empty()
    {
        return Err(format!(
            "optimality obligation `{}` has incomplete CalibrationTuple (all fields must be non-empty)",
            obl.symbol
        ));
    }
    if !is_valid_spec_gate(&obl.calibration.spec_gate) {
        return Err(format!(
            "optimality obligation `{}` has invalid calibration.spec_gate `{}`",
            obl.symbol, obl.calibration.spec_gate
        ));
    }
    if !is_valid_proof_engine(&obl.equiv_proof_engine) {
        return Err(format!(
            "optimality obligation `{}` has invalid equiv_proof_engine `{}`",
            obl.symbol, obl.equiv_proof_engine
        ));
    }
    if !is_valid_proof_engine(&obl.lower_bound_proof_engine) {
        return Err(format!(
            "optimality obligation `{}` has invalid lower_bound_proof_engine `{}`",
            obl.symbol, obl.lower_bound_proof_engine
        ));
    }

    // Check baseline/candidate cost vector agreement when primary_metric maps to a CostVector field.
    if let Some(v) = obl.baseline_cost.metric_value(&obl.primary_metric)
        && v != obl.baseline_c0
    {
        return Err(format!(
            "optimality obligation `{}` baseline_cost.{} ({}) != baseline_c0 ({})",
            obl.symbol, obl.primary_metric, v, obl.baseline_c0
        ));
    }
    if let Some(ref cc) = obl.candidate_cost
        && let Some(v) = cc.metric_value(&obl.primary_metric)
        && v != obl.candidate_u
    {
        return Err(format!(
            "optimality obligation `{}` candidate_cost.{} ({}) != candidate_u ({})",
            obl.symbol, obl.primary_metric, v, obl.candidate_u
        ));
    }

    // Rule 5: Spec Sufficiency Pre-Gate hard lock.
    if obl.calibration.spec_gate == SPEC_GATE_INSUFFICIENT
        && !matches!(obl.state, OptimalityState::Unknown { .. })
    {
        return Err(format!(
            "optimality obligation `{}` has spec_gate=`insufficient` but non-unknown state `{}` (fail-closed anti-theatre violation)",
            obl.symbol,
            obl.state.tag_name()
        ));
    }

    // Two-sided upper clamping holds unconditionally (`U <= C0`), even for Unknown.
    if obl.candidate_u > obl.baseline_c0 {
        return Err(format!(
            "optimality clamping violation on `{}`: candidate_u ({}) > baseline_c0 ({})",
            obl.symbol, obl.candidate_u, obl.baseline_c0
        ));
    }

    match &obl.state {
        OptimalityState::Unknown { reason } => {
            if reason.trim().is_empty() {
                return Err(format!(
                    "optimality obligation `{}` in `unknown` state must provide a non-empty `reason`",
                    obl.symbol
                ));
            }
            if let Some(l) = obl.lower_bound_l
                && l > obl.candidate_u
            {
                return Err(format!(
                    "optimality clamping violation on `{}`: lower_bound_l ({}) > candidate_u ({})",
                    obl.symbol, l, obl.candidate_u
                ));
            }
            Ok(())
        }
        other => {
            // Rule 1: Every non-Unknown state MUST carry a proven `lower_bound_l` with `L <= U <= C0`.
            let Some(l) = obl.lower_bound_l else {
                return Err(format!(
                    "optimality clamping violation on `{}`: non-unknown state `{}` requires `lower_bound_l` to be `Some`",
                    obl.symbol,
                    other.tag_name()
                ));
            };
            if l > obl.candidate_u {
                return Err(format!(
                    "optimality clamping violation on `{}`: lower_bound_l ({}) > candidate_u ({})",
                    obl.symbol, l, obl.candidate_u
                ));
            }
            if obl.lower_bound_proof_engine == PROOF_ENGINE_NONE {
                return Err(format!(
                    "optimality obligation `{}` in state `{}` cannot have lower_bound_proof_engine=`none`",
                    obl.symbol,
                    other.tag_name()
                ));
            }
            if obl.candidate_u < obl.baseline_c0 && obl.equiv_proof_engine == PROOF_ENGINE_NONE {
                return Err(format!(
                    "optimality obligation `{}` claims candidate_u ({}) < baseline_c0 ({}) without an equivalence proof (equiv_proof_engine=`none`)",
                    obl.symbol, obl.candidate_u, obl.baseline_c0
                ));
            }

            let actual_gap = obl.candidate_u - l;
            match other {
                OptimalityState::OptimalWithin { epsilon_abs, .. } => {
                    // Rule 2: `U - L <= epsilon_abs` and `spec_gate != "insufficient"`.
                    if actual_gap > *epsilon_abs {
                        return Err(format!(
                            "optimality clamping violation on `{}`: OptimalWithin claims epsilon_abs={} but candidate_u - lower_bound_l = {} - {} = {}",
                            obl.symbol, epsilon_abs, obl.candidate_u, l, actual_gap
                        ));
                    }
                }
                OptimalityState::ProvenImprovement {
                    proven_savings,
                    remaining_gap_upper_bound,
                } => {
                    // Rule 3: `U < C0`, exact `proven_savings`, exact `remaining_gap_upper_bound`,
                    // and `equiv_proof_engine != "none"`.
                    if obl.candidate_u >= obl.baseline_c0 {
                        return Err(format!(
                            "optimality violation on `{}`: ProvenImprovement requires candidate_u ({}) < baseline_c0 ({})",
                            obl.symbol, obl.candidate_u, obl.baseline_c0
                        ));
                    }
                    let expected_savings = obl.baseline_c0 - obl.candidate_u;
                    if *proven_savings != expected_savings {
                        return Err(format!(
                            "optimality violation on `{}`: ProvenImprovement proven_savings ({}) != baseline_c0 - candidate_u ({})",
                            obl.symbol, proven_savings, expected_savings
                        ));
                    }
                    if *remaining_gap_upper_bound != actual_gap {
                        return Err(format!(
                            "optimality violation on `{}`: ProvenImprovement remaining_gap_upper_bound ({}) != candidate_u - lower_bound_l ({})",
                            obl.symbol, remaining_gap_upper_bound, actual_gap
                        ));
                    }
                    if obl.equiv_proof_engine == PROOF_ENGINE_NONE {
                        return Err(format!(
                            "optimality violation on `{}`: ProvenImprovement requires equiv_proof_engine != `none`",
                            obl.symbol
                        ));
                    }
                }
                OptimalityState::BoundedGap { gap_upper_bound } => {
                    // Rule 4: `U == C0` and `gap_upper_bound == U - L`.
                    if obl.candidate_u != obl.baseline_c0 {
                        return Err(format!(
                            "optimality violation on `{}`: BoundedGap requires candidate_u ({}) == baseline_c0 ({})",
                            obl.symbol, obl.candidate_u, obl.baseline_c0
                        ));
                    }
                    if *gap_upper_bound != actual_gap {
                        return Err(format!(
                            "optimality violation on `{}`: BoundedGap gap_upper_bound ({}) != candidate_u - lower_bound_l ({})",
                            obl.symbol, gap_upper_bound, actual_gap
                        ));
                    }
                }
                OptimalityState::LocallyIrreducible {
                    neighborhood,
                    gap_upper_bound,
                } => {
                    if neighborhood.trim().is_empty() {
                        return Err(format!(
                            "optimality violation on `{}`: LocallyIrreducible requires non-empty `neighborhood`",
                            obl.symbol
                        ));
                    }
                    if *gap_upper_bound != actual_gap {
                        return Err(format!(
                            "optimality violation on `{}`: LocallyIrreducible gap_upper_bound ({}) != candidate_u - lower_bound_l ({})",
                            obl.symbol, gap_upper_bound, actual_gap
                        ));
                    }
                }
                OptimalityState::Unknown { .. } => unreachable!(),
            }
            Ok(())
        }
    }
}

/// Fail-closed validator for a complete [`OptimalityAuditSection`].
pub fn validate_optimality_section(section: &OptimalityAuditSection) -> Result<(), String> {
    if section.schema_version != OPTIMALITY_AUDIT_SCHEMA_VERSION {
        return Err(format!(
            "unsupported optimality section schema_version {} (expected {})",
            section.schema_version, OPTIMALITY_AUDIT_SCHEMA_VERSION
        ));
    }
    for (idx, obl) in section.obligations.iter().enumerate() {
        validate_obligation(obl).map_err(|e| format!("obligation[{}]: {}", idx, e))?;
    }
    // Rule 6: `state_counts` MUST match the exact tally of `obligations`.
    let expected = OptimalityStateCounts::from_obligations(&section.obligations);
    if section.state_counts != expected {
        return Err(format!(
            "optimality state_counts mismatch: recorded {:?} != actual tally {:?}",
            section.state_counts, expected
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_calibration(spec_gate: &str) -> CalibrationTuple {
        CalibrationTuple {
            spec_id: "a".repeat(64),
            spec_gate: spec_gate.to_string(),
            search_space: "aarch64_alu_branchless".into(),
            cost_model: "cost-v1:instructions".into(),
            target_arch: "aarch64-macos".into(),
        }
    }

    fn base_obligation(
        symbol: &str,
        spec_gate: &str,
        c0: u64,
        u: u64,
        l: Option<u64>,
        state: OptimalityState,
    ) -> OptimalityObligationReceipt {
        let mut baseline_cost = CostVector::default();
        baseline_cost.instructions = Some(c0);
        let candidate_cost = if u < c0 {
            let mut cc = CostVector::default();
            cc.instructions = Some(u);
            Some(cc)
        } else {
            None
        };
        OptimalityObligationReceipt {
            symbol: symbol.into(),
            file: "rt_core.taut".into(),
            calibration: sample_calibration(spec_gate),
            primary_metric: "instructions".into(),
            baseline_c0: c0,
            candidate_u: u,
            lower_bound_l: l,
            state,
            baseline_cost,
            candidate_cost,
            equiv_proof_engine: if u < c0 {
                PROOF_ENGINE_Z3_QF_BV.into()
            } else {
                PROOF_ENGINE_NONE.into()
            },
            lower_bound_proof_engine: if l.is_some() {
                PROOF_ENGINE_L0_KERNEL.into()
            } else {
                PROOF_ENGINE_NONE.into()
            },
            lean_theorem: None,
            lean_state: LeanReceiptState::NotGenerated,
            unreachable_branches: None,
        }
    }

    #[test]
    fn valid_five_state_section_round_trips_and_validates() {
        let obligations = vec![
            base_obligation(
                "arena_align_up",
                SPEC_GATE_UNIQUE_RESULT,
                40,
                3,
                Some(3),
                OptimalityState::OptimalWithin {
                    epsilon_abs: 0,
                    epsilon_bps: 0,
                },
            ),
            base_obligation(
                "ring_batch_take",
                SPEC_GATE_UNIQUE_RESULT,
                22,
                15,
                Some(10),
                OptimalityState::ProvenImprovement {
                    proven_savings: 7,
                    remaining_gap_upper_bound: 5,
                },
            ),
            base_obligation(
                "chan_select_slot",
                SPEC_GATE_UNIQUE_RESULT,
                5,
                5,
                Some(4),
                OptimalityState::BoundedGap { gap_upper_bound: 1 },
            ),
            base_obligation(
                "sysmon_action",
                SPEC_GATE_BEHAVIORAL_CONTRACT,
                15,
                15,
                Some(11),
                OptimalityState::LocallyIrreducible {
                    neighborhood: "peephole_r2".into(),
                    gap_upper_bound: 4,
                },
            ),
            base_obligation(
                "weak_under_specified",
                SPEC_GATE_INSUFFICIENT,
                12,
                12,
                None,
                OptimalityState::Unknown {
                    reason: REASON_SPEC_PRE_GATE_FAILED.into(),
                },
            ),
        ];
        let sec = OptimalityAuditSection::new(true, obligations);
        validate_optimality_section(&sec).expect("all 5 valid states must pass");
        assert_eq!(sec.state_counts.optimal_within, 1);
        assert_eq!(sec.state_counts.proven_improvement, 1);
        assert_eq!(sec.state_counts.bounded_gap, 1);
        assert_eq!(sec.state_counts.locally_irreducible, 1);
        assert_eq!(sec.state_counts.unknown, 1);
        assert_eq!(sec.state_counts.total(), 5);

        let json = serde_json::to_string_pretty(&sec).expect("serialize");
        // Missing CostVector fields must NOT be faked as 0 in JSON.
        assert!(!json.contains("\"atomic_fence_ops\": 0"));
        assert!(!json.contains("\"reg_moves\": 0"));
        let decoded: OptimalityAuditSection = serde_json::from_str(&json).expect("deserialize");
        assert_eq!(decoded, sec);
        validate_optimality_section(&decoded).expect("round-tripped section must validate");
    }

    #[test]
    fn anti_theatre_rejects_inverted_lower_bound_gt_candidate() {
        let bad = base_obligation(
            "bad_clamp",
            SPEC_GATE_UNIQUE_RESULT,
            20,
            10,
            Some(12), // L > U!
            OptimalityState::OptimalWithin {
                epsilon_abs: 0,
                epsilon_bps: 0,
            },
        );
        let err = validate_obligation(&bad).unwrap_err();
        assert!(err.contains("lower_bound_l (12) > candidate_u (10)"), "err={err}");
    }

    #[test]
    fn anti_theatre_rejects_candidate_gt_baseline() {
        let bad = base_obligation(
            "regression",
            SPEC_GATE_UNIQUE_RESULT,
            10,
            12, // U > C0!
            Some(5),
            OptimalityState::BoundedGap { gap_upper_bound: 7 },
        );
        let err = validate_obligation(&bad).unwrap_err();
        assert!(err.contains("candidate_u (12) > baseline_c0 (10)"), "err={err}");
    }

    #[test]
    fn anti_theatre_rejects_fake_optimal_within_exceeding_epsilon() {
        let bad = base_obligation(
            "fake_opt",
            SPEC_GATE_UNIQUE_RESULT,
            20,
            15,
            Some(10), // gap = 5 > epsilon_abs = 2!
            OptimalityState::OptimalWithin {
                epsilon_abs: 2,
                epsilon_bps: 2000,
            },
        );
        let err = validate_obligation(&bad).unwrap_err();
        assert!(err.contains("OptimalWithin claims epsilon_abs=2"), "err={err}");
    }

    #[test]
    fn anti_theatre_rejects_proven_improvement_without_equiv_proof() {
        let mut bad = base_obligation(
            "unproved_improv",
            SPEC_GATE_UNIQUE_RESULT,
            22,
            15,
            Some(10),
            OptimalityState::ProvenImprovement {
                proven_savings: 7,
                remaining_gap_upper_bound: 5,
            },
        );
        bad.equiv_proof_engine = PROOF_ENGINE_NONE.into();
        let err = validate_obligation(&bad).unwrap_err();
        assert!(err.contains("equiv_proof_engine=`none`"), "err={err}");
    }

    #[test]
    fn anti_theatre_rejects_proven_improvement_with_wrong_savings_or_no_improvement() {
        let bad_no_improv = base_obligation(
            "flat",
            SPEC_GATE_UNIQUE_RESULT,
            15,
            15,
            Some(10),
            OptimalityState::ProvenImprovement {
                proven_savings: 0,
                remaining_gap_upper_bound: 5,
            },
        );
        assert!(validate_obligation(&bad_no_improv).is_err());

        let bad_savings = base_obligation(
            "inflated",
            SPEC_GATE_UNIQUE_RESULT,
            22,
            15,
            Some(10),
            OptimalityState::ProvenImprovement {
                proven_savings: 99,
                remaining_gap_upper_bound: 5,
            },
        );
        assert!(validate_obligation(&bad_savings).is_err());
    }

    #[test]
    fn anti_theatre_rejects_insufficient_spec_gate_with_non_unknown_state() {
        // Simulates degenerate `return 1` pseudo-optimization under an under-specified contract.
        let bad = base_obligation(
            "ring_batch_take_return_1",
            SPEC_GATE_INSUFFICIENT,
            22,
            2,
            Some(2),
            OptimalityState::OptimalWithin {
                epsilon_abs: 0,
                epsilon_bps: 0,
            },
        );
        let err = validate_obligation(&bad).unwrap_err();
        assert!(err.contains("spec_gate=`insufficient`"), "err={err}");
    }

    #[test]
    fn anti_theatre_rejects_bounded_gap_mismatch_and_missing_lower_bound() {
        let bad_gap = base_obligation(
            "bad_gap",
            SPEC_GATE_UNIQUE_RESULT,
            10,
            10,
            Some(4),
            OptimalityState::BoundedGap { gap_upper_bound: 99 },
        );
        assert!(validate_obligation(&bad_gap).is_err());

        let bad_none_l = base_obligation(
            "missing_l",
            SPEC_GATE_UNIQUE_RESULT,
            10,
            10,
            None,
            OptimalityState::BoundedGap { gap_upper_bound: 0 },
        );
        assert!(validate_obligation(&bad_none_l).is_err());
    }

    #[test]
    fn anti_theatre_rejects_mismatched_state_counts() {
        let obl = base_obligation(
            "weak_fn",
            SPEC_GATE_INSUFFICIENT,
            10,
            10,
            None,
            OptimalityState::Unknown {
                reason: REASON_SPEC_PRE_GATE_FAILED.into(),
            },
        );
        let mut sec = OptimalityAuditSection::new(true, vec![obl]);
        sec.state_counts.optimal_within = 1;
        sec.state_counts.unknown = 0;
        let err = validate_optimality_section(&sec).unwrap_err();
        assert!(err.contains("state_counts mismatch"), "err={err}");
    }
}
