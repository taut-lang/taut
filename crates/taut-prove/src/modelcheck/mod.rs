use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;
use std::path::Path;
use taut_syntax::*;

/// Explicit 4-state verification verdict (ADR-0004):
/// callers can always distinguish exhaustive bounded exploration, unbounded inductive proof,
/// concrete counterexample refutation, and fail-closed `Unknown` (resource cap / unsupported expr).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ModelCheckVerdict {
    ExhaustiveInModel,
    InductivelyProved,
    CounterexampleFound,
    Unknown,
}

impl ModelCheckVerdict {
    pub fn as_str(self) -> &'static str {
        match self {
            ModelCheckVerdict::ExhaustiveInModel => "ExhaustiveInModel",
            ModelCheckVerdict::InductivelyProved => "InductivelyProved",
            ModelCheckVerdict::CounterexampleFound => "CounterexampleFound",
            ModelCheckVerdict::Unknown => "Unknown",
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ModelCheckCaseResult {
    pub protocol: String,
    pub case_name: String,
    pub expect_violation: bool,
    pub passed: bool,
    pub verdict: ModelCheckVerdict,
    pub states_explored: usize,
    #[serde(default)]
    pub transitions_explored: usize,
    #[serde(default)]
    pub max_depth_reached: usize,
    #[serde(default)]
    pub dedup_hits: usize,
    #[serde(default)]
    pub deadlock_states: usize,
    pub violated_invariant: Option<String>,
    #[serde(default)]
    pub expected_invariant: Option<String>,
    #[serde(default)]
    pub fault_traversed: Option<bool>,
    #[serde(default)]
    pub reason: Option<String>,
    #[serde(default)]
    pub diagnostic_span: Option<Span>,
    pub counterexample_trace: Vec<String>,
    #[serde(default)]
    pub counterexample_events: Vec<String>,
    #[serde(default)]
    pub counterexample_cycle_events: Vec<String>,
    #[serde(default)]
    pub counterexample_states: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ModelCheckSuiteReport {
    pub ok: bool,
    pub cases: Vec<ModelCheckCaseResult>,
}

/// Structured runtime trace event recorded for Trace Refinement verification!
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "kind")]
pub enum TraceEvent {
    ClaimSlice {
        session_id: String,
        worker_id: String,
        branch_id: i64,
        exec_epoch: i64,
    },
    ProxyEmit {
        session_id: String,
        branch_id: i64,
        exec_epoch: i64,
        run_id: String,
        seq: u64,
    },
    ProxyRejectedStale {
        session_id: String,
        worker_epoch: i64,
        auth_epoch: i64,
    },
    StorageCommitRejectedStale {
        session_id: String,
        worker_epoch: i64,
        auth_epoch: i64,
    },
    Interrupt {
        session_id: String,
        new_branch: i64,
        new_epoch: i64,
    },
    CommitTurn {
        session_id: String,
        branch_id: i64,
        exec_epoch: i64,
        run_id: String,
    },
    LateReceiptAudit {
        session_id: String,
        branch_id: i64,
        exec_epoch: i64,
    },
    SnapshotBuilt {
        session_id: String,
        active_branch: i64,
        live_run_id: Option<String>,
        committed_run_ids: Vec<String>,
    },
    SyncGapReset410 {
        session_id: String,
        since_seq: u64,
        floor_seq: u64,
    },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TraceRefinementReport {
    pub ok: bool,
    pub events_checked: usize,
    pub violations: Vec<String>,
}

/// Verify that a real runtime execution trace refines the formal safety invariants!
pub fn verify_runtime_trace(events: &[TraceEvent]) -> TraceRefinementReport {
    let mut violations = Vec::new();
    let mut session_epoch: BTreeMap<String, i64> = BTreeMap::new();
    let mut session_branch: BTreeMap<String, i64> = BTreeMap::new();

    for (idx, ev) in events.iter().enumerate() {
        match ev {
            TraceEvent::ClaimSlice {
                session_id,
                branch_id,
                exec_epoch,
                ..
            } => {
                let prev_e = *session_epoch.get(session_id).unwrap_or(&0);
                if *exec_epoch <= prev_e {
                    violations.push(format!(
                        "step {}: MonotoneExecEpoch violated on `{}`: {} <= {}",
                        idx, session_id, exec_epoch, prev_e
                    ));
                }
                session_epoch.insert(session_id.clone(), *exec_epoch);
                session_branch.entry(session_id.clone()).or_insert(*branch_id);
            }
            TraceEvent::Interrupt {
                session_id,
                new_branch,
                new_epoch,
            } => {
                let prev_e = *session_epoch.get(session_id).unwrap_or(&0);
                let prev_b = *session_branch.get(session_id).unwrap_or(&1);
                if *new_epoch <= prev_e {
                    violations.push(format!(
                        "step {}: Interrupt did not advance exec_epoch ({} <= {})",
                        idx, new_epoch, prev_e
                    ));
                }
                if *new_branch <= prev_b {
                    violations.push(format!(
                        "step {}: Interrupt did not open new branch ({} <= {})",
                        idx, new_branch, prev_b
                    ));
                }
                session_epoch.insert(session_id.clone(), *new_epoch);
                session_branch.insert(session_id.clone(), *new_branch);
            }
            TraceEvent::ProxyEmit {
                session_id,
                branch_id,
                exec_epoch,
                ..
            } => {
                let cur_e = *session_epoch.get(session_id).unwrap_or(&0);
                let cur_b = *session_branch.get(session_id).unwrap_or(branch_id);
                if *exec_epoch != cur_e {
                    violations.push(format!(
                        "step {}: NoStaleProxyCall violated: emitted with epoch {}, auth is {}",
                        idx, exec_epoch, cur_e
                    ));
                }
                if *branch_id != cur_b {
                    violations.push(format!(
                        "step {}: NoCrossBranchStream violated: emitted on branch {}, active is {}",
                        idx, branch_id, cur_b
                    ));
                }
            }
            TraceEvent::ProxyRejectedStale {
                worker_epoch,
                auth_epoch,
                ..
            }
            | TraceEvent::StorageCommitRejectedStale {
                worker_epoch,
                auth_epoch,
                ..
            } => {
                if worker_epoch == auth_epoch {
                    violations.push(format!(
                        "step {}: falsely rejected current epoch {}",
                        idx, worker_epoch
                    ));
                }
            }
            TraceEvent::CommitTurn {
                session_id,
                branch_id,
                exec_epoch,
                ..
            } => {
                let cur_e = *session_epoch.get(session_id).unwrap_or(&0);
                let cur_b = *session_branch.get(session_id).unwrap_or(branch_id);
                if *exec_epoch != cur_e {
                    violations.push(format!(
                        "step {}: SingleActiveExecutor violated on commit: epoch {} != {}",
                        idx, exec_epoch, cur_e
                    ));
                }
                if *branch_id != cur_b {
                    violations.push(format!(
                        "step {}: NoCrossBranchPollution violated on commit: branch {} != {}",
                        idx, branch_id, cur_b
                    ));
                }
            }
            TraceEvent::SnapshotBuilt {
                live_run_id,
                committed_run_ids,
                ..
            } => {
                if let Some(lr) = live_run_id {
                    if committed_run_ids.contains(lr) {
                        violations.push(format!(
                            "step {}: NoDuplicateBubbleOnHandoff violated: run `{}` present in BOTH history and live_bubble",
                            idx, lr
                        ));
                    }
                }
            }
            TraceEvent::LateReceiptAudit { .. } => {}
            TraceEvent::SyncGapReset410 {
                since_seq,
                floor_seq,
                ..
            } => {
                if since_seq >= floor_seq {
                    violations.push(format!(
                        "step {}: spurious 410 reset when since_seq ({}) >= floor_seq ({})",
                        idx, since_seq, floor_seq
                    ));
                }
            }
        }
    }

    TraceRefinementReport {
        ok: violations.is_empty(),
        events_checked: events.len(),
        violations,
    }
}

/// Compile & model-check ALL user/stdlib `@comptime.check` protocol cases (such as
/// pure-Taut `std/lock/lock.taut`'s `@lock.lattice` / `@lock.acquires` direct + transitive
/// deadlock checks) AND executable `impl StateMachine` + `@verify.model_check(...)` specs!
pub fn check_program_protocols(program: &Program) -> ModelCheckSuiteReport {
    check_program_protocols_with_comptime_props(program, &BTreeMap::new())
}

/// Like [`check_program_protocols`], seeding executable MIR model checking with authoritative
/// `VerifiedHir.comptime_type_props` resolved by `taut-verify` (including local `x.type.*`).
pub fn check_program_protocols_with_comptime_props(
    program: &Program,
    comptime_type_props: &BTreeMap<NodeId, ComptimeTypePropVal>,
) -> ModelCheckSuiteReport {
    let mut cases = Vec::new();

    // 1. Ingest structured `ModelCheckCaseResult` cases emitted by pure-Taut `@comptime.check`
    //    verification libraries (e.g. `std/lock/lock.taut` or user-defined domain verifiers).
    if let Some(raw_cases) = program.comptime_artifacts.get("verify.protocol_cases") {
        if let Ok(mut emitted) = serde_json::from_str::<Vec<ModelCheckCaseResult>>(raw_cases) {
            cases.append(&mut emitted);
        }
    }

    // 2. Shared-MIR Executable `StateMachine` Model Checking (`@verify.model_check(...)`)!
    //    Explores the EXACT production `pure fn step(self, event) Result[Self, Rejection]`
    //    via `taut-mir` CFG evaluation, producing Taut-replayable event counterexamples.
    cases.extend(check_executable_state_machines(program, comptime_type_props));

    let ok = cases.iter().all(|c| c.passed);
    ModelCheckSuiteReport { ok, cases }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn unknown_case_ext(
    proto_name: &str,
    case_name: &str,
    expect_violation: bool,
    is_paired_fault: bool,
    expected_invariant: Option<String>,
    states_explored: usize,
    span: Span,
    reason: String,
) -> ModelCheckCaseResult {
    ModelCheckCaseResult {
        protocol: proto_name.to_string(),
        case_name: case_name.to_string(),
        expect_violation,
        passed: false,
        verdict: ModelCheckVerdict::Unknown,
        states_explored,
        transitions_explored: 0,
        max_depth_reached: 0,
        dedup_hits: 0,
        deadlock_states: 0,
        violated_invariant: None,
        expected_invariant,
        fault_traversed: if is_paired_fault { Some(false) } else { None },
        reason: Some(reason),
        diagnostic_span: Some(span),
        counterexample_trace: Vec::new(),
        counterexample_events: Vec::new(),
        counterexample_cycle_events: Vec::new(),
        counterexample_states: Vec::new(),
    }
}


mod builtins;
mod distributed;
mod dpor;
mod ghost_pred;
mod liveness;
mod mir_explore;
mod tla_quint;

pub use builtins::{
    LivenessCheckResult, check_builtin_liveness, check_liveness_leads_to, export_tla_specs,
    replay_trace_jsonl_file, run_all_protocol_checks,
};
pub use distributed::{
    DistributedRoleSpec, MixedVersionReport, NetworkFaultModel, verify_distributed_composition,
    verify_mixed_version_upgrade,
};
pub use dpor::{DporConfig, DporReport, DporStep, explore_concurrent_dpor};
pub use liveness::{
    FairnessConstraint, FairnessKind, LabeledEdge, LassoCounterexample,
    find_fair_liveness_counterexample,
};
pub use tla_quint::{
    export_program_quint_specs, export_program_tla_specs, export_quint_specs,
    render_program_quint_specs, render_program_tla_specs,
};

use mir_explore::check_executable_state_machines;
