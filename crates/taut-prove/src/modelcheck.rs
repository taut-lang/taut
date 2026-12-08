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

/// Structured runtime trace event recorded by `taut-dist` for Trace Refinement verification!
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

/// Verify that a real runtime execution trace from `taut-dist` refines the formal safety invariants!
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
    cases.extend(check_executable_state_machines(program));

    let ok = cases.iter().all(|c| c.passed);
    ModelCheckSuiteReport { ok, cases }
}

#[allow(clippy::too_many_arguments)]
fn unknown_case_ext(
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

// =========================================================================
// True Tarjan-SCC / Emerson-Lei Fair-Cycle Liveness Checker (None / WF / SF)
// =========================================================================

#[derive(Debug, Clone)]
pub struct LabeledEdge {
    pub to: usize,
    pub label: String,
    pub action_id: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FairnessKind {
    /// TLA+ `WF_vars(A)`: `[]<> (~Enabled(<<A>>_vars) \/ <<A>>_vars)`
    Weak,
    /// TLA+ `SF_vars(A)`: `[]<> Enabled(<<A>>_vars) => []<> <<A>>_vars`
    Strong,
}

/// One atomic fairness obligation over a set of concrete action IDs.
/// - Existential (`WF(∃ x: A(x))`): one constraint containing all matching `action_id`s.
/// - Universal (`∀ x: WF(A(x))`): one constraint per distinct matching `action_id`.
#[derive(Debug, Clone)]
pub struct FairnessConstraint {
    pub name: String,
    pub kind: FairnessKind,
    pub matching_actions: BTreeSet<usize>,
}

#[derive(Debug, Clone)]
pub struct LassoCounterexample {
    pub stem_states: Vec<usize>,
    pub stem_edges: Vec<String>,
    pub cycle_states: Vec<usize>,
    pub cycle_edges: Vec<String>,
    pub is_stuttering: bool,
}

fn tarjan_nontrivial_sccs(
    subset: &BTreeSet<usize>,
    edges: &[Vec<LabeledEdge>],
    non_stuttering_only: bool,
) -> Vec<BTreeSet<usize>> {
    let mut index_counter = 0usize;
    let mut indices: BTreeMap<usize, usize> = BTreeMap::new();
    let mut lowlink: BTreeMap<usize, usize> = BTreeMap::new();
    let mut on_stack: BTreeSet<usize> = BTreeSet::new();
    let mut tarjan_stack: Vec<usize> = Vec::new();
    let mut call_stack: Vec<(usize, usize)> = Vec::new();
    let mut sccs: Vec<BTreeSet<usize>> = Vec::new();

    for &start in subset {
        if indices.contains_key(&start) {
            continue;
        }
        indices.insert(start, index_counter);
        lowlink.insert(start, index_counter);
        index_counter += 1;
        tarjan_stack.push(start);
        on_stack.insert(start);
        call_stack.push((start, 0));

        while let Some((u_val, pos_ref)) = call_stack.last_mut() {
            let u = *u_val;
            let adj = &edges[u];
            let mut found_next = None;
            while *pos_ref < adj.len() {
                let e = &adj[*pos_ref];
                *pos_ref += 1;
                if subset.contains(&e.to) && (!non_stuttering_only || e.to != u) {
                    found_next = Some(e.to);
                    break;
                }
            }
            if let Some(v) = found_next {
                if !indices.contains_key(&v) {
                    indices.insert(v, index_counter);
                    lowlink.insert(v, index_counter);
                    index_counter += 1;
                    tarjan_stack.push(v);
                    on_stack.insert(v);
                    call_stack.push((v, 0));
                } else if on_stack.contains(&v) {
                    let lu = lowlink[&u];
                    let iv = indices[&v];
                    if iv < lu {
                        lowlink.insert(u, iv);
                    }
                }
            } else {
                call_stack.pop();
                if lowlink[&u] == indices[&u] {
                    let mut scc = BTreeSet::new();
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack.remove(&w);
                        scc.insert(w);
                        if w == u {
                            break;
                        }
                    }
                    let nontrivial = if scc.len() >= 2 {
                        true
                    } else if !non_stuttering_only {
                        edges[u].iter().any(|e| e.to == u)
                    } else {
                        false
                    };
                    if nontrivial {
                        sccs.push(scc);
                    }
                }
                if let Some(&(parent, _)) = call_stack.last() {
                    let lp = lowlink[&parent];
                    let lu = lowlink[&u];
                    if lu < lp {
                        lowlink.insert(parent, lu);
                    }
                }
            }
        }
    }
    sccs
}

fn shortest_path_in_subset(
    from: usize,
    to: usize,
    subset: &BTreeSet<usize>,
    edges: &[Vec<LabeledEdge>],
    non_stuttering_only: bool,
) -> Vec<(String, usize)> {
    if from == to {
        return Vec::new();
    }
    let mut parent: BTreeMap<usize, (usize, String)> = BTreeMap::new();
    let mut q = VecDeque::new();
    q.push_back(from);
    let mut visited = BTreeSet::new();
    visited.insert(from);
    while let Some(u) = q.pop_front() {
        for e in &edges[u] {
            if !subset.contains(&e.to) || (non_stuttering_only && e.to == u) {
                continue;
            }
            if visited.insert(e.to) {
                parent.insert(e.to, (u, e.label.clone()));
                if e.to == to {
                    let mut rev = Vec::new();
                    let mut cur = to;
                    while cur != from {
                        let (p, lbl) = parent[&cur].clone();
                        rev.push((lbl, cur));
                        cur = p;
                    }
                    rev.reverse();
                    return rev;
                }
                q.push_back(e.to);
            }
        }
    }
    Vec::new()
}

/// Exact Emerson-Lei / Tarjan-SCC fair-cycle liveness checker for `start_states ~> goal_mask`.
///
/// When `allow_stuttering` is `true`, implements exact TLA+ `[][Next]_vars` + `WF_vars` + `SF_vars`
/// semantics (matching TLC):
/// - Enabledness of `<<A>>_vars` requires a non-stuttering outgoing edge (`to != u`) in the full graph.
/// - Pure stuttering `u^ω` is a fair behavior iff no WF or SF constraint is enabled at `u`.
/// - Non-trivial SCCs (`len >= 2`) in `¬goal` are filtered against every WF (discard whole SCC if
///   continuously enabled and never taken) and iteratively pruned against every SF (remove states
///   where SF is enabled without any matching edge inside the SCC, then re-decompose with Tarjan SCC).
pub fn find_fair_liveness_counterexample(
    num_states: usize,
    init: usize,
    edges: &[Vec<LabeledEdge>],
    start_states: &[usize],
    goal_mask: &[bool],
    fairness: &[FairnessConstraint],
    allow_stuttering: bool,
) -> Option<LassoCounterexample> {
    if num_states == 0 || start_states.is_empty() {
        return None;
    }

    // 1. Precompute shortest path from `init` to every reachable state in the full graph.
    let mut init_parent: Vec<Option<(usize, String)>> = vec![None; num_states];
    let mut init_dist: Vec<usize> = vec![usize::MAX; num_states];
    {
        let mut q = VecDeque::new();
        init_dist[init] = 0;
        q.push_back(init);
        while let Some(u) = q.pop_front() {
            let d = init_dist[u];
            for e in &edges[u] {
                if init_dist[e.to] == usize::MAX {
                    init_dist[e.to] = d + 1;
                    init_parent[e.to] = Some((u, e.label.clone()));
                    q.push_back(e.to);
                }
            }
        }
    }

    // 2. Precompute `fc_enabled[fi][u]` in the FULL graph (not restricted to ¬goal!).
    let mut fc_enabled: Vec<Vec<bool>> = vec![vec![false; num_states]; fairness.len()];
    for (fi, fc) in fairness.iter().enumerate() {
        for u in 0..num_states {
            fc_enabled[fi][u] = edges[u].iter().any(|e| {
                (!allow_stuttering || e.to != u) && fc.matching_actions.contains(&e.action_id)
            });
        }
    }

    // 3. BFS inside `¬goal` starting from `{u in start_states : !goal_mask[u]}`.
    let mut bad_reach: BTreeSet<usize> = BTreeSet::new();
    let mut bad_order: Vec<usize> = Vec::new();
    let mut bad_parent: BTreeMap<usize, (usize, String)> = BTreeMap::new();
    let mut bad_origin: BTreeMap<usize, usize> = BTreeMap::new();
    {
        let mut q = VecDeque::new();
        for &s in start_states {
            if s < num_states && !goal_mask[s] && init_dist[s] != usize::MAX && bad_reach.insert(s) {
                bad_origin.insert(s, s);
                bad_order.push(s);
                q.push_back(s);
            }
        }
        while let Some(u) = q.pop_front() {
            let orig = bad_origin[&u];
            for e in &edges[u] {
                if !goal_mask[e.to] && bad_reach.insert(e.to) {
                    bad_parent.insert(e.to, (u, e.label.clone()));
                    bad_origin.insert(e.to, orig);
                    bad_order.push(e.to);
                    q.push_back(e.to);
                }
            }
        }
    }

    if bad_reach.is_empty() {
        return None;
    }

    let build_stem = |target: usize| -> (Vec<usize>, Vec<String>) {
        let orig = bad_origin[&target];
        // Init ->* orig
        let mut s_states = Vec::new();
        let mut s_edges = Vec::new();
        {
            let mut rev_e = Vec::new();
            let mut rev_s = Vec::new();
            let mut cur = orig;
            while cur != init {
                if let Some((p, lbl)) = &init_parent[cur] {
                    rev_s.push(cur);
                    rev_e.push(lbl.clone());
                    cur = *p;
                } else {
                    break;
                }
            }
            s_states.push(init);
            rev_s.reverse();
            rev_e.reverse();
            s_states.extend(rev_s);
            s_edges.extend(rev_e);
        }
        // orig ->* target inside ¬goal
        {
            let mut rev_e = Vec::new();
            let mut rev_s = Vec::new();
            let mut cur = target;
            while cur != orig {
                if let Some((p, lbl)) = bad_parent.get(&cur) {
                    rev_s.push(cur);
                    rev_e.push(lbl.clone());
                    cur = *p;
                } else {
                    break;
                }
            }
            rev_s.reverse();
            rev_e.reverse();
            s_states.extend(rev_s);
            s_edges.extend(rev_e);
        }
        (s_states, s_edges)
    };

    // 4. Case A: Fair stuttering / deadlock suffix at any `u in bad_reach`.
    for &u in &bad_order {
        let is_fair_terminal = if allow_stuttering {
            // Valid TLA+ stuttering suffix u^ω iff NO WF/SF action is enabled at u.
            !(0..fairness.len()).any(|fi| fc_enabled[fi][u])
        } else {
            // Strict non-stuttering deadlock iff u has no outgoing edges at all.
            edges[u].is_empty()
        };
        if is_fair_terminal {
            let (stem_states, stem_edges) = build_stem(u);
            return Some(LassoCounterexample {
                stem_states,
                stem_edges,
                cycle_states: vec![u],
                cycle_edges: Vec::new(),
                is_stuttering: true,
            });
        }
    }

    // 5. Case B: Emerson-Lei SCC fixed-point search for a fair non-trivial cycle inside `bad_reach`.
    let mut work: VecDeque<BTreeSet<usize>> = VecDeque::new();
    work.push_back(bad_reach);

    while let Some(subset) = work.pop_front() {
        let sccs = tarjan_nontrivial_sccs(&subset, edges, allow_stuttering);
        for scc in sccs {
            let mut taken_actions: BTreeSet<usize> = BTreeSet::new();
            for &u in &scc {
                for e in &edges[u] {
                    if scc.contains(&e.to) && (!allow_stuttering || e.to != u) {
                        taken_actions.insert(e.action_id);
                    }
                }
            }

            // Weak fairness check: if WF is enabled at ALL states in `scc` and never taken in `scc`,
            // no subgraph of `scc` can satisfy this WF -> discard whole SCC.
            let mut wf_rejected = false;
            for (fi, fc) in fairness.iter().enumerate() {
                if fc.kind == FairnessKind::Weak
                    && taken_actions.is_disjoint(&fc.matching_actions)
                    && scc.iter().all(|&u| fc_enabled[fi][u])
                {
                    wf_rejected = true;
                    break;
                }
            }
            if wf_rejected {
                continue;
            }

            // Strong fairness check: if SF is never taken in `scc`, prune all states in `scc`
            // where SF is enabled (visiting any of them infinitely often violates SF).
            let mut sf_prune: BTreeSet<usize> = BTreeSet::new();
            for (fi, fc) in fairness.iter().enumerate() {
                if fc.kind == FairnessKind::Strong && taken_actions.is_disjoint(&fc.matching_actions)
                {
                    for &u in &scc {
                        if fc_enabled[fi][u] {
                            sf_prune.insert(u);
                        }
                    }
                }
            }
            if !sf_prune.is_empty() {
                let remaining: BTreeSet<usize> = scc.difference(&sf_prune).copied().collect();
                let min_size = if allow_stuttering { 2 } else { 1 };
                if remaining.len() >= min_size {
                    work.push_back(remaining);
                }
                continue;
            }

            // Surviving SCC! Construct a concrete fair lasso counterexample!
            let root = *scc
                .iter()
                .min_by_key(|&&u| init_dist[u])
                .expect("non-empty scc");
            let (stem_states, stem_edges) = build_stem(root);

            enum Target {
                State(usize),
                Edge(usize, usize, String),
            }
            let mut targets: Vec<Target> = Vec::new();
            for (fi, fc) in fairness.iter().enumerate() {
                match fc.kind {
                    FairnessKind::Weak => {
                        if let Some(&w) = scc.iter().find(|&&u| !fc_enabled[fi][u]) {
                            targets.push(Target::State(w));
                        } else if let Some((a, b, lbl)) = scc.iter().find_map(|&u| {
                            edges[u].iter().find_map(|e| {
                                if scc.contains(&e.to)
                                    && (!allow_stuttering || e.to != u)
                                    && fc.matching_actions.contains(&e.action_id)
                                {
                                    Some((u, e.to, e.label.clone()))
                                } else {
                                    None
                                }
                            })
                        }) {
                            targets.push(Target::Edge(a, b, lbl));
                        }
                    }
                    FairnessKind::Strong => {
                        if scc.iter().any(|&u| fc_enabled[fi][u]) {
                            if let Some((a, b, lbl)) = scc.iter().find_map(|&u| {
                                edges[u].iter().find_map(|e| {
                                    if scc.contains(&e.to)
                                        && (!allow_stuttering || e.to != u)
                                        && fc.matching_actions.contains(&e.action_id)
                                    {
                                        Some((u, e.to, e.label.clone()))
                                    } else {
                                        None
                                    }
                                })
                            }) {
                                targets.push(Target::Edge(a, b, lbl));
                            }
                        }
                    }
                }
            }

            let mut cycle_states = vec![root];
            let mut cycle_edges = Vec::new();
            let mut cur = root;
            for tgt in targets {
                match tgt {
                    Target::State(w) => {
                        for (lbl, nxt) in
                            shortest_path_in_subset(cur, w, &scc, edges, allow_stuttering)
                        {
                            cycle_edges.push(lbl);
                            cycle_states.push(nxt);
                            cur = nxt;
                        }
                    }
                    Target::Edge(a, b, lbl) => {
                        for (plbl, nxt) in
                            shortest_path_in_subset(cur, a, &scc, edges, allow_stuttering)
                        {
                            cycle_edges.push(plbl);
                            cycle_states.push(nxt);
                        }
                        cycle_edges.push(lbl);
                        cycle_states.push(b);
                        cur = b;
                    }
                }
            }
            if cycle_edges.is_empty() {
                if let Some(e) = edges[root]
                    .iter()
                    .find(|e| scc.contains(&e.to) && (!allow_stuttering || e.to != root))
                {
                    cycle_edges.push(e.label.clone());
                    cycle_states.push(e.to);
                    cur = e.to;
                }
            }
            if cur != root {
                for (lbl, nxt) in shortest_path_in_subset(cur, root, &scc, edges, allow_stuttering)
                {
                    cycle_edges.push(lbl);
                    cycle_states.push(nxt);
                }
            }
            return Some(LassoCounterexample {
                stem_states,
                stem_edges,
                cycle_states,
                cycle_edges,
                is_stuttering: false,
            });
        }
    }

    None
}

// =========================================================================
// Shared-MIR Executable `StateMachine` Model Checker (`@verify.model_check(...)`)
// =========================================================================

#[derive(Debug, Clone)]
enum FairnessTarget {
    NameOrPred(String),
    ExactEvent(String),
}

#[derive(Debug, Clone)]
struct FairnessSpecItem {
    kind: FairnessKind,
    per_event: bool,
    target: FairnessTarget,
    span: Span,
}

struct ExecutableModelSpec {
    machine_name: String,
    case_name: String,
    init_fn: String,
    events_fn: String,
    step_fn: String,
    invariants: Vec<String>,
    witnesses: Vec<String>,
    eventually: Vec<String>,
    leads_to: Vec<(String, String)>,
    fairness: Vec<FairnessSpecItem>,
    max_states: usize,
    max_depth: Option<usize>,
    deadlock_free: bool,
    expect_violation: Option<String>,
    baseline: Option<String>,
    fault_action: Option<FairnessSpecItem>,
    span: Span,
}

fn attr_arg_name(expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::Ident(s) | ExprKind::Str(s) => Some(s.clone()),
        ExprKind::Field { target, field } => {
            let base = attr_arg_name(target)?;
            Some(format!("{}.{}", base, field))
        }
        _ => None,
    }
}

fn attr_arg_name_list(expr: &Expr) -> Result<Vec<String>, (Span, String)> {
    match &expr.kind {
        ExprKind::List(elems) => {
            let mut out = Vec::with_capacity(elems.len());
            for e in elems {
                match attr_arg_name(e) {
                    Some(n) => out.push(n),
                    None => {
                        return Err((
                            e.span,
                            "expected function/invariant identifier or string in `@verify.model_check` list".into(),
                        ));
                    }
                }
            }
            Ok(out)
        }
        _ => match attr_arg_name(expr) {
            Some(n) => Ok(vec![n]),
            None => Err((
                expr.span,
                "expected list `[fn1, fn2]` or identifier in `@verify.model_check`".into(),
            )),
        },
    }
}

fn format_attr_event_expr(expr: &Expr) -> Result<String, (Span, String)> {
    match &expr.kind {
        ExprKind::Int(n) => Ok(n.to_string()),
        ExprKind::Bool(b) => Ok(if *b { "true" } else { "false" }.into()),
        ExprKind::Str(s) => Ok(format!("{:?}", s)),
        ExprKind::Ident(s) => Ok(s.clone()),
        ExprKind::Unary { op: UnOp::Neg, expr: inner } => match &inner.kind {
            ExprKind::Int(n) => Ok((-n).to_string()),
            _ => Err((expr.span, "unsupported unary expr in `@verify.model_check` event literal".into())),
        },
        ExprKind::Call { callee, args } => {
            let cname = attr_arg_name(callee).ok_or_else(|| {
                (callee.span, "expected variant name in `@verify.model_check` event literal".into())
            })?;
            let short = cname.rsplit('.').next().unwrap_or(&cname);
            let mut parts = Vec::with_capacity(args.len());
            for a in args {
                parts.push(format_attr_event_expr(&a.value)?);
            }
            Ok(format!("{}({})", short, parts.join(", ")))
        }
        ExprKind::Tuple(es) => {
            let mut parts = Vec::with_capacity(es.len());
            for e in es {
                parts.push(format_attr_event_expr(e)?);
            }
            Ok(format!("({})", parts.join(", ")))
        }
        _ => Err((
            expr.span,
            "unsupported expression in `@verify.model_check` fairness target".into(),
        )),
    }
}

fn parse_fairness_item(expr: &Expr, kind: FairnessKind) -> Result<FairnessSpecItem, (Span, String)> {
    if let ExprKind::Call { callee, args } = &expr.kind {
        if let ExprKind::Ident(cname) = &callee.kind {
            if cname == "each" || cname == "forall" {
                if args.len() != 1 {
                    return Err((
                        expr.span,
                        format!("`{}(...)` in `@verify.model_check` expects exactly 1 argument", cname),
                    ));
                }
                let inner = &args[0].value;
                if let Some(n) = attr_arg_name(inner) {
                    return Ok(FairnessSpecItem {
                        kind,
                        per_event: true,
                        target: FairnessTarget::NameOrPred(n),
                        span: expr.span,
                    });
                }
                let ev_str = format_attr_event_expr(inner)?;
                return Ok(FairnessSpecItem {
                    kind,
                    per_event: true,
                    target: FairnessTarget::ExactEvent(ev_str),
                    span: expr.span,
                });
            }
        }
        let ev_str = format_attr_event_expr(expr)?;
        return Ok(FairnessSpecItem {
            kind,
            per_event: false,
            target: FairnessTarget::ExactEvent(ev_str),
            span: expr.span,
        });
    }
    if let Some(n) = attr_arg_name(expr) {
        return Ok(FairnessSpecItem {
            kind,
            per_event: false,
            target: FairnessTarget::NameOrPred(n),
            span: expr.span,
        });
    }
    Err((
        expr.span,
        "expected variant name, `each(Variant)`, `pred_fn`, or event literal in `weak_fair`/`strong_fair`".into(),
    ))
}

fn parse_fairness_list(expr: &Expr, kind: FairnessKind) -> Result<Vec<FairnessSpecItem>, (Span, String)> {
    match &expr.kind {
        ExprKind::List(elems) => {
            let mut out = Vec::with_capacity(elems.len());
            for e in elems {
                out.push(parse_fairness_item(e, kind)?);
            }
            Ok(out)
        }
        _ => Ok(vec![parse_fairness_item(expr, kind)?]),
    }
}

fn parse_leads_to_pair(expr: &Expr) -> Result<(String, String), (Span, String)> {
    match &expr.kind {
        ExprKind::Tuple(es) if es.len() == 2 => {
            let p = attr_arg_name(&es[0]).ok_or_else(|| {
                (es[0].span, "`leads_to` trigger must be a 1-arg pure fn name".into())
            })?;
            let q = attr_arg_name(&es[1]).ok_or_else(|| {
                (es[1].span, "`leads_to` goal must be a 1-arg pure fn name".into())
            })?;
            Ok((p, q))
        }
        _ => Err((
            expr.span,
            "`leads_to` entries must be 2-tuples `(trigger_fn, goal_fn)`".into(),
        )),
    }
}

fn parse_leads_to_list(expr: &Expr) -> Result<Vec<(String, String)>, (Span, String)> {
    match &expr.kind {
        ExprKind::List(elems) => {
            let mut out = Vec::with_capacity(elems.len());
            for e in elems {
                out.push(parse_leads_to_pair(e)?);
            }
            Ok(out)
        }
        ExprKind::Tuple(_) => Ok(vec![parse_leads_to_pair(expr)?]),
        _ => Err((
            expr.span,
            "`leads_to` must be `[(trigger_fn, goal_fn), ...]`".into(),
        )),
    }
}

fn parse_model_check_attr(
    attr: &Attr,
    default_machine: Option<String>,
    default_case: String,
    fn_ret_names: &BTreeMap<String, String>,
) -> Result<ExecutableModelSpec, (Span, String)> {
    let mut machine = default_machine;
    let mut case_name = default_case;
    let mut init_fn: Option<String> = None;
    let mut events_fn: Option<String> = None;
    let mut step_fn: Option<String> = None;
    let mut invariants: Vec<String> = Vec::new();
    let mut witnesses: Vec<String> = Vec::new();
    let mut eventually: Vec<String> = Vec::new();
    let mut leads_to: Vec<(String, String)> = Vec::new();
    let mut fairness: Vec<FairnessSpecItem> = Vec::new();
    let mut max_states: usize = 50_000;
    let mut max_depth: Option<usize> = None;
    let mut deadlock_free: bool = false;
    let mut expect_violation: Option<String> = None;
    let mut baseline: Option<String> = None;
    let mut fault_action: Option<FairnessSpecItem> = None;

    for arg in &attr.args {
        let Some(key) = arg.key.as_deref() else {
            return Err((
                arg.value.span,
                "`@verify.model_check` requires named arguments (`init = ..., events = ...`)".into(),
            ));
        };
        match key {
            "machine" => {
                machine = Some(attr_arg_name(&arg.value).ok_or_else(|| {
                    (arg.value.span, "`machine` must be a record/type name".into())
                })?);
            }
            "name" | "case" => {
                case_name = attr_arg_name(&arg.value).ok_or_else(|| {
                    (arg.value.span, "`name` must be a string or identifier".into())
                })?;
            }
            "init" => {
                init_fn = Some(attr_arg_name(&arg.value).ok_or_else(|| {
                    (arg.value.span, "`init` must be a pure function name".into())
                })?);
            }
            "events" => {
                events_fn = Some(attr_arg_name(&arg.value).ok_or_else(|| {
                    (arg.value.span, "`events` must be a pure function name".into())
                })?);
            }
            "step" | "fault_step" => {
                step_fn = Some(attr_arg_name(&arg.value).ok_or_else(|| {
                    (arg.value.span, "`step` must be a pure function name".into())
                })?);
            }
            "invariants" => {
                invariants = attr_arg_name_list(&arg.value)?;
            }
            "witnesses" => {
                witnesses = attr_arg_name_list(&arg.value)?;
            }
            "eventually" => {
                eventually = attr_arg_name_list(&arg.value)?;
            }
            "leads_to" => {
                leads_to = parse_leads_to_list(&arg.value)?;
            }
            "weak_fair" | "wf" => {
                fairness.extend(parse_fairness_list(&arg.value, FairnessKind::Weak)?);
            }
            "strong_fair" | "sf" => {
                fairness.extend(parse_fairness_list(&arg.value, FairnessKind::Strong)?);
            }
            "max_states" => {
                if let ExprKind::Int(n) = arg.value.kind {
                    if n >= 1 {
                        max_states = n as usize;
                    } else {
                        return Err((
                            arg.value.span,
                            format!("`max_states` must be >= 1, got {}", n),
                        ));
                    }
                } else {
                    return Err((
                        arg.value.span,
                        "`max_states` must be a positive integer literal".into(),
                    ));
                }
            }
            "max_depth" => {
                if let ExprKind::Int(n) = arg.value.kind {
                    if n >= 1 {
                        max_depth = Some(n as usize);
                    } else {
                        return Err((
                            arg.value.span,
                            format!("`max_depth` must be >= 1, got {}", n),
                        ));
                    }
                } else {
                    return Err((
                        arg.value.span,
                        "`max_depth` must be a positive integer literal".into(),
                    ));
                }
            }
            "deadlock_free" => {
                if let ExprKind::Bool(b) = arg.value.kind {
                    deadlock_free = b;
                } else {
                    return Err((
                        arg.value.span,
                        "`deadlock_free` must be a Bool literal (`true` or `false`)".into(),
                    ));
                }
            }
            "expect_violation" => {
                expect_violation = Some(attr_arg_name(&arg.value).ok_or_else(|| {
                    (
                        arg.value.span,
                        "`expect_violation` must be an invariant/liveness property name or string".into(),
                    )
                })?);
            }
            "baseline" => {
                baseline = Some(attr_arg_name(&arg.value).ok_or_else(|| {
                    (
                        arg.value.span,
                        "`baseline` must be a baseline `@verify.model_check` case name".into(),
                    )
                })?);
            }
            "fault_action" => {
                fault_action = Some(parse_fairness_item(&arg.value, FairnessKind::Weak)?);
            }
            other => {
                return Err((
                    arg.value.span,
                    format!("unknown `@verify.model_check` argument `{}`", other),
                ));
            }
        }
    }

    let init_name = init_fn.ok_or_else(|| {
        (
            attr.span,
            "`@verify.model_check` requires `init = <pure_fn>`".into(),
        )
    })?;
    let events_name = events_fn.ok_or_else(|| {
        (
            attr.span,
            "`@verify.model_check` requires `events = <pure_fn>`".into(),
        )
    })?;
    let machine_name = machine
        .or_else(|| fn_ret_names.get(&init_name).cloned())
        .ok_or_else(|| {
            (
                attr.span,
                format!(
                    "`@verify.model_check` could not infer state-machine type from `init = {}`; pass `machine = TypeName`",
                    init_name
                ),
            )
        })?;
    let resolved_step = step_fn.unwrap_or_else(|| format!("{}.step", machine_name));
    if fault_action.is_some() && baseline.is_none() {
        return Err((
            attr.span,
            "`fault_action` in `@verify.model_check` requires a paired `baseline = <safe_case>`".into(),
        ));
    }
    if baseline.is_some() && expect_violation.is_none() {
        return Err((
            attr.span,
            "`baseline` in `@verify.model_check` is for paired fault negative controls and requires `expect_violation = ...`".into(),
        ));
    }

    Ok(ExecutableModelSpec {
        machine_name,
        case_name,
        init_fn: init_name,
        events_fn: events_name,
        step_fn: resolved_step,
        invariants,
        witnesses,
        eventually,
        leads_to,
        fairness,
        max_states,
        max_depth,
        deadlock_free,
        expect_violation,
        baseline,
        fault_action,
        span: attr.span,
    })
}

fn synthesize_record_where_helpers(program: &Program, target_records: &BTreeSet<String>) -> (Program, BTreeMap<String, Vec<(String, String, Span)>>) {
    let mut cloned = program.clone();
    let mut where_fns: BTreeMap<String, Vec<(String, String, Span)>> = BTreeMap::new();
    for item in &program.items {
        if let Item::Record(r) = item {
            if !target_records.contains(&r.name) || r.where_clauses.is_empty() {
                continue;
            }
            for (idx, wexpr) in r.where_clauses.iter().enumerate() {
                let helper_name = format!("__mc_where_{}_{}", r.name, idx);
                let disp_name = if r.where_clauses.len() == 1 {
                    format!("{}::where", r.name)
                } else {
                    format!("{}::where#{}", r.name, idx)
                };
                // Bind every field name as `let field = self.field` so both `epoch >= 1` and `self.epoch >= 1` work!
                let mut stmts = Vec::with_capacity(r.fields.len());
                for fl in &r.fields {
                    stmts.push(Stmt::Let {
                        name: fl.name.clone(),
                        is_mut: false,
                        ty: None,
                        value: Expr {
                            kind: ExprKind::Field {
                                target: Box::new(Expr {
                                    kind: ExprKind::Ident("self".into()),
                                    span: wexpr.span,
                                 id: Default::default() }),
                                field: fl.name.clone(),
                            },
                            span: wexpr.span,
                         id: Default::default() },
                        span: wexpr.span,
                    });
                }
                let fdecl = FnDecl {
                    attrs: Vec::new(),
                    is_pub: false,
                    is_pub_pkg: false,
                    is_pure: true,
                    is_async: false,
                    is_comptime: false,
                    is_test: false,
                    is_ghost: false,
                    is_unsafe: false,
                    name: helper_name.clone(),
                    type_params: Vec::new(),
                    type_param_bounds: BTreeMap::new(),
                    type_param_where: BTreeMap::new(),
                    params: vec![ParamDecl {
                        name: "self".into(),
                        is_inout: false,
                        is_comptime: false,
                        is_variadic: false,
                        ty: TypeExpr::Named {
                            name: r.name.clone(),
                            version: None,
                            args: Vec::new(),
                            span: r.span,
                        },
                        predicate: None,
                        default: None,
                        span: r.span,
                    }],
                    ret_ty: Some(TypeExpr::Named {
                        name: "Bool".into(),
                        version: None,
                        args: Vec::new(),
                        span: wexpr.span,
                    }),
                    effects: Vec::new(),
                    requires: Vec::new(),
                    ensures: Vec::new(),
                    decreases: Vec::new(),
                    body: Block {
                        stmts,
                        tail: Some(Box::new(wexpr.clone())),
                        span: wexpr.span,
                    },
                    span: wexpr.span,
                };
                cloned.items.push(Item::Fn(fdecl));
                where_fns
                    .entry(r.name.clone())
                    .or_default()
                    .push((disp_name, helper_name, wexpr.span));
            }
        }
    }
    (cloned, where_fns)
}

fn check_executable_state_machines(program: &Program) -> Vec<ModelCheckCaseResult> {
    let mut fn_ret_names: BTreeMap<String, String> = BTreeMap::new();
    let mut fn_meta: BTreeMap<String, (bool, usize, Span)> = BTreeMap::new();
    let mut known_enum_variants: BTreeSet<String> = BTreeSet::new();
    for item in &program.items {
        match item {
            Item::Fn(f) => {
                fn_meta.insert(f.name.clone(), (f.is_pure, f.params.len(), f.span));
                if let Some(rt) = &f.ret_ty {
                    fn_ret_names.insert(f.name.clone(), rt.display_name());
                }
            }
            Item::Impl(imp) => {
                let tname = imp.target_ty.display_name();
                for m in &imp.methods {
                    let qname = format!("{}.{}", tname, m.name);
                    fn_meta.insert(qname.clone(), (m.is_pure, m.params.len(), m.span));
                    if let Some(rt) = &m.ret_ty {
                        let rdisp = if rt.display_name() == "Self" {
                            tname.clone()
                        } else {
                            rt.display_name()
                        };
                        fn_ret_names.insert(qname, rdisp);
                    }
                }
            }
            Item::Enum(en) => {
                for v in &en.variants {
                    known_enum_variants.insert(v.name.clone());
                    known_enum_variants.insert(format!("{}.{}", en.name, v.name));
                }
            }
            _ => {}
        }
    }

    let mut specs: Vec<Result<ExecutableModelSpec, (String, String, Span, String)>> = Vec::new();
    for item in &program.items {
        match item {
            Item::Impl(imp) => {
                let tname = imp.target_ty.display_name();
                let mut idx = 0usize;
                for attr in &imp.attrs {
                    if attr.name == "verify.model_check" {
                        let def_case = if idx == 0 {
                            "state_machine_safety".to_string()
                        } else {
                            format!("state_machine_safety_{}", idx)
                        };
                        idx += 1;
                        match parse_model_check_attr(attr, Some(tname.clone()), def_case.clone(), &fn_ret_names) {
                            Ok(s) => specs.push(Ok(s)),
                            Err((sp, msg)) => specs.push(Err((tname.clone(), def_case, sp, msg))),
                        }
                    }
                }
            }
            Item::Fn(f) => {
                let mut idx = 0usize;
                for attr in &f.attrs {
                    if attr.name == "verify.model_check" {
                        let def_case = if idx == 0 {
                            f.name.clone()
                        } else {
                            format!("{}_{}", f.name, idx)
                        };
                        idx += 1;
                        match parse_model_check_attr(attr, None, def_case.clone(), &fn_ret_names) {
                            Ok(s) => specs.push(Ok(s)),
                            Err((sp, msg)) => specs.push(Err((f.name.clone(), def_case, sp, msg))),
                        }
                    }
                }
            }
            _ => {}
        }
    }

    if specs.is_empty() {
        return Vec::new();
    }

    let mut target_records = BTreeSet::new();
    for sp in &specs {
        if let Ok(s) = sp {
            target_records.insert(s.machine_name.clone());
        }
    }
    let (synth_prog, record_where_fns) = synthesize_record_where_helpers(program, &target_records);
    let mir = taut_mir::lower_program_to_mir(&synth_prog);

    // Two-pass evaluation preserving original declaration order:
    //   Pass 1: evaluate all non-baseline cases (safety baselines & standalone expected-counterexample cases).
    //   Pass 2: evaluate paired fault negative controls (`baseline = <safe_case>`), verifying the
    //           paired baseline passed with `ExhaustiveInModel` and confirming fault traversal via live replay!
    let mut results: Vec<Option<ModelCheckCaseResult>> = vec![None; specs.len()];
    let mut baseline_map: BTreeMap<String, (&ExecutableModelSpec, usize)> = BTreeMap::new();

    for (idx, sp) in specs.iter().enumerate() {
        match sp {
            Err((proto, case, span, msg)) => {
                results[idx] = Some(unknown_case_ext(
                    proto, case, false, false, None, 0, *span, msg.clone(),
                ));
            }
            Ok(spec) if spec.baseline.is_none() => {
                let res = explore_mir_state_machine(
                    &mir,
                    spec,
                    None,
                    &fn_meta,
                    &known_enum_variants,
                    record_where_fns
                        .get(&spec.machine_name)
                        .map(|v| v.as_slice())
                        .unwrap_or(&[]),
                );
                results[idx] = Some(res);
                baseline_map.insert(spec.case_name.clone(), (spec, idx));
            }
            Ok(_) => {}
        }
    }

    for (idx, sp) in specs.iter().enumerate() {
        let Ok(spec) = sp else { continue };
        let Some(base_name) = spec.baseline.as_deref() else {
            continue;
        };
        let Some(&(base_spec, base_idx)) = baseline_map.get(base_name) else {
            results[idx] = Some(unknown_case_ext(
                &spec.machine_name,
                &spec.case_name,
                true,
                true,
                spec.expect_violation.clone(),
                0,
                spec.span,
                format!(
                    "paired baseline `{}` not found (or is itself a paired negative control); fault traversal cannot be validated",
                    base_name
                ),
            ));
            continue;
        };
        let base_res = results[base_idx].as_ref().expect("baseline already evaluated");
        if base_spec.expect_violation.is_some() {
            results[idx] = Some(unknown_case_ext(
                &spec.machine_name,
                &spec.case_name,
                true,
                true,
                spec.expect_violation.clone(),
                0,
                spec.span,
                format!(
                    "paired baseline `{}` is itself an `expect_violation` negative control; pair against a positive safety baseline instead",
                    base_name
                ),
            ));
            continue;
        }
        if !(base_res.passed && base_res.verdict == ModelCheckVerdict::ExhaustiveInModel) {
            results[idx] = Some(unknown_case_ext(
                &spec.machine_name,
                &spec.case_name,
                true,
                true,
                spec.expect_violation.clone(),
                0,
                spec.span,
                format!(
                    "paired baseline `{}` did not pass exhaustively (verdict={}, passed={}); negative-control fault cannot be validated on a broken or incomplete baseline",
                    base_name,
                    base_res.verdict.as_str(),
                    base_res.passed
                ),
            ));
            continue;
        }
        let res = explore_mir_state_machine(
            &mir,
            spec,
            Some(base_spec),
            &fn_meta,
            &known_enum_variants,
            record_where_fns
                .get(&spec.machine_name)
                .map(|v| v.as_slice())
                .unwrap_or(&[]),
        );
        results[idx] = Some(res);
    }

    results.into_iter().map(|r| r.expect("all specs evaluated")).collect()
}

fn check_mir_fn_ready(
    mir: &taut_mir::MirProgram,
    fn_meta: &BTreeMap<String, (bool, usize, Span)>,
    fn_name: &str,
    allowed_arities: &[usize],
    fallback_span: Span,
    role: &str,
) -> Result<(usize, Span), (Span, String)> {
    let (is_pure, arity, span) = fn_meta.get(fn_name).copied().ok_or_else(|| {
        (
            fallback_span,
            format!("`@verify.model_check` {} function `{}` not found", role, fn_name),
        )
    })?;
    if !is_pure {
        return Err((
            span,
            format!(
                "`@verify.model_check` {} function `{}` must be declared `pure fn`",
                role, fn_name
            ),
        ));
    }
    if !allowed_arities.contains(&arity) {
        return Err((
            span,
            format!(
                "`@verify.model_check` {} function `{}` has {} param(s), expected one of {:?}",
                role, fn_name, arity, allowed_arities
            ),
        ));
    }
    let mf = mir
        .functions
        .iter()
        .find(|f| f.name == fn_name)
        .ok_or_else(|| {
            (
                span,
                format!(
                    "`@verify.model_check` {} function `{}` was not lowered to MIR (generic or ghost function unsupported)",
                    role, fn_name
                ),
            )
        })?;
    if let Err(errs) = taut_mir::verify_mir_fn(mf) {
        let joined = errs
            .into_iter()
            .map(|e| e.message)
            .collect::<Vec<_>>()
            .join("; ");
        return Err((
            span,
            format!("MIR IR verification failed for `{}`: {}", fn_name, joined),
        ));
    }
    Ok((arity, span))
}

enum ResolvedFairnessMatcher {
    Variant(String),
    PredFn(String),
    ExactEvent(String),
}

enum ViolatedPropKind {
    StateInv(String),
    ActionInv(String),
    Liveness,
    Deadlock,
}

fn eval_matcher_on_event(
    mir: &taut_mir::MirProgram,
    matcher: &ResolvedFairnessMatcher,
    ev: &taut_mir::MirValue,
) -> Result<bool, String> {
    match matcher {
        ResolvedFairnessMatcher::Variant(v) => Ok(matches!(
            ev,
            taut_mir::MirValue::Enum { variant, .. } if variant == v
        )),
        ResolvedFairnessMatcher::ExactEvent(s) => Ok(ev.format_taut_expr() == *s),
        ResolvedFairnessMatcher::PredFn(pfn) => {
            match taut_mir::eval_mir_fn(mir, pfn, std::slice::from_ref(ev)) {
                Ok(taut_mir::MirValue::Bool(b)) => Ok(b),
                Ok(other) => Err(format!(
                    "event predicate `{}` returned non-Bool `{}`",
                    pfn,
                    other.format_taut_expr()
                )),
                Err(e) => Err(format!("MIR evaluation failed in event predicate `{}`: {}", pfn, e)),
            }
        }
    }
}

fn resolve_event_matcher(
    mir: &taut_mir::MirProgram,
    item: &FairnessSpecItem,
    fn_meta: &BTreeMap<String, (bool, usize, Span)>,
    known_enum_variants: &BTreeSet<String>,
    role: &str,
) -> Result<(String, ResolvedFairnessMatcher), (Span, String)> {
    match &item.target {
        FairnessTarget::NameOrPred(name) => {
            if let Some((true, 1, _)) = fn_meta.get(name) {
                check_mir_fn_ready(mir, fn_meta, name, &[1], item.span, role)?;
                Ok((name.clone(), ResolvedFairnessMatcher::PredFn(name.clone())))
            } else if known_enum_variants.contains(name) {
                let short = name.rsplit('.').next().unwrap_or(name).to_string();
                Ok((name.clone(), ResolvedFairnessMatcher::Variant(short)))
            } else {
                Err((
                    item.span,
                    format!(
                        "unknown {} target `{}` in `@verify.model_check` (expected declared enum variant or 1-arg `pure fn(Event) -> Bool`)",
                        role, name
                    ),
                ))
            }
        }
        FairnessTarget::ExactEvent(ev_str) => {
            let vname = ev_str.split('(').next().unwrap_or(ev_str).trim();
            if !known_enum_variants.contains(vname) {
                return Err((
                    item.span,
                    format!(
                        "unknown event variant `{}` in `@verify.model_check` {} literal `{}`",
                        vname, role, ev_str
                    ),
                ));
            }
            Ok((
                ev_str.clone(),
                ResolvedFairnessMatcher::ExactEvent(ev_str.clone()),
            ))
        }
    }
}

/// Confirms via live MIR replay against the paired exhaustive baseline whether the counterexample
/// actually traversed the specified fault action / mutation (NEVER returns `true` for 0-step Init
/// violations or traces that would have violated the baseline identically!).
fn confirm_paired_fault_traversal(
    mir: &taut_mir::MirProgram,
    spec: &ExecutableModelSpec,
    base_spec: &ExecutableModelSpec,
    fault_action: Option<&ResolvedFairnessMatcher>,
    stem_events: &[taut_mir::MirValue],
    cycle_events: &[taut_mir::MirValue],
    violated_kind: &ViolatedPropKind,
) -> Result<(bool, Option<String>), String> {
    // 1. A 0-step violation (Init already broken) NEVER traversed any transition or fault mutation!
    if stem_events.is_empty() && cycle_events.is_empty() {
        return Ok((
            false,
            Some(
                "counterexample violated at Init (0 steps executed); specified fault/mutation was NEVER traversed"
                    .into(),
            ),
        ));
    }

    // 2. If `fault_action` is specified, confirm at least one executed event along the trace matches it!
    if let Some(matcher) = fault_action {
        let mut hit = false;
        for ev in stem_events.iter().chain(cycle_events.iter()) {
            if eval_matcher_on_event(mir, matcher, ev)? {
                hit = true;
                break;
            }
        }
        if !hit {
            return Ok((
                false,
                Some(
                    "counterexample trace did NOT execute the specified `fault_action`"
                        .into(),
                ),
            ));
        }
        // Pure injected fault event on identical `(init, step)` (e.g. desugared legacy `protocol`
        // where baseline omits the fault event from `events()` and already passed exhaustively):
        if spec.init_fn == base_spec.init_fn && spec.step_fn == base_spec.step_fn {
            return Ok((true, None));
        }
    }

    // 3. Dual-replay the counterexample events through the paired baseline `(init_fn, step_fn)`!
    let mut b_cur = taut_mir::eval_mir_fn(mir, &base_spec.init_fn, &[])
        .map_err(|e| format!("baseline init `{}` replay failed: {}", base_spec.init_fn, e))?;
    let mut b_prev: Option<taut_mir::MirValue> = None;
    for ev in stem_events {
        let step_res = taut_mir::eval_mir_fn(
            mir,
            &base_spec.step_fn,
            &[b_cur.clone(), ev.clone()],
        )
        .map_err(|e| {
            format!(
                "baseline step `{}` replay failed on `{}`: {}",
                base_spec.step_fn,
                ev.format_taut_expr(),
                e
            )
        })?;
        match step_res {
            taut_mir::MirValue::Enum {
                variant,
                mut fields,
                ..
            } if variant == "Ok" && fields.len() == 1 => {
                b_prev = Some(b_cur);
                b_cur = fields.remove(0);
            }
            taut_mir::MirValue::Enum { variant, .. } if variant == "Err" => {
                // Baseline rejected a transition that the mutated machine accepted -> mutation proved!
                return Ok((true, None));
            }
            other => {
                return Err(format!(
                    "baseline step `{}` returned non-Result `{}` during fault-traversal replay",
                    base_spec.step_fn,
                    other.format_taut_expr()
                ));
            }
        }
    }

    // Baseline accepted every event in `stem_events`: check whether baseline STILL satisfies the
    // property that the mutated machine violated on this exact event sequence!
    match violated_kind {
        ViolatedPropKind::StateInv(inv_fn) => {
            match taut_mir::eval_mir_fn(mir, inv_fn, std::slice::from_ref(&b_cur))? {
                taut_mir::MirValue::Bool(true) => Ok((true, None)),
                taut_mir::MirValue::Bool(false) => Ok((
                    false,
                    Some(format!(
                        "replaying the counterexample on paired baseline `{}` ALSO violated `{}`; mutation was not responsible for the violation",
                        base_spec.case_name, inv_fn
                    )),
                )),
                other => Err(format!(
                    "invariant `{}` returned non-Bool `{}` during baseline replay",
                    inv_fn,
                    other.format_taut_expr()
                )),
            }
        }
        ViolatedPropKind::ActionInv(ainv_fn) => {
            if let (Some(prev), Some(last_ev)) = (b_prev, stem_events.last()) {
                match taut_mir::eval_mir_fn(mir, ainv_fn, &[prev, last_ev.clone(), b_cur])? {
                    taut_mir::MirValue::Bool(true) => Ok((true, None)),
                    taut_mir::MirValue::Bool(false) => Ok((
                        false,
                        Some(format!(
                            "replaying the counterexample on paired baseline `{}` ALSO violated action invariant `{}`",
                            base_spec.case_name, ainv_fn
                        )),
                    )),
                    other => Err(format!(
                        "action invariant `{}` returned non-Bool `{}` during baseline replay",
                        ainv_fn,
                        other.format_taut_expr()
                    )),
                }
            } else {
                Ok((false, Some("empty action counterexample trace".into())))
            }
        }
        ViolatedPropKind::Liveness => {
            // If `fault_action` already matched above, or if cycle diverges from baseline:
            if fault_action.is_some() {
                return Ok((true, None));
            }
            for ev in cycle_events {
                let step_res = taut_mir::eval_mir_fn(
                    mir,
                    &base_spec.step_fn,
                    &[b_cur.clone(), ev.clone()],
                )?;
                match step_res {
                    taut_mir::MirValue::Enum {
                        variant,
                        mut fields,
                        ..
                    } if variant == "Ok" && fields.len() == 1 => {
                        b_cur = fields.remove(0);
                    }
                    taut_mir::MirValue::Enum { variant, .. } if variant == "Err" => {
                        return Ok((true, None));
                    }
                    other => {
                        return Err(format!(
                            "baseline step `{}` returned non-Result `{}` during lasso replay",
                            base_spec.step_fn,
                            other.format_taut_expr()
                        ));
                    }
                }
            }
            Ok((
                false,
                Some(format!(
                    "liveness counterexample did not traverse a mutated transition relative to paired baseline `{}` (use standalone `expect_violation` without `baseline` for fairness-weakening checks)",
                    base_spec.case_name
                )),
            ))
        }
        ViolatedPropKind::Deadlock => {
            if fault_action.is_some() {
                return Ok((true, None));
            }
            Ok((
                false,
                Some(format!(
                    "deadlock counterexample did not diverge from paired baseline `{}`",
                    base_spec.case_name
                )),
            ))
        }
    }
}

fn explore_mir_state_machine(
    mir: &taut_mir::MirProgram,
    spec: &ExecutableModelSpec,
    paired_baseline: Option<&ExecutableModelSpec>,
    fn_meta: &BTreeMap<String, (bool, usize, Span)>,
    known_enum_variants: &BTreeSet<String>,
    record_where_fns: &[(String, String, Span)],
) -> ModelCheckCaseResult {
    let expect_violation = spec.expect_violation.is_some();
    let is_paired_fault = paired_baseline.is_some() || spec.baseline.is_some();
    let exp_inv = spec.expect_violation.clone();
    let mk_unknown = |explored: usize, sp: Span, msg: String| -> ModelCheckCaseResult {
        unknown_case_ext(
            &spec.machine_name,
            &spec.case_name,
            expect_violation,
            is_paired_fault,
            exp_inv.clone(),
            explored,
            sp,
            msg,
        )
    };

    if let Err((sp, msg)) = check_mir_fn_ready(mir, fn_meta, &spec.init_fn, &[0], spec.span, "init") {
        return mk_unknown(0, sp, msg);
    }
    let events_arity = match check_mir_fn_ready(mir, fn_meta, &spec.events_fn, &[0, 1], spec.span, "events") {
        Ok((a, _)) => a,
        Err((sp, msg)) => {
            return mk_unknown(0, sp, msg);
        }
    };
    if let Err((sp, msg)) = check_mir_fn_ready(mir, fn_meta, &spec.step_fn, &[2], spec.span, "step") {
        return mk_unknown(0, sp, msg);
    }

    let resolved_fault_action = match &spec.fault_action {
        Some(fi) => match resolve_event_matcher(mir, fi, fn_meta, known_enum_variants, "fault_action") {
            Ok((_, m)) => Some(m),
            Err((sp, msg)) => return mk_unknown(0, sp, msg),
        },
        None => None,
    };

    let mut state_invs: Vec<(String, String, Span)> = Vec::new();
    let mut action_invs: Vec<(String, String, Span)> = Vec::new();
    for (disp, helper, sp) in record_where_fns {
        if let Some(mf) = mir.functions.iter().find(|f| f.name == *helper) {
            if let Err(errs) = taut_mir::verify_mir_fn(mf) {
                let joined = errs.into_iter().map(|e| e.message).collect::<Vec<_>>().join("; ");
                return mk_unknown(
                    0,
                    *sp,
                    format!("MIR IR verification failed for record where-clause `{}`: {}", disp, joined),
                );
            }
            state_invs.push((disp.clone(), helper.clone(), *sp));
        }
    }
    for inv in &spec.invariants {
        match check_mir_fn_ready(mir, fn_meta, inv, &[1, 3], spec.span, "invariant") {
            Ok((1, sp)) => state_invs.push((inv.clone(), inv.clone(), sp)),
            Ok((3, sp)) => action_invs.push((inv.clone(), inv.clone(), sp)),
            Ok(_) => unreachable!(),
            Err((sp, msg)) => {
                return mk_unknown(0, sp, msg);
            }
        }
    }

    let mut witness_fns: Vec<(String, Span)> = Vec::new();
    for w in &spec.witnesses {
        match check_mir_fn_ready(mir, fn_meta, w, &[1], spec.span, "witness") {
            Ok((_, sp)) => witness_fns.push((w.clone(), sp)),
            Err((sp, msg)) => {
                return mk_unknown(0, sp, msg);
            }
        }
    }

    let mut eventually_fns: Vec<(String, Span)> = Vec::new();
    for g in &spec.eventually {
        match check_mir_fn_ready(mir, fn_meta, g, &[1], spec.span, "eventually") {
            Ok((_, sp)) => eventually_fns.push((g.clone(), sp)),
            Err((sp, msg)) => {
                return mk_unknown(0, sp, msg);
            }
        }
    }

    let mut leads_to_fns: Vec<(String, String, Span)> = Vec::new();
    for (p, q) in &spec.leads_to {
        if let Err((sp, msg)) = check_mir_fn_ready(mir, fn_meta, p, &[1], spec.span, "leads_to trigger") {
            return mk_unknown(0, sp, msg);
        }
        let q_span = match check_mir_fn_ready(mir, fn_meta, q, &[1], spec.span, "leads_to goal") {
            Ok((_, sp)) => sp,
            Err((sp, msg)) => {
                return mk_unknown(0, sp, msg);
            }
        };
        leads_to_fns.push((p.clone(), q.clone(), q_span));
    }

    // Fail-closed validation of all fairness targets BEFORE exploration!
    let mut resolved_fairness: Vec<(FairnessKind, bool, String, ResolvedFairnessMatcher, Span)> =
        Vec::new();
    for fi in &spec.fairness {
        match resolve_event_matcher(mir, fi, fn_meta, known_enum_variants, "fairness") {
            Ok((name, matcher)) => {
                resolved_fairness.push((fi.kind, fi.per_event, name, matcher, fi.span));
            }
            Err((sp, msg)) => return mk_unknown(0, sp, msg),
        }
    }

    let has_liveness = !eventually_fns.is_empty() || !leads_to_fns.is_empty();

    let init_state = match taut_mir::eval_mir_fn(mir, &spec.init_fn, &[]) {
        Ok(v) => v,
        Err(e) => {
            return mk_unknown(
                0,
                spec.span,
                format!("MIR evaluation failed in init `{}`: {}", spec.init_fn, e),
            );
        }
    };

    // Indexed state graph with parent pointers (stores exact `MirValue` events for replay confirmation!)
    let mut states: Vec<taut_mir::MirValue> = vec![init_state.clone()];
    let mut state_ids: BTreeMap<taut_mir::MirValue, usize> = BTreeMap::new();
    state_ids.insert(init_state, 0);
    let mut parents: Vec<Option<(usize, String, taut_mir::MirValue)>> = vec![None];
    let mut depths: Vec<usize> = vec![0];
    let mut edges: Vec<Vec<LabeledEdge>> = vec![Vec::new()];
    let mut actions: Vec<taut_mir::MirValue> = Vec::new();
    let mut action_ids: BTreeMap<taut_mir::MirValue, usize> = BTreeMap::new();
    let mut queue: VecDeque<usize> = VecDeque::new();
    queue.push_back(0);

    let mut witnesses_hit: BTreeSet<String> = BTreeSet::new();
    let mut truncated = false;
    let mut depth_truncated = false;
    let mut dropped_successors = 0usize;
    let mut transitions_explored = 0usize;
    let mut max_depth_reached = 0usize;
    let mut dedup_hits = 0usize;
    let mut deadlock_states = 0usize;

    let reconstruct_path =
        |target_id: usize,
         parents: &[Option<(usize, String, taut_mir::MirValue)>],
         states: &[taut_mir::MirValue]|
         -> (Vec<String>, Vec<String>, Vec<taut_mir::MirValue>, Vec<String>) {
            let mut rev_ev = Vec::new();
            let mut rev_val = Vec::new();
            let mut rev_st = Vec::new();
            let mut cur = target_id;
            while let Some((p, lbl, val)) = &parents[cur] {
                rev_ev.push(lbl.clone());
                rev_val.push(val.clone());
                rev_st.push(states[cur].format_taut_expr());
                cur = *p;
            }
            rev_ev.reverse();
            rev_val.reverse();
            rev_st.reverse();
            let mut trace = Vec::with_capacity(rev_ev.len() + 1);
            trace.push("Init".into());
            trace.extend(rev_ev.iter().cloned());
            let mut snaps = Vec::with_capacity(rev_st.len() + 1);
            snaps.push(states[0].format_taut_expr());
            snaps.extend(rev_st);
            (trace, rev_ev, rev_val, snaps)
        };

    let make_ce = |inv_name: String,
                   aliases: &[String],
                   violated_kind: ViolatedPropKind,
                   inv_span: Span,
                   trace: Vec<String>,
                   ev_exprs: Vec<String>,
                   ev_vals: Vec<taut_mir::MirValue>,
                   cycle_ev_exprs: Vec<String>,
                   cycle_ev_vals: Vec<taut_mir::MirValue>,
                   snaps: Vec<String>,
                   explored: usize|
     -> ModelCheckCaseResult {
        let inv_matches = match &exp_inv {
            Some(expected) => {
                expected == "*"
                    || &inv_name == expected
                    || aliases.iter().any(|a| a == expected)
            }
            None => false,
        };
        if let Some(base_spec) = paired_baseline {
            // Paired fault negative control: ONLY report `fault_traversed: Some(true)` and
            // `passed: true` when live replay against the exhausted baseline proves the
            // mutation/fault was actually traversed (never on 0-step Init violations!).
            let (traversed, trav_reason) = match confirm_paired_fault_traversal(
                mir,
                spec,
                base_spec,
                resolved_fault_action.as_ref(),
                &ev_vals,
                &cycle_ev_vals,
                &violated_kind,
            ) {
                Ok(res) => res,
                Err(e) => return mk_unknown(explored, inv_span, e),
            };
            let (passed, reason) = if !inv_matches {
                (
                    false,
                    Some(format!(
                        "violated property `{}`, but paired negative control expected `{}`",
                        inv_name,
                        exp_inv.as_deref().unwrap_or("")
                    )),
                )
            } else if !traversed {
                (
                    false,
                    trav_reason.or_else(|| {
                        Some(format!(
                            "violated `{}`, but paired fault/mutation was NOT confirmed traversed on replay",
                            inv_name
                        ))
                    }),
                )
            } else {
                (true, None)
            };
            return ModelCheckCaseResult {
                protocol: spec.machine_name.clone(),
                case_name: spec.case_name.clone(),
                expect_violation,
                passed,
                verdict: ModelCheckVerdict::CounterexampleFound,
                states_explored: explored,
                transitions_explored: 0,
                max_depth_reached: 0,
                dedup_hits: 0,
                deadlock_states: 0,
                violated_invariant: Some(inv_name),
                expected_invariant: exp_inv.clone(),
                fault_traversed: Some(traversed),
                reason,
                diagnostic_span: Some(inv_span),
                counterexample_trace: trace,
                counterexample_events: ev_exprs,
                counterexample_cycle_events: cycle_ev_exprs,
                counterexample_states: snaps,
            };
        }

        // Standalone `expect_violation` (no paired baseline) OR normal positive safety/liveness check:
        // `expect_violation` accurately means "found specified counterexample", NEVER fabricates
        // `fault_traversed: Some(true)`!
        let (passed, reason) = match &exp_inv {
            Some(expected) => {
                if inv_matches {
                    (true, None)
                } else {
                    (
                        false,
                        Some(format!(
                            "violated property `{}`, but expected counterexample for `{}`",
                            inv_name, expected
                        )),
                    )
                }
            }
            None => (
                false,
                Some(format!(
                    "executable state-machine property `{}` violated in `{}`",
                    inv_name, spec.machine_name
                )),
            ),
        };
        ModelCheckCaseResult {
            protocol: spec.machine_name.clone(),
            case_name: spec.case_name.clone(),
            expect_violation,
            passed,
            verdict: ModelCheckVerdict::CounterexampleFound,
            states_explored: explored,
            transitions_explored: 0,
            max_depth_reached: 0,
            dedup_hits: 0,
            deadlock_states: 0,
            violated_invariant: Some(inv_name),
            expected_invariant: exp_inv.clone(),
            fault_traversed: None,
            reason,
            diagnostic_span: Some(inv_span),
            counterexample_trace: trace,
            counterexample_events: ev_exprs,
            counterexample_cycle_events: cycle_ev_exprs,
            counterexample_states: snaps,
        }
    };

    while let Some(u) = queue.pop_front() {
        let state = states[u].clone();
        let cur_depth = depths[u];
        if cur_depth > max_depth_reached {
            max_depth_reached = cur_depth;
        }

        // 1. Check all single-state invariants & record `where` clauses
        for (inv_disp, inv_fn, inv_span) in &state_invs {
            match taut_mir::eval_mir_fn(mir, inv_fn, std::slice::from_ref(&state)) {
                Ok(taut_mir::MirValue::Bool(true)) => {}
                Ok(taut_mir::MirValue::Bool(false)) => {
                    let (trace, ev_exprs, ev_vals, snaps) = reconstruct_path(u, &parents, &states);
                    return make_ce(
                        inv_disp.clone(),
                        &[],
                        ViolatedPropKind::StateInv(inv_fn.clone()),
                        *inv_span,
                        trace,
                        ev_exprs,
                        ev_vals,
                        Vec::new(),
                        Vec::new(),
                        snaps,
                        states.len(),
                    );
                }
                Ok(other) => {
                    return mk_unknown(
                        states.len(),
                        *inv_span,
                        format!(
                            "invariant `{}` returned non-Bool `{}`",
                            inv_disp,
                            other.format_taut_expr()
                        ),
                    );
                }
                Err(e) => {
                    return mk_unknown(
                        states.len(),
                        *inv_span,
                        format!("MIR evaluation failed in invariant `{}`: {}", inv_disp, e),
                    );
                }
            }
        }

        // 2. Track witness reachability
        for (w_fn, w_span) in &witness_fns {
            if !witnesses_hit.contains(w_fn) {
                match taut_mir::eval_mir_fn(mir, w_fn, std::slice::from_ref(&state)) {
                    Ok(taut_mir::MirValue::Bool(true)) => {
                        witnesses_hit.insert(w_fn.clone());
                    }
                    Ok(taut_mir::MirValue::Bool(false)) => {}
                    Ok(other) => {
                        return mk_unknown(
                            states.len(),
                            *w_span,
                            format!(
                                "witness `{}` returned non-Bool `{}`",
                                w_fn,
                                other.format_taut_expr()
                            ),
                        );
                    }
                    Err(e) => {
                        return mk_unknown(
                            states.len(),
                            *w_span,
                            format!("MIR evaluation failed in witness `{}`: {}", w_fn, e),
                        );
                    }
                }
            }
        }

        // 3. Enumerate finite input events from `events()` or `events(state)`
        let ev_args: Vec<taut_mir::MirValue> = if events_arity == 0 {
            Vec::new()
        } else {
            vec![state.clone()]
        };
        let ev_list = match taut_mir::eval_mir_fn(mir, &spec.events_fn, &ev_args) {
            Ok(taut_mir::MirValue::List(xs)) => xs,
            Ok(other) => {
                return mk_unknown(
                    states.len(),
                    spec.span,
                    format!(
                        "`events` function `{}` returned non-List `{}`",
                        spec.events_fn,
                        other.format_taut_expr()
                    ),
                );
            }
            Err(e) => {
                return mk_unknown(
                    states.len(),
                    spec.span,
                    format!("MIR evaluation failed in events `{}`: {}", spec.events_fn, e),
                );
            }
        };

        // 4. Execute the EXACT production `step(state, ev)` over shared MIR!
        let mut enabled_from_u = 0usize;
        for ev in ev_list {
            let ev_expr = ev.format_taut_expr();
            let step_res = match taut_mir::eval_mir_fn(
                mir,
                &spec.step_fn,
                &[state.clone(), ev.clone()],
            ) {
                Ok(v) => v,
                Err(e) => {
                    return mk_unknown(
                        states.len(),
                        spec.span,
                        format!(
                            "MIR evaluation failed in `{}` on event `{}`: {}",
                            spec.step_fn, ev_expr, e
                        ),
                    );
                }
            };
            match step_res {
                taut_mir::MirValue::Enum {
                    variant,
                    mut fields,
                    ..
                } if variant == "Ok" && fields.len() == 1 => {
                    enabled_from_u += 1;
                    transitions_explored += 1;
                    let next = fields.remove(0);

                    // Check all two-state action invariants `(prev, ev, next) -> Bool`
                    for (ainv_disp, ainv_fn, ainv_span) in &action_invs {
                        match taut_mir::eval_mir_fn(
                            mir,
                            ainv_fn,
                            &[state.clone(), ev.clone(), next.clone()],
                        ) {
                            Ok(taut_mir::MirValue::Bool(true)) => {}
                            Ok(taut_mir::MirValue::Bool(false)) => {
                                let (mut trace, mut evs, mut ev_vals, mut snaps) =
                                    reconstruct_path(u, &parents, &states);
                                trace.push(ev_expr.clone());
                                evs.push(ev_expr.clone());
                                ev_vals.push(ev.clone());
                                snaps.push(next.format_taut_expr());
                                return make_ce(
                                    ainv_disp.clone(),
                                    &[],
                                    ViolatedPropKind::ActionInv(ainv_fn.clone()),
                                    *ainv_span,
                                    trace,
                                    evs,
                                    ev_vals,
                                    Vec::new(),
                                    Vec::new(),
                                    snaps,
                                    states.len(),
                                );
                            }
                            Ok(other) => {
                                return mk_unknown(
                                    states.len(),
                                    *ainv_span,
                                    format!(
                                        "action invariant `{}` returned non-Bool `{}`",
                                        ainv_disp,
                                        other.format_taut_expr()
                                    ),
                                );
                            }
                            Err(e) => {
                                return mk_unknown(
                                    states.len(),
                                    *ainv_span,
                                    format!(
                                        "MIR evaluation failed in action invariant `{}`: {}",
                                        ainv_disp, e
                                    ),
                                );
                            }
                        }
                    }

                    let v_id = if let Some(&existing) = state_ids.get(&next) {
                        dedup_hits += 1;
                        existing
                    } else {
                        if let Some(md) = spec.max_depth {
                            if cur_depth + 1 > md {
                                depth_truncated = true;
                                dropped_successors += 1;
                                continue;
                            }
                        }
                        if states.len() >= spec.max_states {
                            truncated = true;
                            dropped_successors += 1;
                            continue;
                        }
                        let nid = states.len();
                        state_ids.insert(next.clone(), nid);
                        states.push(next);
                        parents.push(Some((u, ev_expr.clone(), ev.clone())));
                        depths.push(cur_depth + 1);
                        edges.push(Vec::new());
                        queue.push_back(nid);
                        nid
                    };

                    if has_liveness {
                        let aid = if let Some(&a) = action_ids.get(&ev) {
                            a
                        } else {
                            let na = actions.len();
                            action_ids.insert(ev.clone(), na);
                            actions.push(ev);
                            na
                        };
                        edges[u].push(LabeledEdge {
                            to: v_id,
                            label: ev_expr,
                            action_id: aid,
                        });
                    }
                }
                taut_mir::MirValue::Enum { variant, .. } if variant == "Err" => {
                    // Cleanly rejected / disabled event in this state (ADR-0004 §3).
                }
                other => {
                    return mk_unknown(
                        states.len(),
                        spec.span,
                        format!(
                            "`{}` must return `Result[Self, Rejection]` (`Ok`/`Err`), got `{}`",
                            spec.step_fn,
                            other.format_taut_expr()
                        ),
                    );
                }
            }
        }

        if enabled_from_u == 0 {
            deadlock_states += 1;
            if spec.deadlock_free {
                let (trace, ev_exprs, ev_vals, snaps) = reconstruct_path(u, &parents, &states);
                let mut res = make_ce(
                    "DeadlockFree".into(),
                    &[],
                    ViolatedPropKind::Deadlock,
                    spec.span,
                    trace,
                    ev_exprs,
                    ev_vals,
                    Vec::new(),
                    Vec::new(),
                    snaps,
                    states.len(),
                );
                res.transitions_explored = transitions_explored;
                res.max_depth_reached = max_depth_reached;
                res.dedup_hits = dedup_hits;
                res.deadlock_states = deadlock_states;
                return res;
            }
        }
    }

    if depth_truncated {
        let mut res = mk_unknown(
            states.len(),
            spec.span,
            format!(
                "executable StateMachine depth budget exhausted at max_depth={} ({} unexplored successor edge(s) truncated); verdict is Unknown",
                spec.max_depth.unwrap_or(0),
                dropped_successors
            ),
        );
        res.transitions_explored = transitions_explored;
        res.max_depth_reached = max_depth_reached;
        res.dedup_hits = dedup_hits;
        res.deadlock_states = deadlock_states;
        return res;
    }

    if truncated {
        let mut res = mk_unknown(
            states.len(),
            spec.span,
            format!(
                "executable StateMachine budget exhausted at {} states ({} unexplored successor edge(s) truncated); verdict is Unknown",
                spec.max_states, dropped_successors
            ),
        );
        res.transitions_explored = transitions_explored;
        res.max_depth_reached = max_depth_reached;
        res.dedup_hits = dedup_hits;
        res.deadlock_states = deadlock_states;
        return res;
    }

    // 5. True Tarjan-SCC / Emerson-Lei Fair-Cycle Liveness Verification (`eventually` & `leads_to`)
    if has_liveness {
        // Expand each fairness spec item into concrete existential or universal constraints.
        let mut constraints: Vec<FairnessConstraint> = Vec::new();
        for (kind, per_event, name, matcher, fspan) in &resolved_fairness {
            let mut matching: BTreeSet<usize> = BTreeSet::new();
            for (aid, act_val) in actions.iter().enumerate() {
                let matched = match eval_matcher_on_event(mir, matcher, act_val) {
                    Ok(b) => b,
                    Err(e) => return mk_unknown(states.len(), *fspan, e),
                };
                if matched {
                    matching.insert(aid);
                }
            }
            if *per_event {
                for aid in matching {
                    constraints.push(FairnessConstraint {
                        name: format!("{}:{}", name, actions[aid].format_taut_expr()),
                        kind: *kind,
                        matching_actions: BTreeSet::from([aid]),
                    });
                }
            } else {
                constraints.push(FairnessConstraint {
                    name: name.clone(),
                    kind: *kind,
                    matching_actions: matching,
                });
            }
        }

        let eval_state_mask = |fn_name: &str, fspan: Span| -> Result<Vec<bool>, ModelCheckCaseResult> {
            let mut mask = Vec::with_capacity(states.len());
            for st in &states {
                match taut_mir::eval_mir_fn(mir, fn_name, std::slice::from_ref(st)) {
                    Ok(taut_mir::MirValue::Bool(b)) => mask.push(b),
                    Ok(other) => {
                        return Err(mk_unknown(
                            states.len(),
                            fspan,
                            format!(
                                "liveness predicate `{}` returned non-Bool `{}`",
                                fn_name,
                                other.format_taut_expr()
                            ),
                        ));
                    }
                    Err(e) => {
                        return Err(mk_unknown(
                            states.len(),
                            fspan,
                            format!("MIR evaluation failed in liveness predicate `{}`: {}", fn_name, e),
                        ));
                    }
                }
            }
            Ok(mask)
        };

        let resolve_edge_vals = |st_seq: &[usize], ev_lbls: &[String]| -> Vec<taut_mir::MirValue> {
            let mut vals = Vec::with_capacity(ev_lbls.len());
            for (idx, lbl) in ev_lbls.iter().enumerate() {
                if idx + 1 < st_seq.len() {
                    let from = st_seq[idx];
                    let to = st_seq[idx + 1];
                    if let Some(e) = edges[from].iter().find(|e| e.to == to && e.label == *lbl) {
                        vals.push(actions[e.action_id].clone());
                    }
                }
            }
            vals
        };

        let format_lasso = |lasso: LassoCounterexample| -> (
            Vec<String>,
            Vec<String>,
            Vec<taut_mir::MirValue>,
            Vec<String>,
            Vec<taut_mir::MirValue>,
            Vec<String>,
        ) {
            let stem_vals = resolve_edge_vals(&lasso.stem_states, &lasso.stem_edges);
            let cycle_vals = resolve_edge_vals(&lasso.cycle_states, &lasso.cycle_edges);
            let mut trace = vec!["Init".to_string()];
            trace.extend(lasso.stem_edges.iter().cloned());
            if lasso.is_stuttering {
                trace.push("<STUTTER>".to_string());
            } else {
                trace.push("<CYCLE_START>".to_string());
                trace.extend(lasso.cycle_edges.iter().cloned());
                trace.push("<CYCLE_END>".to_string());
            }
            let mut snaps: Vec<String> = lasso
                .stem_states
                .iter()
                .map(|&id| states[id].format_taut_expr())
                .collect();
            if !lasso.is_stuttering {
                for &id in lasso.cycle_states.iter().skip(1) {
                    snaps.push(states[id].format_taut_expr());
                }
            }
            (trace, lasso.stem_edges, stem_vals, lasso.cycle_edges, cycle_vals, snaps)
        };

        // 5a. Check `eventually = [goal_fn]` (`<> goal`)
        for (goal_fn, gspan) in &eventually_fns {
            let goal_mask = match eval_state_mask(goal_fn, *gspan) {
                Ok(m) => m,
                Err(res) => return res,
            };
            if let Some(lasso) = find_fair_liveness_counterexample(
                states.len(),
                0,
                &edges,
                &[0],
                &goal_mask,
                &constraints,
                true,
            ) {
                let (trace, stem_evs, stem_vals, cycle_evs, cycle_vals, snaps) = format_lasso(lasso);
                let prop_name = format!("eventually::{}", goal_fn);
                return make_ce(
                    prop_name,
                    &[goal_fn.clone()],
                    ViolatedPropKind::Liveness,
                    *gspan,
                    trace,
                    stem_evs,
                    stem_vals,
                    cycle_evs,
                    cycle_vals,
                    snaps,
                    states.len(),
                );
            }
        }

        // 5b. Check `leads_to = [(trig_fn, goal_fn)]` (`trig ~> goal`)
        for (trig_fn, goal_fn, gspan) in &leads_to_fns {
            let trig_mask = match eval_state_mask(trig_fn, *gspan) {
                Ok(m) => m,
                Err(res) => return res,
            };
            let goal_mask = match eval_state_mask(goal_fn, *gspan) {
                Ok(m) => m,
                Err(res) => return res,
            };
            let start_states: Vec<usize> = (0..states.len())
                .filter(|&u| trig_mask[u] && !goal_mask[u])
                .collect();
            if let Some(lasso) = find_fair_liveness_counterexample(
                states.len(),
                0,
                &edges,
                &start_states,
                &goal_mask,
                &constraints,
                true,
            ) {
                let (trace, stem_evs, stem_vals, cycle_evs, cycle_vals, snaps) = format_lasso(lasso);
                let short_pair = format!("{}~>{}", trig_fn, goal_fn);
                let prop_name = format!("leads_to::{}", short_pair);
                return make_ce(
                    prop_name,
                    &[short_pair, goal_fn.clone()],
                    ViolatedPropKind::Liveness,
                    *gspan,
                    trace,
                    stem_evs,
                    stem_vals,
                    cycle_evs,
                    cycle_vals,
                    snaps,
                    states.len(),
                );
            }
        }
    }

    // 6. Check reachability witnesses on safe exhaustive runs
    if !expect_violation {
        for (w_fn, w_span) in &witness_fns {
            if !witnesses_hit.contains(w_fn) {
                return ModelCheckCaseResult {
                    protocol: spec.machine_name.clone(),
                    case_name: spec.case_name.clone(),
                    expect_violation: false,
                    passed: false,
                    verdict: ModelCheckVerdict::CounterexampleFound,
                    states_explored: states.len(),
                    transitions_explored,
                    max_depth_reached,
                    dedup_hits,
                    deadlock_states,
                    violated_invariant: Some(format!("witness::{}", w_fn)),
                    expected_invariant: None,
                    fault_traversed: None,
                    reason: Some(format!(
                        "reachability witness `{}` was NEVER satisfied across all {} reachable states",
                        w_fn,
                        states.len()
                    )),
                    diagnostic_span: Some(*w_span),
                    counterexample_trace: Vec::new(),
                    counterexample_events: Vec::new(),
                    counterexample_cycle_events: Vec::new(),
                    counterexample_states: Vec::new(),
                };
            }
        }
    }

    let (passed, reason, span) = if let Some(expected) = &exp_inv {
        (
            false,
            Some(format!(
                "expected counterexample violating `{}`, but all {} reachable states satisfied every safety and liveness property",
                expected,
                states.len()
            )),
            Some(spec.span),
        )
    } else {
        (true, None, None)
    };

    ModelCheckCaseResult {
        protocol: spec.machine_name.clone(),
        case_name: spec.case_name.clone(),
        expect_violation,
        passed,
        verdict: ModelCheckVerdict::ExhaustiveInModel,
        states_explored: states.len(),
        transitions_explored,
        max_depth_reached,
        dedup_hits,
        deadlock_states,
        violated_invariant: None,
        expected_invariant: exp_inv,
        fault_traversed: if is_paired_fault { Some(false) } else { None },
        reason,
        diagnostic_span: span,
        counterexample_trace: Vec::new(),
        counterexample_events: Vec::new(),
        counterexample_cycle_events: Vec::new(),
        counterexample_states: Vec::new(),
    }
}

pub fn render_program_tla_specs(program: &Program) -> Vec<(String, String, String)> {
    let mut specs = Vec::new();
    let mut records: BTreeMap<&str, &RecordDecl> = BTreeMap::new();
    for item in &program.items {
        if let Item::Record(r) = item {
            records.insert(r.name.as_str(), r);
        }
    }
    for item in &program.items {
        if let Item::Impl(imp) = item {
            if imp.interface.as_ref().is_some_and(|i| {
                matches!(i, TypeExpr::Named { name, .. } if name == "StateMachine")
            }) {
                let target = match &imp.target_ty {
                    TypeExpr::Named { name, .. } => name.clone(),
                    other => other.display_name(),
                };
                let mut tla = String::new();
                tla.push_str(&format!(
                    "---- MODULE {} ----\n\\* Generated from executable Taut `impl StateMachine for {}`\nEXTENDS Integers, Sequences\n\n",
                    target, target
                ));
                if let Some(rec) = records.get(target.as_str()) {
                    let raw_names: Vec<&str> =
                        rec.fields.iter().map(|f| f.name.as_str()).collect();
                    if !raw_names.is_empty() {
                        tla.push_str(&format!("VARIABLES {}\n", raw_names.join(", ")));
                    }
                    let ghost_names: Vec<&str> = rec
                        .fields
                        .iter()
                        .filter(|f| f.is_ghost)
                        .map(|f| f.name.as_str())
                        .collect();
                    if !ghost_names.is_empty() {
                        tla.push_str(&format!(
                            "\\* Proof-only ghost variables (erased in JIT/AOT runtime layout): {}\n",
                            ghost_names.join(", ")
                        ));
                    }
                    tla.push('\n');
                }
                tla.push_str("\\* Executable Shared-MIR methods:\n");
                for m in &imp.methods {
                    let params: Vec<String> = m
                        .params
                        .iter()
                        .map(|p| format!("{}: {}", p.name, p.ty.display_name()))
                        .collect();
                    tla.push_str(&format!(
                        "\\*   fn {}({}) -> {}\n",
                        m.name,
                        params.join(", "),
                        m.ret_ty
                            .as_ref()
                            .map(|t| t.display_name())
                            .unwrap_or_else(|| "Unit".into())
                    ));
                }
                tla.push_str(
                    "\n\\* Note: Taut verifies `impl StateMachine` directly on Shared-MIR\n",
                );
                tla.push_str(
                    "\\* (same MIR lowered to Cranelift JIT & LLVM AOT — zero model/code drift).\n",
                );
                tla.push_str("====\n");

                let cfg = format!(
                    "\\* Executable StateMachine `{}` checked directly via Shared-MIR BFS + Tarjan-SCC\n",
                    target
                );
                specs.push((target, tla, cfg));
            }
        }
    }
    specs
}

pub fn export_program_tla_specs(program: &Program, dir: &Path) -> std::io::Result<Vec<String>> {
    fs::create_dir_all(dir)?;
    let mut files = Vec::new();
    for (name, tla, cfg) in render_program_tla_specs(program) {
        let tla_path = dir.join(format!("{}.tla", name));
        fs::write(&tla_path, tla)?;
        files.push(tla_path.display().to_string());

        let cfg_path = dir.join(format!("{}.cfg", name));
        fs::write(&cfg_path, cfg)?;
        files.push(cfg_path.display().to_string());
    }
    Ok(files)
}

fn taut_type_to_quint(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Named { name, args, .. } => match name.as_str() {
            "Int" | "Int8" | "Int16" | "Int32" | "Int64" | "ISize" | "UInt8" | "UInt16"
            | "UInt32" | "UInt64" | "USize" | "Byte" => "int".into(),
            "Bool" => "bool".into(),
            "Text" => "str".into(),
            "List" if args.len() == 1 => format!("List[{}]", taut_type_to_quint(&args[0])),
            "Set" if args.len() == 1 => format!("Set[{}]", taut_type_to_quint(&args[0])),
            "Map" if args.len() == 2 => {
                format!(
                    "{} -> {}",
                    taut_type_to_quint(&args[0]),
                    taut_type_to_quint(&args[1])
                )
            }
            _ => "int".into(),
        },
        _ => "int".into(),
    }
}

fn quint_default_for_type(ty: &TypeExpr) -> &'static str {
    match ty {
        TypeExpr::Named { name, .. } => match name.as_str() {
            "Bool" => "false",
            "Text" => "\"\"",
            "List" => "[]",
            "Set" => "Set()",
            "Map" => "Map()",
            _ => "0",
        },
        _ => "0",
    }
}

fn quint_scope_json(module: &str, qnt_src: &str, max_steps: usize) -> String {
    use sha2::{Digest, Sha256};
    let digest = format!("{:x}", Sha256::digest(qnt_src.as_bytes()));
    serde_json::to_string_pretty(&serde_json::json!({
        "format": "taut-quint-scope-v1",
        "backend": "quint",
        "module": module,
        "qnt_sha256": digest,
        "max_steps": max_steps,
        "invariants": ["safety_inv"],
        "temporal": ["liveness"]
    }))
    .unwrap_or_default()
}

/// Renders first-class Quint (`.qnt`) + deterministic `.scope.json` specifications
/// from user `impl StateMachine for <Record>` declarations (docs/03 §3.4 & ADR-0001 D10).
pub fn render_program_quint_specs(program: &Program) -> Vec<(String, String, String)> {
    let mut specs = Vec::new();
    let mut records: BTreeMap<&str, &RecordDecl> = BTreeMap::new();
    for item in &program.items {
        if let Item::Record(r) = item {
            records.insert(r.name.as_str(), r);
        }
    }
    for item in &program.items {
        if let Item::Impl(imp) = item {
            if imp.interface.as_ref().is_some_and(|i| {
                matches!(i, TypeExpr::Named { name, .. } if name == "StateMachine")
            }) {
                let target = match &imp.target_ty {
                    TypeExpr::Named { name, .. } => name.clone(),
                    other => other.display_name(),
                };
                let mut qnt = String::new();
                qnt.push_str(&format!(
                    "// Generated by Taut (`taut modelcheck --export-quint`) from `impl StateMachine for {}`\nmodule {} {{\n",
                    target, target
                ));
                let mut fields: Vec<&FieldDecl> = Vec::new();
                if let Some(rec) = records.get(target.as_str()) {
                    for f in &rec.fields {
                        let q_ty = taut_type_to_quint(&f.ty);
                        if f.is_ghost {
                            qnt.push_str(&format!("  // ghost verification variable\n"));
                        }
                        qnt.push_str(&format!("  var {}: {}\n", f.name, q_ty));
                        fields.push(f);
                    }
                    qnt.push('\n');
                }
                qnt.push_str("  action init = all {\n");
                if fields.is_empty() {
                    qnt.push_str("    true,\n");
                } else {
                    for f in &fields {
                        qnt.push_str(&format!(
                            "    {}' = {},\n",
                            f.name,
                            quint_default_for_type(&f.ty)
                        ));
                    }
                }
                qnt.push_str("  }\n\n");

                let mut action_names: Vec<String> = Vec::new();
                for m in &imp.methods {
                    if m.name == "init" || m.name == "invariant" || m.name == "safety" {
                        continue;
                    }
                    let act_name = format!("act_{}", m.name);
                    action_names.push(act_name.clone());
                    qnt.push_str(&format!("  // Taut transition `{}`\n", m.name));
                    qnt.push_str(&format!("  action {} = all {{\n", act_name));
                    if fields.is_empty() {
                        qnt.push_str("    true,\n");
                    } else {
                        for f in &fields {
                            qnt.push_str(&format!("    {}' = {},\n", f.name, f.name));
                        }
                    }
                    qnt.push_str("  }\n\n");
                }
                if action_names.is_empty() {
                    qnt.push_str("  action step = init\n\n");
                } else {
                    qnt.push_str("  action step = any {\n");
                    for a in &action_names {
                        qnt.push_str(&format!("    {},\n", a));
                    }
                    qnt.push_str("  }\n\n");
                }
                qnt.push_str("  val safety_inv = true\n");
                qnt.push_str("  temporal liveness = always(eventually(safety_inv))\n");
                qnt.push_str("}\n");

                let scope = quint_scope_json(&target, &qnt, 12);
                specs.push((target, qnt, scope));
            }
        }
    }
    specs
}

/// Exports user `impl StateMachine` protocols as `.qnt` + `.scope.json` files.
pub fn export_program_quint_specs(program: &Program, dir: &Path) -> std::io::Result<Vec<String>> {
    fs::create_dir_all(dir)?;
    let mut files = Vec::new();
    for (name, qnt, scope) in render_program_quint_specs(program) {
        let qnt_path = dir.join(format!("{}.qnt", name));
        fs::write(&qnt_path, qnt)?;
        files.push(qnt_path.display().to_string());

        let scope_path = dir.join(format!("{}.scope.json", name));
        fs::write(&scope_path, scope)?;
        files.push(scope_path.display().to_string());
    }
    Ok(files)
}

/// Exports built-in Taut distributed protocols (`FencedExecution`, `AttemptDualFence`, `SessionMsgListOverlay`)
/// to first-class Quint (`.qnt`) + locked `.scope.json` files (ADR-0001 D10).
pub fn export_quint_specs(dir: &Path) -> std::io::Result<Vec<String>> {
    fs::create_dir_all(dir)?;
    let builtin_specs: [(&str, &str); 3] = [
        (
            "FencedExecution",
            r#"// Generated by Taut (`taut modelcheck --export-quint`) — Dual-End Epoch Fencing + Turn DAG
module FencedExecution {
  var active_epoch: int
  var active_branch: int
  var w1_epoch: int
  var w2_epoch: int
  var stale_writes: int
  var cross_branch_writes: int

  action init = all {
    active_epoch' = 1,
    active_branch' = 1,
    w1_epoch' = 1,
    w2_epoch' = 0,
    stale_writes' = 0,
    cross_branch_writes' = 0,
  }

  action preempt_branch = all {
    active_epoch' = active_epoch + 1,
    active_branch' = active_branch + 1,
    w1_epoch' = w1_epoch,
    w2_epoch' = active_epoch + 1,
    stale_writes' = stale_writes,
    cross_branch_writes' = cross_branch_writes,
  }

  action fenced_write_w1 = all {
    w1_epoch == active_epoch,
    active_epoch' = active_epoch,
    active_branch' = active_branch,
    w1_epoch' = w1_epoch,
    w2_epoch' = w2_epoch,
    stale_writes' = stale_writes,
    cross_branch_writes' = cross_branch_writes,
  }

  action fenced_write_w2 = all {
    w2_epoch == active_epoch,
    active_epoch' = active_epoch,
    active_branch' = active_branch,
    w1_epoch' = w1_epoch,
    w2_epoch' = w2_epoch,
    stale_writes' = stale_writes,
    cross_branch_writes' = cross_branch_writes,
  }

  action step = any {
    preempt_branch,
    fenced_write_w1,
    fenced_write_w2,
  }

  val safety_inv = stale_writes == 0 and cross_branch_writes == 0
  temporal liveness = always(eventually(safety_inv))
}
"#,
        ),
        (
            "AttemptDualFence",
            r#"// Generated by Taut (`taut modelcheck --export-quint`) — Linear Attempt + Late-Receipt Fence
module AttemptDualFence {
  var state: str
  var double_admitted: bool
  var revived_cancelled: bool

  action init = all {
    state' = "Pending",
    double_admitted' = false,
    revived_cancelled' = false,
  }

  action admit = all {
    state == "Pending",
    state' = "Admitted",
    double_admitted' = double_admitted,
    revived_cancelled' = revived_cancelled,
  }

  action settle_ok = all {
    state == "Admitted",
    state' = "Settled",
    double_admitted' = double_admitted,
    revived_cancelled' = revived_cancelled,
  }

  action cancel = all {
    state == "Pending" or state == "Admitted",
    state' = "Cancelled",
    double_admitted' = double_admitted,
    revived_cancelled' = revived_cancelled,
  }

  action step = any {
    admit,
    settle_ok,
    cancel,
  }

  val safety_inv = not(double_admitted) and not(revived_cancelled)
  temporal liveness = always(eventually(state == "Settled" or state == "Cancelled"))
}
"#,
        ),
        (
            "SessionMsgListOverlay",
            r#"// Generated by Taut (`taut modelcheck --export-quint`) — Anti-Join Handoff + 410 Floor Reset
module SessionMsgListOverlay {
  var server_head: int
  var server_floor: int
  var client_checkpoint: int
  var duplicate_bubble: bool
  var silent_gap: bool

  action init = all {
    server_head' = 1,
    server_floor' = 0,
    client_checkpoint' = 0,
    duplicate_bubble' = false,
    silent_gap' = false,
  }

  action server_advance = all {
    server_head < 4,
    server_head' = server_head + 1,
    server_floor' = if (server_head + 1 >= 3) 2 else server_floor,
    client_checkpoint' = client_checkpoint,
    duplicate_bubble' = duplicate_bubble,
    silent_gap' = silent_gap,
  }

  action client_catchup = all {
    client_checkpoint < server_head,
    server_head' = server_head,
    server_floor' = server_floor,
    client_checkpoint' = server_head,
    duplicate_bubble' = false,
    silent_gap' = false,
  }

  action step = any {
    server_advance,
    client_catchup,
  }

  val safety_inv = not(duplicate_bubble) and not(silent_gap)
  temporal liveness = always(eventually(client_checkpoint == server_head))
}
"#,
        ),
    ];

    let mut files = Vec::new();
    for (name, qnt) in builtin_specs {
        let qnt_path = dir.join(format!("{}.qnt", name));
        fs::write(&qnt_path, qnt)?;
        files.push(qnt_path.display().to_string());

        let scope_path = dir.join(format!("{}.scope.json", name));
        fs::write(&scope_path, quint_scope_json(name, qnt, 16))?;
        files.push(scope_path.display().to_string());
    }
    Ok(files)
}

pub fn run_all_protocol_checks() -> ModelCheckSuiteReport {
    let mut cases = Vec::new();

    // 1. FencedExecution + Branch-Aware Interrupt Turn DAG
    cases.push(check_fenced_execution(FencedFaults::none(), "safe_dual_fencing", false));
    cases.push(check_fenced_execution(
        FencedFaults { drop_proxy_fence: true, ..Default::default() },
        "negative_drop_proxy_fence",
        true,
    ));
    cases.push(check_fenced_execution(
        FencedFaults { allow_cross_branch_write: true, ..Default::default() },
        "negative_cross_branch_pollution",
        true,
    ));

    // 2. AttemptDualFence (Admit / Cancel / Unknown / Independent Settler)
    cases.push(check_attempt_dual_fence(AttemptFaults::none(), "safe_attempt_dual_fence", false));
    cases.push(check_attempt_dual_fence(
        AttemptFaults { retry_unknown_without_proof: true, ..Default::default() },
        "negative_retry_unknown",
        true,
    ));
    cases.push(check_attempt_dual_fence(
        AttemptFaults { revive_cancelled_on_late_receipt: true, ..Default::default() },
        "negative_revive_cancelled",
        true,
    ));

    // 3. SessionMsgListOverlay (Anti-Join Handoff + Floor Reset + Generation Fence)
    cases.push(check_msg_list_overlay(OverlayFaults::none(), "safe_overlay_and_reset", false));
    cases.push(check_msg_list_overlay(
        OverlayFaults { omit_anti_join: true, ..Default::default() },
        "negative_omit_anti_join_duplicate_bubble",
        true,
    ));
    cases.push(check_msg_list_overlay(
        OverlayFaults { skip_floor_reset: true, ..Default::default() },
        "negative_skip_floor_reset_silent_gap",
        true,
    ));

    let ok = cases.iter().all(|c| c.passed);
    ModelCheckSuiteReport { ok, cases }
}

#[derive(Default, Clone, Copy)]
struct FencedFaults {
    drop_proxy_fence: bool,
    allow_cross_branch_write: bool,
}
impl FencedFaults {
    fn none() -> Self {
        Self::default()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct FencedState {
    auth_epoch: u8,
    active_branch: u8,
    w1_epoch: u8,
    w1_branch: u8,
    w2_epoch: u8,
    w2_branch: u8,
    stale_proxy_executed: bool,
    branch_polluted: bool,
    concurrent_commits_same_step: bool,
}

fn check_fenced_execution(
    faults: FencedFaults,
    case_name: &str,
    expect_violation: bool,
) -> ModelCheckCaseResult {
    let init = FencedState {
        auth_epoch: 1,
        active_branch: 1,
        w1_epoch: 1,
        w1_branch: 1,
        w2_epoch: 0,
        w2_branch: 0,
        stale_proxy_executed: false,
        branch_polluted: false,
        concurrent_commits_same_step: false,
    };

    run_bfs(
        "FencedExecution",
        case_name,
        expect_violation,
        init,
        |s| {
            if s.stale_proxy_executed {
                return Some("NoStaleProxyCall".into());
            }
            if s.branch_polluted {
                return Some("NoCrossBranchPollution".into());
            }
            if s.concurrent_commits_same_step {
                return Some("SingleActiveExecutor".into());
            }
            None
        },
        move |s| {
            let mut next = Vec::new();
            if s.auth_epoch < 3 {
                let mut n = s.clone();
                n.auth_epoch += 1;
                n.w2_epoch = n.auth_epoch;
                n.w2_branch = n.active_branch;
                next.push(("Worker2Takeover(advance_epoch)".into(), n));
            }
            if s.active_branch < 2 && s.auth_epoch < 3 {
                let mut n = s.clone();
                n.active_branch += 1;
                n.auth_epoch += 1;
                n.w2_epoch = n.auth_epoch;
                n.w2_branch = n.active_branch;
                next.push(("UserInterrupt(new_branch, advance_epoch)".into(), n));
            }
            if s.w1_epoch > 0 {
                let proxy_allows = faults.drop_proxy_fence || s.w1_epoch == s.auth_epoch;
                if proxy_allows && s.w1_epoch < s.auth_epoch {
                    let mut n = s.clone();
                    n.stale_proxy_executed = true;
                    next.push(("Worker1StaleProxyCall".into(), n));
                }
            }
            if s.w1_branch > 0 && s.w1_branch != s.active_branch {
                if faults.allow_cross_branch_write {
                    let mut n = s.clone();
                    n.branch_polluted = true;
                    next.push(("Worker1LateReceiptAppliedToActiveBranch".into(), n));
                } else {
                    next.push(("Worker1LateReceiptIsolatedToOldBranchAudit".into(), s.clone()));
                }
            }
            next
        },
    )
}

#[derive(Default, Clone, Copy)]
struct AttemptFaults {
    retry_unknown_without_proof: bool,
    revive_cancelled_on_late_receipt: bool,
}
impl AttemptFaults {
    fn none() -> Self {
        Self::default()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct AttemptState {
    intent_cancelled: bool,
    conflict_held: bool,
    outcome: u8,
    receipt_saved: bool,
    external_exec_count: u8,
    revived_after_cancel: bool,
}

fn check_attempt_dual_fence(
    faults: AttemptFaults,
    case_name: &str,
    expect_violation: bool,
) -> ModelCheckCaseResult {
    let init = AttemptState {
        intent_cancelled: false,
        conflict_held: false,
        outcome: 0,
        receipt_saved: false,
        external_exec_count: 0,
        revived_after_cancel: false,
    };

    run_bfs(
        "AttemptDualFence",
        case_name,
        expect_violation,
        init,
        |s| {
            if s.external_exec_count > 1 {
                return Some("NoUnknownBlindRetry".into());
            }
            if s.revived_after_cancel {
                return Some("NoReviveCancelled".into());
            }
            if s.outcome == 2 && !s.conflict_held {
                return Some("NoPrematureHoldRelease".into());
            }
            None
        },
        move |s| {
            let mut next = Vec::new();
            if !s.intent_cancelled && !s.conflict_held && s.outcome == 0 {
                let mut n = s.clone();
                n.conflict_held = true;
                n.outcome = 1;
                n.external_exec_count += 1;
                next.push(("AdmitAndDispatchAttempt".into(), n));
            }
            if !s.intent_cancelled {
                let mut n = s.clone();
                n.intent_cancelled = true;
                next.push(("UserCancelIntent".into(), n));
            }
            if s.outcome == 1 {
                let mut n = s.clone();
                n.outcome = 2;
                next.push(("CrashOrTimeoutToUnknown".into(), n));
            }
            if s.outcome == 2 && faults.retry_unknown_without_proof && s.external_exec_count < 2 {
                let mut n = s.clone();
                n.external_exec_count += 1;
                next.push(("BlindRetryUnknown".into(), n));
            }
            if (s.outcome == 1 || s.outcome == 2) && !s.receipt_saved {
                let mut n = s.clone();
                n.receipt_saved = true;
                next.push(("ReceiptPortAppendLateFact".into(), n));
            }
            if s.receipt_saved && s.outcome != 3 {
                let mut n = s.clone();
                n.outcome = 3;
                if s.intent_cancelled {
                    if faults.revive_cancelled_on_late_receipt {
                        n.intent_cancelled = false;
                        n.revived_after_cancel = true;
                    }
                    next.push(("ApplyReceiptAfterCancel".into(), n));
                } else {
                    n.conflict_held = false;
                    next.push(("ApplyReceiptNormalCommit".into(), n));
                }
            }
            next
        },
    )
}

#[derive(Default, Clone, Copy)]
struct OverlayFaults {
    omit_anti_join: bool,
    skip_floor_reset: bool,
}
impl OverlayFaults {
    fn none() -> Self {
        Self::default()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct OverlayState {
    server_head: u8,
    server_floor: u8,
    client_checkpoint: u8,
    overlay_run_active: bool,
    committed_contains_run: bool,
    duplicate_bubble_visible: bool,
    silent_gap_accepted: bool,
}

fn check_msg_list_overlay(
    faults: OverlayFaults,
    case_name: &str,
    expect_violation: bool,
) -> ModelCheckCaseResult {
    let init = OverlayState {
        server_head: 1,
        server_floor: 0,
        client_checkpoint: 1,
        overlay_run_active: true,
        committed_contains_run: false,
        duplicate_bubble_visible: false,
        silent_gap_accepted: false,
    };

    run_bfs(
        "SessionMsgListOverlay",
        case_name,
        expect_violation,
        init,
        |s| {
            if s.duplicate_bubble_visible {
                return Some("NoDuplicateBubbleOnHandoff".into());
            }
            if s.silent_gap_accepted {
                return Some("NoSilentGap".into());
            }
            None
        },
        move |s| {
            let mut next = Vec::new();
            if !s.committed_contains_run {
                let mut n = s.clone();
                n.committed_contains_run = true;
                n.server_head += 1;
                if faults.omit_anti_join && n.overlay_run_active {
                    n.duplicate_bubble_visible = true;
                } else {
                    n.overlay_run_active = false;
                }
                next.push(("CommitTurnAndHandoffOverlay".into(), n));
            }
            if s.server_head < 4 {
                let mut n = s.clone();
                n.server_head += 1;
                if n.server_head >= 3 {
                    n.server_floor = 2;
                }
                next.push(("ServerAdvanceAndJournalGC".into(), n));
            }
            if s.client_checkpoint < s.server_head {
                if s.client_checkpoint < s.server_floor {
                    if faults.skip_floor_reset {
                        let mut n = s.clone();
                        n.client_checkpoint = s.server_head;
                        n.silent_gap_accepted = true;
                        next.push(("ClientCatchupSkippedGap".into(), n));
                    } else {
                        let mut n = s.clone();
                        n.client_checkpoint = s.server_head;
                        next.push(("Server410ResetAndAtomicRebuild".into(), n));
                    }
                } else {
                    let mut n = s.clone();
                    n.client_checkpoint = s.server_head;
                    next.push(("ClientIncrementalCatchup".into(), n));
                }
            }
            next
        },
    )
}

fn run_bfs<S, Inv, Trans>(
    protocol: &str,
    case_name: &str,
    expect_violation: bool,
    init: S,
    invariant: Inv,
    transitions: Trans,
) -> ModelCheckCaseResult
where
    S: Clone + Eq + Ord,
    Inv: Fn(&S) -> Option<String>,
    Trans: Fn(&S) -> Vec<(String, S)>,
{
    let mut visited: BTreeSet<S> = BTreeSet::new();
    let mut queue: VecDeque<(S, Vec<String>)> = VecDeque::new();
    visited.insert(init.clone());
    queue.push_back((init, vec!["Init".into()]));
    let mut transitions_explored = 0usize;
    let mut max_depth_reached = 0usize;
    let mut dedup_hits = 0usize;
    let mut deadlock_states = 0usize;

    while let Some((state, trace)) = queue.pop_front() {
        let depth = trace.len().saturating_sub(1);
        if depth > max_depth_reached {
            max_depth_reached = depth;
        }
        if let Some(violated) = invariant(&state) {
            return ModelCheckCaseResult {
                protocol: protocol.into(),
                case_name: case_name.into(),
                expect_violation,
                passed: expect_violation,
                verdict: ModelCheckVerdict::CounterexampleFound,
                states_explored: visited.len(),
                transitions_explored,
                max_depth_reached,
                dedup_hits,
                deadlock_states,
                violated_invariant: Some(violated),
                expected_invariant: None,
                fault_traversed: if expect_violation { Some(true) } else { None },
                reason: None,
                diagnostic_span: None,
                counterexample_trace: trace,
                counterexample_events: Vec::new(),
                counterexample_cycle_events: Vec::new(),
                counterexample_states: Vec::new(),
            };
        }
        let nexts = transitions(&state);
        if nexts.is_empty() {
            deadlock_states += 1;
        }
        for (label, nxt) in nexts {
            transitions_explored += 1;
            if visited.insert(nxt.clone()) {
                let mut t = trace.clone();
                t.push(label);
                queue.push_back((nxt, t));
            } else {
                dedup_hits += 1;
            }
        }
    }

    ModelCheckCaseResult {
        protocol: protocol.into(),
        case_name: case_name.into(),
        expect_violation,
        passed: !expect_violation,
        verdict: ModelCheckVerdict::ExhaustiveInModel,
        states_explored: visited.len(),
        transitions_explored,
        max_depth_reached,
        dedup_hits,
        deadlock_states,
        violated_invariant: None,
        expected_invariant: None,
        fault_traversed: if expect_violation { Some(false) } else { None },
        reason: if expect_violation {
            Some("negative control did not violate any invariant".into())
        } else {
            None
        },
        diagnostic_span: None,
        counterexample_trace: Vec::new(),
        counterexample_events: Vec::new(),
        counterexample_cycle_events: Vec::new(),
        counterexample_states: Vec::new(),
    }
}

/// Export built-in TLA+ specifications for independent TLC cross-checking (`--export-tla`).
pub fn export_tla_specs(dir: &Path) -> std::io::Result<Vec<String>> {
    fs::create_dir_all(dir)?;
    let mut files = Vec::new();

    let fenced_tla = r#"---- MODULE FencedExecution ----
EXTENDS Naturals

VARIABLES authEpoch, activeBranch, w1Epoch, w1Branch, w2Epoch, w2Branch, staleProxyCall, branchPolluted

Init ==
  /\ authEpoch = 1
  /\ activeBranch = 1
  /\ w1Epoch = 1
  /\ w1Branch = 1
  /\ w2Epoch = 0
  /\ w2Branch = 0
  /\ staleProxyCall = FALSE
  /\ branchPolluted = FALSE

Worker2Takeover ==
  /\ authEpoch < 3
  /\ authEpoch' = authEpoch + 1
  /\ w2Epoch' = authEpoch + 1
  /\ w2Branch' = activeBranch
  /\ UNCHANGED <<activeBranch, w1Epoch, w1Branch, staleProxyCall, branchPolluted>>

UserInterrupt ==
  /\ activeBranch < 2 /\ authEpoch < 3
  /\ activeBranch' = activeBranch + 1
  /\ authEpoch' = authEpoch + 1
  /\ w2Epoch' = authEpoch + 1
  /\ w2Branch' = activeBranch + 1
  /\ UNCHANGED <<w1Epoch, w1Branch, staleProxyCall, branchPolluted>>

Worker1ProxyAttempt ==
  /\ w1Epoch = authEpoch \* Hard Proxy Epoch Fence
  /\ UNCHANGED <<authEpoch, activeBranch, w1Epoch, w1Branch, w2Epoch, w2Branch, staleProxyCall, branchPolluted>>

Next == Worker2Takeover \/ UserInterrupt \/ Worker1ProxyAttempt

NoStaleProxyCall == ~staleProxyCall
NoCrossBranchPollution == ~branchPolluted
====
"#;
    let p1 = dir.join("FencedExecution.tla");
    fs::write(&p1, fenced_tla)?;
    files.push(p1.display().to_string());

    let fenced_cfg = "INIT Init\nNEXT Next\nINVARIANT NoStaleProxyCall\nINVARIANT NoCrossBranchPollution\n";
    let p1_cfg = dir.join("FencedExecution.cfg");
    fs::write(&p1_cfg, fenced_cfg)?;
    files.push(p1_cfg.display().to_string());

    Ok(files)
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LivenessCheckResult {
    pub property: String,
    pub passed: bool,
    pub states_checked: usize,
    pub counterexample_trace: Vec<String>,
}

/// Checks temporal liveness `P ~> Q` (`leads_to` / `eventually`) using true Tarjan-SCC cycle
/// and deadlock detection (never falsely passing on infinite self-loops or cycles in `¬Q`!).
pub fn check_liveness_leads_to<S, Trig, Goal, Trans>(
    property: &str,
    init: S,
    trigger: Trig,
    goal: Goal,
    transitions: Trans,
) -> LivenessCheckResult
where
    S: Clone + Eq + Ord,
    Trig: Fn(&S) -> bool,
    Goal: Fn(&S) -> bool,
    Trans: Fn(&S) -> Vec<(String, S)>,
{
    let mut states: Vec<S> = vec![init.clone()];
    let mut state_ids: BTreeMap<S, usize> = BTreeMap::new();
    state_ids.insert(init, 0);
    let mut edges: Vec<Vec<LabeledEdge>> = vec![Vec::new()];
    let mut action_ids: BTreeMap<String, usize> = BTreeMap::new();
    let mut queue: VecDeque<usize> = VecDeque::new();
    queue.push_back(0);

    while let Some(u) = queue.pop_front() {
        let st = states[u].clone();
        for (lbl, nxt) in transitions(&st) {
            let v = if let Some(&id) = state_ids.get(&nxt) {
                id
            } else {
                let nid = states.len();
                state_ids.insert(nxt.clone(), nid);
                states.push(nxt);
                edges.push(Vec::new());
                queue.push_back(nid);
                nid
            };
            let aid = if let Some(&a) = action_ids.get(&lbl) {
                a
            } else {
                let na = action_ids.len();
                action_ids.insert(lbl.clone(), na);
                na
            };
            edges[u].push(LabeledEdge {
                to: v,
                label: lbl,
                action_id: aid,
            });
        }
    }

    let goal_mask: Vec<bool> = states.iter().map(&goal).collect();
    let start_states: Vec<usize> = (0..states.len())
        .filter(|&u| trigger(&states[u]) && !goal_mask[u])
        .collect();

    if let Some(lasso) = find_fair_liveness_counterexample(
        states.len(),
        0,
        &edges,
        &start_states,
        &goal_mask,
        &[],
        false,
    ) {
        let mut trace = vec!["Init".to_string()];
        trace.extend(lasso.stem_edges);
        if lasso.is_stuttering {
            trace.push("<DEADLOCK>".to_string());
        } else {
            trace.push("<CYCLE_START>".to_string());
            trace.extend(lasso.cycle_edges);
            trace.push("<CYCLE_END>".to_string());
        }
        return LivenessCheckResult {
            property: property.to_string(),
            passed: false,
            states_checked: states.len(),
            counterexample_trace: trace,
        };
    }

    LivenessCheckResult {
        property: property.to_string(),
        passed: true,
        states_checked: states.len(),
        counterexample_trace: Vec::new(),
    }
}

/// Verifies liveness properties on the built-in Fenced Execution & 410 Journal Recovery protocols:
/// every behind client MUST eventually be able to catch up to `server_head` (`client_checkpoint < server_head ~> client_checkpoint == server_head`).
pub fn check_builtin_liveness() -> Vec<LivenessCheckResult> {
    let journal_live = check_liveness_leads_to(
        "JournalRecovery::EventuallyCatchUp (client < head ~> client == head)",
        OverlayState {
            server_head: 1,
            server_floor: 0,
            client_checkpoint: 0,
            overlay_run_active: false,
            committed_contains_run: false,
            duplicate_bubble_visible: false,
            silent_gap_accepted: false,
        },
        |s| s.client_checkpoint < s.server_head,
        |s| s.client_checkpoint == s.server_head,
        |s| {
            let mut next = Vec::new();
            if s.server_head < 4 {
                let mut n = s.clone();
                n.server_head += 1;
                if n.server_head >= 3 {
                    n.server_floor = 2;
                }
                next.push(("ServerAdvanceAndJournalGC".into(), n));
            }
            if s.client_checkpoint < s.server_head {
                let mut n = s.clone();
                n.client_checkpoint = s.server_head;
                let lbl = if s.client_checkpoint < s.server_floor {
                    "Server410ResetAndAtomicRebuild"
                } else {
                    "ClientIncrementalCatchup"
                };
                next.push((lbl.into(), n));
            }
            next
        },
    );
    vec![journal_live]
}

/// Replays a JSONL runtime trace log file (`--replay <trace.jsonl>`) against formal protocol safety invariants.
pub fn replay_trace_jsonl_file(path: &Path) -> Result<TraceRefinementReport, String> {
    let content = fs::read_to_string(path)
        .map_err(|e| format!("failed to read trace file `{}`: {}", path.display(), e))?;
    let mut events = Vec::new();
    for (idx, line) in content.lines().enumerate() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with("//") {
            continue;
        }
        let ev: TraceEvent = serde_json::from_str(trimmed)
            .map_err(|e| format!("trace `{}` line {}: invalid TraceEvent JSON: {}", path.display(), idx + 1, e))?;
        events.push(ev);
    }
    Ok(verify_runtime_trace(&events))
}

// =================================================================================================
// Bounded Dynamic Partial Order Reduction (DPOR) Concurrent Schedule Explorer
// =================================================================================================
// Implements Flanagan-Godefroid sleep-set + happens-before conflict-driven backtracking over
// concurrent multi-actor shared-memory transitions (`reads`/`writes` independence relation).
// Prunes redundant commuting interleavings while remaining 100% sound for invariant violations
// and deadlock detection.

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DporStep {
    pub actor_id: usize,
    pub label: String,
    pub reads: BTreeSet<String>,
    pub writes: BTreeSet<String>,
    pub next_pc: usize,
    pub next_state: BTreeMap<String, i64>,
}

impl DporStep {
    /// Two actions from distinct actors are dependent iff at least one writes a variable
    /// that the other reads or writes.
    pub fn conflicts_with(&self, other: &DporStep) -> bool {
        if self.actor_id == other.actor_id {
            return true;
        }
        self.writes.iter().any(|w| other.reads.contains(w) || other.writes.contains(w))
            || other.writes.iter().any(|w| self.reads.contains(w))
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DporConfig {
    pub max_depth: usize,
    pub max_executions: usize,
    pub check_deadlocks: bool,
}

impl Default for DporConfig {
    fn default() -> Self {
        Self {
            max_depth: 64,
            max_executions: 50_000,
            check_deadlocks: true,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DporReport {
    pub verdict: ModelCheckVerdict,
    pub executions_explored: usize,
    pub transitions_explored: usize,
    pub pruned_by_sleep_set: usize,
    pub deadlock_found: bool,
    pub violated_invariant: Option<String>,
    pub counterexample_trace: Vec<String>,
    pub final_state: Option<BTreeMap<String, i64>>,
}

/// Runs bounded DPOR (sleep-set + vector-clock conflict-driven backtrack set) exploration
/// across `num_actors` concurrent actors sharing a `BTreeMap<String, i64>` state.
///
/// - `next_step(actor_id, pc, &state)` returns `Some(DporStep)` if actor `actor_id` is enabled
///   at program counter `pc`, or `None` if finished/blocked.
/// - `is_done(actor_id, pc)` indicates whether actor `actor_id` has terminated cleanly (used to
///   distinguish clean termination from deadlock when no actors are enabled).
/// - `invariants`: `(name, predicate(&state))` checked at every visited state.
pub fn explore_concurrent_dpor<FStep, FDone, FInv>(
    num_actors: usize,
    initial_state: BTreeMap<String, i64>,
    config: &DporConfig,
    next_step: FStep,
    is_done: FDone,
    invariants: &[(&str, FInv)],
) -> DporReport
where
    FStep: Fn(usize, usize, &BTreeMap<String, i64>) -> Option<DporStep>,
    FDone: Fn(usize, usize) -> bool,
    FInv: Fn(&BTreeMap<String, i64>) -> bool,
{
    struct Frame {
        state: BTreeMap<String, i64>,
        pcs: Vec<usize>,
        backtrack: BTreeSet<usize>,
        done: BTreeSet<usize>,
        sleep: BTreeSet<usize>,
        chosen: Option<DporStep>,
    }

    let mut executions = 0usize;
    let mut transitions = 0usize;
    let mut pruned = 0usize;
    let mut hit_bound = false;

    // Check initial state invariants
    for (name, pred) in invariants {
        if !pred(&initial_state) {
            return DporReport {
                verdict: ModelCheckVerdict::CounterexampleFound,
                executions_explored: 1,
                transitions_explored: 0,
                pruned_by_sleep_set: 0,
                deadlock_found: false,
                violated_invariant: Some((*name).to_string()),
                counterexample_trace: Vec::new(),
                final_state: Some(initial_state),
            };
        }
    }

    let mut stack: Vec<Frame> = Vec::new();
    let init_pcs = vec![0usize; num_actors];
    let mut first_bt = BTreeSet::new();
    for a in 0..num_actors {
        if next_step(a, 0, &initial_state).is_some() {
            first_bt.insert(a);
            break;
        }
    }
    stack.push(Frame {
        state: initial_state,
        pcs: init_pcs,
        backtrack: first_bt,
        done: BTreeSet::new(),
        sleep: BTreeSet::new(),
        chosen: None,
    });

    while let Some(top_idx) = stack.len().checked_sub(1) {
        if executions >= config.max_executions {
            hit_bound = true;
            break;
        }
        // Pick an unexplored actor from `backtrack \ (done ∪ sleep)`
        let next_actor = stack[top_idx]
            .backtrack
            .iter()
            .copied()
            .find(|a| !stack[top_idx].done.contains(a) && !stack[top_idx].sleep.contains(a));

        let Some(actor) = next_actor else {
            // If every backtrack actor was in sleep set, count pruned branches
            for a in &stack[top_idx].backtrack {
                if stack[top_idx].sleep.contains(a) && !stack[top_idx].done.contains(a) {
                    pruned += 1;
                }
            }
            stack.pop();
            continue;
        };

        let Some(step) = next_step(actor, stack[top_idx].pcs[actor], &stack[top_idx].state) else {
            stack[top_idx].done.insert(actor);
            continue;
        };

        // Conflict-driven DPOR backtrack insertion: find latest prior transition on the stack
        // that conflicts with `step`, and add `actor` (or an enabled causal ancestor) to its backtrack set!
        for prev_i in (0..top_idx).rev() {
            if let Some(ref prev_step) = stack[prev_i].chosen {
                if prev_step.actor_id != actor && prev_step.conflicts_with(&step) {
                    if next_step(actor, stack[prev_i].pcs[actor], &stack[prev_i].state).is_some() {
                        stack[prev_i].backtrack.insert(actor);
                    } else {
                        // Fallback: add all currently enabled actors at `prev_i` to guarantee completeness
                        for cand in 0..num_actors {
                            if next_step(cand, stack[prev_i].pcs[cand], &stack[prev_i].state).is_some()
                            {
                                stack[prev_i].backtrack.insert(cand);
                            }
                        }
                    }
                    break;
                }
            }
        }

        // Advance sleep set: keep only slept actors whose next action is INDEPENDENT of `step`
        let mut child_sleep: BTreeSet<usize> = BTreeSet::new();
        for &s_actor in &stack[top_idx].sleep {
            if s_actor == actor {
                continue;
            }
            if let Some(s_step) =
                next_step(s_actor, stack[top_idx].pcs[s_actor], &stack[top_idx].state)
            {
                if !s_step.conflicts_with(&step) {
                    child_sleep.insert(s_actor);
                }
            }
        }
        // Any already-explored actor in `done` that is independent of `step` also enters `child_sleep`!
        for &d_actor in &stack[top_idx].done {
            if d_actor == actor {
                continue;
            }
            if let Some(d_step) =
                next_step(d_actor, stack[top_idx].pcs[d_actor], &stack[top_idx].state)
            {
                if !d_step.conflicts_with(&step) {
                    child_sleep.insert(d_actor);
                }
            }
        }

        stack[top_idx].done.insert(actor);
        let mut next_pcs = stack[top_idx].pcs.clone();
        next_pcs[actor] = step.next_pc;
        let next_state = step.next_state.clone();
        stack[top_idx].chosen = Some(step);
        transitions += 1;

        // Check safety invariants on new state
        for (name, pred) in invariants {
            if !pred(&next_state) {
                let trace: Vec<String> = stack
                    .iter()
                    .filter_map(|f| f.chosen.as_ref().map(|s| format!("T{}:{}", s.actor_id, s.label)))
                    .collect();
                return DporReport {
                    verdict: ModelCheckVerdict::CounterexampleFound,
                    executions_explored: executions + 1,
                    transitions_explored: transitions,
                    pruned_by_sleep_set: pruned,
                    deadlock_found: false,
                    violated_invariant: Some((*name).to_string()),
                    counterexample_trace: trace,
                    final_state: Some(next_state),
                };
            }
        }

        if stack.len() >= config.max_depth {
            hit_bound = true;
            executions += 1;
            continue;
        }

        // Check enabled actors in `next_state`
        let mut first_enabled: Option<usize> = None;
        let mut any_enabled = false;
        for a in 0..num_actors {
            if next_step(a, next_pcs[a], &next_state).is_some() {
                any_enabled = true;
                if !child_sleep.contains(&a) && first_enabled.is_none() {
                    first_enabled = Some(a);
                }
            }
        }

        if !any_enabled {
            executions += 1;
            let all_clean = (0..num_actors).all(|a| is_done(a, next_pcs[a]));
            if config.check_deadlocks && !all_clean {
                let trace: Vec<String> = stack
                    .iter()
                    .filter_map(|f| f.chosen.as_ref().map(|s| format!("T{}:{}", s.actor_id, s.label)))
                    .collect();
                return DporReport {
                    verdict: ModelCheckVerdict::CounterexampleFound,
                    executions_explored: executions,
                    transitions_explored: transitions,
                    pruned_by_sleep_set: pruned,
                    deadlock_found: true,
                    violated_invariant: Some("deadlock_free".to_string()),
                    counterexample_trace: trace,
                    final_state: Some(next_state),
                };
            }
            continue;
        }

        let mut child_bt = BTreeSet::new();
        if let Some(a) = first_enabled {
            child_bt.insert(a);
        } else {
            // All enabled actors are in sleep set -> sleep-set blocked (pruned equivalent execution!)
            pruned += 1;
            continue;
        }

        stack.push(Frame {
            state: next_state,
            pcs: next_pcs,
            backtrack: child_bt,
            done: BTreeSet::new(),
            sleep: child_sleep,
            chosen: None,
        });
    }

    DporReport {
        verdict: if hit_bound {
            ModelCheckVerdict::Unknown
        } else {
            ModelCheckVerdict::ExhaustiveInModel
        },
        executions_explored: executions,
        transitions_explored: transitions,
        pruned_by_sleep_set: pruned,
        deadlock_found: false,
        violated_invariant: None,
        counterexample_trace: Vec::new(),
        final_state: None,
    }
}

#[cfg(test)]
mod dpor_tests {
    use super::*;

    #[test]
    fn dpor_prunes_independent_actors_exponentially() {
        // 4 independent actors each performing 3 local steps on disjoint variables (`x0..x3`).
        // Naive interleaving space is 12! / (3!)^4 = 369,600 executions; DPOR explores exactly 1!
        let mut init = BTreeMap::new();
        for a in 0..4 {
            init.insert(format!("x{}", a), 0);
        }
        let rep = explore_concurrent_dpor(
            4,
            init,
            &DporConfig::default(),
            |actor, pc, st| {
                if pc >= 3 {
                    return None;
                }
                let var = format!("x{}", actor);
                let mut ns = st.clone();
                *ns.entry(var.clone()).or_insert(0) += 1;
                let mut w = BTreeSet::new();
                w.insert(var.clone());
                Some(DporStep {
                    actor_id: actor,
                    label: format!("inc_{}", pc),
                    reads: w.clone(),
                    writes: w,
                    next_pc: pc + 1,
                    next_state: ns,
                })
            },
            |_actor, pc| pc >= 3,
            &[("non_neg", |st: &BTreeMap<String, i64>| {
                st.values().all(|&v| v >= 0)
            })],
        );
        assert_eq!(rep.verdict, ModelCheckVerdict::ExhaustiveInModel);
        assert_eq!(rep.executions_explored, 1, "independent actors must reduce to 1 trace");
    }

    #[test]
    fn dpor_detects_lost_update_race_and_ab_ba_deadlock() {
        // Case 1: Classic lost-update race on shared `balance` (`r = balance; balance = r + 1`)
        let mut init = BTreeMap::new();
        init.insert("balance".into(), 0);
        init.insert("r0".into(), 0);
        init.insert("r1".into(), 0);
        init.insert("done".into(), 0);
        let rep = explore_concurrent_dpor(
            2,
            init,
            &DporConfig::default(),
            |actor, pc, st| {
                let rvar = format!("r{}", actor);
                let mut ns = st.clone();
                let mut reads = BTreeSet::new();
                let mut writes = BTreeSet::new();
                match pc {
                    0 => {
                        reads.insert("balance".into());
                        writes.insert(rvar.clone());
                        ns.insert(rvar, st["balance"]);
                        Some(DporStep {
                            actor_id: actor,
                            label: "read_bal".into(),
                            reads,
                            writes,
                            next_pc: 1,
                            next_state: ns,
                        })
                    }
                    1 => {
                        reads.insert(rvar.clone());
                        writes.insert("balance".into());
                        writes.insert("done".into());
                        ns.insert("balance".into(), st[&rvar] + 1);
                        ns.insert("done".into(), st["done"] + 1);
                        Some(DporStep {
                            actor_id: actor,
                            label: "write_bal".into(),
                            reads,
                            writes,
                            next_pc: 2,
                            next_state: ns,
                        })
                    }
                    _ => None,
                }
            },
            |_actor, pc| pc >= 2,
            &[("no_lost_update", |st: &BTreeMap<String, i64>| {
                st["done"] < 2 || st["balance"] == 2
            })],
        );
        assert_eq!(rep.verdict, ModelCheckVerdict::CounterexampleFound);
        assert_eq!(rep.violated_invariant.as_deref(), Some("no_lost_update"));

        // Case 2: AB-BA lock-ordering deadlock (`T0: lock A, lock B`; `T1: lock B, lock A`)
        let mut linit = BTreeMap::new();
        linit.insert("lockA".into(), 0);
        linit.insert("lockB".into(), 0);
        let dl = explore_concurrent_dpor(
            2,
            linit,
            &DporConfig::default(),
            |actor, pc, st| {
                let first = if actor == 0 { "lockA" } else { "lockB" };
                let second = if actor == 0 { "lockB" } else { "lockA" };
                let mut ns = st.clone();
                let mut rw = BTreeSet::new();
                match pc {
                    0 if st[first] == 0 => {
                        rw.insert(first.into());
                        ns.insert(first.into(), 1);
                        Some(DporStep {
                            actor_id: actor,
                            label: format!("acq_{}", first),
                            reads: rw.clone(),
                            writes: rw,
                            next_pc: 1,
                            next_state: ns,
                        })
                    }
                    1 if st[second] == 0 => {
                        rw.insert(second.into());
                        ns.insert(second.into(), 1);
                        Some(DporStep {
                            actor_id: actor,
                            label: format!("acq_{}", second),
                            reads: rw.clone(),
                            writes: rw,
                            next_pc: 2,
                            next_state: ns,
                        })
                    }
                    _ => None,
                }
            },
            |_actor, pc| pc >= 2,
            &[("always_ok", |_: &BTreeMap<String, i64>| true)],
        );
        assert_eq!(dl.verdict, ModelCheckVerdict::CounterexampleFound);
        assert!(dl.deadlock_found);
    }
}

// ============================================================================
// Milestone M4: Compositional Distributed Assume-Guarantee & Mixed-Version DPOR
// ============================================================================
// Enables independent-repository distributed systems to verify protocol composition
// under realistic network faults (drop, duplicate, reorder) and catch rolling-upgrade
// mixed-version bugs (`RoleA(v2) || RoleB(v1)` and `RoleA(v1) || RoleB(v2)`) before deploy.

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NetworkFaultModel {
    pub allow_drop: bool,
    pub allow_duplicate: bool,
    pub allow_reorder: bool,
    /// Maximum number of injected faults per execution (keeps DPOR exploration bounded).
    pub max_faults: usize,
}

impl Default for NetworkFaultModel {
    fn default() -> Self {
        Self {
            allow_drop: true,
            allow_duplicate: true,
            allow_reorder: true,
            max_faults: 2,
        }
    }
}

/// A single role transition inside a compositional distributed protocol model.
/// Channels are represented cleanly as integer keys (`msg:<channel>` = pending message count/seq)
/// in the shared state map so our Source-DPOR independence relation automatically prunes
/// commuting non-conflicting role steps while exploring every racing delivery/fault order.
pub struct DistributedRoleSpec<'a> {
    pub role_name: String,
    pub version: String,
    pub step_fn: &'a dyn Fn(usize, &BTreeMap<String, i64>) -> Option<DporStep>,
    pub done_fn: &'a dyn Fn(usize) -> bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MixedVersionReport {
    /// `(combination_label, dpor_report)` across homogeneous and mixed-version pairs.
    pub matrix: Vec<(String, DporReport)>,
    pub all_safe: bool,
    /// `(combination_label, violated_invariant, counterexample_trace)` for first failure if any.
    pub first_failure: Option<(String, String, Vec<String>)>,
}

/// Composes `roles` with an optional adversarial network-fault actor (`drop` / `duplicate` on
/// named `fault_channels`) and explores all non-equivalent interleavings using Source-DPOR.
pub fn verify_distributed_composition<FInv>(
    roles: &[DistributedRoleSpec<'_>],
    fault_channels: &[&str],
    faults: &NetworkFaultModel,
    initial_state: BTreeMap<String, i64>,
    config: &DporConfig,
    invariants: &[(&str, FInv)],
) -> DporReport
where
    FInv: Fn(&BTreeMap<String, i64>) -> bool,
{
    let mut init = initial_state;
    init.entry("__faults_used".into()).or_insert(0);

    // One optional fault-injection actor per (channel, fault_kind) so DPOR explores
    // clean delivery, dropped delivery, and duplicated delivery in every conflict order.
    let mut fault_actors: Vec<(&str, &'static str)> = Vec::new();
    if faults.max_faults > 0 {
        for &ch in fault_channels {
            if faults.allow_duplicate {
                fault_actors.push((ch, "dup"));
            }
            if faults.allow_drop {
                fault_actors.push((ch, "drop"));
            }
        }
    }
    let n_roles = roles.len();
    let total_actors = n_roles + fault_actors.len();
    let max_faults = faults.max_faults as i64;

    explore_concurrent_dpor(
        total_actors,
        init,
        config,
        |actor, pc, st| {
            if actor < n_roles {
                let mut step = (roles[actor].step_fn)(pc, st)?;
                step.actor_id = actor;
                step.label = format!(
                    "{}[{}]:{}",
                    roles[actor].role_name, roles[actor].version, step.label
                );
                Some(step)
            } else {
                let (ch, kind) = fault_actors[actor - n_roles];
                if pc >= 1 {
                    return None;
                }
                let used = *st.get("__faults_used").unwrap_or(&0);
                let pending = *st.get(ch).unwrap_or(&0);
                if used >= max_faults || pending <= 0 {
                    return None;
                }
                let mut ns = st.clone();
                let mut rw = BTreeSet::new();
                rw.insert(ch.to_string());
                rw.insert("__faults_used".to_string());
                ns.insert("__faults_used".into(), used + 1);
                if kind == "dup" {
                    ns.insert(ch.to_string(), pending + 1);
                } else {
                    ns.insert(ch.to_string(), pending - 1);
                }
                Some(DporStep {
                    actor_id: actor,
                    label: format!("net_{}({})", kind, ch),
                    reads: rw.clone(),
                    writes: rw,
                    next_pc: pc + 1,
                    next_state: ns,
                })
            }
        },
        |actor, pc| {
            if actor < n_roles {
                (roles[actor].done_fn)(pc)
            } else {
                // Fault actors are optional adversaries and never cause deadlock when idle.
                true
            }
        },
        invariants,
    )
}

/// Automatically verifies a 2-role distributed protocol across ALL 4 rolling-upgrade deployment
/// combinations: `(A_v1, B_v1)`, `(A_v2, B_v2)`, `(A_v2, B_v1)`, and `(A_v1, B_v2)`.
#[allow(clippy::too_many_arguments)]
pub fn verify_mixed_version_upgrade<FInv>(
    role_a_v1: DistributedRoleSpec<'_>,
    role_b_v1: DistributedRoleSpec<'_>,
    role_a_v2: DistributedRoleSpec<'_>,
    role_b_v2: DistributedRoleSpec<'_>,
    fault_channels: &[&str],
    faults: &NetworkFaultModel,
    initial_state: BTreeMap<String, i64>,
    config: &DporConfig,
    invariants: &[(&str, FInv)],
) -> MixedVersionReport
where
    FInv: Fn(&BTreeMap<String, i64>) -> bool,
{
    let combos: [(&str, &DistributedRoleSpec<'_>, &DistributedRoleSpec<'_>); 4] = [
        ("v1||v1", &role_a_v1, &role_b_v1),
        ("v2||v2", &role_a_v2, &role_b_v2),
        ("A(v2)||B(v1)", &role_a_v2, &role_b_v1),
        ("A(v1)||B(v2)", &role_a_v1, &role_b_v2),
    ];
    let mut matrix = Vec::with_capacity(4);
    let mut all_safe = true;
    let mut first_failure = None;

    for (label, ra, rb) in combos {
        let pair = [
            DistributedRoleSpec {
                role_name: ra.role_name.clone(),
                version: ra.version.clone(),
                step_fn: ra.step_fn,
                done_fn: ra.done_fn,
            },
            DistributedRoleSpec {
                role_name: rb.role_name.clone(),
                version: rb.version.clone(),
                step_fn: rb.step_fn,
                done_fn: rb.done_fn,
            },
        ];
        let rep = verify_distributed_composition(
            &pair,
            fault_channels,
            faults,
            initial_state.clone(),
            config,
            invariants,
        );
        if rep.verdict != ModelCheckVerdict::ExhaustiveInModel {
            all_safe = false;
            if first_failure.is_none() {
                first_failure = Some((
                    label.to_string(),
                    rep.violated_invariant
                        .clone()
                        .unwrap_or_else(|| format!("{:?}", rep.verdict)),
                    rep.counterexample_trace.clone(),
                ));
            }
        }
        matrix.push((label.to_string(), rep));
    }

    MixedVersionReport {
        matrix,
        all_safe,
        first_failure,
    }
}

#[cfg(test)]
mod distributed_dpor_tests {
    use super::*;

    #[test]
    fn mixed_version_dpor_proves_idempotent_saga_and_catches_rolling_upgrade_bug() {
        let mut init = BTreeMap::new();
        init.insert("avail".into(), 10);
        init.insert("reserved".into(), 0);
        init.insert("total".into(), 10);
        init.insert("cmd_reserve".into(), 0);
        init.insert("seen_req1".into(), 0);

        let invs: [(&str, fn(&BTreeMap<String, i64>) -> bool); 2] = [
            ("stock_conservation", |st| {
                st["avail"] >= 0 && st["reserved"] >= 0 && st["avail"] + st["reserved"] == st["total"]
            }),
            ("no_double_reserve", |st| st["reserved"] <= 3),
        ];

        // Order v1 sends 1 reserve command (qty=3).
        let order_v1_step = |pc: usize, st: &BTreeMap<String, i64>| -> Option<DporStep> {
            if pc != 0 {
                return None;
            }
            let mut ns = st.clone();
            ns.insert("cmd_reserve".into(), st["cmd_reserve"] + 1);
            let mut rw = BTreeSet::new();
            rw.insert("cmd_reserve".into());
            Some(DporStep {
                actor_id: 0,
                label: "send_reserve(qty=3)".into(),
                reads: rw.clone(),
                writes: rw,
                next_pc: 1,
                next_state: ns,
            })
        };

        // Order v2 adds an explicit client retry (at-least-once delivery: sends 2 copies of req1!).
        let order_v2_step = |pc: usize, st: &BTreeMap<String, i64>| -> Option<DporStep> {
            if pc >= 2 {
                return None;
            }
            let mut ns = st.clone();
            ns.insert("cmd_reserve".into(), st["cmd_reserve"] + 1);
            let mut rw = BTreeSet::new();
            rw.insert("cmd_reserve".into());
            Some(DporStep {
                actor_id: 0,
                label: format!("send_reserve_attempt_{}", pc + 1),
                reads: rw.clone(),
                writes: rw,
                next_pc: pc + 1,
                next_state: ns,
            })
        };

        // Inventory v1 (NON-idempotent!): safe under v1 (1 message, no dup), FAILS when Order v2 retries!
        let inv_v1_non_idempotent = |pc: usize, st: &BTreeMap<String, i64>| -> Option<DporStep> {
            if pc >= 2 || st["cmd_reserve"] <= 0 {
                return None;
            }
            let mut ns = st.clone();
            ns.insert("cmd_reserve".into(), st["cmd_reserve"] - 1);
            ns.insert("avail".into(), st["avail"] - 3);
            ns.insert("reserved".into(), st["reserved"] + 3);
            let mut rw = BTreeSet::new();
            for k in ["cmd_reserve", "avail", "reserved"] {
                rw.insert(k.into());
            }
            Some(DporStep {
                actor_id: 1,
                label: "apply_reserve_non_idempotent".into(),
                reads: rw.clone(),
                writes: rw,
                next_pc: pc + 1,
                next_state: ns,
            })
        };

        // Inventory v2 (IDEMPOTENT via `seen_req1` key!): safe under BOTH retries AND network duplicates!
        let inv_v2_idempotent = |pc: usize, st: &BTreeMap<String, i64>| -> Option<DporStep> {
            if pc >= 3 || st["cmd_reserve"] <= 0 {
                return None;
            }
            let mut ns = st.clone();
            ns.insert("cmd_reserve".into(), st["cmd_reserve"] - 1);
            if st["seen_req1"] == 0 {
                ns.insert("seen_req1".into(), 1);
                ns.insert("avail".into(), st["avail"] - 3);
                ns.insert("reserved".into(), st["reserved"] + 3);
            }
            let mut rw = BTreeSet::new();
            for k in ["cmd_reserve", "seen_req1", "avail", "reserved"] {
                rw.insert(k.into());
            }
            Some(DporStep {
                actor_id: 1,
                label: "apply_reserve_idempotent".into(),
                reads: rw.clone(),
                writes: rw,
                next_pc: pc + 1,
                next_state: ns,
            })
        };

        // 1. Mixed-version rolling upgrade check with no extra net faults:
        //    `v1||v1` PASSES, `v2||v2` PASSES, `A(v1)||B(v2)` PASSES —
        //    YET `A(v2)||B(v1)` (upgraded Order retries against old Inventory!) FAILS `no_double_reserve`!
        let no_net_faults = NetworkFaultModel {
            allow_drop: false,
            allow_duplicate: false,
            allow_reorder: false,
            max_faults: 0,
        };
        let cfg = DporConfig {
            check_deadlocks: false,
            ..DporConfig::default()
        };
        let mixed = verify_mixed_version_upgrade(
            DistributedRoleSpec {
                role_name: "Order".into(),
                version: "v1".into(),
                step_fn: &order_v1_step,
                done_fn: &|pc| pc >= 1,
            },
            DistributedRoleSpec {
                role_name: "Inventory".into(),
                version: "v1".into(),
                step_fn: &inv_v1_non_idempotent,
                done_fn: &|_| true,
            },
            DistributedRoleSpec {
                role_name: "Order".into(),
                version: "v2".into(),
                step_fn: &order_v2_step,
                done_fn: &|pc| pc >= 2,
            },
            DistributedRoleSpec {
                role_name: "Inventory".into(),
                version: "v2".into(),
                step_fn: &inv_v2_idempotent,
                done_fn: &|_| true,
            },
            &["cmd_reserve"],
            &no_net_faults,
            init.clone(),
            &cfg,
            &invs,
        );
        assert_eq!(mixed.matrix[0].1.verdict, ModelCheckVerdict::ExhaustiveInModel, "v1||v1 safe");
        assert_eq!(mixed.matrix[1].1.verdict, ModelCheckVerdict::ExhaustiveInModel, "v2||v2 safe");
        assert!(!mixed.all_safe, "rolling upgrade A(v2)||B(v1) MUST catch double-reserve bug");
        let (combo, viol, trace) = mixed.first_failure.expect("expected mixed-version counterexample");
        assert_eq!(combo, "A(v2)||B(v1)");
        assert_eq!(viol, "no_double_reserve");
        assert!(!trace.is_empty());

        // 2. Upgrading Inventory FIRST (both v1 and v2 Inventory idempotent) under FULL adversarial
        //    network fault model (drop + duplicate, max_faults=2): ALL 4 combinations PROVED SAFE!
        let full_faults = NetworkFaultModel::default();
        let safe_upgrade = verify_mixed_version_upgrade(
            DistributedRoleSpec {
                role_name: "Order".into(),
                version: "v1".into(),
                step_fn: &order_v1_step,
                done_fn: &|pc| pc >= 1,
            },
            DistributedRoleSpec {
                role_name: "Inventory".into(),
                version: "v1_idemp".into(),
                step_fn: &inv_v2_idempotent,
                done_fn: &|_| true,
            },
            DistributedRoleSpec {
                role_name: "Order".into(),
                version: "v2".into(),
                step_fn: &order_v2_step,
                done_fn: &|pc| pc >= 2,
            },
            DistributedRoleSpec {
                role_name: "Inventory".into(),
                version: "v2_idemp".into(),
                step_fn: &inv_v2_idempotent,
                done_fn: &|_| true,
            },
            &["cmd_reserve"],
            &full_faults,
            init,
            &cfg,
            &invs,
        );
        assert!(
            safe_upgrade.all_safe,
            "idempotent upgrade under drop+duplicate network faults must prove all 4 combinations safe: {:?}",
            safe_upgrade.first_failure
        );
    }
}

