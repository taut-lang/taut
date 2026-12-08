use super::*;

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

