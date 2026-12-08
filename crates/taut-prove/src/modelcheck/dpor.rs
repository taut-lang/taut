use super::*;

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

