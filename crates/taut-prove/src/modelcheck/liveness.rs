use super::*;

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

