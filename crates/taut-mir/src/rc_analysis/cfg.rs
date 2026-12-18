//! Canonical MIR CFG, Dominator, Reachability & Operand-Traversal Primitives.
//!
//! Single source of truth shared across `taut-mir::verify`, `taut-mir::perceus`,
//! `taut-mir::wasm_json`, `taut-llvm`, `taut-codegen`, and `taut-kova`:
//! - Zero-allocation operand visitors (`visit_inst_uses`, `visit_term_uses`, `compute_val_use_counts`)
//! - Reachability traversals (BFS + predecessor counts, RPO, trap-pruned reachability)
//! - Cooper–Harvey–Kennedy O(N) exact dominator solver (`compute_exact_dominators`)
//! - Forward CFG reachability & barrier-avoiding reachability (`compute_can_reach`, `can_reach_avoiding`)
//! - Single-predecessor pure trap-guard chains (`compute_single_trap_preds`, `single_trap_chain`)

use crate::{BasicBlock, BlockId, MirFunction, MirInst, MirTerminator, MirVal};
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

/// Visits every `MirVal` operand read by `inst` without heap allocation.
#[inline]
pub fn visit_inst_uses(inst: &MirInst, mut f: impl FnMut(MirVal)) {
    match inst {
        MirInst::StoreLocal { val, .. } => f(*val),
        MirInst::UnaryOp { operand, .. } | MirInst::CastInt { operand, .. } => f(*operand),
        MirInst::BinOp { lhs, rhs, .. } => {
            f(*lhs);
            f(*rhs);
        }
        MirInst::LoadIndex { target, index, .. } => {
            f(*target);
            f(*index);
        }
        MirInst::StoreIndex { index, val, .. } => {
            f(*index);
            f(*val);
        }
        MirInst::AllocRecord { fields, .. } => {
            for (_, v) in fields {
                f(*v);
            }
        }
        MirInst::AllocEnum { fields, .. } => {
            for v in fields {
                f(*v);
            }
        }
        MirInst::EnumTagEq { target, .. }
        | MirInst::EnumFieldLoad { target, .. }
        | MirInst::TupleLoad { target, .. }
        | MirInst::FieldLoad { target, .. } => f(*target),
        MirInst::FieldStore { target, val, .. } => {
            f(*target);
            f(*val);
        }
        MirInst::AllocTuple { elems, .. } | MirInst::AllocList { elems, .. } => {
            for v in elems {
                f(*v);
            }
        }
        MirInst::Call { args, .. } => {
            for a in args {
                f(*a);
            }
        }
        MirInst::MethodCall { receiver, args, .. } => {
            f(*receiver);
            for a in args {
                f(*a);
            }
        }
        MirInst::MemLoad { ptr, .. } => f(*ptr),
        MirInst::MemStore { ptr, val, .. } => {
            f(*ptr);
            f(*val);
        }
        MirInst::ConstInt { .. }
        | MirInst::ConstFloat { .. }
        | MirInst::ConstBool { .. }
        | MirInst::ConstText { .. }
        | MirInst::ConstCStr { .. }
        | MirInst::ConstUnit { .. }
        | MirInst::LoadLocal { .. }
        | MirInst::AddrOfLocal { .. }
        | MirInst::RcMove { .. }
        | MirInst::DropLocal { .. }
        | MirInst::Trap { .. }
        | MirInst::Unsupported { .. } => {}
    }
}

/// Visits every `MirVal` operand read by `term` without heap allocation.
#[inline]
pub fn visit_term_uses(term: &MirTerminator, mut f: impl FnMut(MirVal)) {
    match term {
        MirTerminator::Jump { args, .. } => {
            for a in args {
                f(*a);
            }
        }
        MirTerminator::Branch {
            cond,
            then_args,
            else_args,
            ..
        } => {
            f(*cond);
            for a in then_args.iter().chain(else_args.iter()) {
                f(*a);
            }
        }
        MirTerminator::Return(Some(v)) => f(*v),
        MirTerminator::Return(None) | MirTerminator::Unreachable => {}
    }
}

/// Computes exact syntactic use counts per `MirVal` across all blocks in `f`.
pub fn compute_val_use_counts(f: &MirFunction) -> BTreeMap<MirVal, usize> {
    let mut counts: BTreeMap<MirVal, usize> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            visit_inst_uses(inst, |v| {
                *counts.entry(v).or_insert(0) += 1;
            });
        }
        visit_term_uses(&bb.term, |v| {
            *counts.entry(v).or_insert(0) += 1;
        });
    }
    counts
}

/// Computes exact syntactic use counts per `MirVal` across `block_indices` only.
pub fn compute_val_use_counts_in_blocks(
    f: &MirFunction,
    block_indices: &[usize],
) -> BTreeMap<MirVal, usize> {
    let mut counts: BTreeMap<MirVal, usize> = BTreeMap::new();
    for &bi in block_indices {
        let bb = &f.blocks[bi];
        for inst in &bb.insts {
            visit_inst_uses(inst, |v| {
                *counts.entry(v).or_insert(0) += 1;
            });
        }
        visit_term_uses(&bb.term, |v| {
            *counts.entry(v).or_insert(0) += 1;
        });
    }
    counts
}

/// True if `bb` unconditionally traps before reaching `bb.term`.
pub fn block_always_traps(bb: &BasicBlock) -> bool {
    let mut const_false: BTreeSet<MirVal> = BTreeSet::new();
    for inst in &bb.insts {
        match inst {
            MirInst::ConstBool { dst, val: false } => {
                const_false.insert(*dst);
            }
            MirInst::Trap { .. } => return true,
            MirInst::Unsupported { reason, .. }
                if reason == "non-exhaustive match fallthrough" =>
            {
                return true;
            }
            MirInst::Call { callee, args, .. }
                if callee == "__mir_assert"
                    && args.len() == 1
                    && const_false.contains(&args[0]) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

/// BFS-reachable block indices from `f.blocks[0]` together with incoming predecessor counts
/// per reachable target `BlockId.0`.
pub fn compute_reachable_bfs_and_preds(mfn: &MirFunction) -> (Vec<usize>, BTreeMap<u32, usize>) {
    let id_to_idx: BTreeMap<u32, usize> = mfn
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id.0, i))
        .collect();
    let mut visited = BTreeSet::new();
    let mut order = Vec::new();
    let mut queue = VecDeque::new();
    if !mfn.blocks.is_empty() {
        visited.insert(0usize);
        queue.push_back(0usize);
    }
    while let Some(bi) = queue.pop_front() {
        order.push(bi);
        match &mfn.blocks[bi].term {
            MirTerminator::Jump { target, .. } => {
                if let Some(&ti) = id_to_idx.get(&target.0)
                    && visited.insert(ti)
                {
                    queue.push_back(ti);
                }
            }
            MirTerminator::Branch {
                then_bb, else_bb, ..
            } => {
                for tgt in [then_bb.0, else_bb.0] {
                    if let Some(&ti) = id_to_idx.get(&tgt)
                        && visited.insert(ti)
                    {
                        queue.push_back(ti);
                    }
                }
            }
            MirTerminator::Return(_) | MirTerminator::Unreachable => {}
        }
    }
    let mut preds: BTreeMap<u32, usize> = BTreeMap::new();
    for &bi in &order {
        match &mfn.blocks[bi].term {
            MirTerminator::Jump { target, .. } => {
                *preds.entry(target.0).or_insert(0) += 1;
            }
            MirTerminator::Branch {
                then_bb, else_bb, ..
            } => {
                *preds.entry(then_bb.0).or_insert(0) += 1;
                *preds.entry(else_bb.0).or_insert(0) += 1;
            }
            MirTerminator::Return(_) | MirTerminator::Unreachable => {}
        }
    }
    (order, preds)
}

/// Computes reachable block indices in Reverse Postorder (RPO) so every dominator block
/// precedes all blocks it dominates.
pub fn compute_reachable_rpo(mfn: &MirFunction) -> Vec<usize> {
    if mfn.blocks.is_empty() {
        return Vec::new();
    }
    let id_to_idx: BTreeMap<u32, usize> = mfn
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id.0, i))
        .collect();
    let mut visited = vec![false; mfn.blocks.len()];
    let mut postorder = Vec::with_capacity(mfn.blocks.len());
    let mut stack: Vec<(usize, bool)> = vec![(0, false)];
    while let Some((bi, done)) = stack.pop() {
        if done {
            postorder.push(bi);
            continue;
        }
        if visited[bi] {
            continue;
        }
        visited[bi] = true;
        stack.push((bi, true));
        let edges = crate::verify::terminator_edges(&mfn.blocks[bi].term);
        for (tgt, _) in edges.into_iter().rev() {
            if let Some(&ni) = id_to_idx.get(&tgt.0)
                && !visited[ni]
            {
                stack.push((ni, false));
            }
        }
    }
    postorder.reverse();
    postorder
}

/// CFG-reachable block IDs from `f.blocks[0]` (standard reachability including trap blocks).
pub fn compute_reachable_block_ids(f: &MirFunction) -> BTreeSet<BlockId> {
    let mut visited = BTreeSet::new();
    let Some(entry) = f.blocks.first() else {
        return visited;
    };
    let mut queue = VecDeque::new();
    visited.insert(entry.id);
    queue.push_back(entry.id);
    let blk_map: BTreeMap<BlockId, &BasicBlock> = f.blocks.iter().map(|b| (b.id, b)).collect();
    while let Some(bid) = queue.pop_front() {
        let Some(bb) = blk_map.get(&bid) else {
            continue;
        };
        match &bb.term {
            MirTerminator::Jump { target, .. } => {
                if visited.insert(*target) {
                    queue.push_back(*target);
                }
            }
            MirTerminator::Branch {
                then_bb, else_bb, ..
            } => {
                if visited.insert(*then_bb) {
                    queue.push_back(*then_bb);
                }
                if visited.insert(*else_bb) {
                    queue.push_back(*else_bb);
                }
            }
            MirTerminator::Return(_) | MirTerminator::Unreachable => {}
        }
    }
    visited
}

/// CFG-reachable block IDs from `f.blocks[0]`, stopping before unreachable post-trap terminators.
pub fn compute_reachable_block_ids_trap_pruned(f: &MirFunction) -> BTreeSet<BlockId> {
    let mut reach = BTreeSet::new();
    let Some(entry) = f.blocks.first() else {
        return reach;
    };
    let by_id: BTreeMap<BlockId, &BasicBlock> = f.blocks.iter().map(|b| (b.id, b)).collect();
    let mut stack = vec![entry.id];
    while let Some(bid) = stack.pop() {
        if !reach.insert(bid) {
            continue;
        }
        let Some(bb) = by_id.get(&bid) else {
            continue;
        };
        if block_always_traps(bb) {
            continue;
        }
        match &bb.term {
            MirTerminator::Jump { target, .. } => stack.push(*target),
            MirTerminator::Branch {
                then_bb, else_bb, ..
            } => {
                stack.push(*then_bb);
                stack.push(*else_bb);
            }
            _ => {}
        }
    }
    reach
}

/// Computes exact dominator sets `doms[u]` for an indexed directed graph `0..n` rooted at
/// `entry` using the Cooper–Harvey–Kennedy (2001) fast iterative immediate-dominator algorithm
/// in RPO, with exact iterative fixed-point fallback for disconnected nodes.
///
/// Handles arbitrary out-degree (e.g. switch tables), cycles, irreducible multi-entry loops,
/// and disconnected synthetic nodes.
pub fn compute_exact_dominators_indexed(
    n: usize,
    entry: Option<usize>,
    succs: &[Vec<usize>],
    raw_preds: &[Vec<usize>],
) -> Vec<BTreeSet<usize>> {
    if n == 0 {
        return Vec::new();
    }
    let mut rpo: Vec<usize> = Vec::with_capacity(n);
    if let Some(entry_idx) = entry
        && entry_idx < n
    {
        let mut visited = vec![false; n];
        let mut stack: Vec<(usize, usize)> = Vec::with_capacity(n.min(256));
        visited[entry_idx] = true;
        stack.push((entry_idx, 0));
        while let Some((u, next_child)) = stack.pop() {
            if next_child < succs[u].len() {
                stack.push((u, next_child + 1));
                let v = succs[u][next_child];
                if v < n && !visited[v] {
                    visited[v] = true;
                    stack.push((v, 0));
                }
            } else {
                rpo.push(u);
            }
        }
        rpo.reverse();
    }

    let n_rpo = rpo.len();
    let mut dense_to_rpo: Vec<usize> = vec![usize::MAX; n];
    for (ri, &di) in rpo.iter().enumerate() {
        dense_to_rpo[di] = ri;
    }

    let mut doms: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];
    if n_rpo > 0 {
        let mut rpo_preds: Vec<Vec<usize>> = vec![Vec::new(); n_rpo];
        for (ri, &di) in rpo.iter().enumerate() {
            for &p_dense in &raw_preds[di] {
                let pr = dense_to_rpo[p_dense];
                if pr != usize::MAX {
                    rpo_preds[ri].push(pr);
                }
            }
        }

        let mut idom: Vec<usize> = vec![usize::MAX; n_rpo];
        idom[0] = 0;

        #[inline]
        fn intersect(mut b1: usize, mut b2: usize, idom: &[usize]) -> usize {
            while b1 != b2 {
                while b1 > b2 {
                    b1 = idom[b1];
                }
                while b2 > b1 {
                    b2 = idom[b2];
                }
            }
            b1
        }

        let mut changed = true;
        while changed {
            changed = false;
            for i in 1..n_rpo {
                let mut new_idom = usize::MAX;
                for &p in &rpo_preds[i] {
                    if idom[p] != usize::MAX {
                        new_idom = if new_idom == usize::MAX {
                            p
                        } else {
                            intersect(p, new_idom, &idom)
                        };
                    }
                }
                if new_idom != usize::MAX && idom[i] != new_idom {
                    idom[i] = new_idom;
                    changed = true;
                }
            }
        }

        for i in 0..n_rpo {
            let mut s = BTreeSet::new();
            let mut cur = i;
            loop {
                s.insert(rpo[cur]);
                if cur == 0 || idom[cur] == cur || idom[cur] == usize::MAX {
                    break;
                }
                cur = idom[cur];
            }
            doms[rpo[i]] = s;
        }
    }

    if n_rpo < n {
        let all: BTreeSet<usize> = (0..n).collect();
        let mut disc: Vec<usize> = Vec::with_capacity(n - n_rpo);
        for di in 0..n {
            if dense_to_rpo[di] == usize::MAX {
                disc.push(di);
                doms[di] = all.clone();
            }
        }
        let mut changed = true;
        while changed {
            changed = false;
            for &di in &disc {
                let ps = &raw_preds[di];
                if ps.is_empty() {
                    continue;
                }
                let mut new_dom: Option<BTreeSet<usize>> = None;
                for &p_dense in ps {
                    let pd = &doms[p_dense];
                    new_dom = Some(match new_dom {
                        None => pd.clone(),
                        Some(cur) => cur.intersection(pd).copied().collect(),
                    });
                }
                if let Some(mut nd) = new_dom {
                    nd.insert(di);
                    if doms[di] != nd {
                        doms[di] = nd;
                        changed = true;
                    }
                }
            }
        }
    }

    doms
}

/// Computes exact dominator sets `doms[b]` for all blocks in `reachable` using the
/// Cooper–Harvey–Kennedy (2001) fast iterative immediate-dominator algorithm in RPO.
///
/// Handles arbitrary cycles, irreducible multi-entry loops, and disconnected synthetic nodes.
pub fn compute_exact_dominators(
    f: &MirFunction,
    reachable: &BTreeSet<BlockId>,
) -> BTreeMap<BlockId, BTreeSet<BlockId>> {
    let mut doms: BTreeMap<BlockId, BTreeSet<BlockId>> = BTreeMap::new();
    let Some(entry_bb) = f.blocks.first().map(|b| b.id) else {
        return doms;
    };
    if reachable.is_empty() {
        return doms;
    }

    let reach_vec: Vec<BlockId> = reachable.iter().copied().collect();
    let n_reach = reach_vec.len();
    let mut id_to_dense: HashMap<BlockId, usize> = HashMap::with_capacity(n_reach * 2);
    for (i, &bid) in reach_vec.iter().enumerate() {
        id_to_dense.insert(bid, i);
    }

    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); n_reach];
    let mut raw_preds: Vec<Vec<usize>> = vec![Vec::new(); n_reach];
    for bb in &f.blocks {
        let Some(&u) = id_to_dense.get(&bb.id) else {
            continue;
        };
        match &bb.term {
            MirTerminator::Jump { target, .. } => {
                if let Some(&v) = id_to_dense.get(target) {
                    succs[u].push(v);
                    raw_preds[v].push(u);
                }
            }
            MirTerminator::Branch {
                then_bb, else_bb, ..
            } => {
                if let Some(&v) = id_to_dense.get(then_bb) {
                    succs[u].push(v);
                    raw_preds[v].push(u);
                }
                if let Some(&v) = id_to_dense.get(else_bb) {
                    succs[u].push(v);
                    raw_preds[v].push(u);
                }
            }
            _ => {}
        }
    }

    let entry_dense = id_to_dense.get(&entry_bb).copied();
    let dense_doms = compute_exact_dominators_indexed(n_reach, entry_dense, &succs, &raw_preds);
    for (di, dset) in dense_doms.into_iter().enumerate() {
        let bid_set: BTreeSet<BlockId> = dset.into_iter().map(|idx| reach_vec[idx]).collect();
        doms.insert(reach_vec[di], bid_set);
    }
    doms
}

/// Computes strict successor reachability `can_reach[from_bid]` (all blocks reachable via
/// `>= 1` CFG edges from `from_bid`) across `reachable`.
pub fn compute_can_reach(
    mfn: &MirFunction,
    reachable: &[usize],
    id_to_bb: &BTreeMap<u32, usize>,
) -> BTreeMap<u32, BTreeSet<u32>> {
    let mut can_reach: BTreeMap<u32, BTreeSet<u32>> = BTreeMap::new();
    for &bi in reachable {
        let start_bid = mfn.blocks[bi].id.0;
        let mut visited: BTreeSet<u32> = BTreeSet::new();
        let mut stack: Vec<u32> = crate::verify::terminator_edges(&mfn.blocks[bi].term)
            .into_iter()
            .map(|(t, _)| t.0)
            .collect();
        while let Some(cur) = stack.pop() {
            if visited.insert(cur)
                && let Some(&cidx) = id_to_bb.get(&cur)
            {
                for (nxt, _) in crate::verify::terminator_edges(&mfn.blocks[cidx].term) {
                    if !visited.contains(&nxt.0) {
                        stack.push(nxt.0);
                    }
                }
            }
        }
        can_reach.insert(start_bid, visited);
    }
    can_reach
}

/// True iff `target_bid` is reachable from `start_bid` via `>= 1` CFG edges WITHOUT ever
/// entering `forbidden_bid` (used to distinguish true forward liveness from loop re-definitions).
pub fn can_reach_avoiding(
    start_bid: u32,
    target_bid: u32,
    forbidden_bid: u32,
    mfn: &MirFunction,
    id_to_bb: &BTreeMap<u32, usize>,
) -> bool {
    if target_bid == forbidden_bid {
        return false;
    }
    let Some(&start_idx) = id_to_bb.get(&start_bid) else {
        return false;
    };
    let mut visited: BTreeSet<u32> = BTreeSet::new();
    let mut stack: Vec<u32> = crate::verify::terminator_edges(&mfn.blocks[start_idx].term)
        .into_iter()
        .map(|(t, _)| t.0)
        .filter(|&b| b != forbidden_bid)
        .collect();
    while let Some(cur) = stack.pop() {
        if cur == target_bid {
            return true;
        }
        if visited.insert(cur)
            && let Some(&cidx) = id_to_bb.get(&cur)
        {
            for (nxt, _) in crate::verify::terminator_edges(&mfn.blocks[cidx].term) {
                if nxt.0 != forbidden_bid && !visited.contains(&nxt.0) {
                    stack.push(nxt.0);
                }
            }
        }
    }
    false
}

/// Maps `bb_id -> pred_bb_id` when `pred_bb_id` is the sole CFG predecessor of `bb_id`, `bb_id`
/// is not the entry block and has no block params, and `pred_bb_id` ends in a `Branch` whose
/// other arm is a pure `MirInst::Trap` / `Unreachable` abort block.
pub fn compute_single_trap_preds(mfn: &MirFunction, reachable: &[usize]) -> BTreeMap<u32, u32> {
    let mut single_trap_pred: BTreeMap<u32, u32> = BTreeMap::new();
    let Some(entry_blk) = mfn.blocks.first() else {
        return single_trap_pred;
    };
    let entry_id = entry_blk.id.0;
    let id_to_bi: BTreeMap<u32, usize> = mfn
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id.0, i))
        .collect();
    let mut preds: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    for &bi in reachable {
        let from_id = mfn.blocks[bi].id.0;
        for (tgt, _) in crate::verify::terminator_edges(&mfn.blocks[bi].term) {
            preds.entry(tgt.0).or_default().push(from_id);
        }
    }
    let is_pure_trap_blk = |bid: u32| -> bool {
        id_to_bi.get(&bid).copied().is_some_and(|idx| {
            let b = &mfn.blocks[idx];
            b.insts.first().is_some_and(|i| matches!(i, MirInst::Trap { .. }))
                || (b.insts.is_empty() && matches!(b.term, MirTerminator::Unreachable))
        })
    };
    for (&tid, ps) in &preds {
        if tid == entry_id || ps.len() != 1 {
            continue;
        }
        let pbid = ps[0];
        if pbid == tid {
            continue;
        }
        let (Some(&tbi), Some(&pbi)) = (id_to_bi.get(&tid), id_to_bi.get(&pbid)) else {
            continue;
        };
        if !mfn.blocks[tbi].params.is_empty() {
            continue;
        }
        if let MirTerminator::Branch {
            then_bb, else_bb, ..
        } = &mfn.blocks[pbi].term
        {
            let other_id = if then_bb.0 == tid {
                Some(else_bb.0)
            } else if else_bb.0 == tid {
                Some(then_bb.0)
            } else {
                None
            };
            if let Some(oid) = other_id
                && is_pure_trap_blk(oid)
            {
                single_trap_pred.insert(tid, pbid);
            }
        }
    }
    single_trap_pred
}

/// If `use_bid` is reached from `def_bid` strictly along `single_trap_pred` edges (1..=8 hops),
/// returns the ordered block-ID chain `[def_bid, ..., use_bid]`.
pub fn single_trap_chain(
    single_trap_pred: &BTreeMap<u32, u32>,
    def_bid: u32,
    use_bid: u32,
) -> Option<Vec<u32>> {
    if def_bid == use_bid {
        return None;
    }
    let mut chain = vec![use_bid];
    let mut cur = use_bid;
    for _ in 0..8 {
        let &pbid = single_trap_pred.get(&cur)?;
        chain.push(pbid);
        if pbid == def_bid {
            chain.reverse();
            return Some(chain);
        }
        cur = pbid;
    }
    None
}

/// Returns the dominance region `dom_region(def_bb)` — all `reachable` blocks dominated by
/// `def_bb` (including `def_bb` itself) — over a pre-built `succs` adjacency map.
pub fn compute_dom_region_by_succs(
    entry: BlockId,
    def_bb: BlockId,
    reachable: &BTreeSet<BlockId>,
    succs: &BTreeMap<BlockId, Vec<BlockId>>,
) -> BTreeSet<BlockId> {
    let mut without_def = BTreeSet::new();
    if entry != def_bb {
        let mut st = vec![entry];
        while let Some(c) = st.pop() {
            if c == def_bb || !without_def.insert(c) {
                continue;
            }
            if let Some(ns) = succs.get(&c) {
                st.extend(ns.iter().copied());
            }
        }
    }
    reachable
        .iter()
        .copied()
        .filter(|b| *b == def_bb || !without_def.contains(b))
        .collect()
}

/// Returns all `reachable` blocks STRICTLY dominated by `def_bb` (excluding `def_bb` itself)
/// over a pre-built `succs` adjacency map.
pub fn compute_strictly_dominated_by_succs(
    entry: BlockId,
    def_bb: BlockId,
    reachable: &BTreeSet<BlockId>,
    succs: &BTreeMap<BlockId, Vec<BlockId>>,
) -> BTreeSet<BlockId> {
    let mut reg = compute_dom_region_by_succs(entry, def_bb, reachable, succs);
    reg.remove(&def_bb);
    reg
}

/// True iff `hdr` is a genuine natural loop header (dominates at least one of its reachable
/// predecessors in `preds`, i.e., has an incoming back-edge).
pub fn is_loop_header_by_succs(
    entry: BlockId,
    hdr: BlockId,
    reachable: &BTreeSet<BlockId>,
    preds: &BTreeMap<BlockId, Vec<BlockId>>,
    succs: &BTreeMap<BlockId, Vec<BlockId>>,
) -> bool {
    let Some(ps) = preds.get(&hdr) else {
        return false;
    };
    let dom = compute_dom_region_by_succs(entry, hdr, reachable, succs);
    ps.iter().any(|p| dom.contains(p))
}

/// True iff `target_bb` is reachable from `from_bb` via `>= 1` CFG edges in `succs` WITHOUT
/// visiting `avoid_bb`.
pub fn can_reach_avoiding_by_succs(
    from_bb: BlockId,
    target_bb: BlockId,
    avoid_bb: BlockId,
    succs: &BTreeMap<BlockId, Vec<BlockId>>,
) -> bool {
    if target_bb == avoid_bb {
        return false;
    }
    let mut visited: BTreeSet<BlockId> = BTreeSet::new();
    let mut stack: Vec<BlockId> = succs
        .get(&from_bb)
        .map(|ss| ss.iter().copied().filter(|&b| b != avoid_bb).collect())
        .unwrap_or_default();
    while let Some(cur) = stack.pop() {
        if cur == target_bb {
            return true;
        }
        if visited.insert(cur)
            && let Some(ns) = succs.get(&cur)
        {
            for &nxt in ns {
                if nxt != avoid_bb && !visited.contains(&nxt) {
                    stack.push(nxt);
                }
            }
        }
    }
    false
}
