//! Stackless Async Frame Cross-Suspend Liveness, `StaticRcMaskPartition` Slot Reuse &
//! Fail-Closed Invariant Verification (Phase 4.1d — Pilot 1B).
//!
//! Isomorphic to `taut-kit/coro_kit` (`liveness.taut` + `packer.taut`), specialized for
//! Taut's uniform 8-byte `TautObj.fields[]` stackless async state machine frames:
//! - Models `Entry` explicitly as `state 0` (constructor-written params live at `bb0` entry),
//!   followed by `Await` suspend states `1..=K` and `PreemptBackEdge` states `K+1..`.
//! - Runs forward `may_def` + backward liveness fixed-point on reachable `AsyncCfgBlock`s,
//!   keeping intra-segment temporaries (`__if_res_*`, `__await_v_*`, local scratch) strictly
//!   stack-only (`0` frame slots, `0` heap reloads/spills).
//! - Uses multi-word `StateBitSet` (`Vec<u64>`) so coroutines with `> 60` suspend states never
//!   truncate or panic, with a fail-closed sequential fallback beyond `MAX_EXACT_SUSPEND_STATES`.
//! - Partitions spilled variables strictly into `RC` (`[4 .. 4 + rc_slots)`) vs `NonRC`
//!   (`[4 + rc_slots .. total_slots)`) so static `TautObj.rc_mask` never mixes RC and NonRC,
//!   packing disjoint live-state sets via deterministic largest-lifetime-first coloring.
//! - Runs an unconditional O(V + S) fail-closed verifier proving `L_part <= total_slots <= naive`
//!   and zero live-state slot collisions across all suspend states.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use taut_syntax::ast_visit::{
    AstVisitor, collect_free_idents_block, collect_free_idents_expr, walk_expr, walk_stmt,
};
use taut_syntax::*;

use crate::async_cfg::{AsyncCfgBlock, AsyncCfgTerm};
use crate::layout::RcBitmap;

/// Fixed 4-word (32B) async frame header: `[state, poll_fn_ptr, result, active_child_frame]`.
pub const ASYNC_HEADER_SLOTS: i64 = 4;

/// Safety cap for exact bitset liveness & O(V^2) coloring; coroutines exceeding this fall back
/// cleanly to conservative sequential non-overlapping slots (never panic or silently truncate).
pub const MAX_EXACT_SUSPEND_STATES: usize = 4096;

/// Multi-word bitset supporting arbitrary suspend-state counts (`> 60` without truncation).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct StateBitSet {
    words: Vec<u64>,
}

impl StateBitSet {
    pub fn new(num_bits: usize) -> Self {
        Self {
            words: vec![0u64; num_bits.div_ceil(64).max(1)],
        }
    }

    #[inline]
    pub fn set(&mut self, bit: usize) -> bool {
        let w = bit >> 6;
        let m = 1u64 << (bit & 63);
        let prev = self.words[w];
        self.words[w] = prev | m;
        self.words[w] != prev
    }

    #[inline]
    pub fn clear(&mut self, bit: usize) {
        let w = bit >> 6;
        let m = 1u64 << (bit & 63);
        self.words[w] &= !m;
    }

    #[inline]
    pub fn contains(&self, bit: usize) -> bool {
        let w = bit >> 6;
        let m = 1u64 << (bit & 63);
        self.words.get(w).is_some_and(|&word| (word & m) != 0)
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.words.iter().all(|&w| w == 0)
    }

    #[inline]
    pub fn intersects(&self, other: &Self) -> bool {
        self.words
            .iter()
            .zip(other.words.iter())
            .any(|(&a, &b)| (a & b) != 0)
    }

    #[inline]
    pub fn union_with(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for (dst, &src) in self.words.iter_mut().zip(other.words.iter()) {
            let next = *dst | src;
            if next != *dst {
                *dst = next;
                changed = true;
            }
        }
        changed
    }

    #[inline]
    pub fn intersect_with(&mut self, other: &Self) {
        for (dst, &src) in self.words.iter_mut().zip(other.words.iter()) {
            *dst &= src;
        }
    }

    #[inline]
    pub fn count_ones(&self) -> usize {
        self.words.iter().map(|w| w.count_ones() as usize).sum()
    }

    #[inline]
    pub fn first_set(&self) -> Option<usize> {
        for (wi, &w) in self.words.iter().enumerate() {
            if w != 0 {
                return Some((wi << 6) + (w.trailing_zeros() as usize));
            }
        }
        None
    }
}

/// Measured cost-model clamping statistics (`L_part <= total_slots <= naive_slots`).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct AsyncFrameOptStats {
    pub naive_slots: i64,
    pub total_slots: i64,
    pub lower_bound_partitioned: i64,
    pub lower_bound_relaxed: i64,
    pub rc_slot_count: i64,
    pub nonrc_slot_count: i64,
    pub stack_only_vars: usize,
    pub spilled_vars: usize,
    pub suspend_state_count: usize,
    pub fallback_sequential: bool,
}

impl AsyncFrameOptStats {
    /// Returns `true` iff exact partitioned optimization achieved the clique lower bound (`OptimalWithin(0)`).
    #[inline]
    pub fn is_exact_optimal(&self) -> bool {
        !self.fallback_sequential && self.total_slots == self.lower_bound_partitioned
    }
}

/// Complete optimized frame-slot layout and per-state liveness plan for one `AsyncCfg`.
#[derive(Debug, Clone)]
pub struct AsyncFramePlan {
    pub frame_slots: BTreeMap<String, i64>,
    pub stack_only_vars: BTreeSet<String>,
    pub referenced_vars: BTreeSet<String>,
    pub await_states: BTreeMap<usize, usize>,
    pub preempt_states: BTreeMap<usize, usize>,
    pub live_at_state: Vec<Vec<String>>,
    pub rc_mask: u64,
    pub rc_mask_words: Vec<u64>,
    pub total_slots: i64,
    pub stats: AsyncFrameOptStats,
}

/// Collects every variable name assigned (target of `Stmt::Assign` or `Stmt::Let` shadowing excluded)
/// anywhere inside `stmt` or nested synchronous expressions/blocks.
struct AssignedIdentCollector<'a> {
    tracked: &'a BTreeMap<String, usize>,
    bound: BTreeSet<String>,
    out: &'a mut StateBitSet,
}

impl<'ast> AstVisitor<'ast> for AssignedIdentCollector<'_> {
    fn visit_block(&mut self, block: &'ast Block) {
        let saved = self.bound.clone();
        for s in &block.stmts {
            self.visit_stmt(s);
        }
        if let Some(t) = &block.tail {
            self.visit_expr(t);
        }
        self.bound = saved;
    }

    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        match stmt {
            Stmt::Ghost { .. } => {}
            Stmt::Let { name, value, .. } => {
                self.visit_expr(value);
                if name != "_" {
                    self.bound.insert(name.clone());
                }
            }
            Stmt::LetTuple { names, value, .. } => {
                self.visit_expr(value);
                for n in names {
                    if n != "_" {
                        self.bound.insert(n.clone());
                    }
                }
            }
            Stmt::LetRecord { fields, value, .. } => {
                self.visit_expr(value);
                for (_, b, _) in fields {
                    if b != "_" {
                        self.bound.insert(b.clone());
                    }
                }
            }
            Stmt::Assign { target, value, .. } => {
                if let Some(root) = lvalue_root_ident(target)
                    && !self.bound.contains(root)
                    && let Some(&vid) = self.tracked.get(root)
                {
                    self.out.set(vid);
                }
                self.visit_expr(target);
                self.visit_expr(value);
            }
            _ => walk_stmt(self, stmt),
        }
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        match &expr.kind {
            ExprKind::Lambda { .. }
            | ExprKind::Quantifier { .. }
            | ExprKind::QuoteExpr(_)
            | ExprKind::QuoteItems(_)
            | ExprKind::QuoteMatchArms(_) => {}
            _ => walk_expr(self, expr),
        }
    }
}

fn lvalue_root_ident(expr: &Expr) -> Option<&str> {
    match &expr.kind {
        ExprKind::Ident(s) => Some(s.as_str()),
        ExprKind::Field { target, .. }
        | ExprKind::TupleIndex { target, .. }
        | ExprKind::Index { target, .. } => lvalue_root_ident(target),
        _ => None,
    }
}

fn collect_expr_uses_bits(
    expr: &Expr,
    var_to_id: &BTreeMap<String, usize>,
    dst: &mut StateBitSet,
) {
    let empty_bound = BTreeSet::new();
    let mut idents = BTreeSet::new();
    collect_free_idents_expr(expr, &empty_bound, &mut idents);
    for id in idents {
        if let Some(&vid) = var_to_id.get(&id) {
            dst.set(vid);
        }
    }
}

fn collect_block_uses_bits(
    blk: &Block,
    var_to_id: &BTreeMap<String, usize>,
    dst: &mut StateBitSet,
) {
    let empty_bound = BTreeSet::new();
    let mut idents = BTreeSet::new();
    collect_free_idents_block(blk, &empty_bound, &mut idents);
    for id in idents {
        if let Some(&vid) = var_to_id.get(&id) {
            dst.set(vid);
        }
    }
}

fn collect_expr_assigned_bits(
    expr: &Expr,
    var_to_id: &BTreeMap<String, usize>,
    dst: &mut StateBitSet,
) {
    let mut vis = AssignedIdentCollector {
        tracked: var_to_id,
        bound: BTreeSet::new(),
        out: dst,
    };
    vis.visit_expr(expr);
}

fn collect_stmt_assigned_bits(
    stmt: &Stmt,
    var_to_id: &BTreeMap<String, usize>,
    dst: &mut StateBitSet,
) {
    let mut vis = AssignedIdentCollector {
        tracked: var_to_id,
        bound: BTreeSet::new(),
        out: dst,
    };
    vis.visit_stmt(stmt);
}

/// Applies the backward liveness transfer of one statement inside an `AsyncCfgBlock`.
fn transfer_stmt_backward(
    stmt: &Stmt,
    var_to_id: &BTreeMap<String, usize>,
    live: &mut StateBitSet,
) {
    match stmt {
        Stmt::Assign {
            target, op, value, ..
        } => {
            if *op == AssignOp::Set
                && let ExprKind::Ident(vname) = &target.kind
                && let Some(&vid) = var_to_id.get(vname)
            {
                // Full overwrite kills the previous value; RHS is evaluated first.
                live.clear(vid);
                collect_expr_uses_bits(value, var_to_id, live);
                return;
            }
            // Compound assignment (`x += v`) or projected lvalue (`rec.f = v`, `xs[i] = v`):
            // reads target (and base object) before mutating, so no kill.
            collect_expr_uses_bits(target, var_to_id, live);
            collect_expr_uses_bits(value, var_to_id, live);
        }
        Stmt::Let { name, value, .. } => {
            if let Some(&vid) = var_to_id.get(name) {
                live.clear(vid);
            }
            collect_expr_uses_bits(value, var_to_id, live);
        }
        Stmt::Expr { expr, .. } => collect_expr_uses_bits(expr, var_to_id, live),
        Stmt::Assert { cond, .. } => collect_expr_uses_bits(cond, var_to_id, live),
        Stmt::While { cond, body, .. } => {
            // Synchronous loop may execute 0 times: conservatively union body uses without kills.
            collect_expr_uses_bits(cond, var_to_id, live);
            collect_block_uses_bits(body, var_to_id, live);
        }
        Stmt::Phase { body, .. } | Stmt::Defer { body, .. } => {
            collect_block_uses_bits(body, var_to_id, live);
        }
        Stmt::Return { value, .. } => {
            if let Some(v) = value {
                collect_expr_uses_bits(v, var_to_id, live);
            }
        }
        Stmt::Break { .. }
        | Stmt::Continue { .. }
        | Stmt::Ghost { .. }
        | Stmt::LetTuple { .. }
        | Stmt::LetRecord { .. }
        | Stmt::For { .. } => {}
    }
}

/// Computes reachable basic blocks starting from entry `bb 0`.
fn compute_reachable_blocks(blocks: &[AsyncCfgBlock]) -> Vec<bool> {
    let mut reach = vec![false; blocks.len()];
    if blocks.is_empty() {
        return reach;
    }
    let mut q = VecDeque::new();
    reach[0] = true;
    q.push_back(0usize);
    while let Some(bi) = q.pop_front() {
        let mut push_succ = |succ: usize| {
            if succ < blocks.len() && !reach[succ] {
                reach[succ] = true;
                q.push_back(succ);
            }
        };
        match &blocks[bi].term {
            AsyncCfgTerm::Goto(t) | AsyncCfgTerm::PreemptBackEdge(t) => push_succ(*t),
            AsyncCfgTerm::Branch {
                then_bb, else_bb, ..
            } => {
                push_succ(*then_bb);
                push_succ(*else_bb);
            }
            AsyncCfgTerm::Await { next_bb, .. } => push_succ(*next_bb),
            AsyncCfgTerm::Return(_) => {}
        }
    }
    reach
}

/// Computes the exact cross-suspend liveness and `StaticRcMaskPartition` slot layout for `blocks`.
pub fn optimize_async_frame(
    blocks: &[AsyncCfgBlock],
    params: &[String],
    var_types: &BTreeMap<String, TypeExpr>,
    rc_vars: &BTreeSet<String>,
) -> AsyncFramePlan {
    // 1. Assign canonical suspend state IDs matching `mir_prep.rs`:
    //    0 = Entry (ctor -> first poll), 1..=K = Await states, K+1.. = PreemptBackEdge states.
    let mut await_states: BTreeMap<usize, usize> = BTreeMap::new();
    let mut preempt_states: BTreeMap<usize, usize> = BTreeMap::new();
    let mut next_state = 1usize;
    for (bi, blk) in blocks.iter().enumerate() {
        if matches!(blk.term, AsyncCfgTerm::Await { .. }) {
            await_states.insert(bi, next_state);
            next_state += 1;
        }
    }
    for (bi, blk) in blocks.iter().enumerate() {
        if matches!(blk.term, AsyncCfgTerm::PreemptBackEdge(_)) {
            preempt_states.insert(bi, next_state);
            next_state += 1;
        }
    }
    let num_states = next_state;

    // 2. Dense index over all tracked variables (`var_types` keys, sorted deterministically).
    let var_names: Vec<String> = var_types.keys().cloned().collect();
    let num_vars = var_names.len();
    let naive_slots = ASYNC_HEADER_SLOTS + (num_vars as i64);
    let var_to_id: BTreeMap<String, usize> = var_names
        .iter()
        .enumerate()
        .map(|(i, n)| (n.clone(), i))
        .collect();

    let reachable = compute_reachable_blocks(blocks);

    // 3. Collect variables actually referenced (read, written, or bound) in reachable blocks.
    let mut ref_bits = StateBitSet::new(num_vars.max(1));
    for (bi, blk) in blocks.iter().enumerate() {
        if !reachable[bi] {
            continue;
        }
        for stmt in &blk.stmts {
            collect_stmt_assigned_bits(stmt, &var_to_id, &mut ref_bits);
            let mut tmp_use = StateBitSet::new(num_vars.max(1));
            transfer_stmt_backward(stmt, &var_to_id, &mut tmp_use);
            ref_bits.union_with(&tmp_use);
        }
        match &blk.term {
            AsyncCfgTerm::Branch { cond, .. } => {
                collect_expr_uses_bits(cond, &var_to_id, &mut ref_bits);
                collect_expr_assigned_bits(cond, &var_to_id, &mut ref_bits);
            }
            AsyncCfgTerm::Await {
                child_expr,
                bind_var,
                ..
            } => {
                collect_expr_uses_bits(child_expr, &var_to_id, &mut ref_bits);
                collect_expr_assigned_bits(child_expr, &var_to_id, &mut ref_bits);
                if let Some(b) = bind_var
                    && let Some(&vid) = var_to_id.get(b)
                {
                    ref_bits.set(vid);
                }
            }
            AsyncCfgTerm::Return(Some(rv)) => {
                collect_expr_uses_bits(rv, &var_to_id, &mut ref_bits);
                collect_expr_assigned_bits(rv, &var_to_id, &mut ref_bits);
            }
            AsyncCfgTerm::Goto(_) | AsyncCfgTerm::PreemptBackEdge(_) | AsyncCfgTerm::Return(None) => {}
        }
    }
    let referenced_vars: BTreeSet<String> = (0..num_vars)
        .filter(|&vid| ref_bits.contains(vid))
        .map(|vid| var_names[vid].clone())
        .collect();

    // 4. Fail-closed sequential fallback when suspend-state count exceeds exact analysis budget.
    if num_states > MAX_EXACT_SUSPEND_STATES {
        return build_sequential_fallback_plan(
            blocks,
            &var_names,
            params,
            rc_vars,
            &referenced_vars,
            await_states,
            preempt_states,
            num_states,
            naive_slots,
        );
    }

    // 5. Forward `may_def` fixed-point (seeded with `params` at `bb 0` entry).
    let mut param_bits = StateBitSet::new(num_vars.max(1));
    for p in params {
        if let Some(&vid) = var_to_id.get(p) {
            param_bits.set(vid);
        }
    }
    let mut blk_stmts_def: Vec<StateBitSet> = Vec::with_capacity(blocks.len());
    let mut blk_term_def: Vec<StateBitSet> = Vec::with_capacity(blocks.len());
    for (bi, blk) in blocks.iter().enumerate() {
        let mut sdef = StateBitSet::new(num_vars.max(1));
        let mut tdef = StateBitSet::new(num_vars.max(1));
        if reachable[bi] {
            for stmt in &blk.stmts {
                collect_stmt_assigned_bits(stmt, &var_to_id, &mut sdef);
            }
            match &blk.term {
                AsyncCfgTerm::Branch { cond, .. } => {
                    collect_expr_assigned_bits(cond, &var_to_id, &mut tdef);
                }
                AsyncCfgTerm::Await { child_expr, .. } => {
                    collect_expr_assigned_bits(child_expr, &var_to_id, &mut tdef);
                }
                AsyncCfgTerm::Return(Some(rv)) => {
                    collect_expr_assigned_bits(rv, &var_to_id, &mut tdef);
                }
                _ => {}
            }
        }
        blk_stmts_def.push(sdef);
        blk_term_def.push(tdef);
    }

    let mut may_def_in: Vec<StateBitSet> = vec![StateBitSet::new(num_vars.max(1)); blocks.len()];
    let mut may_def_after_stmts: Vec<StateBitSet> =
        vec![StateBitSet::new(num_vars.max(1)); blocks.len()];
    let mut may_def_after_term: Vec<StateBitSet> =
        vec![StateBitSet::new(num_vars.max(1)); blocks.len()];
    if !blocks.is_empty() {
        may_def_in[0] = param_bits.clone();
    }
    loop {
        let mut changed = false;
        for (bi, blk) in blocks.iter().enumerate() {
            if !reachable[bi] {
                continue;
            }
            let mut after_s = may_def_in[bi].clone();
            after_s.union_with(&blk_stmts_def[bi]);
            if after_s != may_def_after_stmts[bi] {
                may_def_after_stmts[bi] = after_s;
                changed = true;
            }
            let mut after_t = may_def_after_stmts[bi].clone();
            after_t.union_with(&blk_term_def[bi]);
            if after_t != may_def_after_term[bi] {
                may_def_after_term[bi] = after_t;
                changed = true;
            }
            match &blk.term {
                AsyncCfgTerm::Goto(t) | AsyncCfgTerm::PreemptBackEdge(t) => {
                    if *t < blocks.len() {
                        changed |= may_def_in[*t].union_with(&may_def_after_stmts[bi]);
                    }
                }
                AsyncCfgTerm::Branch {
                    then_bb, else_bb, ..
                } => {
                    if *then_bb < blocks.len() {
                        changed |= may_def_in[*then_bb].union_with(&may_def_after_term[bi]);
                    }
                    if *else_bb < blocks.len() {
                        changed |= may_def_in[*else_bb].union_with(&may_def_after_term[bi]);
                    }
                }
                AsyncCfgTerm::Await {
                    bind_var, next_bb, ..
                } => {
                    if *next_bb < blocks.len() {
                        let mut out_d = may_def_after_term[bi].clone();
                        if let Some(b) = bind_var
                            && let Some(&vid) = var_to_id.get(b)
                        {
                            out_d.set(vid);
                        }
                        changed |= may_def_in[*next_bb].union_with(&out_d);
                    }
                }
                AsyncCfgTerm::Return(_) => {}
            }
        }
        if !changed {
            break;
        }
    }

    // 6. Exact backward liveness fixed-point over reachable blocks.
    let mut live_in: Vec<StateBitSet> = vec![StateBitSet::new(num_vars.max(1)); blocks.len()];
    loop {
        let mut changed = false;
        for bi in (0..blocks.len()).rev() {
            if !reachable[bi] {
                continue;
            }
            let blk = &blocks[bi];
            let mut live = StateBitSet::new(num_vars.max(1));
            match &blk.term {
                AsyncCfgTerm::Goto(t) | AsyncCfgTerm::PreemptBackEdge(t) => {
                    if *t < blocks.len() {
                        live.union_with(&live_in[*t]);
                    }
                }
                AsyncCfgTerm::Branch {
                    cond,
                    then_bb,
                    else_bb,
                } => {
                    if *then_bb < blocks.len() {
                        live.union_with(&live_in[*then_bb]);
                    }
                    if *else_bb < blocks.len() {
                        live.union_with(&live_in[*else_bb]);
                    }
                    collect_expr_uses_bits(cond, &var_to_id, &mut live);
                }
                AsyncCfgTerm::Await {
                    child_expr,
                    bind_var,
                    next_bb,
                } => {
                    if *next_bb < blocks.len() {
                        live.union_with(&live_in[*next_bb]);
                    }
                    if let Some(b) = bind_var
                        && let Some(&vid) = var_to_id.get(b)
                    {
                        live.clear(vid);
                    }
                    collect_expr_uses_bits(child_expr, &var_to_id, &mut live);
                }
                AsyncCfgTerm::Return(val_opt) => {
                    if let Some(v) = val_opt {
                        collect_expr_uses_bits(v, &var_to_id, &mut live);
                    }
                }
            }
            for stmt in blk.stmts.iter().rev() {
                transfer_stmt_backward(stmt, &var_to_id, &mut live);
            }
            if live != live_in[bi] {
                live_in[bi] = live;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // 7. Extract exact live variable sets at every suspend state `0..num_states`.
    let mut state_live_vars: Vec<StateBitSet> = vec![StateBitSet::new(num_vars.max(1)); num_states];
    // State 0 (Entry): constructor-written params read before being overwritten.
    if !blocks.is_empty() {
        let mut entry_live = live_in[0].clone();
        entry_live.intersect_with(&param_bits);
        state_live_vars[0] = entry_live;
    }
    // States 1..=K (Await): live across `Await` = (live_in[next_bb] \ {bind_var}) ∩ may_def_after_term[bi].
    for (&bi, &pstate) in &await_states {
        if !reachable[bi] {
            continue;
        }
        if let AsyncCfgTerm::Await {
            bind_var, next_bb, ..
        } = &blocks[bi].term
        {
            let mut s_live = if *next_bb < blocks.len() {
                live_in[*next_bb].clone()
            } else {
                StateBitSet::new(num_vars.max(1))
            };
            if let Some(b) = bind_var
                && let Some(&vid) = var_to_id.get(b)
            {
                s_live.clear(vid);
            }
            s_live.intersect_with(&may_def_after_term[bi]);
            state_live_vars[pstate] = s_live;
        }
    }
    // States K+1.. (PreemptBackEdge): live across preemption = live_in[target] ∩ may_def_after_stmts[bi].
    for (&bi, &rstate) in &preempt_states {
        if !reachable[bi] {
            continue;
        }
        if let AsyncCfgTerm::PreemptBackEdge(target) = blocks[bi].term {
            let mut s_live = if target < blocks.len() {
                live_in[target].clone()
            } else {
                StateBitSet::new(num_vars.max(1))
            };
            s_live.intersect_with(&may_def_after_stmts[bi]);
            state_live_vars[rstate] = s_live;
        }
    }

    // Transpose `state_live_vars` -> per-variable `var_live_states[vid]` bitset.
    let mut var_live_states: Vec<StateBitSet> = vec![StateBitSet::new(num_states); num_vars];
    let mut live_at_state: Vec<Vec<String>> = vec![Vec::new(); num_states];
    for (s, svars) in state_live_vars.iter().enumerate() {
        for (vid, vname) in var_names.iter().enumerate() {
            if svars.contains(vid) {
                var_live_states[vid].set(s);
                live_at_state[s].push(vname.clone());
            }
        }
    }

    // 8. Partition spilled variables (`mask != 0`) strictly into RC vs NonRC.
    let mut stack_only_vars = BTreeSet::new();
    let mut rc_spilled: Vec<usize> = Vec::new();
    let mut nonrc_spilled: Vec<usize> = Vec::new();
    for (vid, vname) in var_names.iter().enumerate() {
        if var_live_states[vid].is_empty() {
            stack_only_vars.insert(vname.clone());
        } else if rc_vars.contains(vname) {
            rc_spilled.push(vid);
        } else {
            nonrc_spilled.push(vid);
        }
    }

    // Exact clique lower bounds (partitioned under static `rc_mask`, plus relaxed unpartitioned).
    let mut max_rc_live = 0usize;
    let mut max_nonrc_live = 0usize;
    let mut max_all_live = 0usize;
    for svars in &state_live_vars {
        let mut rc_c = 0usize;
        let mut nonrc_c = 0usize;
        for (vid, vname) in var_names.iter().enumerate() {
            if svars.contains(vid) {
                if rc_vars.contains(vname) {
                    rc_c += 1;
                } else {
                    nonrc_c += 1;
                }
            }
        }
        max_rc_live = max_rc_live.max(rc_c);
        max_nonrc_live = max_nonrc_live.max(nonrc_c);
        max_all_live = max_all_live.max(rc_c + nonrc_c);
    }
    let lower_bound_partitioned = ASYNC_HEADER_SLOTS + (max_rc_live as i64) + (max_nonrc_live as i64);
    let lower_bound_relaxed = ASYNC_HEADER_SLOTS + (max_all_live as i64);

    // 9. Deterministic first-fit disjoint-state coloring within each partition.
    let mut frame_slots: BTreeMap<String, i64> = BTreeMap::new();
    let rc_slot_count = pack_partition(
        &rc_spilled,
        &var_names,
        &var_live_states,
        ASYNC_HEADER_SLOTS,
        &mut frame_slots,
    );
    let nonrc_slot_count = pack_partition(
        &nonrc_spilled,
        &var_names,
        &var_live_states,
        ASYNC_HEADER_SLOTS + rc_slot_count,
        &mut frame_slots,
    );
    let total_slots = ASYNC_HEADER_SLOTS + rc_slot_count + nonrc_slot_count;

    // 10. Build exact `RcBitmap`: bit 3 (`active_child_frame`) + contiguous RC partition `[4..4+rc_slot_count)`.
    let mut rc_slot_indices: Vec<usize> = Vec::with_capacity(1 + rc_slot_count as usize);
    rc_slot_indices.push(3);
    for s in ASYNC_HEADER_SLOTS..(ASYNC_HEADER_SLOTS + rc_slot_count) {
        rc_slot_indices.push(s as usize);
    }
    let bitmap = RcBitmap::from_rc_indices(total_slots as usize, &rc_slot_indices);

    // Ensure every spilled variable is in `referenced_vars` (defensive invariant).
    let mut final_referenced = referenced_vars;
    for k in frame_slots.keys() {
        final_referenced.insert(k.clone());
    }

    let plan = AsyncFramePlan {
        frame_slots,
        stack_only_vars,
        referenced_vars: final_referenced,
        await_states,
        preempt_states,
        live_at_state,
        rc_mask: bitmap.inline_mask as u64,
        rc_mask_words: bitmap.overflow_words,
        total_slots,
        stats: AsyncFrameOptStats {
            naive_slots,
            total_slots,
            lower_bound_partitioned,
            lower_bound_relaxed,
            rc_slot_count,
            nonrc_slot_count,
            stack_only_vars: num_vars - (rc_spilled.len() + nonrc_spilled.len()),
            spilled_vars: rc_spilled.len() + nonrc_spilled.len(),
            suspend_state_count: num_states,
            fallback_sequential: false,
        },
    };

    // 11. Unconditional O(V + S) fail-closed invariant audit (both debug & release!).
    if let Err(msg) = verify_async_frame_plan(&plan, blocks, rc_vars) {
        debug_assert!(false, "async frame plan invariant violation: {}", msg);
        return build_sequential_fallback_plan(
            blocks,
            &var_names,
            params,
            rc_vars,
            &plan.referenced_vars,
            plan.await_states,
            plan.preempt_states,
            num_states,
            naive_slots,
        );
    }

    plan
}

/// Deterministic largest-lifetime-first greedy disjoint-state slot packer for one RC/NonRC partition.
fn pack_partition(
    vids: &[usize],
    var_names: &[String],
    var_live_states: &[StateBitSet],
    base_slot: i64,
    out_slots: &mut BTreeMap<String, i64>,
) -> i64 {
    let mut ordered: Vec<usize> = vids.to_vec();
    ordered.sort_by(|&a, &b| {
        let ca = var_live_states[a].count_ones();
        let cb = var_live_states[b].count_ones();
        cb.cmp(&ca)
            .then_with(|| {
                var_live_states[a]
                    .first_set()
                    .cmp(&var_live_states[b].first_set())
            })
            .then_with(|| var_names[a].cmp(&var_names[b]))
    });

    let mut buckets: Vec<StateBitSet> = Vec::new();
    for vid in ordered {
        let mask = &var_live_states[vid];
        let mut chosen = None;
        for (bi, bmask) in buckets.iter_mut().enumerate() {
            if !bmask.intersects(mask) {
                bmask.union_with(mask);
                chosen = Some(bi);
                break;
            }
        }
        let slot_off = match chosen {
            Some(bi) => bi as i64,
            None => {
                let bi = buckets.len() as i64;
                buckets.push(mask.clone());
                bi
            }
        };
        out_slots.insert(var_names[vid].clone(), base_slot + slot_off);
    }
    buckets.len() as i64
}

/// Fail-closed sequential non-overlapping fallback when suspend states exceed `MAX_EXACT_SUSPEND_STATES`.
#[allow(clippy::too_many_arguments)]
fn build_sequential_fallback_plan(
    blocks: &[AsyncCfgBlock],
    var_names: &[String],
    params: &[String],
    rc_vars: &BTreeSet<String>,
    referenced_vars: &BTreeSet<String>,
    await_states: BTreeMap<usize, usize>,
    preempt_states: BTreeMap<usize, usize>,
    num_states: usize,
    naive_slots: i64,
) -> AsyncFramePlan {
    let mut frame_slots = BTreeMap::new();
    let mut rc_names: Vec<String> = Vec::new();
    let mut nonrc_names: Vec<String> = Vec::new();
    for v in var_names {
        if rc_vars.contains(v) {
            rc_names.push(v.clone());
        } else {
            nonrc_names.push(v.clone());
        }
    }
    let mut next_slot = ASYNC_HEADER_SLOTS;
    let mut rc_slot_indices = vec![3usize];
    for v in &rc_names {
        frame_slots.insert(v.clone(), next_slot);
        rc_slot_indices.push(next_slot as usize);
        next_slot += 1;
    }
    let rc_slot_count = rc_names.len() as i64;
    for v in &nonrc_names {
        frame_slots.insert(v.clone(), next_slot);
        next_slot += 1;
    }
    let nonrc_slot_count = nonrc_names.len() as i64;
    let total_slots = next_slot.max(ASYNC_HEADER_SLOTS);
    let bitmap = RcBitmap::from_rc_indices(total_slots as usize, &rc_slot_indices);

    // Map each Await state `pstate` to its `bind_var` so fallback checkout NEVER overwrites the
    // freshly bound child-future result (`mir_prep.rs` binds `bname` before `emit_checkout_state_slots`).
    let mut await_state_bind_var: BTreeMap<usize, &str> = BTreeMap::new();
    for (&bi, &pstate) in &await_states {
        if let Some(blk) = blocks.get(bi)
            && let AsyncCfgTerm::Await {
                bind_var: Some(bname),
                ..
            } = &blk.term
        {
            await_state_bind_var.insert(pstate, bname.as_str());
        }
    }

    let param_set: BTreeSet<&str> = params.iter().map(String::as_str).collect();
    let mut live_at_state: Vec<Vec<String>> = Vec::with_capacity(num_states);
    if num_states > 0 {
        live_at_state.push(
            var_names
                .iter()
                .filter(|v| param_set.contains(v.as_str()))
                .cloned()
                .collect(),
        );
        for s in 1..num_states {
            if let Some(&bname) = await_state_bind_var.get(&s) {
                live_at_state.push(
                    var_names
                        .iter()
                        .filter(|v| v.as_str() != bname)
                        .cloned()
                        .collect(),
                );
            } else {
                live_at_state.push(var_names.to_vec());
            }
        }
    }
    let mut final_ref = referenced_vars.clone();
    for v in var_names {
        final_ref.insert(v.clone());
    }
    AsyncFramePlan {
        frame_slots,
        stack_only_vars: BTreeSet::new(),
        referenced_vars: final_ref,
        await_states,
        preempt_states,
        live_at_state,
        rc_mask: bitmap.inline_mask as u64,
        rc_mask_words: bitmap.overflow_words,
        total_slots,
        stats: AsyncFrameOptStats {
            naive_slots,
            total_slots,
            lower_bound_partitioned: total_slots,
            lower_bound_relaxed: total_slots,
            rc_slot_count,
            nonrc_slot_count,
            stack_only_vars: 0,
            spilled_vars: var_names.len(),
            suspend_state_count: num_states,
            fallback_sequential: true,
        },
    }
}

/// Independent fail-closed O(V + S) verifier for `AsyncFramePlan`.
pub fn verify_async_frame_plan(
    plan: &AsyncFramePlan,
    blocks: &[AsyncCfgBlock],
    rc_vars: &BTreeSet<String>,
) -> Result<(), String> {
    if plan.total_slots < ASYNC_HEADER_SLOTS {
        return Err(format!("total_slots {} < header {}", plan.total_slots, ASYNC_HEADER_SLOTS));
    }
    if plan.stats.total_slots < plan.stats.lower_bound_partitioned {
        return Err(format!(
            "total_slots {} < L_part {}",
            plan.stats.total_slots, plan.stats.lower_bound_partitioned
        ));
    }
    if plan.stats.total_slots > plan.stats.naive_slots {
        return Err(format!(
            "total_slots {} > naive_slots {}",
            plan.stats.total_slots, plan.stats.naive_slots
        ));
    }
    let rc_end = ASYNC_HEADER_SLOTS + plan.stats.rc_slot_count;
    if rc_end + plan.stats.nonrc_slot_count != plan.total_slots {
        return Err("RC + NonRC partition sizes do not sum to total_slots".to_string());
    }

    // 1. Check bounds & zero RC/NonRC slot mixing.
    for (vname, &slot) in &plan.frame_slots {
        if slot < ASYNC_HEADER_SLOTS || slot >= plan.total_slots {
            return Err(format!("var `{vname}` assigned out-of-range slot {slot}"));
        }
        let is_rc = rc_vars.contains(vname);
        if is_rc && slot >= rc_end {
            return Err(format!("RC var `{vname}` assigned into NonRC slot {slot} >= {rc_end}"));
        }
        if !is_rc && slot < rc_end {
            return Err(format!("NonRC var `{vname}` assigned into RC slot {slot} < {rc_end}"));
        }
    }

    // 2. Check zero live-state slot collisions across EVERY suspend state (including Entry state 0).
    let mut seen_slots: BTreeMap<i64, &str> = BTreeMap::new();
    for (state_id, live_vars) in plan.live_at_state.iter().enumerate() {
        seen_slots.clear();
        for vname in live_vars {
            let Some(&slot) = plan.frame_slots.get(vname) else {
                return Err(format!("live var `{vname}` at state {state_id} has no frame slot"));
            };
            if let Some(prev) = seen_slots.insert(slot, vname.as_str()) {
                return Err(format!(
                    "live-state collision at state {state_id}: `{prev}` and `{vname}` share slot {slot}"
                ));
            }
        }
    }

    // 3. Verify `rc_mask` / `rc_mask_words` matches `[3] ∪ [4 .. rc_end)` exactly.
    let bit_is_set = |idx: usize| -> bool {
        if plan.rc_mask_words.is_empty() {
            idx < 64 && ((plan.rc_mask >> idx) & 1) != 0
        } else {
            plan.rc_mask_words
                .get(idx >> 6)
                .is_some_and(|&w| ((w >> (idx & 63)) & 1) != 0)
        }
    };
    if !bit_is_set(3) {
        return Err("active_child_frame slot 3 missing from rc_mask".to_string());
    }
    for s in ASYNC_HEADER_SLOTS..plan.total_slots {
        let expected_rc = s < rc_end;
        if bit_is_set(s as usize) != expected_rc {
            return Err(format!(
                "rc_mask bit mismatch at slot {s}: expected_rc={expected_rc}"
            ));
        }
    }

    // 4. Verify no `Await` state lists its own `bind_var` in `live_at_state[pstate]`,
    //    guaranteeing `mir_prep` checkout never clobbers the freshly awaited child result.
    for (&bi, &pstate) in &plan.await_states {
        let Some(live_vars) = plan.live_at_state.get(pstate) else {
            return Err(format!(
                "await state {pstate} (bb{bi}) out of bounds for live_at_state (len {})",
                plan.live_at_state.len()
            ));
        };
        if let Some(blk) = blocks.get(bi)
            && let AsyncCfgTerm::Await {
                bind_var: Some(bname),
                ..
            } = &blk.term
            && live_vars.iter().any(|v| v == bname)
        {
            return Err(format!(
                "await state {pstate} (bb{bi}) must not include bind_var `{bname}` in live_at_state"
            ));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::async_cfg::build_async_cfg_preempt_all_loops;
    use crate::layout::LayoutTable;
    use crate::lower_interfaces;

    fn build_cfg_for_fn(src: &str, fn_name: &str) -> crate::async_cfg::AsyncCfg {
        let mut prog = taut_syntax::parse(src).expect("parse async test");
        taut_syntax::assign_node_ids(&mut prog);
        let prep = lower_interfaces::prepare_program_for_codegen(&prog).expect("prepare");
        let layouts = LayoutTable::compute(&prep);
        let mut fn_ret_tys: BTreeMap<String, Option<TypeExpr>> = BTreeMap::new();
        for item in &prep.program.items {
            if let Item::Fn(f) = item && f.type_params.is_empty() {
                fn_ret_tys.insert(f.name.clone(), f.ret_ty.clone());
            }
        }
        let target = prep
            .program
            .items
            .iter()
            .find_map(|i| match i {
                Item::Fn(f) if f.name == fn_name => Some(f),
                _ => None,
            })
            .expect("target async fn");
        build_async_cfg_preempt_all_loops(
            target,
            &layouts.alias_bases,
            &layouts.record_names,
            &layouts.enum_names,
            &layouts.enum_tags,
            &fn_ret_tys,
            Some(&layouts.layout_engine),
            None,
        )
    }

    #[test]
    fn entry_param_is_never_dropped_as_stack_only() {
        let src = r#"
pub async fn fetch_branch_step(seed Int) Int {
    let first = yield_val(seed + 10).await
    let second = yield_val(first + 5).await
    second
}
"#;
        let cfg = build_cfg_for_fn(src, "fetch_branch_step");
        assert!(cfg.live_at_state[0].contains(&"seed".to_string()));
        assert!(cfg.frame_slots.contains_key("seed"));
        assert!(cfg.stack_only_vars.contains("first"));
        assert!(cfg.stack_only_vars.contains("second"));
        assert_eq!(cfg.total_slots, 5, "4 header + 1 seed = 5 slots (40B)");
        assert_eq!(cfg.opt_stats.naive_slots, 7);
        assert_eq!(cfg.opt_stats.lower_bound_partitioned, 5);
        assert!(cfg.opt_stats.is_exact_optimal());
    }

    #[test]
    fn intra_segment_if_res_temps_allocate_zero_frame_slots() {
        let src = r#"
pub async fn early_branch(x Int, flag Bool) Int {
    if flag {
        return x + 1
    }
    let tmp = x * 2
    let y = yield_val(tmp).await
    y + 1
}
"#;
        let cfg = build_cfg_for_fn(src, "early_branch");
        for (name, _) in &cfg.frame_slots {
            assert!(
                !name.starts_with("__if_res_"),
                "intra-segment temp `{name}` must not occupy a frame slot"
            );
        }
        assert!(cfg.stack_only_vars.contains("tmp"));
        assert!(cfg.stack_only_vars.contains("y"));
        assert_eq!(cfg.total_slots, 6, "4 header + x + flag (both Entry-only) = 6 slots");
        assert!(cfg.opt_stats.is_exact_optimal());
    }

    #[test]
    fn disjoint_nonrc_and_disjoint_rc_reuse_slots_without_cross_partition_mixing() {
        let src = r#"
pub async fn make_text(s Text) Text {
    discard yield_val(0).await
    s
}

pub async fn two_phase_rc_and_scalar(host Text, port Int, timeout_ms Int) Int {
    let ips = make_text(host).await
    let deadline = timeout_ms + 100
    discard yield_val(port).await
    discard yield_val(deadline).await
    len(ips) + port
}
"#;
        let cfg = build_cfg_for_fn(src, "two_phase_rc_and_scalar");
        // `host` (Entry only) and `ips` (Await1 + Await2) are both RC and disjoint -> SAME RC slot 4!
        assert!(cfg.rc_vars.contains("host") && cfg.rc_vars.contains("ips"));
        assert_eq!(
            cfg.frame_slots.get("host"),
            cfg.frame_slots.get("ips"),
            "disjoint RC vars `host` and `ips` must share one RC slot: {:?}",
            cfg.frame_slots
        );
        assert_eq!(cfg.frame_slots["host"], 4);
        // `timeout_ms` (Entry + Await0) and `deadline` (Await1) are both NonRC and disjoint -> share slot!
        assert_eq!(
            cfg.frame_slots.get("timeout_ms"),
            cfg.frame_slots.get("deadline"),
            "disjoint NonRC vars `timeout_ms` and `deadline` must share one NonRC slot: {:?}",
            cfg.frame_slots
        );
        // Never mix RC and NonRC in the same slot.
        let rc_slot = cfg.frame_slots["host"];
        assert_ne!(cfg.frame_slots["port"], rc_slot);
        assert_ne!(cfg.frame_slots["timeout_ms"], rc_slot);
        assert_eq!(cfg.opt_stats.rc_slot_count, 1);
        assert_eq!(cfg.opt_stats.nonrc_slot_count, 2);
        assert_eq!(cfg.total_slots, 7);
        assert!(cfg.opt_stats.is_exact_optimal());
    }

    #[test]
    fn rc_and_nonrc_disjoint_vars_never_share_slot_under_static_rc_mask() {
        let src = r#"
pub async fn rc_then_scalar(host Text) Int {
    let req = len(host)
    discard yield_val(req).await
    req + 1
}
"#;
        let cfg = build_cfg_for_fn(src, "rc_then_scalar");
        assert!(cfg.rc_vars.contains("host"));
        assert!(!cfg.rc_vars.contains("req"));
        assert_ne!(
            cfg.frame_slots["host"], cfg.frame_slots["req"],
            "RC `host` and NonRC `req` must stay in separate partitions under StaticRcMaskPartition"
        );
        assert_eq!(cfg.frame_slots["host"], 4);
        assert_eq!(cfg.frame_slots["req"], 5);
        assert_eq!(cfg.opt_stats.lower_bound_partitioned, 6);
        assert_eq!(cfg.opt_stats.lower_bound_relaxed, 5);
        assert_eq!(cfg.total_slots, 6);
        assert!(cfg.opt_stats.is_exact_optimal());
    }

    #[test]
    fn exceeds_60_suspend_states_without_truncation_or_panic() {
        let mut body = String::from("pub async fn deep_chain(seed Int) Int {\n    var acc = seed\n");
        for i in 0..70 {
            body.push_str(&format!("    let v{i} = yield_val(acc + {i}).await\n    acc = v{i}\n"));
        }
        body.push_str("    acc\n}\n");
        let cfg = build_cfg_for_fn(&body, "deep_chain");
        assert_eq!(cfg.opt_stats.suspend_state_count, 71, "Entry + 70 awaits = 71 states");
        assert!(!cfg.opt_stats.fallback_sequential, "StateBitSet handles 71 states exactly");
        assert_eq!(cfg.total_slots, 5, "only 1 scalar live at any state (`seed` at S0, `acc` at S1..S70 -> 1 shared slot)");
        assert!(cfg.opt_stats.is_exact_optimal());
    }

    #[test]
    fn sequential_fallback_excludes_await_bind_var_and_verifier_rejects_inclusion() {
        let src = r#"
pub async fn two_awaits_in_loop(seed Int, label Text) Int {
    var acc = seed
    var i = 0
    while i < 2 {
        let first = yield_val(acc + len(label)).await
        let second = yield_val(first + 1).await
        acc = second
        i += 1
    }
    acc
}
"#;
        let cfg = build_cfg_for_fn(src, "two_awaits_in_loop");
        let var_names: Vec<String> = cfg.var_types.keys().cloned().collect();
        let params = vec!["seed".to_string(), "label".to_string()];
        let num_states = 1 + cfg.await_states.len() + cfg.preempt_states.len();
        let naive_slots = ASYNC_HEADER_SLOTS + (var_names.len() as i64);

        let mut plan = build_sequential_fallback_plan(
            &cfg.blocks,
            &var_names,
            &params,
            &cfg.rc_vars,
            &cfg.referenced_vars,
            cfg.await_states.clone(),
            cfg.preempt_states.clone(),
            num_states,
            naive_slots,
        );
        assert!(plan.stats.fallback_sequential);
        verify_async_frame_plan(&plan, &cfg.blocks, &cfg.rc_vars)
            .expect("sequential fallback plan must pass verifier");

        // Verify each await state excludes its own `bind_var` while keeping other vars live,
        // and that PreemptBackEdge states still retain all vars.
        let mut checked_bind_states = 0usize;
        let mut first_await_state = None;
        for (&bi, &pstate) in &plan.await_states {
            if let AsyncCfgTerm::Await {
                bind_var: Some(bname),
                ..
            } = &cfg.blocks[bi].term
            {
                checked_bind_states += 1;
                if first_await_state.is_none() {
                    first_await_state = Some((pstate, bname.clone()));
                }
                assert!(
                    !plan.live_at_state[pstate].contains(bname),
                    "fallback state {pstate} must exclude bind_var `{bname}`: {:?}",
                    plan.live_at_state[pstate]
                );
                assert!(
                    plan.live_at_state[pstate].contains(&"label".to_string()),
                    "fallback state {pstate} must still keep non-bind vars live"
                );
            }
        }
        assert_eq!(checked_bind_states, 2, "expected 2 bound await states");
        for &rstate in plan.preempt_states.values() {
            assert_eq!(plan.live_at_state[rstate].len(), var_names.len());
        }

        // Negative control: injecting `bind_var` back into `live_at_state[pstate]` MUST fail closed!
        let (bad_state, bad_bind) = first_await_state.expect("await state with bind_var");
        plan.live_at_state[bad_state].push(bad_bind.clone());
        let err = verify_async_frame_plan(&plan, &cfg.blocks, &cfg.rc_vars)
            .expect_err("verifier must reject await state containing its own bind_var");
        assert!(
            err.contains("bind_var") && err.contains(&bad_bind),
            "unexpected verifier error: {err}"
        );
    }
}
