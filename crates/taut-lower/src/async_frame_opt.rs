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

use crate::async_cfg::{AsyncCfg, AsyncCfgBlock, AsyncCfgTerm};
use crate::layout::RcBitmap;

/// Fixed 4-word (32B) async frame header: `[state, poll_fn_ptr, result, active_child_frame]`.
pub const ASYNC_HEADER_SLOTS: i64 = 4;

/// Uniform Taut async frame slot width in bytes (`TautObj.fields[]` 8-byte words).
pub const ASYNC_SLOT_BYTES: u64 = 8;

/// Fixed async frame header size in bytes (`4 * 8 = 32`).
pub const ASYNC_HEADER_BYTES: u64 = (ASYNC_HEADER_SLOTS as u64) * ASYNC_SLOT_BYTES;

/// Async frame slot & frame alignment in bytes.
pub const ASYNC_FRAME_ALIGN_BYTES: u64 = 8;

/// Canonical cost unit recorded in async optimality receipts.
pub const ASYNC_FRAME_UNIT: &str = "frame_bytes";

/// Canonical GC/RC slot partition model recorded in async optimality receipts.
pub const ASYNC_GC_PARTITION_MODEL: &str = "rc_vs_non_rc_disjoint";

/// Canonical search space identifier (aligned with `taut-prove::optimality` calibration).
pub const ASYNC_SEARCH_SPACE: &str = "coro_frame:static_rc_mask_partition";

/// Canonical cost model identifier (aligned with `taut-kit/coro_kit/packer.taut`).
pub const ASYNC_COST_MODEL: &str = "cost-v1:frame_bytes";

/// Fallback reason when suspend state count exceeds `MAX_EXACT_SUSPEND_STATES`.
pub const ASYNC_FALLBACK_REASON_STATE_LIMIT: &str = "suspend_state_count_exceeds_exact_limit";

/// Fallback reason when an optimized frame plan fails internal fail-closed verification.
pub const ASYNC_FALLBACK_REASON_PLAN_VERIFY_FAILED: &str =
    "frame_plan_invariant_verification_failed";

/// Lower-bound proof engine identifier for exact clique lower bounds verified by the L0 verifier.
pub const ASYNC_LB_ENGINE_L0_KERNEL: &str = "l0_kernel";

/// Lower-bound proof engine identifier when no verified lower-bound witness exists.
pub const ASYNC_LB_ENGINE_NONE: &str = "none";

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
///
/// When `fallback_sequential == true`, NO lower bound is claimed (`raw_lower_bound_partitioned == None`,
/// `lower_bound_partitioned == -1`), preventing unsound promotion of conservative fallback layouts.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct AsyncFrameOptStats {
    pub naive_slots: i64,
    pub total_slots: i64,
    /// Unclipped partitioned clique lower bound in slots (`-1` when `fallback_sequential == true`).
    pub lower_bound_partitioned: i64,
    /// Unclipped unpartitioned clique lower bound in slots (`-1` when `fallback_sequential == true`).
    pub lower_bound_relaxed: i64,
    /// Unclipped raw partitioned clique lower bound in slots (`None` when `fallback_sequential == true`).
    pub raw_lower_bound_partitioned: Option<i64>,
    /// Unclipped raw unpartitioned clique lower bound in slots (`None` when `fallback_sequential == true`).
    pub raw_lower_bound_relaxed: Option<i64>,
    pub header_bytes: u64,
    pub slot_bytes: u64,
    pub alignment_bytes: u64,
    pub rc_slot_count: i64,
    pub nonrc_slot_count: i64,
    pub max_rc_live: usize,
    pub max_nonrc_live: usize,
    pub max_all_live: usize,
    /// Suspend state ID realizing `max_rc_live` (`None` when `fallback_sequential == true`).
    pub rc_witness_state_id: Option<usize>,
    /// Suspend state ID realizing `max_nonrc_live` (`None` when `fallback_sequential == true`).
    pub nonrc_witness_state_id: Option<usize>,
    /// Suspend state ID realizing `max_all_live` (`None` when `fallback_sequential == true`).
    pub relaxed_witness_state_id: Option<usize>,
    pub stack_only_vars: usize,
    pub spilled_vars: usize,
    pub suspend_state_count: usize,
    pub fallback_sequential: bool,
    pub fallback_reason: Option<&'static str>,
}

impl AsyncFrameOptStats {
    #[inline]
    pub fn effective_slot_bytes(&self) -> u64 {
        if self.slot_bytes == 0 {
            ASYNC_SLOT_BYTES
        } else {
            self.slot_bytes
        }
    }

    #[inline]
    pub fn effective_header_bytes(&self) -> u64 {
        if self.header_bytes == 0 {
            ASYNC_HEADER_BYTES
        } else {
            self.header_bytes
        }
    }

    #[inline]
    pub fn effective_alignment_bytes(&self) -> u64 {
        if self.alignment_bytes == 0 {
            ASYNC_FRAME_ALIGN_BYTES
        } else {
            self.alignment_bytes
        }
    }

    /// Actual packed frame size `U` in bytes.
    #[inline]
    pub fn candidate_frame_bytes(&self) -> u64 {
        (self.total_slots.max(0) as u64).saturating_mul(self.effective_slot_bytes())
    }

    /// Naive unoptimized frame size (`4 + num_vars` slots) in bytes.
    #[inline]
    pub fn naive_frame_bytes(&self) -> u64 {
        (self.naive_slots.max(0) as u64).saturating_mul(self.effective_slot_bytes())
    }

    /// Contiguous RC partition prefix end offset (`header_bytes + rc_slot_count * slot_bytes`),
    /// matching `taut-kit/coro_kit/packer.taut`'s `ptrdata_bytes`.
    #[inline]
    pub fn ptrdata_bytes(&self) -> u64 {
        self.effective_header_bytes().saturating_add(
            (self.rc_slot_count.max(0) as u64).saturating_mul(self.effective_slot_bytes()),
        )
    }

    /// Unclipped raw partitioned clique lower bound `L_raw` in bytes (`None` on fallback).
    /// NEVER clamped to `candidate_frame_bytes()` or `naive_frame_bytes()`.
    #[inline]
    pub fn raw_lower_bound_bytes(&self) -> Option<u64> {
        self.raw_lower_bound_partitioned
            .and_then(|s| (s >= 0).then_some((s as u64).saturating_mul(self.effective_slot_bytes())))
    }

    /// Unclipped raw unpartitioned (relaxed) clique lower bound in bytes (`None` on fallback).
    #[inline]
    pub fn raw_relaxed_lower_bound_bytes(&self) -> Option<u64> {
        self.raw_lower_bound_relaxed
            .and_then(|s| (s >= 0).then_some((s as u64).saturating_mul(self.effective_slot_bytes())))
    }

    /// Maximum simultaneously live payload bytes across suspension states (`None` on fallback).
    #[inline]
    pub fn max_live_state_bytes(&self) -> Option<u64> {
        (!self.fallback_sequential)
            .then_some((self.max_all_live as u64).saturating_mul(self.effective_slot_bytes()))
    }

    /// Returns `true` iff exact partitioned optimization achieved the clique lower bound (`OptimalWithin(0)`).
    #[inline]
    pub fn is_exact_optimal(&self) -> bool {
        !self.fallback_sequential
            && self.total_slots >= ASYNC_HEADER_SLOTS
            && self.raw_lower_bound_partitioned == Some(self.total_slots)
    }
}

/// One packed variable slot inside an async coroutine frame (aligned with `coro_kit::PackedSlot`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AsyncPackedSlotWitness {
    pub var_name: String,
    pub slot_index: i64,
    pub offset_bytes: u64,
    pub size_bytes: u64,
    pub align_bytes: u64,
    pub is_rc: bool,
    pub live_states: Vec<usize>,
}

/// Complete production layout, partition & liveness witness exported directly from `AsyncCfg`
/// for independent fail-closed feasibility and lower-bound verification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AsyncFrameLayoutWitness {
    pub header_bytes: u64,
    pub slot_bytes: u64,
    pub alignment_bytes: u64,
    pub ptrdata_bytes: u64,
    pub candidate_u_bytes: u64,
    pub naive_baseline_bytes: u64,
    pub raw_lower_bound_bytes: Option<u64>,
    pub raw_relaxed_lower_bound_bytes: Option<u64>,
    pub max_live_state_bytes: Option<u64>,
    pub rc_slot_count: u64,
    pub nonrc_slot_count: u64,
    pub stack_only_var_count: usize,
    pub spilled_var_count: usize,
    pub suspend_state_count: usize,
    pub used_fallback: bool,
    pub fallback_reason: Option<String>,
    pub rc_witness_state_id: Option<usize>,
    pub nonrc_witness_state_id: Option<usize>,
    pub relaxed_witness_state_id: Option<usize>,
    pub packed_slots: Vec<AsyncPackedSlotWitness>,
    pub live_at_state: Vec<Vec<String>>,
    pub rc_vars: BTreeSet<String>,
    pub rc_mask: u64,
    pub rc_mask_words: Vec<u64>,
    pub await_state_bind_vars: BTreeMap<usize, String>,
    pub conflict_edge_count: usize,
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
            ASYNC_FALLBACK_REASON_STATE_LIMIT,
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

    // Exact unclipped clique lower bounds (partitioned under static `rc_mask`, plus relaxed unpartitioned)
    // along with explicit witness suspend-state IDs for independent verification.
    let mut max_rc_live = 0usize;
    let mut max_nonrc_live = 0usize;
    let mut max_all_live = 0usize;
    let mut rc_witness_state_id = 0usize;
    let mut nonrc_witness_state_id = 0usize;
    let mut relaxed_witness_state_id = 0usize;
    for (state_id, svars) in state_live_vars.iter().enumerate() {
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
        if rc_c > max_rc_live {
            max_rc_live = rc_c;
            rc_witness_state_id = state_id;
        }
        if nonrc_c > max_nonrc_live {
            max_nonrc_live = nonrc_c;
            nonrc_witness_state_id = state_id;
        }
        if rc_c + nonrc_c > max_all_live {
            max_all_live = rc_c + nonrc_c;
            relaxed_witness_state_id = state_id;
        }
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
            raw_lower_bound_partitioned: Some(lower_bound_partitioned),
            raw_lower_bound_relaxed: Some(lower_bound_relaxed),
            header_bytes: ASYNC_HEADER_BYTES,
            slot_bytes: ASYNC_SLOT_BYTES,
            alignment_bytes: ASYNC_FRAME_ALIGN_BYTES,
            rc_slot_count,
            nonrc_slot_count,
            max_rc_live,
            max_nonrc_live,
            max_all_live,
            rc_witness_state_id: Some(rc_witness_state_id),
            nonrc_witness_state_id: Some(nonrc_witness_state_id),
            relaxed_witness_state_id: Some(relaxed_witness_state_id),
            stack_only_vars: num_vars - (rc_spilled.len() + nonrc_spilled.len()),
            spilled_vars: rc_spilled.len() + nonrc_spilled.len(),
            suspend_state_count: num_states,
            fallback_sequential: false,
            fallback_reason: None,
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
            ASYNC_FALLBACK_REASON_PLAN_VERIFY_FAILED,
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

/// Fail-closed sequential non-overlapping fallback when suspend states exceed `MAX_EXACT_SUSPEND_STATES`
/// or an optimized plan fails internal verification.
///
/// Never fabricates a lower bound (`lower_bound_partitioned = -1`, `raw_lower_bound_partitioned = None`),
/// matching `taut-kit/coro_kit/packer.taut` fail-closed fallback semantics.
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
    fallback_reason: &'static str,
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
            lower_bound_partitioned: -1,
            lower_bound_relaxed: -1,
            raw_lower_bound_partitioned: None,
            raw_lower_bound_relaxed: None,
            header_bytes: ASYNC_HEADER_BYTES,
            slot_bytes: ASYNC_SLOT_BYTES,
            alignment_bytes: ASYNC_FRAME_ALIGN_BYTES,
            rc_slot_count,
            nonrc_slot_count,
            max_rc_live: 0,
            max_nonrc_live: 0,
            max_all_live: 0,
            rc_witness_state_id: None,
            nonrc_witness_state_id: None,
            relaxed_witness_state_id: None,
            stack_only_vars: 0,
            spilled_vars: var_names.len(),
            suspend_state_count: num_states,
            fallback_sequential: true,
            fallback_reason: Some(fallback_reason),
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
        return Err(format!(
            "total_slots {} < header {}",
            plan.total_slots, ASYNC_HEADER_SLOTS
        ));
    }
    if plan.stats.total_slots != plan.total_slots {
        return Err(format!(
            "stats.total_slots {} != plan.total_slots {}",
            plan.stats.total_slots, plan.total_slots
        ));
    }
    if plan.stats.rc_slot_count < 0 || plan.stats.nonrc_slot_count < 0 {
        return Err("negative RC/NonRC partition slot count".to_string());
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

    // 0. Verify lower-bound invariants & witness states without clamping.
    if plan.stats.fallback_sequential {
        if plan.stats.raw_lower_bound_partitioned.is_some()
            || plan.stats.lower_bound_partitioned != -1
            || plan.stats.raw_lower_bound_relaxed.is_some()
            || plan.stats.lower_bound_relaxed != -1
        {
            return Err(
                "fallback sequential plan must not claim an exact lower bound (expected None / -1)"
                    .to_string(),
            );
        }
        if plan.stats.fallback_reason.is_none() {
            return Err("fallback sequential plan must record a fallback_reason".to_string());
        }
        // Strict total slot disjointness across all variables in sequential fallback mode.
        let mut used_slots: BTreeMap<i64, &str> = BTreeMap::new();
        for (vname, &slot) in &plan.frame_slots {
            if let Some(prev) = used_slots.insert(slot, vname.as_str()) {
                return Err(format!(
                    "fallback plan slot collision: `{prev}` and `{vname}` share slot {slot}"
                ));
            }
        }
    } else {
        let Some(lb_part) = plan.stats.raw_lower_bound_partitioned else {
            return Err("non-fallback plan missing raw_lower_bound_partitioned".to_string());
        };
        let Some(lb_rel) = plan.stats.raw_lower_bound_relaxed else {
            return Err("non-fallback plan missing raw_lower_bound_relaxed".to_string());
        };
        if lb_part != plan.stats.lower_bound_partitioned || lb_rel != plan.stats.lower_bound_relaxed
        {
            return Err("raw_lower_bound_* disagrees with lower_bound_*".to_string());
        }
        if lb_part < ASYNC_HEADER_SLOTS || lb_rel < ASYNC_HEADER_SLOTS {
            return Err(format!(
                "lower bound below header slots: L_part={lb_part}, L_rel={lb_rel}"
            ));
        }
        if lb_rel > lb_part {
            return Err(format!(
                "relaxed lower bound {lb_rel} exceeds partitioned lower bound {lb_part}"
            ));
        }
        if lb_part > plan.stats.total_slots {
            return Err(format!(
                "contradictory raw lower bound: L_part ({lb_part}) > total_slots ({})",
                plan.stats.total_slots
            ));
        }
        // Independently re-derive clique counts from witness suspend states.
        let (Some(rc_w), Some(nonrc_w), Some(rel_w)) = (
            plan.stats.rc_witness_state_id,
            plan.stats.nonrc_witness_state_id,
            plan.stats.relaxed_witness_state_id,
        ) else {
            return Err("non-fallback plan missing witness state IDs".to_string());
        };
        let count_state_cliques = |sid: usize| -> Result<(usize, usize, usize), String> {
            let live = plan.live_at_state.get(sid).ok_or_else(|| {
                format!(
                    "witness state {sid} out of bounds for live_at_state (len {})",
                    plan.live_at_state.len()
                )
            })?;
            let mut seen = BTreeSet::new();
            let mut rc_c = 0usize;
            let mut nonrc_c = 0usize;
            for v in live {
                if !seen.insert(v.as_str()) {
                    return Err(format!("duplicate live var `{v}` at state {sid}"));
                }
                if rc_vars.contains(v) {
                    rc_c += 1;
                } else {
                    nonrc_c += 1;
                }
            }
            Ok((rc_c, nonrc_c, rc_c + nonrc_c))
        };
        let (rc_c, _, _) = count_state_cliques(rc_w)?;
        let (_, nonrc_c, _) = count_state_cliques(nonrc_w)?;
        let (_, _, all_c) = count_state_cliques(rel_w)?;
        if rc_c != plan.stats.max_rc_live
            || nonrc_c != plan.stats.max_nonrc_live
            || all_c != plan.stats.max_all_live
        {
            return Err(format!(
                "witness state clique mismatch: witnessed (rc={rc_c}, nonrc={nonrc_c}, all={all_c}) != recorded ({}, {}, {})",
                plan.stats.max_rc_live, plan.stats.max_nonrc_live, plan.stats.max_all_live
            ));
        }
        let expected_lb_part = ASYNC_HEADER_SLOTS + (rc_c as i64) + (nonrc_c as i64);
        let expected_lb_rel = ASYNC_HEADER_SLOTS + (all_c as i64);
        if lb_part != expected_lb_part || lb_rel != expected_lb_rel {
            return Err(format!(
                "claimed lower bounds ({lb_part}, {lb_rel}) != witness-derived ({expected_lb_part}, {expected_lb_rel})"
            ));
        }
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

/// Extracts a self-contained production layout, partition, conflict-graph & liveness witness
/// directly from an `AsyncCfg` emitted by production lowering (`build_async_cfg*`).
pub fn extract_async_frame_witness(cfg: &AsyncCfg) -> AsyncFrameLayoutWitness {
    let slot_bytes = cfg.opt_stats.effective_slot_bytes();
    let header_bytes = cfg.opt_stats.effective_header_bytes();
    let alignment_bytes = cfg.opt_stats.effective_alignment_bytes();
    let rc_slot_count = cfg.opt_stats.rc_slot_count.max(0) as u64;
    let nonrc_slot_count = cfg.opt_stats.nonrc_slot_count.max(0) as u64;
    let ptrdata_bytes = cfg.opt_stats.ptrdata_bytes();
    let candidate_u_bytes = (cfg.total_slots.max(0) as u64).saturating_mul(slot_bytes);
    let naive_baseline_bytes = cfg.opt_stats.naive_frame_bytes();

    // Map each variable to its sorted list of live suspend states and count undirected conflict edges.
    let mut var_states: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    let mut conflict_pairs: BTreeSet<(&str, &str)> = BTreeSet::new();
    for (sid, live_vars) in cfg.live_at_state.iter().enumerate() {
        for (i, v) in live_vars.iter().enumerate() {
            var_states.entry(v.as_str()).or_default().push(sid);
            for u in &live_vars[(i + 1)..] {
                let pair = if v.as_str() <= u.as_str() {
                    (v.as_str(), u.as_str())
                } else {
                    (u.as_str(), v.as_str())
                };
                conflict_pairs.insert(pair);
            }
        }
    }

    let mut packed_slots: Vec<AsyncPackedSlotWitness> = cfg
        .frame_slots
        .iter()
        .map(|(vname, &slot_idx)| AsyncPackedSlotWitness {
            var_name: vname.clone(),
            slot_index: slot_idx,
            offset_bytes: (slot_idx.max(0) as u64).saturating_mul(slot_bytes),
            size_bytes: slot_bytes,
            align_bytes: alignment_bytes,
            is_rc: cfg.rc_vars.contains(vname),
            live_states: var_states.remove(vname.as_str()).unwrap_or_default(),
        })
        .collect();
    packed_slots.sort_by(|a, b| {
        a.offset_bytes
            .cmp(&b.offset_bytes)
            .then_with(|| a.var_name.cmp(&b.var_name))
    });

    let mut await_state_bind_vars: BTreeMap<usize, String> = BTreeMap::new();
    for (&bi, &pstate) in &cfg.await_states {
        if let Some(blk) = cfg.blocks.get(bi)
            && let AsyncCfgTerm::Await {
                bind_var: Some(bname),
                ..
            } = &blk.term
        {
            await_state_bind_vars.insert(pstate, bname.clone());
        }
    }

    AsyncFrameLayoutWitness {
        header_bytes,
        slot_bytes,
        alignment_bytes,
        ptrdata_bytes,
        candidate_u_bytes,
        naive_baseline_bytes,
        raw_lower_bound_bytes: cfg.opt_stats.raw_lower_bound_bytes(),
        raw_relaxed_lower_bound_bytes: cfg.opt_stats.raw_relaxed_lower_bound_bytes(),
        max_live_state_bytes: cfg.opt_stats.max_live_state_bytes(),
        rc_slot_count,
        nonrc_slot_count,
        stack_only_var_count: cfg.opt_stats.stack_only_vars,
        spilled_var_count: cfg.opt_stats.spilled_vars,
        suspend_state_count: cfg.opt_stats.suspend_state_count,
        used_fallback: cfg.opt_stats.fallback_sequential,
        fallback_reason: cfg.opt_stats.fallback_reason.map(str::to_string),
        rc_witness_state_id: cfg.opt_stats.rc_witness_state_id,
        nonrc_witness_state_id: cfg.opt_stats.nonrc_witness_state_id,
        relaxed_witness_state_id: cfg.opt_stats.relaxed_witness_state_id,
        packed_slots,
        live_at_state: cfg.live_at_state.clone(),
        rc_vars: cfg.rc_vars.clone(),
        rc_mask: cfg.rc_mask,
        rc_mask_words: cfg.rc_mask_words.clone(),
        await_state_bind_vars,
        conflict_edge_count: conflict_pairs.len(),
    }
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
            ASYNC_FALLBACK_REASON_STATE_LIMIT,
        );
        assert!(plan.stats.fallback_sequential);
        assert_eq!(plan.stats.raw_lower_bound_partitioned, None);
        assert_eq!(plan.stats.lower_bound_partitioned, -1);
        assert!(!plan.stats.is_exact_optimal());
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

    #[test]
    fn extract_witness_exposes_real_layout_and_odd_cycle_bounded_gap_without_clamping() {
        let src = r#"
pub async fn leaf_step(x Int) Int {
    x + 1
}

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
        let cfg = build_cfg_for_fn(src, "odd_cycle_c5");
        let w = extract_async_frame_witness(&cfg);
        assert_eq!(w.header_bytes, 32);
        assert_eq!(w.slot_bytes, 8);
        assert_eq!(w.alignment_bytes, 8);
        assert!(!w.used_fallback);
        // C5 conflict graph: clique number ω(C5)=2 => L_raw = 32 + 2*8 = 48B; chromatic number χ(C5)=3 => U = 32 + 3*8 = 56B!
        assert_eq!(w.raw_lower_bound_bytes, Some(48));
        assert_eq!(w.candidate_u_bytes, 56);
        assert!(w.naive_baseline_bytes >= 88);
        assert_eq!(w.rc_slot_count, 0);
        assert_eq!(w.nonrc_slot_count, 3);
        assert!(w.rc_witness_state_id.is_some());
        assert!(w.nonrc_witness_state_id.is_some());
        assert!(!cfg.opt_stats.is_exact_optimal());
        assert!(w.conflict_edge_count >= 5, "C5 has at least 5 conflict edges, got {}", w.conflict_edge_count);
    }

    #[test]
    fn verifier_rejects_contradictory_raw_lb_and_fallback_fake_lb() {
        let src = r#"
pub async fn empty_async() Int {
    42
}
"#;
        let cfg = build_cfg_for_fn(src, "empty_async");
        assert_eq!(cfg.total_slots, 4);
        assert_eq!(cfg.opt_stats.raw_lower_bound_bytes(), Some(32));
        assert_eq!(cfg.opt_stats.candidate_frame_bytes(), 32);

        // Negative control 1 (bound-negative.smt2): L_raw = 5 slots (40B) > total_slots = 4 (32B) MUST fail closed!
        let mut bad_plan = AsyncFramePlan {
            frame_slots: cfg.frame_slots.clone(),
            stack_only_vars: cfg.stack_only_vars.clone(),
            referenced_vars: cfg.referenced_vars.clone(),
            await_states: cfg.await_states.clone(),
            preempt_states: cfg.preempt_states.clone(),
            live_at_state: cfg.live_at_state.clone(),
            rc_mask: cfg.rc_mask,
            rc_mask_words: cfg.rc_mask_words.clone(),
            total_slots: cfg.total_slots,
            stats: cfg.opt_stats.clone(),
        };
        bad_plan.stats.raw_lower_bound_partitioned = Some(5);
        bad_plan.stats.lower_bound_partitioned = 5;
        let err = verify_async_frame_plan(&bad_plan, &cfg.blocks, &cfg.rc_vars)
            .expect_err("L_raw (5) > total_slots (4) MUST fail closed");
        assert!(err.contains("contradictory raw lower bound"), "err={err}");

        // Negative control 2: fallback plan claiming an exact lower bound MUST fail closed!
        let mut bad_fb = bad_plan;
        bad_fb.stats.fallback_sequential = true;
        bad_fb.stats.fallback_reason = Some(ASYNC_FALLBACK_REASON_STATE_LIMIT);
        bad_fb.stats.raw_lower_bound_partitioned = Some(4);
        bad_fb.stats.lower_bound_partitioned = 4;
        let err_fb = verify_async_frame_plan(&bad_fb, &cfg.blocks, &cfg.rc_vars)
            .expect_err("fallback plan claiming lower bound MUST fail closed");
        assert!(err_fb.contains("fallback sequential plan must not claim"), "err={err_fb}");
    }
}
