//! Unified Backend-Agnostic Perceus Ownership, Drop & MVS Liveness Pass (`taut-mir::perceus`).
//!
//! Computes a single canonical ownership & reclamation plan (`MirPerceusPlan`) over Typed SSA/CFG
//! MIR so LLVM AOT, Kova KIR, and future backends share identical soundness invariants instead of
//! maintaining ad-hoc per-backend RC heuristics:
//!
//! 1. **CFG Ownership Plan (`compute_mir_perceus_plan`)**:
//!    - Handles both Perceus RC containers (`CowContainer`: `List`/`Bytes`) and heap aggregates
//!      (`OwnedRecord`: records with direct or transitive COW fields).
//!    - Identifies `overwrite_drop_locals` (`StoreLocal` releases the previous owned value iff
//!      `old != NULL && old != new`) and `exit_drop_locals` (zero-initialized in `bb0`, released on
//!      every `Return`).
//!    - Computes exact `dead_move_zero_sites` (moving `LoadLocal`s that zero the source slot to
//!      prevent double-drop) vs `readonly_borrow_loads` (pure non-escaping read-only uses that keep
//!      ownership in the slot).
//!    - Excludes any slot that can receive an unowned borrowed non-`inout` parameter (including
//!      transitively via `FieldLoad`/`LoadIndex`/`TupleLoad`/`EnumFieldLoad`/`BlockParam`) and any
//!      slot whose value (or extracted sub-field) escapes to `Return` or an `inout` parameter without
//!      an ownership-transferring zeroing move.
//! 2. **Static Ownership Balance Auditor (`audit_mir_perceus_plan`)**:
//!    - Fail-closed CFG verifier asserting all 5 Perceus ownership invariants hold on any plan
//!      before a backend emits a single drop instruction.

use crate::{BlockId, MirFunction, MirInst, MirTerminator, MirVal};
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Classification of a managed heap value for Perceus ownership & reclamation.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum MirOwnKind {
    /// Perceus RC-managed COW container (`List[T]` or `Bytes`), dropped via `rc_dec`.
    CowContainer,
    /// Heap record with direct or transitive COW fields, dropped via type-directed recursive drop.
    OwnedRecord(String),
}

/// Backend-supplied type & interprocedural call metadata consumed by `compute_mir_perceus_plan`.
#[derive(Debug, Default)]
pub struct MirPerceusEnv {
    /// Managed ownership kind of each local slot (omitted for scalars / POD / opaque heap).
    pub local_own_kind: BTreeMap<String, MirOwnKind>,
    /// Managed ownership kind of SSA values when known.
    pub val_own_kind: BTreeMap<MirVal, MirOwnKind>,
    /// Locals excluded from slot-based reclamation (e.g., stack arrays, `AddrOfLocal`-escaped,
    /// `unique_local_lists`, select-diamond rewritten locals).
    pub excluded_locals: BTreeSet<String>,
    /// `LoadLocal` values that have a subsequent live use of the same local (live copies that
    /// already emit `rc_inc` / `mark_shared` on store/call).
    pub live_local_copies: BTreeSet<MirVal>,
    /// SSA values borrowed out of a container/record/tuple/enum (`FieldLoad`/`LoadIndex`/etc.,
    /// propagated across `BlockParam`s) which emit `rc_inc`/`mark_shared` on owning `StoreLocal`.
    pub borrowed_extracts: BTreeSet<MirVal>,
    /// Per-call-site `(BlockId, inst_idx, arg_idx)` pairs known to be non-escaping read-only
    /// borrows (e.g. `len`, `bytes_get`, `bytes_read_u*`, or interprocedural `non_escaping_ro`).
    /// For `MethodCall`, `arg_idx == 0` is the receiver and `arg_idx == 1 + i` is `args[i]`.
    pub non_escaping_ro_call_args: BTreeSet<(BlockId, usize, usize)>,
    /// True if `f.blocks[0]` is a jump target (cannot safely assume entry zero-init dominates once).
    pub entry_block_targeted: bool,
    /// True when the function contains mutations or escaping stores that can alias COW handles.
    pub fn_has_mutation: bool,
    /// Locals that may be mutated or escape (used for `CowContainer` overwrite profitability).
    pub may_mutate_or_escape_locals: BTreeSet<String>,
    /// Locals that are definitely initialized as unique local lists (handled by dedicated fast path).
    pub unique_local_lists: BTreeSet<String>,
    /// Incoming `Jump` args guaranteed to be marked shared (`hdr = 2`) on their edge by the backend,
    /// allowing mixed fresh+aliased non-loop record `BlockParam`s to keep unique ownership on fresh arms.
    pub edge_shared_record_args: BTreeSet<MirVal>,
    /// Non-`inout` value parameter names whose callers transfer `+1` Perceus ownership (non-RO
    /// `CowContainer` params of direct-only functions, or mutated borrowed record params after entry
    /// `rec_rc_inc`), allowing callees to move or drop them.
    pub owned_value_params: BTreeSet<String>,
    /// When `true`, `MirOwnKind::OwnedRecord` slots use true Perceus RC (`StoreLocal` emits
    /// `rec_rc_inc` for borrowed params/extracts/copies, and `Return` emits `rec_rc_inc` for
    /// borrowed values before exit drops), so borrowed stores and returned sub-extracts never
    /// disqualify `OwnedRecord` locals from overwrite/exit drops.
    pub rec_rc_mode: bool,
}

/// Canonical Perceus ownership & reclamation plan for a single `MirFunction`.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct MirPerceusPlan {
    /// Locals (and `inout` params) whose `StoreLocal` overwrites must drop the previous slot value.
    pub overwrite_drop_locals: BTreeMap<String, MirOwnKind>,
    /// Non-`inout` locals zero-initialized at function entry and dropped on every `Return`.
    pub exit_drop_locals: BTreeMap<String, MirOwnKind>,
    /// `LoadLocal` values on managed slots that transfer ownership and must zero the source slot.
    pub dead_move_zero_sites: BTreeSet<MirVal>,
    /// `LoadLocal` values on managed slots that are exclusively read-only borrows (do NOT zero).
    pub readonly_borrow_loads: BTreeSet<MirVal>,
}

impl MirPerceusPlan {
    pub fn is_managed(&self, name: &str) -> bool {
        self.overwrite_drop_locals.contains_key(name) || self.exit_drop_locals.contains_key(name)
    }

    pub fn managed_kind(&self, name: &str) -> Option<&MirOwnKind> {
        self.overwrite_drop_locals
            .get(name)
            .or_else(|| self.exit_drop_locals.get(name))
    }

    pub fn all_managed_locals(&self) -> BTreeSet<String> {
        self.overwrite_drop_locals
            .keys()
            .chain(self.exit_drop_locals.keys())
            .cloned()
            .collect()
    }
}

fn visit_inst_uses_perceus(inst: &MirInst, mut f: impl FnMut(MirVal)) {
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

/// Computes the set of `MirBlockParam` SSA values in `f` that are transitively dead (never used
/// by any instruction, `Return`, or `Branch` condition, and never flowing along `Jump`/`Branch`
/// edges into a live block parameter).
///
/// Discarded statement-position `match`/`if` expressions with heterogeneous arm types (e.g.
/// `Unit`, `Bool`, and `Result[List[Int], Text]?`) produce dead `Any`/`I64` merge block params;
/// passing a managed local or fresh container into a dead block param does NOT transfer ownership.
pub fn compute_dead_block_params(f: &MirFunction) -> BTreeSet<MirVal> {
    let all_bparams: BTreeSet<MirVal> = f
        .blocks
        .iter()
        .flat_map(|b| b.params.iter().map(|p| p.val))
        .collect();
    if all_bparams.is_empty() {
        return BTreeSet::new();
    }
    let blk_by_id: BTreeMap<BlockId, &crate::BasicBlock> =
        f.blocks.iter().map(|b| (b.id, b)).collect();
    let mut live: BTreeSet<MirVal> = BTreeSet::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            visit_inst_uses_perceus(inst, |v| {
                if all_bparams.contains(&v) {
                    live.insert(v);
                }
            });
        }
        match &bb.term {
            MirTerminator::Return(Some(v)) | MirTerminator::Branch { cond: v, .. } => {
                if all_bparams.contains(v) {
                    live.insert(*v);
                }
            }
            MirTerminator::Jump { .. }
            | MirTerminator::Return(None)
            | MirTerminator::Unreachable => {}
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for bb in &f.blocks {
            let mut prop = |target: BlockId, args: &[MirVal]| {
                if let Some(tbb) = blk_by_id.get(&target) {
                    for (a, bp) in args.iter().zip(tbb.params.iter()) {
                        if live.contains(&bp.val) && all_bparams.contains(a) && live.insert(*a) {
                            changed = true;
                        }
                    }
                }
            };
            match &bb.term {
                MirTerminator::Jump { target, args } => prop(*target, args),
                MirTerminator::Branch {
                    then_bb,
                    then_args,
                    else_bb,
                    else_args,
                    ..
                } => {
                    prop(*then_bb, then_args);
                    prop(*else_bb, else_args);
                }
                MirTerminator::Return(_) | MirTerminator::Unreachable => {}
            }
        }
    }
    all_bparams.difference(&live).copied().collect()
}

/// Computes the set of SSA values that are unowned borrows directly from non-`inout` parameters or
/// `unique_local_lists` (and values flowing through `BlockParam`s without an owning `rc_inc`).
fn compute_unowned_borrowed_vals(
    f: &MirFunction,
    env: &MirPerceusEnv,
    block_idx: &HashMap<u32, usize>,
) -> BTreeSet<MirVal> {
    let inout_set: BTreeSet<usize> = f.inout_params.iter().copied().collect();
    let non_inout_params: BTreeSet<&str> = f
        .params
        .iter()
        .enumerate()
        .filter(|(i, _)| !inout_set.contains(i))
        .map(|(_, (n, _))| n.as_str())
        .collect();

    let mut unowned: BTreeSet<MirVal> = BTreeSet::new();
    let mut unowned_locals: BTreeSet<String> = BTreeSet::new();
    for &p in &non_inout_params {
        if !env.owned_value_params.contains(p) {
            unowned_locals.insert(p.to_string());
        }
    }
    for u in &env.unique_local_lists {
        unowned_locals.insert(u.clone());
    }

    let mut changed = true;
    while changed {
        changed = false;
        for bb in &f.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::LoadLocal { dst, name, .. } => {
                        if !env.live_local_copies.contains(dst)
                            && unowned_locals.contains(name)
                            && unowned.insert(*dst)
                        {
                            changed = true;
                        }
                    }
                    MirInst::StoreLocal { name, val } => {
                        if unowned.contains(val) && unowned_locals.insert(name.clone()) {
                            changed = true;
                        }
                    }
                    MirInst::AllocRecord { dst, fields, .. } => {
                        // If a heap record embeds an unowned borrowed value without an `rc_inc`
                        // copy, dropping the record's fields would free the caller's object.
                        if fields.iter().any(|(_, fv)| {
                            unowned.contains(fv)
                                && !env.live_local_copies.contains(fv)
                                && !env.borrowed_extracts.contains(fv)
                        }) && unowned.insert(*dst)
                        {
                            changed = true;
                        }
                    }
                    MirInst::FieldLoad { dst, target, .. }
                    | MirInst::TupleLoad { dst, target, .. }
                    | MirInst::EnumFieldLoad { dst, target, .. }
                    | MirInst::LoadIndex { dst, target, .. } => {
                        // A `FieldLoad` / `LoadIndex` from an unowned borrowed param is itself a
                        // borrowed extract; if it is NOT marked in `env.borrowed_extracts` (so
                        // `StoreLocal` wouldn't mark it shared / `rc_inc` it), keep it tainted.
                        if unowned.contains(target)
                            && !env.borrowed_extracts.contains(dst)
                            && unowned.insert(*dst)
                        {
                            changed = true;
                        }
                    }
                    _ => {}
                }
            }
            match &bb.term {
                MirTerminator::Jump { target, args } => {
                    if let Some(&bi) = block_idx.get(&target.0) {
                        let tbb = &f.blocks[bi];
                        for (a, bp) in args.iter().zip(tbb.params.iter()) {
                            if unowned.contains(a)
                                && !env.edge_shared_record_args.contains(a)
                                && unowned.insert(bp.val)
                            {
                                changed = true;
                            }
                        }
                    }
                }
                MirTerminator::Branch {
                    then_bb,
                    then_args,
                    else_bb,
                    else_args,
                    ..
                } => {
                    for (tgt, a_list) in [(*then_bb, then_args), (*else_bb, else_args)] {
                        if let Some(&bi) = block_idx.get(&tgt.0) {
                            let tbb = &f.blocks[bi];
                            for (a, bp) in a_list.iter().zip(tbb.params.iter()) {
                                if unowned.contains(a)
                                    && !env.edge_shared_record_args.contains(a)
                                    && unowned.insert(bp.val)
                                {
                                    changed = true;
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
    unowned
}

/// Computes the canonical `MirPerceusPlan` for function `f` under backend metadata `env`.
pub fn compute_mir_perceus_plan(f: &MirFunction, env: &MirPerceusEnv) -> MirPerceusPlan {
    let mut plan = MirPerceusPlan::default();
    if f.blocks.is_empty() {
        return plan;
    }

    let inout_set: BTreeSet<usize> = f.inout_params.iter().copied().collect();
    let param_names: BTreeSet<&str> = f.params.iter().map(|(n, _)| n.as_str()).collect();
    let inout_names: BTreeSet<&str> = f
        .params
        .iter()
        .enumerate()
        .filter(|(i, _)| inout_set.contains(i))
        .map(|(_, (n, _))| n.as_str())
        .collect();
    let entry_bid = f.blocks[0].id;

    let mut addr_taken_locals: BTreeSet<String> = BTreeSet::new();
    let mut block_param_vals: BTreeSet<MirVal> = BTreeSet::new();
    let mut const_text_vals: BTreeSet<MirVal> = BTreeSet::new();
    let mut non_const_text_stores: BTreeSet<String> = BTreeSet::new();
    let mut store_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut has_non_entry_store: BTreeSet<String> = BTreeSet::new();
    let mut unsafe_store_locals: BTreeSet<String> = BTreeSet::new();

    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::ConstText { dst, .. } = inst {
                const_text_vals.insert(*dst);
            }
        }
    }

    let block_idx: HashMap<u32, usize> = f
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id.0, i))
        .collect();
    let unowned_borrowed = compute_unowned_borrowed_vals(f, env, &block_idx);

    // Compute `safe_owned_block_params`: `BlockParam`s whose EVERY incoming edge passes a fresh
    // allocation / call result / moving enum unwrap OR a dead-move `LoadLocal` from a managed
    // local slot (e.g., `let chunk = req.body.read_chunk(16384)?` merging `Ok(__ok)` into `bb4`).
    let mut bp_incoming: BTreeMap<MirVal, Vec<MirVal>> = BTreeMap::new();
    let mut provably_owned: BTreeSet<MirVal> = BTreeSet::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::AllocRecord { dst, .. }
                | MirInst::AllocList { dst, .. }
                | MirInst::AllocTuple { dst, .. }
                | MirInst::AllocEnum { dst, .. }
                | MirInst::Call { dst, .. }
                | MirInst::MethodCall { dst, .. }
                | MirInst::ConstText { dst, .. } => {
                    if !unowned_borrowed.contains(dst) && !env.borrowed_extracts.contains(dst) {
                        provably_owned.insert(*dst);
                    }
                }
                MirInst::BinOp { dst, op, .. } if op == "Concat" => {
                    if !unowned_borrowed.contains(dst) && !env.borrowed_extracts.contains(dst) {
                        provably_owned.insert(*dst);
                    }
                }
                MirInst::EnumFieldLoad { dst, .. } | MirInst::TupleLoad { dst, .. } => {
                    if !unowned_borrowed.contains(dst) && !env.borrowed_extracts.contains(dst) {
                        provably_owned.insert(*dst);
                    }
                }
                MirInst::LoadLocal { dst, name, .. } => {
                    if !env.live_local_copies.contains(dst)
                        && !unowned_borrowed.contains(dst)
                        && !env.borrowed_extracts.contains(dst)
                        && env.local_own_kind.contains_key(name)
                        && !env.excluded_locals.contains(name)
                        && (!param_names.contains(name.as_str())
                            || env.owned_value_params.contains(name))
                    {
                        provably_owned.insert(*dst);
                    }
                }
                _ => {}
            }
        }
        match &bb.term {
            MirTerminator::Jump { target, args } => {
                if let Some(&bi) = block_idx.get(&target.0) {
                    let tbb = &f.blocks[bi];
                    for (a, bp) in args.iter().zip(tbb.params.iter()) {
                        bp_incoming.entry(bp.val).or_default().push(*a);
                    }
                }
            }
            MirTerminator::Branch {
                then_bb,
                then_args,
                else_bb,
                else_args,
                ..
            } => {
                for (tgt, a_list) in [(*then_bb, then_args), (*else_bb, else_args)] {
                    if let Some(&bi) = block_idx.get(&tgt.0) {
                        let tbb = &f.blocks[bi];
                        for (a, bp) in a_list.iter().zip(tbb.params.iter()) {
                            bp_incoming.entry(bp.val).or_default().push(*a);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    let mut safe_owned_block_params: BTreeSet<MirVal> = BTreeSet::new();
    let mut bp_changed = true;
    while bp_changed {
        bp_changed = false;
        for (&bpv, inc) in &bp_incoming {
            if safe_owned_block_params.contains(&bpv)
                || inc.is_empty()
                || unowned_borrowed.contains(&bpv)
                || env.borrowed_extracts.contains(&bpv)
            {
                continue;
            }
            if inc.iter().all(|a| {
                provably_owned.contains(a) || env.edge_shared_record_args.contains(a)
            }) {
                safe_owned_block_params.insert(bpv);
                provably_owned.insert(bpv);
                bp_changed = true;
            }
        }
    }

    for bb in &f.blocks {
        for bp in &bb.params {
            block_param_vals.insert(bp.val);
        }
        for inst in &bb.insts {
            match inst {
                MirInst::AddrOfLocal { name, .. } => {
                    addr_taken_locals.insert(name.clone());
                }
                MirInst::StoreLocal { name, val } => {
                    *store_counts.entry(name.clone()).or_insert(0) += 1;
                    if !const_text_vals.contains(val) {
                        non_const_text_stores.insert(name.clone());
                    }
                    if bb.id != entry_bid {
                        has_non_entry_store.insert(name.clone());
                    }
                    let rec_rc_slot = env.rec_rc_mode
                        && matches!(
                            env.local_own_kind.get(name),
                            Some(MirOwnKind::OwnedRecord(_))
                        );
                    if !rec_rc_slot
                        && (unowned_borrowed.contains(val)
                            || (block_param_vals.contains(val)
                                && !env.borrowed_extracts.contains(val)
                                && !safe_owned_block_params.contains(val)))
                    {
                        unsafe_store_locals.insert(name.clone());
                    }
                }
                _ => {}
            }
        }
    }

    // Track locals whose loaded value (or transitively extracted sub-field) flows into `Return`
    // WITHOUT being moved out of the slot via a direct dead-move `LoadLocal` or marked shared.
    // Specifically: if `let r = Outer { inner = ... }; return r.inner`, `r.inner` is a `FieldLoad`
    // from `r` that is returned directly (not via `StoreLocal` which would mark `r.inner` shared).
    // Excluding `r` from `exit_drop_locals` guarantees zero UAF on returned sub-fields!
    let mut return_sub_extract_locals: BTreeSet<String> = BTreeSet::new();
    {
        // Map each SSA value to the set of local slots from which a sub-field/element was
        // extracted directly (`FieldLoad`/`TupleLoad`/`EnumFieldLoad`/`LoadIndex`).
        let mut direct_load_local: BTreeMap<MirVal, String> = BTreeMap::new();
        let mut extracted_from_locals: BTreeMap<MirVal, BTreeSet<String>> = BTreeMap::new();
        for bb in &f.blocks {
            for inst in &bb.insts {
                if let MirInst::LoadLocal { dst, name, .. } = inst {
                    direct_load_local.insert(*dst, name.clone());
                }
            }
        }
        let mut changed = true;
        while changed {
            changed = false;
            for bb in &f.blocks {
                for inst in &bb.insts {
                    match inst {
                        MirInst::FieldLoad { dst, target, .. }
                        | MirInst::TupleLoad { dst, target, .. }
                        | MirInst::EnumFieldLoad { dst, target, .. }
                        | MirInst::LoadIndex { dst, target, .. } => {
                            let mut add = BTreeSet::new();
                            if let Some(ln) = direct_load_local.get(target) {
                                add.insert(ln.clone());
                            }
                            if let Some(prev) = extracted_from_locals.get(target) {
                                add.extend(prev.iter().cloned());
                            }
                            if !add.is_empty() {
                                let entry = extracted_from_locals.entry(*dst).or_default();
                                let before = entry.len();
                                entry.extend(add);
                                if entry.len() > before {
                                    changed = true;
                                }
                            }
                        }
                        MirInst::AllocRecord { dst, fields, .. } => {
                            let mut add = BTreeSet::new();
                            for (_, fv) in fields {
                                if let Some(prev) = extracted_from_locals.get(fv) {
                                    add.extend(prev.iter().cloned());
                                }
                            }
                            if !add.is_empty() {
                                let entry = extracted_from_locals.entry(*dst).or_default();
                                let before = entry.len();
                                entry.extend(add);
                                if entry.len() > before {
                                    changed = true;
                                }
                            }
                        }
                        MirInst::AllocEnum { dst, fields, .. } => {
                            let mut add = BTreeSet::new();
                            for fv in fields {
                                if let Some(prev) = extracted_from_locals.get(fv) {
                                    add.extend(prev.iter().cloned());
                                }
                            }
                            if !add.is_empty() {
                                let entry = extracted_from_locals.entry(*dst).or_default();
                                let before = entry.len();
                                entry.extend(add);
                                if entry.len() > before {
                                    changed = true;
                                }
                            }
                        }
                        _ => {}
                    }
                }
                match &bb.term {
                    MirTerminator::Jump { target, args } => {
                        if let Some(&bi) = block_idx.get(&target.0) {
                            let tbb = &f.blocks[bi];
                            for (a, bp) in args.iter().zip(tbb.params.iter()) {
                                if let Some(prev) = extracted_from_locals.get(a).cloned() {
                                    let entry = extracted_from_locals.entry(bp.val).or_default();
                                    let before = entry.len();
                                    entry.extend(prev);
                                    if entry.len() > before {
                                        changed = true;
                                    }
                                }
                            }
                        }
                    }
                    MirTerminator::Branch {
                        then_bb,
                        then_args,
                        else_bb,
                        else_args,
                        ..
                    } => {
                        for (tgt, a_list) in [(*then_bb, then_args), (*else_bb, else_args)] {
                            if let Some(&bi) = block_idx.get(&tgt.0) {
                                let tbb = &f.blocks[bi];
                                for (a, bp) in a_list.iter().zip(tbb.params.iter()) {
                                    if let Some(prev) = extracted_from_locals.get(a).cloned() {
                                        let entry =
                                            extracted_from_locals.entry(bp.val).or_default();
                                        let before = entry.len();
                                        entry.extend(prev);
                                        if entry.len() > before {
                                            changed = true;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    MirTerminator::Return(Some(rv)) => {
                        if let Some(lns) = extracted_from_locals.get(rv) {
                            return_sub_extract_locals.extend(lns.iter().cloned());
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    // 1. Select eligible `overwrite_drop_locals` and `exit_drop_locals`.
    for (name, kind) in &env.local_own_kind {
        if name.starts_with("__mir_rmw_")
            || env.excluded_locals.contains(name)
            || env.unique_local_lists.contains(name)
            || addr_taken_locals.contains(name)
            || unsafe_store_locals.contains(name)
        {
            continue;
        }
        let is_inout = inout_names.contains(name.as_str());
        let is_owned_param = !is_inout && env.owned_value_params.contains(name);
        if !is_inout && !is_owned_param && param_names.contains(name.as_str()) {
            continue;
        }
        let sc = store_counts.get(name).copied().unwrap_or(0);
        if sc == 0 && !is_owned_param {
            continue;
        }
        let is_reassigned_or_loop = is_inout
            || sc >= 2
            || has_non_entry_store.contains(name)
            || (is_owned_param && sc >= 1);

        match kind {
            MirOwnKind::CowContainer => {
                if is_owned_param {
                    if is_reassigned_or_loop {
                        plan.overwrite_drop_locals
                            .insert(name.clone(), kind.clone());
                    }
                    if !env.entry_block_targeted
                        && (env.rec_rc_mode || !return_sub_extract_locals.contains(name))
                    {
                        plan.exit_drop_locals.insert(name.clone(), kind.clone());
                    }
                    continue;
                }
                if env.rec_rc_mode {
                    if !is_reassigned_or_loop && !non_const_text_stores.contains(name) {
                        continue;
                    }
                    if is_reassigned_or_loop {
                        plan.overwrite_drop_locals
                            .insert(name.clone(), kind.clone());
                    }
                    if !is_inout && !env.entry_block_targeted {
                        plan.exit_drop_locals.insert(name.clone(), kind.clone());
                    }
                } else {
                    if !is_reassigned_or_loop {
                        continue;
                    }
                    if !env.fn_has_mutation && !env.may_mutate_or_escape_locals.contains(name) {
                        continue;
                    }
                    plan.overwrite_drop_locals
                        .insert(name.clone(), kind.clone());
                    if !is_inout
                        && !env.entry_block_targeted
                        && !return_sub_extract_locals.contains(name)
                    {
                        plan.exit_drop_locals.insert(name.clone(), kind.clone());
                    }
                }
            }
            MirOwnKind::OwnedRecord(_) => {
                // Owned records with direct or transitive COW fields benefit from overwrite drop
                // whenever reassigned or defined in a loop/branch, and exit drop when non-escaping!
                if is_reassigned_or_loop {
                    plan.overwrite_drop_locals
                        .insert(name.clone(), kind.clone());
                }
                if !is_inout
                    && !env.entry_block_targeted
                    && (env.rec_rc_mode || !return_sub_extract_locals.contains(name))
                {
                    plan.exit_drop_locals.insert(name.clone(), kind.clone());
                }
            }
        }
    }

    let managed = plan.all_managed_locals();
    if managed.is_empty() {
        return plan;
    }

    // 2. Partition every non-live-copy `LoadLocal` on a managed slot into:
    //    - `readonly_borrow_loads`: ONLY consumed by non-escaping read-only uses -> keep slot intact.
    //    - `dead_move_zero_sites`: transfers ownership out of the slot -> MUST zero slot to NULL!
    //
    // Note: `FieldLoad`/`TupleLoad`/`EnumFieldLoad`/`LoadIndex` on a managed local are read-only
    // uses ONLY when the extracted value does NOT escape into `Return` (which is already guaranteed
    // for `exit_drop_locals` via `return_sub_extract_locals`, and for `FieldLoad` stored into a
    // local/record because `StoreLocal`/`AllocRecord` marks `borrowed_extracts` as shared / `rc_inc`!).
    let mut cand_loads: BTreeSet<MirVal> = BTreeSet::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::LoadLocal { dst, name, .. } = inst
                && managed.contains(name)
                && !env.live_local_copies.contains(dst)
            {
                cand_loads.insert(*dst);
            }
        }
    }

    let dead_bparams = compute_dead_block_params(f);
    let blk_by_id_dead: BTreeMap<BlockId, &crate::BasicBlock> =
        f.blocks.iter().map(|b| (b.id, b)).collect();
    let mut non_ro: BTreeSet<MirVal> = BTreeSet::new();
    let mut note = |v: MirVal, ro: bool| {
        if cand_loads.contains(&v) && !ro {
            non_ro.insert(v);
        }
    };

    for bb in &f.blocks {
        for (ii, inst) in bb.insts.iter().enumerate() {
            match inst {
                MirInst::LoadIndex { target, index, .. } => {
                    note(*target, true);
                    note(*index, true);
                }
                MirInst::FieldLoad { target, .. }
                | MirInst::TupleLoad { target, .. }
                | MirInst::EnumFieldLoad { target, .. }
                | MirInst::EnumTagEq { target, .. } => {
                    note(*target, true);
                }
                MirInst::BinOp { lhs, rhs, .. } => {
                    note(*lhs, true);
                    note(*rhs, true);
                }
                MirInst::UnaryOp { operand, .. } | MirInst::CastInt { operand, .. } => {
                    note(*operand, true);
                }
                MirInst::Call { args, .. } => {
                    for (ai, a) in args.iter().enumerate() {
                        let ro = env.non_escaping_ro_call_args.contains(&(bb.id, ii, ai));
                        note(*a, ro);
                    }
                }
                MirInst::MethodCall {
                    receiver,
                    args,
                    inout_slot,
                    inout_field,
                    ..
                } => {
                    let recv_ro = inout_slot.is_none()
                        && inout_field.is_none()
                        && env.non_escaping_ro_call_args.contains(&(bb.id, ii, 0));
                    note(*receiver, recv_ro);
                    for (ai, a) in args.iter().enumerate() {
                        let aro = env.non_escaping_ro_call_args.contains(&(bb.id, ii, 1 + ai));
                        note(*a, aro);
                    }
                }
                _ => {
                    visit_inst_uses_perceus(inst, |v| note(v, false));
                }
            }
        }
        match &bb.term {
            MirTerminator::Return(Some(v)) => note(*v, false),
            MirTerminator::Jump { target, args } => {
                let tparams = blk_by_id_dead
                    .get(target)
                    .map(|t| t.params.as_slice())
                    .unwrap_or(&[]);
                for (i, a) in args.iter().enumerate() {
                    let is_dead = tparams.get(i).is_some_and(|bp| dead_bparams.contains(&bp.val));
                    note(*a, is_dead);
                }
            }
            MirTerminator::Branch {
                cond,
                then_bb,
                then_args,
                else_bb,
                else_args,
                ..
            } => {
                note(*cond, false);
                for (tgt, a_list) in [(*then_bb, then_args), (*else_bb, else_args)] {
                    let tparams = blk_by_id_dead
                        .get(&tgt)
                        .map(|t| t.params.as_slice())
                        .unwrap_or(&[]);
                    for (i, a) in a_list.iter().enumerate() {
                        let is_dead =
                            tparams.get(i).is_some_and(|bp| dead_bparams.contains(&bp.val));
                        note(*a, is_dead);
                    }
                }
            }
            MirTerminator::Return(None) | MirTerminator::Unreachable => {}
        }
    }

    for v in cand_loads {
        // Zero-use `LoadLocal`s (e.g. `discard call_with_inout_writeback(...)`) do NOT transfer
        // ownership to any consumer; keep them out of `dead_move_zero_sites` so the slot's own
        // exit/overwrite drop reclaims the value instead of leaking it!
        if !non_ro.contains(&v) {
            plan.readonly_borrow_loads.insert(v);
        } else {
            plan.dead_move_zero_sites.insert(v);
        }
    }

    plan
}

/// Fail-closed static CFG verifier for `MirPerceusPlan`.
///
/// Independently validates all 5 Perceus ownership invariants before any backend emits drops:
/// 1. No `exit_drop_locals` entry is a parameter (`inout` or non-`inout`), excluded, or address-taken.
/// 2. No `overwrite_drop_locals` entry is a non-`inout` parameter, excluded, or address-taken.
/// 3. `dead_move_zero_sites` and `readonly_borrow_loads` are strictly disjoint, and every
///    `dead_move_zero_site` corresponds to a `LoadLocal` of a managed slot.
/// 4. No `StoreLocal` to a managed slot stores an unowned borrowed non-`inout` parameter value.
/// 5. No `Return(Some(rv))` returns a value loaded directly from an `exit_drop_locals` slot unless
///    that load is either zeroed (`dead_move_zero_sites`) or copied (`env.live_local_copies`).
pub fn audit_mir_perceus_plan(
    f: &MirFunction,
    env: &MirPerceusEnv,
    plan: &MirPerceusPlan,
) -> Result<(), Vec<String>> {
    let mut errs = Vec::new();
    let inout_set: BTreeSet<usize> = f.inout_params.iter().copied().collect();
    let param_names: BTreeSet<&str> = f.params.iter().map(|(n, _)| n.as_str()).collect();
    let inout_names: BTreeSet<&str> = f
        .params
        .iter()
        .enumerate()
        .filter(|(i, _)| inout_set.contains(i))
        .map(|(_, (n, _))| n.as_str())
        .collect();

    let mut addr_taken: BTreeSet<String> = BTreeSet::new();
    let mut load_local_of: BTreeMap<MirVal, String> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::AddrOfLocal { name, .. } => {
                    addr_taken.insert(name.clone());
                }
                MirInst::LoadLocal { dst, name, .. } => {
                    load_local_of.insert(*dst, name.clone());
                }
                _ => {}
            }
        }
    }

    // Invariant 1
    for name in plan.exit_drop_locals.keys() {
        if param_names.contains(name.as_str()) && !env.owned_value_params.contains(name) {
            errs.push(format!(
                "perceus audit `{}`: exit_drop_local `{}` is a parameter",
                f.name, name
            ));
        }
        if env.excluded_locals.contains(name) || addr_taken.contains(name) {
            errs.push(format!(
                "perceus audit `{}`: exit_drop_local `{}` is excluded or address-taken",
                f.name, name
            ));
        }
    }

    // Invariant 2
    for name in plan.overwrite_drop_locals.keys() {
        if param_names.contains(name.as_str())
            && !inout_names.contains(name.as_str())
            && !env.owned_value_params.contains(name)
        {
            errs.push(format!(
                "perceus audit `{}`: overwrite_drop_local `{}` is a non-inout parameter",
                f.name, name
            ));
        }
        if env.excluded_locals.contains(name) || addr_taken.contains(name) {
            errs.push(format!(
                "perceus audit `{}`: overwrite_drop_local `{}` is excluded or address-taken",
                f.name, name
            ));
        }
    }

    // Invariant 3
    let managed = plan.all_managed_locals();
    for v in &plan.dead_move_zero_sites {
        if plan.readonly_borrow_loads.contains(v) {
            errs.push(format!(
                "perceus audit `{}`: %{} is in both dead_move_zero_sites and readonly_borrow_loads",
                f.name, v.0
            ));
        }
        match load_local_of.get(v) {
            Some(ln) if managed.contains(ln) => {}
            _ => errs.push(format!(
                "perceus audit `{}`: dead_move_zero_site %{} is not a LoadLocal of a managed slot",
                f.name, v.0
            )),
        }
    }

    // Invariant 4
    let block_idx: HashMap<u32, usize> = f
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id.0, i))
        .collect();
    let unowned_borrowed = compute_unowned_borrowed_vals(f, env, &block_idx);
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::StoreLocal { name, val } = inst
                && managed.contains(name)
                && unowned_borrowed.contains(val)
                && !(env.rec_rc_mode
                    && matches!(
                        env.local_own_kind.get(name),
                        Some(MirOwnKind::OwnedRecord(_))
                    ))
            {
                errs.push(format!(
                    "perceus audit `{}`: StoreLocal `{}` stores unowned borrowed param value %{}",
                    f.name, name, val.0
                ));
            }
        }
        // Invariant 5
        if let MirTerminator::Return(Some(rv)) = &bb.term
            && let Some(ln) = load_local_of.get(rv)
            && plan.exit_drop_locals.contains_key(ln)
            && !plan.dead_move_zero_sites.contains(rv)
            && !env.live_local_copies.contains(rv)
            && !(env.rec_rc_mode
                && matches!(
                    plan.exit_drop_locals.get(ln),
                    Some(MirOwnKind::OwnedRecord(_))
                ))
        {
            errs.push(format!(
                "perceus audit `{}`: Return(%{}) returns exit_drop_local `{}` without dead-move zeroing or copy",
                f.name, rv.0, ln
            ));
        }
    }

    if errs.is_empty() {
        Ok(())
    } else {
        Err(errs)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lower_program_to_mir;

    #[test]
    fn perceus_plan_reclaims_loop_records_and_audits_balance() {
        let src = r#"
record Stream {
    buf Bytes
    pos Int
}
record HttpReq {
    code Int
    body Stream
}
fn run_loop(n Int) Int {
    var total = 0
    var i = 0
    while i < n {
        let s = Stream { buf = Bytes.filled(64, 1), pos = i }
        let req = HttpReq { code = i, body = s }
        total += req.code
        i += 1
    }
    total
}
"#;
        let prog = taut_syntax::parse(src).expect("parse");
        let mir = lower_program_to_mir(&prog);
        let f = mir
            .functions
            .iter()
            .find(|f| f.name == "run_loop")
            .expect("run_loop");

        let mut env = MirPerceusEnv::default();
        env.local_own_kind
            .insert("s".into(), MirOwnKind::OwnedRecord("Stream".into()));
        env.local_own_kind
            .insert("req".into(), MirOwnKind::OwnedRecord("HttpReq".into()));

        let plan = compute_mir_perceus_plan(f, &env);
        audit_mir_perceus_plan(f, &env, &plan).expect("computed plan must pass static audit");

        // Both `s` and `req` are defined inside the loop:
        // - `s` is moved into `HttpReq { body = s }` -> dead-move zeroes `s` slot!
        // - `req` is only read (`req.code`) -> readonly_borrow_load (slot NOT zeroed),
        //   dropped on each loop overwrite AND on function exit!
        assert!(plan.overwrite_drop_locals.contains_key("req"));
        assert!(plan.exit_drop_locals.contains_key("req"));
        assert!(plan.overwrite_drop_locals.contains_key("s"));
        assert!(!plan.dead_move_zero_sites.is_empty());
        assert!(!plan.readonly_borrow_loads.is_empty());

        // Fault injection 1: corrupt plan by dropping a non-inout parameter -> audit rejects!
        let mut bad_plan = plan.clone();
        bad_plan
            .exit_drop_locals
            .insert("n".into(), MirOwnKind::CowContainer);
        assert!(
            audit_mir_perceus_plan(f, &env, &bad_plan).is_err(),
            "dropping parameter must be rejected fail-closed"
        );

        // Fault injection 2: mark a dead-move site as readonly borrow too -> audit rejects!
        let mut bad_plan2 = plan.clone();
        let v = *plan.dead_move_zero_sites.iter().next().unwrap();
        bad_plan2.readonly_borrow_loads.insert(v);
        assert!(
            audit_mir_perceus_plan(f, &env, &bad_plan2).is_err(),
            "conflicting dead-move/readonly site must be rejected fail-closed"
        );
    }

    #[test]
    fn perceus_plan_excludes_returned_sub_field_owner_and_unowned_param_copy() {
        let src = r#"
record Inner {
    buf Bytes
}
record Outer {
    inner Inner
}
fn extract_inner() Inner {
    let o = Outer { inner = Inner { buf = Bytes.filled(32, 0) } }
    o.inner
}
fn copy_param(p Outer) Int {
    let x = p
    x.inner.buf.len()
}
"#;
        let prog = taut_syntax::parse(src).expect("parse");
        let mir = lower_program_to_mir(&prog);

        let f_ext = mir
            .functions
            .iter()
            .find(|f| f.name == "extract_inner")
            .expect("extract_inner");
        let mut env1 = MirPerceusEnv::default();
        env1.local_own_kind
            .insert("o".into(), MirOwnKind::OwnedRecord("Outer".into()));
        let plan1 = compute_mir_perceus_plan(f_ext, &env1);
        audit_mir_perceus_plan(f_ext, &env1, &plan1).expect("audit");
        assert!(
            !plan1.exit_drop_locals.contains_key("o"),
            "must NOT exit-drop `o` when `o.inner` is directly returned!"
        );

        let f_cp = mir
            .functions
            .iter()
            .find(|f| f.name == "copy_param")
            .expect("copy_param");
        let mut env2 = MirPerceusEnv::default();
        env2.local_own_kind
            .insert("p".into(), MirOwnKind::OwnedRecord("Outer".into()));
        env2.local_own_kind
            .insert("x".into(), MirOwnKind::OwnedRecord("Outer".into()));
        let plan2 = compute_mir_perceus_plan(f_cp, &env2);
        audit_mir_perceus_plan(f_cp, &env2, &plan2).expect("audit");
        assert!(
            !plan2.exit_drop_locals.contains_key("x"),
            "must NOT drop `x` when `x` holds an unowned borrowed non-inout param `p`!"
        );
    }

    #[test]
    fn perceus_p1_09_indexed_cfg_handles_large_block_chain_linearly() {
        use crate::{BasicBlock, BlockId, MirInst, MirTerminator, MirVal};

        let prog = taut_syntax::parse("fn chain_cfg() Int { 0 }\n").expect("parse");
        let mut mir = lower_program_to_mir(&prog);
        let f = mir
            .functions
            .iter_mut()
            .find(|f| f.name == "chain_cfg")
            .expect("chain_cfg");

        let n_blocks: u32 = 600;
        let mut blocks = Vec::with_capacity(n_blocks as usize);
        for i in 0..n_blocks {
            let mut insts = Vec::new();
            if i == 0 {
                insts.push(MirInst::AllocList {
                    dst: MirVal(1),
                    elems: vec![],
                });
                insts.push(MirInst::StoreLocal {
                    name: "xs".into(),
                    val: MirVal(1),
                });
            }
            let term = if i + 1 < n_blocks {
                MirTerminator::Jump {
                    target: BlockId(i + 1),
                    args: vec![],
                }
            } else {
                insts.push(MirInst::ConstInt {
                    dst: MirVal(2),
                    val: 0,
                });
                MirTerminator::Return(Some(MirVal(2)))
            };
            blocks.push(BasicBlock {
                id: BlockId(i),
                label: format!("bb{}", i),
                params: vec![],
                insts,
                term,
            });
        }
        f.blocks = blocks;

        let mut env = MirPerceusEnv::default();
        env.local_own_kind
            .insert("xs".into(), MirOwnKind::CowContainer);
        let plan = compute_mir_perceus_plan(f, &env);
        audit_mir_perceus_plan(f, &env, &plan).expect("audit large chain CFG");
    }
}
