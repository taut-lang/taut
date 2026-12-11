//! MVS Copy-on-Write Analysis & Compile-Time KIR Soundness Translation Validator.
//!
//! Provides two independent lines of defense for Kova backend soundness:
//!   1. **Exact CFG MVS CoW Analysis** (`compute_live_local_copies`, `compute_mvs_cow_info`):
//!      - Backward local-variable liveness + single-use same-block move detection.
//!      - Fixpoint propagation of borrowed container extractions (`LoadIndex`, `FieldLoad`,
//!        `TupleLoad`, `EnumFieldLoad`) and live-local copies across ALL `if`/`match`/`??`/loop
//!        `BlockParam` (Phi) and `SelectDiamond` merge edges.
//!   2. **Fail-Closed KIR Translation Validator** (`validate_fn_kir_soundness`):
//!      - Independently audits the *actual emitted KIR text* of every lowered function:
//!        * Check 1 (MVS/RC Conservation): every aliased/borrowed COW container (`List`/`Bytes`)
//!          flowing into a mutable/escaping slot, aggregate, non-readonly/Ptr-returning call,
//!          or `ret` MUST be covered by an emitted `call.void @kova_taut_rc_inc(...)`.
//!        * Check 2 (`load.invariant` Aliasing): no `load.invariant` may alias a post-init
//!          `store` or mutable `call` argument on the same base pointer & offset.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use taut_mir::{BasicBlock, BlockId, MirFunction, MirInst, MirTerminator, MirVal};

use super::analysis::flat_pod_list_words_if_enabled;
use super::ssa_opt::is_unboxed_scalar_rec;
use super::prep::KovaProgramMeta;
use super::types::*;

/// Per-function MVS Copy-on-Write aliasing metadata & dead-value tracking.
#[derive(Debug, Default)]
pub(crate) struct MvsCowInfo {
    /// Values extracted out of an owning container/aggregate (`LoadIndex`, `FieldLoad`,
    /// `TupleLoad`, `EnumFieldLoad`) OR merged from any aliased/borrowed value across
    /// `Jump`/`Branch` `BlockParam` (Phi) / `SelectDiamond` edges.
    pub(crate) val_borrowed_extract: BTreeSet<MirVal>,
    /// Locals that may be mutated, passed `inout`, passed to non-readonly or Ptr-returning calls,
    /// copied to another local/aggregate, passed through block params, or returned.
    pub(crate) may_mutate_or_escape_locals: BTreeSet<String>,
    /// `Call` `dst`s (`push`/`bytes_set`/`list_pop_shrink`/`list_clear`/`bytes_append`)
    /// whose `args[0]` is a `FieldLoad(target, field)` immediately written back to the
    /// exact same `(target, field)` via `FieldStore` in the same block (in-place RMW!).
    pub(crate) field_rmw_call_dsts: BTreeSet<MirVal>,
    /// Same-block field RMW calls on non-static-unique records: maps call `dst` -> parent record
    /// `MirVal` so `calls.rs` guards `rc_inc` with `@kova_taut_rc_inc_if_rec_shared(parent, field)`
    /// (zero CoW/leak when `parent` is unique at runtime, full CoW when `parent` is shared).
    pub(crate) field_rmw_guarded_parent: BTreeMap<MirVal, MirVal>,
    /// All `MirVal`s read by at least one instruction or terminator in the function.
    pub(crate) used_vals: BTreeSet<MirVal>,
    /// True if the function performs any container/field/memory mutation or non-readonly call.
    pub(crate) fn_has_mutation: bool,
    /// `EnumFieldLoad` `dst` values performing a moving unwrap out of a single-use fresh enum.
    pub(crate) moving_enum_unwraps: BTreeSet<MirVal>,
    /// `__mir_rmw_*` temp list slots whose sole `StoreLocal` comes from `FieldLoad(parent, _)`
    /// in the same block, mapped to that `parent` record `MirVal` (guarded by `parent[-8] == 1`).
    pub(crate) rmw_list_parent_val: BTreeMap<String, MirVal>,
    /// `(BlockId, inst_idx)` of `StoreIndex` / `FieldStore` sites across which ZERO raw
    /// un-`rc_inc`'d borrowed COW `FieldLoad`/`LoadIndex` SSA values remain live in registers.
    pub(crate) safe_cow_overwrite_sites: BTreeSet<(BlockId, usize)>,
    /// Single-def read-only record borrow locals (e.g. `RecordUpdate` base temp) whose uses all
    /// occur in the same block with zero intervening mutations/calls (never need `mark_record_shared`).
    pub(crate) dead_ro_rec_locals: BTreeSet<String>,
}

/// Exact backward local-variable liveness + single-use same-block check for MVS CoW.
/// A `LoadLocal { dst, name, .. }` is omitted from `val_live_local_copy` (treated as a
/// zero-refcount last-use move) ONLY when ALL four hold:
///   1. `name` is not address-taken (`!escaping_locals.contains(name)`),
///   2. `name` is dead immediately after this `LoadLocal` on all CFG paths (with all
///      `inout` parameters treated as live-out at `Return`),
///   3. `dst` has at most one syntactic use (`use_count <= 1`), AND
///   4. that single use (if any) resides in the SAME basic block as the `LoadLocal`.
pub(crate) fn compute_live_local_copies(
    f: &MirFunction,
    escaping_locals: &BTreeSet<String>,
) -> BTreeSet<MirVal> {
    let n = f.blocks.len();
    let mut bb_idx_map: BTreeMap<BlockId, usize> = BTreeMap::new();
    for (i, bb) in f.blocks.iter().enumerate() {
        bb_idx_map.insert(bb.id, i);
    }
    let inout_names: BTreeSet<&str> = f
        .inout_params
        .iter()
        .filter_map(|&pi| f.params.get(pi).map(|(nm, _)| nm.as_str()))
        .collect();
    let mut val_uses: BTreeMap<MirVal, (usize, BlockId)> = BTreeMap::new();
    let mut add_use = |v: MirVal, bid: BlockId| {
        val_uses
            .entry(v)
            .and_modify(|(c, b)| {
                *c += 1;
                *b = bid;
            })
            .or_insert((1, bid));
    };
    for bb in &f.blocks {
        let bid = bb.id;
        for inst in &bb.insts {
            match inst {
                MirInst::StoreLocal { val, .. } => add_use(*val, bid),
                MirInst::UnaryOp { operand, .. } | MirInst::CastInt { operand, .. } => {
                    add_use(*operand, bid)
                }
                MirInst::BinOp { lhs, rhs, .. } => {
                    add_use(*lhs, bid);
                    add_use(*rhs, bid);
                }
                MirInst::LoadIndex { target, index, .. } => {
                    add_use(*target, bid);
                    add_use(*index, bid);
                }
                MirInst::StoreIndex { index, val, .. } => {
                    add_use(*index, bid);
                    add_use(*val, bid);
                }
                MirInst::AllocRecord { fields, .. } => {
                    for (_, fv) in fields {
                        add_use(*fv, bid);
                    }
                }
                MirInst::AllocEnum { fields, .. } => {
                    for fv in fields {
                        add_use(*fv, bid);
                    }
                }
                MirInst::EnumTagEq { target, .. }
                | MirInst::EnumFieldLoad { target, .. }
                | MirInst::TupleLoad { target, .. }
                | MirInst::FieldLoad { target, .. } => add_use(*target, bid),
                MirInst::AllocTuple { elems, .. } | MirInst::AllocList { elems, .. } => {
                    for e in elems {
                        add_use(*e, bid);
                    }
                }
                MirInst::FieldStore { target, val, .. } => {
                    add_use(*target, bid);
                    add_use(*val, bid);
                }
                MirInst::Call { args, .. } => {
                    for a in args {
                        add_use(*a, bid);
                    }
                }
                MirInst::MethodCall { receiver, args, .. } => {
                    add_use(*receiver, bid);
                    for a in args {
                        add_use(*a, bid);
                    }
                }
                MirInst::MemLoad { ptr, .. } => add_use(*ptr, bid),
                MirInst::MemStore { ptr, val, .. } => {
                    add_use(*ptr, bid);
                    add_use(*val, bid);
                }
                _ => {}
            }
        }
        match &bb.term {
            MirTerminator::Return(Some(rv)) => add_use(*rv, bid),
            MirTerminator::Jump { args, .. } => {
                for a in args {
                    add_use(*a, bid);
                }
            }
            MirTerminator::Branch {
                cond,
                then_args,
                else_args,
                ..
            } => {
                add_use(*cond, bid);
                for a in then_args.iter().chain(else_args.iter()) {
                    add_use(*a, bid);
                }
            }
            _ => {}
        }
    }
    let step_back = |inst: &MirInst, live: &mut BTreeSet<String>| match inst {
        MirInst::StoreLocal { name, .. } => {
            live.remove(name);
        }
        MirInst::LoadLocal { name, .. } | MirInst::AddrOfLocal { name, .. } => {
            live.insert(name.clone());
        }
        MirInst::StoreIndex { target, .. } => {
            live.insert(target.clone());
        }
        MirInst::AllocRecord {
            reuse_from: Some(rn),
            ..
        } => {
            live.insert(rn.clone());
        }
        MirInst::Call { dst, .. } => {
            if let Some(ps) = f.call_inout_writebacks.get(dst) {
                for (_, ln) in ps {
                    live.insert(ln.clone());
                }
            }
        }
        MirInst::MethodCall {
            inout_slot,
            inout_field,
            ..
        } => {
            if let Some(s) = inout_slot {
                live.insert(s.clone());
            }
            if let Some((s, _)) = inout_field {
                live.insert(s.clone());
            }
        }
        _ => {}
    };
    let mut live_in: Vec<BTreeSet<String>> = vec![BTreeSet::new(); n];
    let mut live_out: Vec<BTreeSet<String>> = vec![BTreeSet::new(); n];
    let mut changed = true;
    while changed {
        changed = false;
        for i in (0..n).rev() {
            let mut out = BTreeSet::new();
            match &f.blocks[i].term {
                MirTerminator::Jump { target, .. } => {
                    if let Some(&si) = bb_idx_map.get(target) {
                        out.extend(live_in[si].iter().cloned());
                    }
                }
                MirTerminator::Branch {
                    then_bb, else_bb, ..
                } => {
                    if let Some(&si) = bb_idx_map.get(then_bb) {
                        out.extend(live_in[si].iter().cloned());
                    }
                    if let Some(&si) = bb_idx_map.get(else_bb) {
                        out.extend(live_in[si].iter().cloned());
                    }
                }
                MirTerminator::Return(_) => {
                    for &nm in &inout_names {
                        out.insert(nm.to_string());
                    }
                }
                MirTerminator::Unreachable => {}
            }
            let mut inn = out.clone();
            for inst in f.blocks[i].insts.iter().rev() {
                step_back(inst, &mut inn);
            }
            if out != live_out[i] || inn != live_in[i] {
                live_out[i] = out;
                live_in[i] = inn;
                changed = true;
            }
        }
    }
    let mut live_copies = BTreeSet::new();
    for (i, bb) in f.blocks.iter().enumerate() {
        let mut live = live_out[i].clone();
        for inst in bb.insts.iter().rev() {
            if let MirInst::LoadLocal { dst, name, .. } = inst {
                let is_dead_move = !escaping_locals.contains(name)
                    && !live.contains(name)
                    && match val_uses.get(dst) {
                        None => true,
                        Some(&(cnt, use_bb)) => cnt <= 1 && use_bb == bb.id,
                    };
                if !is_dead_move {
                    live_copies.insert(*dst);
                }
            }
            step_back(inst, &mut live);
        }
    }
    live_copies
}

/// True if `csig` has zero `inout` params and every pointer parameter is provably non-escaping RO.
#[inline]
pub(crate) fn is_non_escaping_readonly_sig(csig: &FnSig) -> bool {
    (csig.inout_indices.is_empty()
        && csig.params.iter().enumerate().all(|(i, p)| *p != KirScalar::Ptr || csig.param_is_non_escaping_ro(i)))
        || (csig.is_pure_readonly && csig.ret != KirRet::Scalar(KirScalar::Ptr))
}

pub(crate) fn compute_mvs_cow_info(
    f: &MirFunction,
    sigs: &BTreeMap<String, FnSig>,
    val_local_origin: &BTreeMap<MirVal, String>,
    val_field_origin: &BTreeMap<MirVal, (MirVal, String)>,
    escaping_locals: &BTreeSet<String>,
    val_live_local_copy: &BTreeSet<MirVal>,
    unique_local_records: &BTreeSet<String>,
    freeable_enum_load_sites: &BTreeSet<(BlockId, usize)>,
) -> MvsCowInfo {
    let mut info = MvsCowInfo::default();
    let mut may_me: BTreeSet<String> = escaping_locals.clone();

    for &pi in &f.inout_params {
        if let Some((pname, _)) = f.params.get(pi) {
            may_me.insert(pname.clone());
        }
    }
    for pairs in f.call_inout_writebacks.values() {
        for (_, ln) in pairs {
            may_me.insert(ln.clone());
        }
    }

    let mark_local_if_val = |v: &MirVal, set: &mut BTreeSet<String>| {
        if let Some(ln) = val_local_origin.get(v) {
            set.insert(ln.clone());
        }
    };

    // Identify moving single-use enum unwraps, `__mir_rmw_` parent records, and overwrite safety.
    let mut fresh_enum_vals: BTreeSet<MirVal> = BTreeSet::new();
    let mut enum_bad_use: BTreeSet<MirVal> = BTreeSet::new();
    let mut enum_non_ret_loads: BTreeMap<MirVal, usize> = BTreeMap::new();
    let mut enum_load_cands: Vec<(MirVal, MirVal)> = Vec::new();
    let mut freeable_unwrap_cands: Vec<MirVal> = Vec::new();
    let mut val_use_counts: BTreeMap<MirVal, usize> = BTreeMap::new();
    let mut rmw_slot_parent: BTreeMap<String, Option<(BlockId, MirVal)>> = BTreeMap::new();
    let mut fl_defs: BTreeMap<MirVal, (BlockId, usize)> = BTreeMap::new();
    let mut fl_raw_uses: BTreeMap<MirVal, Vec<(BlockId, usize)>> = BTreeMap::new();
    let mut local_stores: BTreeMap<String, Vec<(BlockId, usize)>> = BTreeMap::new();
    let mut local_loads: BTreeMap<String, Vec<(BlockId, usize)>> = BTreeMap::new();
    let mut mut_indices: BTreeMap<BlockId, Vec<usize>> = BTreeMap::new();
    for bb in &f.blocks {
        let ends_in_ret = matches!(bb.term, MirTerminator::Return(_));
        for (ii, inst) in bb.insts.iter().enumerate() {
            match inst {
                MirInst::Call { dst, .. }
                | MirInst::MethodCall { dst, .. }
                | MirInst::AllocEnum { dst, .. } => {
                    fresh_enum_vals.insert(*dst);
                }
                MirInst::FieldLoad { dst, .. } | MirInst::LoadIndex { dst, .. } => {
                    fl_defs.insert(*dst, (bb.id, ii));
                }
                MirInst::LoadLocal { name, .. } => {
                    local_loads.entry(name.clone()).or_default().push((bb.id, ii));
                }
                _ => {}
            }
            let is_mut_barrier = match inst {
                MirInst::StoreIndex { .. } | MirInst::FieldStore { .. } | MirInst::MemStore { .. } => true,
                MirInst::Call { callee, .. } => {
                    let is_ro = matches!(callee.as_str(), "Bytes.new" | "bytes_new")
                        || is_readonly_builtin_name(callee)
                        || sigs.get(callee).is_some_and(|s| s.is_pure_readonly);
                    !is_ro
                }
                MirInst::MethodCall { method, .. } => !is_readonly_method_name(method),
                _ => false,
            };
            if is_mut_barrier {
                mut_indices.entry(bb.id).or_default().push(ii);
            }
            if let MirInst::StoreLocal { name, val } = inst {
                local_stores.entry(name.clone()).or_default().push((bb.id, ii));
                if name.starts_with("__mir_rmw_") {
                    let parent = val_field_origin.get(val).map(|(p, _)| (bb.id, *p));
                    rmw_slot_parent
                        .entry(name.clone())
                        .and_modify(|cur| {
                            if *cur != parent {
                                *cur = None;
                            }
                        })
                        .or_insert(parent);
                }
            }
            let mut note_use = |v: MirVal, raw: bool| {
                *val_use_counts.entry(v).or_insert(0) += 1;
                enum_bad_use.insert(v);
                if raw {
                    fl_raw_uses.entry(v).or_default().push((bb.id, ii));
                }
            };
            match inst {
                MirInst::EnumTagEq { target, .. } => {
                    *val_use_counts.entry(*target).or_insert(0) += 1;
                    fl_raw_uses.entry(*target).or_default().push((bb.id, ii));
                }
                MirInst::EnumFieldLoad { dst, target, index, .. } => {
                    *val_use_counts.entry(*target).or_insert(0) += 1;
                    fl_raw_uses.entry(*target).or_default().push((bb.id, ii));
                    if freeable_enum_load_sites.contains(&(bb.id, ii)) {
                        freeable_unwrap_cands.push(*dst);
                    }
                    if !ends_in_ret {
                        *enum_non_ret_loads.entry(*target).or_insert(0) += 1;
                        if *index == 0 { enum_load_cands.push((*dst, *target)); }
                    } else {
                        enum_bad_use.insert(*dst);
                    }
                }
                // `StoreLocal` (non-`__mir_rmw_`) and `AllocRecord` already `rc_inc` borrowed COW fields!
                MirInst::StoreLocal { name, val } => note_use(*val, name.starts_with("__mir_rmw_")),
                MirInst::AllocRecord { fields, .. } => { for (_, v) in fields { note_use(*v, false); } }
                MirInst::MemLoad { ptr: v, .. }
                | MirInst::FieldLoad { target: v, .. }
                | MirInst::TupleLoad { target: v, .. }
                | MirInst::UnaryOp { operand: v, .. }
                | MirInst::CastInt { operand: v, .. } => note_use(*v, true),
                MirInst::LoadIndex { target: a, index: b, .. }
                | MirInst::FieldStore { target: a, val: b, .. }
                | MirInst::StoreIndex { index: a, val: b, .. }
                | MirInst::BinOp { lhs: a, rhs: b, .. }
                | MirInst::MemStore { ptr: a, val: b, .. } => { note_use(*a, true); note_use(*b, true); }
                MirInst::AllocTuple { elems: vs, .. }
                | MirInst::AllocList { elems: vs, .. }
                | MirInst::AllocEnum { fields: vs, .. }
                | MirInst::Call { args: vs, .. } => { for v in vs { note_use(*v, true); } }
                MirInst::MethodCall { receiver, args, .. } => {
                    note_use(*receiver, true);
                    for a in args { note_use(*a, true); }
                }
                _ => {}
            }
        }
        let tidx = bb.insts.len();
        match &bb.term {
            MirTerminator::Return(Some(rv)) => {
                *val_use_counts.entry(*rv).or_insert(0) += 1;
                fl_raw_uses.entry(*rv).or_default().push((bb.id, tidx));
            }
            MirTerminator::Jump { args, .. } => for a in args { *val_use_counts.entry(*a).or_insert(0) += 1; enum_bad_use.insert(*a); fl_raw_uses.entry(*a).or_default().push((bb.id, tidx)); },
            MirTerminator::Branch { cond, then_args, else_args, .. } => {
                for a in std::iter::once(cond).chain(then_args).chain(else_args) {
                    *val_use_counts.entry(*a).or_insert(0) += 1;
                    enum_bad_use.insert(*a);
                    fl_raw_uses.entry(*a).or_default().push((bb.id, tidx));
                }
            }
            _ => {}
        }
    }
    for (dst, target) in enum_load_cands {
        if fresh_enum_vals.contains(&target)
            && !enum_bad_use.contains(&target)
            && enum_non_ret_loads.get(&target).copied().unwrap_or(0) == 1
        {
            info.moving_enum_unwraps.insert(dst);
        }
    }
    for dst in freeable_unwrap_cands {
        if val_use_counts.get(&dst).copied().unwrap_or(0) <= 1 {
            info.moving_enum_unwraps.insert(dst);
        }
    }
    for (slot, p_opt) in rmw_slot_parent {
        if let Some((def_bb, parent_v)) = p_opt {
            let same_bb_only = local_loads
                .get(&slot)
                .is_none_or(|ls| ls.iter().all(|&(b, _)| b == def_bb));
            if same_bb_only {
                info.rmw_list_parent_val.insert(slot, parent_v);
            }
        }
    }
    let mut cross_bb_raw_fl: BTreeSet<BlockId> = BTreeSet::new();
    let mut same_bb_spans: BTreeMap<BlockId, Vec<(usize, usize)>> = BTreeMap::new();
    for (v, &(def_bb, def_ii)) in &fl_defs {
        if let Some(uses) = fl_raw_uses.get(v) {
            let mut max_ii = def_ii;
            for &(u_bb, u_ii) in uses {
                if u_bb != def_bb {
                    cross_bb_raw_fl.insert(u_bb);
                    cross_bb_raw_fl.insert(def_bb);
                } else if u_ii > max_ii {
                    max_ii = u_ii;
                }
            }
            if max_ii > def_ii {
                same_bb_spans.entry(def_bb).or_default().push((def_ii, max_ii));
            }
        }
    }
    for bb in &f.blocks {
        let spans = same_bb_spans.get(&bb.id);
        for (ii, inst) in bb.insts.iter().enumerate() {
            if matches!(inst, MirInst::StoreIndex { .. } | MirInst::FieldStore { .. })
                && !cross_bb_raw_fl.contains(&bb.id)
                && !spans.is_some_and(|list| list.iter().any(|&(d, u)| d < ii && u > ii))
            {
                info.safe_cow_overwrite_sites.insert((bb.id, ii));
            }
        }
    }

    for bb in &f.blocks {
        let mut field_stores_in_bb: Vec<(MirVal, &str, MirVal)> = Vec::new();
        for inst in &bb.insts {
            if let MirInst::FieldStore {
                target, field, val, ..
            } = inst
            {
                field_stores_in_bb.push((*target, field.as_str(), *val));
            }
        }

        for inst in &bb.insts {
            match inst {
                MirInst::StoreLocal { val, .. } => {
                    info.used_vals.insert(*val);
                }
                MirInst::AllocTuple { elems, .. } | MirInst::AllocList { elems, .. } => {
                    for e in elems {
                        info.used_vals.insert(*e);
                    }
                }
                MirInst::AllocRecord { fields, .. } => {
                    for (_, fv) in fields {
                        info.used_vals.insert(*fv);
                    }
                }
                MirInst::AllocEnum { fields, .. } => {
                    for fv in fields {
                        info.used_vals.insert(*fv);
                    }
                }
                MirInst::FieldLoad { dst, target, .. } => {
                    info.val_borrowed_extract.insert(*dst);
                    info.used_vals.insert(*target);
                }
                MirInst::TupleLoad { dst, target, .. } => {
                    info.val_borrowed_extract.insert(*dst);
                    info.used_vals.insert(*target);
                }
                MirInst::EnumFieldLoad { dst, target, .. } => {
                    if !info.moving_enum_unwraps.contains(dst) {
                        info.val_borrowed_extract.insert(*dst);
                    }
                    info.used_vals.insert(*target);
                }
                MirInst::LoadIndex {
                    dst, target, index, ..
                } => {
                    info.val_borrowed_extract.insert(*dst);
                    info.used_vals.insert(*target);
                    info.used_vals.insert(*index);
                }
                MirInst::FieldStore { target, val, .. } => {
                    info.used_vals.insert(*target);
                    info.used_vals.insert(*val);
                }
                MirInst::StoreIndex { index, val, .. } => {
                    info.used_vals.insert(*index);
                    info.used_vals.insert(*val);
                }
                MirInst::EnumTagEq { target, .. } => {
                    info.used_vals.insert(*target);
                }
                MirInst::BinOp { lhs, rhs, .. } => {
                    info.used_vals.insert(*lhs);
                    info.used_vals.insert(*rhs);
                }
                MirInst::UnaryOp { operand, .. } | MirInst::CastInt { operand, .. } => {
                    info.used_vals.insert(*operand);
                }
                MirInst::MemLoad { ptr, .. } => {
                    info.used_vals.insert(*ptr);
                }
                MirInst::MemStore { ptr, val, .. } => {
                    info.used_vals.insert(*ptr);
                    info.used_vals.insert(*val);
                }
                MirInst::Call { dst, callee, args, .. } => {
                    if matches!(callee.as_str(), "__cell_get" | "cell_get" | "__closure_get") {
                        info.val_borrowed_extract.insert(*dst);
                    }
                    for a in args {
                        info.used_vals.insert(*a);
                    }
                }
                MirInst::MethodCall { receiver, args, .. } => {
                    info.used_vals.insert(*receiver);
                    for a in args {
                        info.used_vals.insert(*a);
                    }
                }
                _ => {}
            }

            match inst {
                MirInst::StoreIndex { target, val, .. } => {
                    info.fn_has_mutation = true;
                    may_me.insert(target.clone());
                    mark_local_if_val(val, &mut may_me);
                }
                MirInst::FieldStore { target, val, .. } => {
                    info.fn_has_mutation = true;
                    mark_local_if_val(target, &mut may_me);
                    mark_local_if_val(val, &mut may_me);
                }
                MirInst::StoreLocal { name, val } => {
                    if let Some(src) = val_local_origin.get(val) {
                        if src != name {
                            may_me.insert(src.clone());
                        }
                    }
                }
                MirInst::AllocList { elems, .. } | MirInst::AllocTuple { elems, .. } => {
                    for e in elems {
                        mark_local_if_val(e, &mut may_me);
                    }
                }
                MirInst::AllocRecord { fields, .. } => {
                    for (_, fv) in fields {
                        mark_local_if_val(fv, &mut may_me);
                    }
                }
                MirInst::AllocEnum { fields, .. } => {
                    for fv in fields {
                        mark_local_if_val(fv, &mut may_me);
                    }
                }
                MirInst::MemStore { val, .. } => {
                    info.fn_has_mutation = true;
                    mark_local_if_val(val, &mut may_me);
                }
                MirInst::Call {
                    dst, callee, args, ..
                } => {
                    if matches!(
                        callee.as_str(),
                        "push" | "bytes_set" | "list_pop_shrink" | "list_clear" | "bytes_append"
                    ) && !args.is_empty()
                    {
                        if let Some((ftarget, ffield)) = val_field_origin.get(&args[0]) {
                            let same_origin = |a: MirVal, b: MirVal| -> bool {
                                a == b
                                    || (val_local_origin.get(&a).is_some()
                                        && val_local_origin.get(&a) == val_local_origin.get(&b))
                            };
                            let target_is_unique_rec = val_local_origin
                                .get(ftarget)
                                .is_some_and(|ln| unique_local_records.contains(ln));
                            if field_stores_in_bb.iter().any(|(st, sf, sv)| {
                                *sv == *dst
                                    && *sf == ffield.as_str()
                                    && same_origin(*st, *ftarget)
                            }) {
                                if target_is_unique_rec {
                                    info.field_rmw_call_dsts.insert(*dst);
                                } else if val_use_counts.get(&args[0]).copied().unwrap_or(0) == 1 {
                                    info.field_rmw_guarded_parent.insert(*dst, *ftarget);
                                }
                            }
                        }
                    }
                    let is_builtin_ro = is_readonly_builtin_name(callee);
                    let is_ro_mut = is_builtin_ro
                        || sigs.get(callee).is_some_and(|s| s.is_pure_readonly);
                    let is_ro_non_esc = is_builtin_ro
                        || sigs.get(callee).is_some_and(is_non_escaping_readonly_sig);
                    if !is_ro_mut {
                        info.fn_has_mutation = true;
                    }
                    if !is_ro_non_esc {
                        for a in args {
                            mark_local_if_val(a, &mut may_me);
                        }
                    }
                }
                MirInst::MethodCall {
                    inout_slot,
                    inout_field,
                    receiver,
                    method,
                    args,
                    ..
                } => {
                    if let Some(s) = inout_slot {
                        may_me.insert(s.clone());
                    }
                    if let Some((s, _)) = inout_field {
                        may_me.insert(s.clone());
                    }
                    let is_ro = is_readonly_method_name(method);
                    if !is_ro {
                        info.fn_has_mutation = true;
                        mark_local_if_val(receiver, &mut may_me);
                        for a in args {
                            mark_local_if_val(a, &mut may_me);
                        }
                    }
                }
                _ => {}
            }
        }
        match &bb.term {
            MirTerminator::Return(Some(rv)) => {
                info.used_vals.insert(*rv);
                mark_local_if_val(rv, &mut may_me);
            }
            MirTerminator::Jump { args, .. } => {
                for a in args {
                    info.used_vals.insert(*a);
                    mark_local_if_val(a, &mut may_me);
                }
            }
            MirTerminator::Branch {
                cond,
                then_args,
                else_args,
                ..
            } => {
                info.used_vals.insert(*cond);
                for a in then_args.iter().chain(else_args.iter()) {
                    info.used_vals.insert(*a);
                    mark_local_if_val(a, &mut may_me);
                }
            }
            _ => {}
        }
    }

    // Fixpoint propagate aliased/borrowed COW values across ALL `if`/`match`/`??`/loop
    // `BlockParam` (Phi) and `SelectDiamond` merge edges so merged values NEVER drop `rc_inc`!
    let mut block_params_by_id: BTreeMap<BlockId, Vec<MirVal>> = BTreeMap::new();
    for bb in &f.blocks {
        if !bb.params.is_empty() {
            block_params_by_id.insert(bb.id, bb.params.iter().map(|p| p.val).collect());
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for bb in &f.blocks {
            let mut propagate = |target: BlockId, args: &[MirVal]| {
                if let Some(params) = block_params_by_id.get(&target) {
                    for (a, &pv) in args.iter().zip(params.iter()) {
                        if info.val_borrowed_extract.contains(a) || val_live_local_copy.contains(a)
                        {
                            if info.val_borrowed_extract.insert(pv) {
                                changed = true;
                            }
                        }
                    }
                }
            };
            match &bb.term {
                MirTerminator::Jump { target, args } => propagate(*target, args),
                MirTerminator::Branch {
                    then_bb,
                    then_args,
                    else_bb,
                    else_args,
                    ..
                } => {
                    propagate(*then_bb, then_args);
                    propagate(*else_bb, else_args);
                }
                _ => {}
            }
        }
    }

    for (lname, stores) in &local_stores {
        if stores.len() == 1 && !may_me.contains(lname) {
            let (def_bb, def_ii) = stores[0];
            if let Some(loads) = local_loads.get(lname)
                && !loads.is_empty()
                && loads.iter().all(|&(b, u)| b == def_bb && u > def_ii)
            {
                let max_u = loads.iter().map(|&(_, u)| u).max().unwrap_or(def_ii);
                let has_barrier = mut_indices
                    .get(&def_bb)
                    .is_some_and(|ms| ms.iter().any(|&m| m > def_ii && m < max_u));
                if !has_barrier {
                    info.dead_ro_rec_locals.insert(lname.clone());
                }
            }
        }
    }

    info.may_mutate_or_escape_locals = may_me;
    info
}

/// Returns `true` when `tn_opt` is a Perceus refcounted COW container (`List[...]` or `Bytes`).
pub(crate) fn is_cow_rc_ty(
    tn_opt: Option<&str>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
) -> bool {
    is_known_list_ty_name(tn_opt)
        || flat_pod_list_words_if_enabled(tn_opt, flat_pod_enabled, meta).is_some()
        || tn_opt.is_some_and(|t| matches!(strip_type_generics(t).as_str(), "Bytes" | "Array"))
}

pub(crate) use super::containers::{
    emit_drop_exclusive_rec_cows, emit_mark_list_records_shared_if_needed,
    emit_mark_record_slot_owned, emit_promote_record_slot_to_local, record_cow_mask_from_meta,
};

/// Emit `call.void @kova_taut_rc_inc(vreg)` if `vreg` holds a COW container (`List`/`Bytes`),
/// and mark any COW-bearing heap records inside a `List[Rec]` as shared (`ptr[-8] = 2`).
pub(crate) fn emit_cow_rc_inc(
    body_out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    vreg: &str,
    tn_opt: Option<&str>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
) {
    if is_cow_rc_ty(tn_opt, flat_pod_enabled, meta) {
        extern_decls.insert(
            "kova_taut_rc_inc".to_string(),
            "extern fn @kova_taut_rc_inc(ptr<as0>) -> () cc(c)".to_string(),
        );
        let _ = writeln!(body_out, "    call.void @kova_taut_rc_inc({})", vreg);
        emit_mark_list_records_shared_if_needed(
            body_out,
            extern_decls,
            vreg,
            tn_opt,
            flat_pod_enabled,
            meta,
        );
    }
}

/// Mark a heap record pointer's 1-word pre-header (`ptr[-8]`) as shared (`2`), so any subsequent
/// non-unique mutation clones ONCE (`O(1)` amortized) while read-only accesses pay 0 allocations.
pub(crate) fn emit_mark_record_shared(
    body_out: &mut String,
    next_tmp: &mut impl FnMut(&str) -> String,
    vreg: &str,
    tn_opt: Option<&str>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    uses_taut_rt: bool,
) {
    if !uses_taut_rt || !layouts.is_known_heap_record(tn_opt, unboxed_scalar_records) {
        return;
    }
    let m8 = next_tmp("rm8");
    let hp = next_tmp("rhp");
    let c2 = next_tmp("rc2");
    let _ = writeln!(body_out, "    {} = const.i64 -8", m8);
    let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", hp, vreg, m8);
    let _ = writeln!(body_out, "    {} = const.i64 2", c2);
    let _ = writeln!(body_out, "    store {}, {}, align 8", hp, c2);
}

/// Emit a fresh heap clone of a record (`@kova_taut_alloc_words(nwords)` with header `[-8] == 1`),
/// copying every non-`skip_slot` word, emitting `@kova_taut_rc_inc` on every copied COW
/// `List`/`Bytes` field, and marking every copied nested heap-record field as shared (`[-8] = 2`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_clone_record(
    body_out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    next_tmp: &mut impl FnMut(&str) -> String,
    src_ptr: &str,
    nwords: usize,
    field_tys: &[String],
    skip_slot: Option<usize>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) -> String {
    extern_decls.insert(
        "kova_taut_alloc_words".to_string(),
        "extern fn @kova_taut_alloc_words(i64) -> (ptr<as0>) cc(c)".to_string(),
    );
    let nw = next_tmp("cnw");
    let cloned = next_tmp("rcl");
    let _ = writeln!(body_out, "    {} = const.i64 {}", nw, nwords.max(1));
    let _ = writeln!(
        body_out,
        "    {} = call.ptr<as0> @kova_taut_alloc_words({})",
        cloned, nw
    );
    for w in 0..nwords.max(1) {
        if skip_slot == Some(w) {
            continue;
        }
        let coff = next_tmp("coff");
        let sptr = next_tmp("csptr");
        let dptr = next_tmp("cdptr");
        let cval = next_tmp("cw");
        let _ = writeln!(body_out, "    {} = const.i64 {}", coff, w * 8);
        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", sptr, src_ptr, coff);
        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", dptr, cloned, coff);
        let fty_opt = field_tys
            .get(w)
            .map(|s| s.as_str())
            .filter(|s| !s.is_empty());
        let is_cow = uses_taut_rt && is_cow_rc_ty(fty_opt, flat_pod_enabled, meta);
        let is_nested_rec =
            uses_taut_rt && !is_cow && layouts.is_known_heap_record(fty_opt, unboxed_scalar_records);
        if is_cow {
            let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", cval, sptr);
            emit_cow_rc_inc(
                body_out,
                extern_decls,
                &cval,
                fty_opt,
                flat_pod_enabled,
                meta,
            );
            let _ = writeln!(body_out, "    store {}, {}, align 8", dptr, cval);
        } else if is_nested_rec {
            let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", cval, sptr);
            emit_mark_record_shared(
                body_out,
                next_tmp,
                &cval,
                fty_opt,
                layouts,
                unboxed_scalar_records,
                uses_taut_rt,
            );
            let _ = writeln!(body_out, "    store {}, {}, align 8", dptr, cval);
        } else {
            let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", cval, sptr);
            let _ = writeln!(body_out, "    store {}, {}, align 8", dptr, cval);
        }
    }
    cloned
}

/// Runtime MVS uniqueness check + cold-path one-time CoW clone for a non-unique heap record.
///
/// Fast path (`src_ptr[-8] == 1`): 0 allocations, 0 `rc_inc`s, direct fallthrough (`O(1)`).
/// Cold path (`src_ptr[-8] != 1`): clones once via `emit_clone_record` (`cloned[-8] == 1`),
/// optionally updates `update_slot` (`store sreg, %cloned`), and merges via `rclone_done_K`.
/// Eliminates `O(N^2)` cloning/CoW blowups when an aliased record is mutated inside a loop!
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_ensure_unique_record(
    body_out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    next_tmp: &mut impl FnMut(&str) -> String,
    split_counter: &mut usize,
    bb_id: u32,
    src_ptr: &str,
    nwords: usize,
    field_tys: &[String],
    skip_slot: Option<usize>,
    update_slot: Option<&str>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) -> String {
    let sid = *split_counter;
    *split_counter += 1;
    let slow_lbl = format!("rclone_slow_{}_{}", bb_id, sid);
    let done_lbl = format!("rclone_done_{}_{}", bb_id, sid);
    let m8 = next_tmp("rm8");
    let hp = next_tmp("rhp");
    let rc = next_tmp("rrc");
    let c1 = next_tmp("rc1");
    let rbit = next_tmp("rbit");
    let c0 = next_tmp("rc0");
    let shared = next_tmp("rsh");
    let uniq = next_tmp("runiq");
    let _ = writeln!(body_out, "    {} = const.i64 -8", m8);
    let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", hp, src_ptr, m8);
    let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", rc, hp);
    let _ = writeln!(body_out, "    {} = const.i64 1", c1);
    let _ = writeln!(body_out, "    {} = and.i64 {}, {}", rbit, rc, c1);
    let _ = writeln!(body_out, "    {} = const.i64 0", c0);
    let _ = writeln!(body_out, "    {} = icmp.eq.i1 {}, {}", shared, rbit, c0);
    let _ = writeln!(
        body_out,
        "    br.cold {}, {}(), {}({})",
        shared, slow_lbl, done_lbl, src_ptr
    );
    let _ = writeln!(body_out, "{}():", slow_lbl);
    let cloned = emit_clone_record(
        body_out,
        extern_decls,
        next_tmp,
        src_ptr,
        nwords,
        field_tys,
        skip_slot,
        layouts,
        unboxed_scalar_records,
        flat_pod_enabled,
        meta,
        uses_taut_rt,
    );
    if let Some(sreg) = update_slot {
        let _ = writeln!(body_out, "    store {}, {}, align 8", sreg, cloned);
    }
    let _ = writeln!(body_out, "    jmp {}({})", done_lbl, cloned);
    let _ = writeln!(body_out, "{}(ptr<as0> {}):", done_lbl, uniq);
    uniq
}

/// Fail-closed uniqueness analysis for locally owned (and uniquely-owned `inout`) heap records.
///
/// A local `L` is in `unique_local_records` iff:
/// - `L` is NOT a by-value parameter and NOT address-taken (`escaping_locals`).
/// - Every `StoreLocal(L, val)` stores ONLY a fresh single-use `AllocRecord`, a self-updating
///   `FieldStore` on `L`, or a fresh single-use return from `fresh_record_return_fns`.
/// - `L` NEVER escapes into another local, container/aggregate, `BlockParam`, or escaping call
///   (and if `L` is an `inout` param, `L` is never returned either).
/// - Under the Unique-Inout Record Invariant (callers clone non-unique records before passing
///   them as `inout`), an `inout` param satisfying these rules is guaranteed uniquely owned!
#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_unique_local_records(
    f: &MirFunction,
    sigs: &BTreeMap<String, FnSig>,
    val_ty_names: &BTreeMap<MirVal, String>,
    local_ty_names: &BTreeMap<String, String>,
    val_local_origin: &BTreeMap<MirVal, String>,
    escaping_locals: &BTreeSet<String>,
    inout_param_map: &BTreeMap<String, usize>,
    fresh_record_return_fns: &BTreeSet<String>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
) -> BTreeSet<String> {
    let mut unique = BTreeSet::new();
    let by_val_params: BTreeSet<&str> = f
        .params
        .iter()
        .enumerate()
        .filter(|(pi, _)| !f.inout_params.contains(pi))
        .map(|(_, (n, _))| n.as_str())
        .collect();

    let mut candidates: BTreeSet<String> = BTreeSet::new();
    for (lname, tn) in local_ty_names {
        if by_val_params.contains(lname.as_str()) || escaping_locals.contains(lname) {
            continue;
        }
        if layouts.is_known_heap_record(Some(tn.as_str()), unboxed_scalar_records) {
            candidates.insert(lname.clone());
        }
    }
    // Also consider non-by-val locals mutated via `FieldStore` when local type name was erased to `Any`.
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::FieldStore { target, .. } = inst
                && let Some(ln) = val_local_origin.get(target)
                && !by_val_params.contains(ln.as_str())
                && !escaping_locals.contains(ln)
            {
                let tn = local_ty_names.get(ln).map(String::as_str);
                if tn.is_none()
                    || tn == Some("Any")
                    || layouts.is_known_heap_record(tn, unboxed_scalar_records)
                {
                    candidates.insert(ln.clone());
                }
            }
        }
    }
    if candidates.is_empty() {
        return unique;
    }

    // Count uses of each SSA value so fresh `AllocRecord` / fresh-return values cannot be
    // simultaneously stored into two locals or an aggregate AND a candidate local.
    let mut val_uses: BTreeMap<MirVal, usize> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::StoreLocal { val, .. } => *val_uses.entry(*val).or_insert(0) += 1,
                MirInst::FieldLoad { target, .. }
                | MirInst::TupleLoad { target, .. }
                | MirInst::EnumFieldLoad { target, .. }
                | MirInst::EnumTagEq { target, .. } => *val_uses.entry(*target).or_insert(0) += 1,
                MirInst::FieldStore { target, val, .. } => {
                    *val_uses.entry(*target).or_insert(0) += 1;
                    *val_uses.entry(*val).or_insert(0) += 1;
                }
                MirInst::LoadIndex { target, index, .. } => {
                    *val_uses.entry(*target).or_insert(0) += 1;
                    *val_uses.entry(*index).or_insert(0) += 1;
                }
                MirInst::StoreIndex { index, val, .. } => {
                    *val_uses.entry(*index).or_insert(0) += 1;
                    *val_uses.entry(*val).or_insert(0) += 1;
                }
                MirInst::AllocList { elems, .. } | MirInst::AllocTuple { elems, .. } => {
                    for e in elems {
                        *val_uses.entry(*e).or_insert(0) += 1;
                    }
                }
                MirInst::AllocRecord { fields, .. } => {
                    for (_, fv) in fields {
                        *val_uses.entry(*fv).or_insert(0) += 1;
                    }
                }
                MirInst::AllocEnum { fields, .. } => {
                    for fv in fields {
                        *val_uses.entry(*fv).or_insert(0) += 1;
                    }
                }
                MirInst::Call { args, .. } => {
                    for a in args {
                        *val_uses.entry(*a).or_insert(0) += 1;
                    }
                }
                MirInst::MethodCall { receiver, args, .. } => {
                    *val_uses.entry(*receiver).or_insert(0) += 1;
                    for a in args {
                        *val_uses.entry(*a).or_insert(0) += 1;
                    }
                }
                MirInst::BinOp { lhs, rhs, .. } => {
                    *val_uses.entry(*lhs).or_insert(0) += 1;
                    *val_uses.entry(*rhs).or_insert(0) += 1;
                }
                MirInst::UnaryOp { operand, .. } | MirInst::CastInt { operand, .. } => {
                    *val_uses.entry(*operand).or_insert(0) += 1;
                }
                MirInst::MemLoad { ptr, .. } => *val_uses.entry(*ptr).or_insert(0) += 1,
                MirInst::MemStore { ptr, val, .. } => {
                    *val_uses.entry(*ptr).or_insert(0) += 1;
                    *val_uses.entry(*val).or_insert(0) += 1;
                }
                _ => {}
            }
        }
        match &bb.term {
            MirTerminator::Return(Some(v)) => *val_uses.entry(*v).or_insert(0) += 1,
            MirTerminator::Jump { args, .. } => {
                for a in args {
                    *val_uses.entry(*a).or_insert(0) += 1;
                }
            }
            MirTerminator::Branch {
                cond,
                then_args,
                else_args,
                ..
            } => {
                *val_uses.entry(*cond).or_insert(0) += 1;
                for a in then_args.iter().chain(else_args.iter()) {
                    *val_uses.entry(*a).or_insert(0) += 1;
                }
            }
            _ => {}
        }
    }

    enum RecSrc {
        FreshSingle,
        SelfFieldStore(String),
    }
    let mut val_rec_src: BTreeMap<MirVal, RecSrc> = BTreeMap::new();
    let mut fs_dst_to_local: BTreeMap<MirVal, String> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::AllocRecord { dst, .. } => {
                    if val_uses.get(dst).copied().unwrap_or(0) <= 1 {
                        val_rec_src.insert(*dst, RecSrc::FreshSingle);
                    }
                }
                MirInst::FieldStore { dst, target, .. } => {
                    if let Some(ln) = val_local_origin.get(target) {
                        val_rec_src.insert(*dst, RecSrc::SelfFieldStore(ln.clone()));
                        fs_dst_to_local.insert(*dst, ln.clone());
                    }
                }
                MirInst::Call { dst, callee, .. } => {
                    if fresh_record_return_fns.contains(callee)
                        && val_uses.get(dst).copied().unwrap_or(0) <= 1
                    {
                        val_rec_src.insert(*dst, RecSrc::FreshSingle);
                    }
                }
                MirInst::MethodCall {
                    dst,
                    receiver,
                    method,
                    ..
                } => {
                    let recv_tn = val_ty_names.get(receiver).map(String::as_str);
                    if let Some(msig) = resolve_method_sig(sigs, recv_tn, method)
                        && sigs
                            .iter()
                            .find(|(_, s)| s.kir_name == msig.kir_name)
                            .is_some_and(|(orig, _)| fresh_record_return_fns.contains(orig))
                        && val_uses.get(dst).copied().unwrap_or(0) <= 1
                    {
                        val_rec_src.insert(*dst, RecSrc::FreshSingle);
                    }
                }
                _ => {}
            }
        }
    }

    let mut disqualified: BTreeSet<String> = BTreeSet::new();
    let mut initialized: BTreeSet<String> = BTreeSet::new();
    for pname in inout_param_map.keys() {
        if candidates.contains(pname) {
            initialized.insert(pname.clone());
        }
    }
    // Disqualify any local passed TWICE as inout to the exact same call (`foo(r, r)`).
    for pairs in f.call_inout_writebacks.values() {
        let mut seen: BTreeSet<&str> = BTreeSet::new();
        for (_, ln) in pairs {
            if !seen.insert(ln.as_str()) {
                disqualified.insert(ln.clone());
            }
        }
    }
    let disq_val = |v: &MirVal, disq: &mut BTreeSet<String>| {
        if let Some(ln) = val_local_origin.get(v) {
            disq.insert(ln.clone());
        }
        if let Some(ln) = fs_dst_to_local.get(v) {
            disq.insert(ln.clone());
        }
    };

    let mut fs_stored_to_self: BTreeSet<MirVal> = BTreeSet::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::StoreLocal { name, val } => {
                    if candidates.contains(name) {
                        match val_rec_src.get(val) {
                            Some(RecSrc::FreshSingle) => {
                                initialized.insert(name.clone());
                            }
                            Some(RecSrc::SelfFieldStore(src_ln)) if src_ln == name => {
                                fs_stored_to_self.insert(*val);
                            }
                            _ => {
                                disqualified.insert(name.clone());
                                disq_val(val, &mut disqualified);
                            }
                        }
                    } else {
                        disq_val(val, &mut disqualified);
                    }
                }
                MirInst::FieldLoad { .. } => {}
                MirInst::FieldStore { dst: _, target: _, val, .. } => {
                    disq_val(val, &mut disqualified);
                }
                MirInst::TupleLoad { target, .. }
                | MirInst::EnumFieldLoad { target, .. }
                | MirInst::EnumTagEq { target, .. } => {
                    disq_val(target, &mut disqualified);
                }
                MirInst::LoadIndex { target, index, .. } => {
                    disq_val(target, &mut disqualified);
                    disq_val(index, &mut disqualified);
                }
                MirInst::StoreIndex { index, val, .. } => {
                    disq_val(index, &mut disqualified);
                    disq_val(val, &mut disqualified);
                }
                MirInst::AllocList { elems, .. } | MirInst::AllocTuple { elems, .. } => {
                    for e in elems {
                        disq_val(e, &mut disqualified);
                    }
                }
                MirInst::AllocRecord { fields, .. } => {
                    for (_, fv) in fields {
                        disq_val(fv, &mut disqualified);
                    }
                }
                MirInst::AllocEnum { fields, .. } => {
                    for fv in fields {
                        disq_val(fv, &mut disqualified);
                    }
                }
                MirInst::MemLoad { ptr, .. } => disq_val(ptr, &mut disqualified),
                MirInst::MemStore { ptr, val, .. } => {
                    disq_val(ptr, &mut disqualified);
                    disq_val(val, &mut disqualified);
                }
                MirInst::BinOp { lhs, rhs, .. } => {
                    disq_val(lhs, &mut disqualified);
                    disq_val(rhs, &mut disqualified);
                }
                MirInst::UnaryOp { operand, .. } | MirInst::CastInt { operand, .. } => {
                    disq_val(operand, &mut disqualified);
                }
                MirInst::Call { dst, callee, args, .. } => {
                    let wb_map: BTreeMap<usize, String> = f
                        .call_inout_writebacks
                        .get(dst)
                        .map(|ps| ps.iter().cloned().collect())
                        .unwrap_or_default();
                    let is_ro_non_esc = sigs
                        .get(callee)
                        .is_some_and(is_non_escaping_readonly_sig);
                    let inout_indices = sigs.get(callee).map(|s| &s.inout_indices);
                    for (ai, a) in args.iter().enumerate() {
                        let is_inout_slot = inout_indices.is_some_and(|s| s.contains(&ai))
                            && wb_map.get(&ai).is_some_and(|sn| {
                                val_local_origin.get(a).is_some_and(|ln| ln == sn)
                            });
                        if !is_inout_slot && !is_ro_non_esc {
                            disq_val(a, &mut disqualified);
                        }
                    }
                }
                MirInst::MethodCall {
                    receiver,
                    method,
                    args,
                    inout_slot,
                    ..
                } => {
                    let recv_tn = val_ty_names.get(receiver).map(String::as_str);
                    let msig = resolve_method_sig(sigs, recv_tn, method);
                    let is_ro_non_esc = msig.is_some_and(is_non_escaping_readonly_sig);
                    let recv_is_inout_slot = msig.is_some_and(|s| s.inout_indices.contains(&0))
                        && inout_slot.as_ref().is_some_and(|sn| {
                            val_local_origin.get(receiver).is_some_and(|ln| ln == sn)
                        });
                    if !recv_is_inout_slot && !is_ro_non_esc {
                        disq_val(receiver, &mut disqualified);
                    }
                    if !is_ro_non_esc {
                        for a in args {
                            disq_val(a, &mut disqualified);
                        }
                    }
                }
                _ => {}
            }
        }
        match &bb.term {
            MirTerminator::Return(Some(v)) => {
                // Returning a non-inout unique local at exit is safe (no post-return mutations),
                // but returning an `inout` parameter would alias the caller's slot!
                if let Some(ln) = val_local_origin.get(v)
                    && inout_param_map.contains_key(ln)
                {
                    disqualified.insert(ln.clone());
                }
                if let Some(ln) = fs_dst_to_local.get(v) {
                    disqualified.insert(ln.clone());
                }
            }
            MirTerminator::Jump { args, .. } => {
                for a in args {
                    disq_val(a, &mut disqualified);
                }
            }
            MirTerminator::Branch {
                cond,
                then_args,
                else_args,
                ..
            } => {
                disq_val(cond, &mut disqualified);
                for a in then_args.iter().chain(else_args.iter()) {
                    disq_val(a, &mut disqualified);
                }
            }
            _ => {}
        }
    }
    // Any `FieldStore` on a candidate local whose result was NOT stored back into that same local
    // (e.g. stored into another local or used elsewhere) disqualifies the local.
    for (fs_dst, ln) in &fs_dst_to_local {
        if !fs_stored_to_self.contains(fs_dst) {
            disqualified.insert(ln.clone());
        }
    }

    for ln in candidates {
        if initialized.contains(&ln) && !disqualified.contains(&ln) {
            unique.insert(ln);
        }
    }
    unique
}

/// Module-wide fixed-point identifying functions whose EVERY `Return(Some(rv))` returns a
/// freshly allocated, unaliased heap record (e.g. `Map.new`, `State.new`, builders).
pub(crate) fn compute_fresh_record_return_fns(
    funcs: &[&MirFunction],
    inferred_funcs: &[(
        BTreeMap<MirVal, KirScalar>,
        BTreeMap<String, KirScalar>,
        BTreeMap<MirVal, String>,
        BTreeMap<String, String>,
    )],
    sigs: &BTreeMap<String, FnSig>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
) -> BTreeSet<String> {
    let mut fresh_fns: BTreeSet<String> = BTreeSet::new();
    let mut per_fn_info: Vec<(
        BTreeMap<MirVal, String>,
        BTreeSet<String>,
        BTreeMap<String, usize>,
        BTreeSet<MirVal>,
        BTreeMap<MirVal, String>,
    )> = Vec::with_capacity(funcs.len());

    for (idx, f) in funcs.iter().enumerate() {
        let (_, _, val_ty_names, _) = &inferred_funcs[idx];
        let mut val_local_origin: BTreeMap<MirVal, String> = BTreeMap::new();
        let mut escaping: BTreeSet<String> = BTreeSet::new();
        let mut alloc_vals: BTreeSet<MirVal> = BTreeSet::new();
        let mut call_callee: BTreeMap<MirVal, String> = BTreeMap::new();
        for bb in &f.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::LoadLocal { dst, name, .. } => {
                        val_local_origin.insert(*dst, name.clone());
                    }
                    MirInst::AllocRecord { dst, .. } => {
                        alloc_vals.insert(*dst);
                    }
                    MirInst::Call { dst, callee, args, .. } => {
                        if matches!(callee.as_str(), "ptr_of" | "mut_ptr_of")
                            && !args.is_empty()
                            && let Some(ln) = val_local_origin.get(&args[0])
                        {
                            escaping.insert(ln.clone());
                        }
                        call_callee.insert(*dst, callee.clone());
                    }
                    MirInst::MethodCall {
                        dst,
                        receiver,
                        method,
                        ..
                    } => {
                        let recv_tn = val_ty_names.get(receiver).map(String::as_str);
                        if let Some(msig) = resolve_method_sig(sigs, recv_tn, method)
                            && let Some((orig, _)) =
                                sigs.iter().find(|(_, s)| s.kir_name == msig.kir_name)
                        {
                            call_callee.insert(*dst, orig.clone());
                        }
                    }
                    _ => {}
                }
            }
        }
        let mut inout_map = BTreeMap::new();
        for &pi in &f.inout_params {
            if let Some((pn, _)) = f.params.get(pi) {
                inout_map.insert(pn.clone(), pi);
            }
        }
        per_fn_info.push((val_local_origin, escaping, inout_map, alloc_vals, call_callee));
    }

    loop {
        let before = fresh_fns.len();
        for (idx, f) in funcs.iter().enumerate() {
            if fresh_fns.contains(&f.name) {
                continue;
            }
            let sig = &sigs[&f.name];
            if sig.ret != KirRet::Scalar(KirScalar::Ptr) {
                continue;
            }
            let (_, _, val_ty_names, local_ty_names) = &inferred_funcs[idx];
            let (val_local_origin, escaping, inout_map, alloc_vals, call_callee) = &per_fn_info[idx];
            let uniq_recs = compute_unique_local_records(
                f,
                sigs,
                val_ty_names,
                local_ty_names,
                val_local_origin,
                escaping,
                inout_map,
                &fresh_fns,
                layouts,
                unboxed_scalar_records,
            );
            let mut saw_ret = false;
            let mut all_fresh = true;
            for bb in &f.blocks {
                if let MirTerminator::Return(Some(rv)) = &bb.term {
                    saw_ret = true;
                    let is_ok = alloc_vals.contains(rv)
                        || call_callee
                            .get(rv)
                            .is_some_and(|c| fresh_fns.contains(c))
                        || val_local_origin.get(rv).is_some_and(|ln| {
                            uniq_recs.contains(ln) && !inout_map.contains_key(ln)
                        });
                    if !is_ok {
                        all_fresh = false;
                        break;
                    }
                }
            }
            if saw_ret && all_fresh {
                fresh_fns.insert(f.name.clone());
            }
        }
        if fresh_fns.len() == before {
            break;
        }
    }
    fresh_fns
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum PtrOff {
    Exact(i64),
    Min(i64),
    Any,
}

fn offsets_may_alias(a: PtrOff, b: PtrOff) -> bool {
    match (a, b) {
        (PtrOff::Exact(x), PtrOff::Exact(y)) => x == y,
        (PtrOff::Exact(x), PtrOff::Min(m)) | (PtrOff::Min(m), PtrOff::Exact(x)) => x >= m,
        _ => true,
    }
}

/// Compile-time Fail-Closed Translation Validator on the *actual emitted KIR* of function `f`.
///
/// 1. **MVS CoW `rc_inc` Conservation**: verifies every reachable MIR sink consuming an
///    aliased/borrowed COW value (`List`/`Bytes`) has an actual `call.void @kova_taut_rc_inc`
///    covering its KIR SSA register (or `freeze`/`bitcast`/`select` alias) in `fn_kir`.
/// 2. **`load.invariant` Aliasing Soundness**: verifies no emitted `load.invariant` aliases
///    any post-init `store` or mutable `call` argument on the same base pointer & offset.
/// 3. **Record MVS Mutation Conservation**: verifies every reachable non-unique heap
///    `MirInst::FieldStore` clones into a fresh `@kova_taut_alloc_words` buffer rather than
///    mutating a shared/borrowed record in-place.
#[allow(clippy::too_many_arguments)]
pub(crate) fn validate_fn_kir_soundness(
    fn_kir: &str,
    f: &MirFunction,
    emitted_blocks: &[&BasicBlock],
    sigs: &BTreeMap<String, FnSig>,
    val_ty_names: &BTreeMap<MirVal, String>,
    local_ty_names: &BTreeMap<String, String>,
    val_local_origin: &BTreeMap<MirVal, String>,
    val_live_local_copy: &BTreeSet<MirVal>,
    mvs_cow: &MvsCowInfo,
    unique_local_records: &BTreeSet<String>,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    dead_return_enum_allocs: &BTreeSet<MirVal>,
    inline_pod_allocs: &BTreeMap<MirVal, Vec<MirVal>>,
    stack_array_locals: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
    first_bb_is_targeted: bool,
) -> Result<(), String> {
    // Check 4 (IEEE-754 float `!=` semantic invariant): bare `fcmp.one` returns `false` on NaN,
    // violating IEEE-754 `NaN != x == true`. Reject fail-closed even for pure scalar functions!
    if fn_kir.contains("= fcmp.one.") {
        return Err(format!(
            "Kova KIR IEEE-754 validation failed in `{}`: bare `fcmp.one` emitted (must lower `!=` via `!(fcmp.oeq)`)",
            f.name
        ));
    }
    // Check 5 (Perceus RC conservation): reject spurious `@kova_taut_rc_inc(%r)` immediately
    // preceding a scalar-returning `call.readonly` on `%r` (permanent unpaired retain / leak).
    if uses_taut_rt {
        let lines: Vec<&str> = fn_kir.lines().map(str::trim).filter(|l| !l.is_empty()).collect();
        for pair in lines.windows(2) {
            if let Some(rest) = pair[0].strip_prefix("call.void @kova_taut_rc_inc(")
                && let Some(reg) = rest.strip_suffix(')')
                && let Some((_, rhs)) = pair[1].split_once(" = call.readonly.")
                && !rhs.starts_with("ptr<")
                && rhs.contains(reg.trim())
            {
                return Err(format!(
                    "Kova KIR RC-conservation validation failed in `{}`: spurious `@kova_taut_rc_inc({})` immediately before scalar-returning `call.readonly`",
                    f.name,
                    reg.trim()
                ));
            }
        }
    }
    // ── Parse actual emitted KIR once for BOTH checks ────────────────────────────────────────
    let mut inced_regs: BTreeSet<String> = BTreeSet::new();
    let mut ptr_aliases: Vec<(String, String)> = Vec::new();
    let mut select_merges: Vec<(String, String, String)> = Vec::new();
    let mut consts: BTreeMap<String, i64> = BTreeMap::new();
    let mut ptr_origins: BTreeMap<String, (String, PtrOff)> = BTreeMap::new();
    let mut fresh_heap_bases: BTreeSet<String> = BTreeSet::new();
    let mut rclone_done_params: BTreeMap<String, String> = BTreeMap::new();
    let mut rclone_slow_jumps: Vec<(String, String)> = Vec::new();
    let mut blk_start_line: BTreeMap<String, usize> = BTreeMap::new();
    let mut loop_spans: Vec<(usize, usize)> = Vec::new();
    let mut inv_loads: Vec<(usize, String, PtrOff)> = Vec::new();
    // (line_idx, in_entry_blk, is_store, root_base, off)
    let mut mut_sites: Vec<(usize, bool, bool, String, PtrOff)> = Vec::new();
    let mut store_counts: BTreeMap<(String, Option<i64>), usize> = BTreeMap::new();
    let mut in_entry = true;
    let mut cur_blk_lbl = String::new();

    for (line_idx, raw) in fn_kir.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with("fn @") || line == "}" {
            continue;
        }
        if line.ends_with(':') {
            let lbl = line.split('(').next().unwrap_or("").trim().to_string();
            cur_blk_lbl = lbl.clone();
            blk_start_line.insert(lbl.clone(), line_idx);
            in_entry = line.starts_with("entry(")
                || line.starts_with("eu_slow_")
                || line.starts_with("rclone_slow_");
            if lbl.starts_with("rclone_done_")
                && let Some(lp) = line.find('(')
                && let Some(rp) = line.rfind(')')
            {
                let ptext = line[lp + 1..rp].trim();
                if let Some(pname) = ptext.split_whitespace().last() {
                    rclone_done_params.insert(lbl, pname.to_string());
                }
            }
            continue;
        }
        if line.starts_with("jmp ") || line.starts_with("br ") || line.starts_with("br.cold ") {
            if cur_blk_lbl.starts_with("rclone_slow_")
                && let Some(rest) = line.strip_prefix("jmp ")
                && let Some(lp) = rest.find('(')
                && let Some(rp) = rest.rfind(')')
            {
                let tgt = rest[..lp].trim().to_string();
                let arg = rest[lp + 1..rp].trim().to_string();
                rclone_slow_jumps.push((tgt, arg));
            }
            for tok in line.split(|c: char| !c.is_alphanumeric() && c != '_') {
                if let Some(&target_line) = blk_start_line.get(tok)
                    && target_line <= line_idx
                {
                    loop_spans.push((target_line, line_idx));
                }
            }
            continue;
        }
        if let Some(rest) = line.strip_prefix("call.void @kova_taut_rc_inc(")
            && let Some(arg) = rest.strip_suffix(')')
        {
            inced_regs.insert(arg.trim().to_string());
            continue;
        }
        if let Some(rest) = line.strip_prefix("call.void @kova_taut_rc_inc_if_rec_shared(")
            && let Some(inner) = rest.strip_suffix(')')
            && let Some((_, arg)) = inner.split_once(',')
        {
            inced_regs.insert(arg.trim().to_string());
            continue;
        }
        if let Some((lhs, rhs)) = line.split_once(" = ") {
            let dst = lhs.trim();
            let rhs = rhs.trim();
            if rhs.contains("@kova_taut_alloc_words(") {
                fresh_heap_bases.insert(dst.to_string());
            }
            if let Some(val_s) = rhs.strip_prefix("const.i64 ") {
                if let Ok(k) = val_s.trim().parse::<i64>() {
                    consts.insert(dst.to_string(), k);
                }
            } else if let Some(rest) = rhs.strip_prefix("freeze.ptr<as0> ") {
                let src = rest.trim().to_string();
                ptr_aliases.push((dst.to_string(), src.clone()));
                let orig = ptr_origins
                    .get(&src)
                    .cloned()
                    .unwrap_or((src, PtrOff::Exact(0)));
                ptr_origins.insert(dst.to_string(), orig);
            } else if let Some(rest) = rhs.strip_prefix("bitcast.ptr<as0> ") {
                let src = rest.trim().to_string();
                ptr_aliases.push((dst.to_string(), src));
            } else if let Some(rest) = rhs.strip_prefix("select.ptr<as0> ") {
                let parts: Vec<&str> = rest.split(',').map(str::trim).collect();
                if parts.len() == 3 {
                    select_merges.push((
                        dst.to_string(),
                        parts[1].to_string(),
                        parts[2].to_string(),
                    ));
                }
            } else if let Some(rest) = rhs.strip_prefix("ptr_add.ptr<as0> ") {
                if let Some((base_s, off_s)) = rest.split_once(',') {
                    let base = base_s.trim();
                    let off_reg = off_s.trim();
                    let (root, base_off) = ptr_origins
                        .get(base)
                        .cloned()
                        .unwrap_or_else(|| (base.to_string(), PtrOff::Exact(0)));
                    let next_off = if let Some(&k) = consts.get(off_reg) {
                        match base_off {
                            PtrOff::Exact(o) => PtrOff::Exact(o.saturating_add(k)),
                            PtrOff::Min(m) if k >= 0 => PtrOff::Min(m.saturating_add(k)),
                            _ => PtrOff::Any,
                        }
                    } else {
                        match base_off {
                            PtrOff::Exact(o) if o >= 40 => PtrOff::Min(o),
                            PtrOff::Min(m) if m >= 40 => PtrOff::Min(m),
                            _ => PtrOff::Any,
                        }
                    };
                    ptr_origins.insert(dst.to_string(), (root, next_off));
                }
            } else if rhs.starts_with("load.invariant.") {
                if let Some(after_op) = rhs.split_once(' ').map(|(_, r)| r) {
                    let ptr_s = after_op.split(',').next().unwrap_or("").trim();
                    let (root, off) = ptr_origins
                        .get(ptr_s)
                        .cloned()
                        .unwrap_or_else(|| (ptr_s.to_string(), PtrOff::Exact(0)));
                    inv_loads.push((line_idx, root, off));
                }
            } else if rhs.starts_with("call.") && !rhs.starts_with("call.readonly.") {
                record_mut_call_args(rhs, line_idx, in_entry, &ptr_origins, &mut mut_sites);
            }
        } else if let Some(rest) = line.strip_prefix("store ") {
            let ptr_s = rest.split(',').next().unwrap_or("").trim();
            let (root, off) = ptr_origins
                .get(ptr_s)
                .cloned()
                .unwrap_or_else(|| (ptr_s.to_string(), PtrOff::Exact(0)));
            let off_key = match off {
                PtrOff::Exact(k) => Some(k),
                _ => None,
            };
            *store_counts.entry((root.clone(), off_key)).or_insert(0) += 1;
            mut_sites.push((line_idx, in_entry, true, root, off));
        } else if line.starts_with("call.") && !line.starts_with("call.readonly.") {
            record_mut_call_args(line, line_idx, in_entry, &ptr_origins, &mut mut_sites);
        }
    }

    // ── Check 2: KIR `load.invariant` aliasing soundness ─────────────────────────────────────
    let in_any_loop = |ln: usize| -> bool {
        loop_spans.iter().any(|&(s, e)| ln >= s && ln <= e)
    };
    for (inv_line, inv_root, inv_off) in &inv_loads {
        for (mut_line, mut_in_entry, is_store, mut_root, mut_off) in &mut_sites {
            if mut_root != inv_root || !offsets_may_alias(*inv_off, *mut_off) {
                continue;
            }
            // Allow one-time initialization stores strictly before `load.invariant`:
            //   - fresh heap allocation (`@kova_taut_alloc_words`) initialized once, OR
            //   - single initialization store outside any loop (entry or straight-line post-loop block).
            let off_key = match mut_off {
                PtrOff::Exact(k) => Some(*k),
                _ => None,
            };
            let single_init_store = *is_store
                && mut_line < inv_line
                && store_counts.get(&(mut_root.clone(), off_key)).copied().unwrap_or(0) == 1
                && (fresh_heap_bases.contains(mut_root)
                    || (*mut_in_entry && !first_bb_is_targeted)
                    || !in_any_loop(*mut_line));
            if single_init_store {
                continue;
            }
            return Err(format!(
                "Kova KIR `load.invariant` soundness violation in `{}`: base `{}` ({:?}) read as invariant at line {} aliases {} at line {} ({:?})",
                f.name,
                inv_root,
                inv_off,
                inv_line,
                if *is_store { "store" } else { "mutable call arg" },
                mut_line,
                mut_off
            ));
        }
    }

    // ── Check 3: Record MVS mutation conservation (non-unique FieldStore MUST clone/guard) ───
    let mut fresh_cloned_regs = fresh_heap_bases.clone();
    let mut fc_changed = true;
    while fc_changed {
        fc_changed = false;
        for (tgt_lbl, arg) in &rclone_slow_jumps {
            if fresh_cloned_regs.contains(arg)
                && let Some(param) = rclone_done_params.get(tgt_lbl)
                && fresh_cloned_regs.insert(param.clone())
            {
                fc_changed = true;
            }
        }
        for (dst, src) in &ptr_aliases {
            if fresh_cloned_regs.contains(src) && fresh_cloned_regs.insert(dst.clone()) {
                fc_changed = true;
            }
        }
    }
    let mut local_alloc_recs: BTreeSet<MirVal> = BTreeSet::new();
    for &bb in emitted_blocks {
        for inst in &bb.insts {
            if let MirInst::AllocRecord { dst, .. } = inst {
                local_alloc_recs.insert(*dst);
            }
        }
    }
    for &bb in emitted_blocks {
        for inst in &bb.insts {
            if let MirInst::FieldStore { dst, target, field, .. } = inst {
                let rec_tn = val_ty_names.get(target).map(String::as_str);
                if rec_tn.is_some_and(|tn| is_unboxed_scalar_rec(tn, unboxed_scalar_records)) {
                    continue;
                }
                let target_unique = local_alloc_recs.contains(target)
                    || val_local_origin
                        .get(target)
                        .is_some_and(|ln| unique_local_records.contains(ln));
                if !target_unique {
                    let dr = reg_name(*dst);
                    if !fresh_cloned_regs.contains(&dr) {
                        return Err(format!(
                            "Kova KIR Record MVS validation failed in `{}`: aliased FieldStore `.{}` (`{}` from `{}`) mutated shared record in-place without cloning",
                            f.name,
                            field,
                            dr,
                            reg_name(*target)
                        ));
                    }
                }
            }
        }
    }

    // ── Check 1: MVS CoW `rc_inc` conservation across all reachable MIR sinks ────────────────
    if !uses_taut_rt {
        return Ok(());
    }
    let mut changed = true;
    while changed {
        changed = false;
        for (dst, src) in &ptr_aliases {
            if inced_regs.contains(src) && inced_regs.insert(dst.clone()) {
                changed = true;
            }
            if inced_regs.contains(dst) && inced_regs.insert(src.clone()) {
                changed = true;
            }
        }
        for (dst, a, b) in &select_merges {
            if inced_regs.contains(a) && inced_regs.contains(b) && inced_regs.insert(dst.clone()) {
                changed = true;
            }
        }
    }

    let is_cow_val = |v: &MirVal, extra_tn: Option<&str>| -> bool {
        let tn = extra_tn.or_else(|| val_ty_names.get(v).map(String::as_str));
        is_cow_rc_ty(tn, flat_pod_enabled, meta)
    };
    let is_aliased = |v: &MirVal| -> bool {
        val_live_local_copy.contains(v) || mvs_cow.val_borrowed_extract.contains(v)
    };
    let require_inc = |v: MirVal, ctx_desc: &str| -> Result<(), String> {
        let r = reg_name(v);
        if !inced_regs.contains(&r) {
            return Err(format!(
                "Kova KIR MVS/RC validation failed in `{}`: aliased COW value `{}` (ty={:?}) reaches {} without `@kova_taut_rc_inc`",
                f.name,
                r,
                val_ty_names.get(&v),
                ctx_desc
            ));
        }
        Ok(())
    };

    for &bb in emitted_blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::StoreLocal { name, val } => {
                    if stack_array_locals.contains(name) {
                        // Value-semantics stack-allocated `[T; N]`: copied word-by-word on stack,
                        // never shares a heap Perceus COW buffer.
                        continue;
                    }
                    let needs = (val_live_local_copy.contains(val)
                        && val_local_origin.get(val).is_some_and(|src| src != name))
                        || (mvs_cow.val_borrowed_extract.contains(val)
                            && !name.starts_with("__mir_rmw_")
                            && (mvs_cow.may_mutate_or_escape_locals.contains(name)
                                || mvs_cow.fn_has_mutation));
                    let tn = local_ty_names
                        .get(name)
                        .or_else(|| val_ty_names.get(val))
                        .map(String::as_str);
                    if needs && is_cow_rc_ty(tn, flat_pod_enabled, meta) {
                        require_inc(*val, &format!("StoreLocal(`{}`)", name))?;
                    }
                }
                MirInst::AllocList { elems, .. } | MirInst::AllocTuple { elems, .. } => {
                    for e in elems {
                        if is_aliased(e) && is_cow_val(e, None) {
                            require_inc(*e, "AllocList/AllocTuple")?;
                        }
                    }
                }
                MirInst::AllocRecord { dst, fields, .. } => {
                    if !inline_pod_allocs.contains_key(dst) {
                        for (_, fv) in fields {
                            if is_aliased(fv) && is_cow_val(fv, None) {
                                require_inc(*fv, "AllocRecord")?;
                            }
                        }
                    }
                }
                MirInst::AllocEnum { dst, fields, .. } => {
                    if !dead_return_enum_allocs.contains(dst) {
                        for fv in fields {
                            if is_aliased(fv) && is_cow_val(fv, None) {
                                require_inc(*fv, "AllocEnum")?;
                            }
                        }
                    }
                }
                MirInst::FieldStore { val, .. } | MirInst::StoreIndex { val, .. } => {
                    if !val_local_origin
                        .get(val)
                        .is_some_and(|s| s.starts_with("__mir_rmw_"))
                        && is_aliased(val)
                        && is_cow_val(val, None)
                    {
                        require_inc(*val, "FieldStore/StoreIndex")?;
                    }
                }
                MirInst::Call {
                    dst, callee, args, ..
                } => {
                    if let Some(csig) = sigs.get(callee) {
                        if !is_non_escaping_readonly_sig(csig) {
                            for (ai, a) in args.iter().enumerate() {
                                if !csig.inout_indices.contains(&ai)
                                    && !csig.param_is_non_escaping_ro(ai)
                                    && is_aliased(a)
                                    && is_cow_val(a, None)
                                {
                                    require_inc(*a, &format!("Call(`{}` arg #{})", callee, ai))?;
                                }
                            }
                        }
                    } else if matches!(callee.as_str(), "push" | "bytes_set" | "list_pop_shrink")
                        && !args.is_empty()
                        && !mvs_cow.field_rmw_call_dsts.contains(dst)
                        && is_aliased(&args[0])
                        && is_cow_val(
                            &args[0],
                            if callee == "bytes_set" {
                                Some("Bytes")
                            } else {
                                None
                            },
                        )
                    {
                        require_inc(args[0], &format!("Call(`{}`)", callee))?;
                    }
                }
                _ => {}
            }
        }
        if let MirTerminator::Return(Some(rv)) = &bb.term {
            if is_aliased(rv) && is_cow_val(rv, None) {
                require_inc(*rv, "Return")?;
            }
        }
    }
    Ok(())
}

fn record_mut_call_args(
    call_expr: &str,
    line_idx: usize,
    in_entry: bool,
    ptr_origins: &BTreeMap<String, (String, PtrOff)>,
    mut_sites: &mut Vec<(usize, bool, bool, String, PtrOff)>,
) {
    let Some(at_pos) = call_expr.find('@') else {
        return;
    };
    let after_at = &call_expr[at_pos + 1..];
    let Some(lparen) = after_at.find('(') else {
        return;
    };
    let callee = &after_at[..lparen];
    if matches!(
        callee,
        "kova_taut_rc_inc"
            | "kova_taut_rc_inc_if_rec_shared"
            | "kova_taut_rc_dec"
            | "kova_taut_free_words"
            | "kova_taut_rc_dec_if_rec_unique"
            | "kova_taut_drop_exclusive_rec_cows"
            | "kova_taut_drop_parent_rec_cows"
            | "kova_taut_mark_list_records_shared"
            | "kova_taut_mark_rec_slot_owned"
            | "kova_taut_mark_rec_slot_owned_rmw"
            | "kova_taut_mark_rec_shared_if_container_shared"
            | "kova_taut_promote_rec_to_local"
            | "kova_taut_ensure_unique"
            | "kova_taut_print_i64"
            | "kova_taut_println_i64"
            | "kova_taut_print_f64"
            | "kova_taut_println_f64"
            | "kova_taut_print_bool"
            | "kova_taut_println_bool"
            | "kova_taut_print_text"
            | "kova_taut_println_text"
            | "kova_taut_eprint_text"
            | "kova_taut_eprintln_text"
    ) || callee.starts_with("__kova_mk_len")
        || callee.starts_with("__kova_mk_simd_cmpeq_mask16")
    {
        return;
    }
    let args_s = after_at[lparen + 1..].trim_end_matches(')');
    for raw_arg in args_s.split(',') {
        let arg = raw_arg.trim();
        if !arg.starts_with('%') {
            continue;
        }
        let (root, off) = ptr_origins
            .get(arg)
            .cloned()
            .unwrap_or_else(|| (arg.to_string(), PtrOff::Exact(0)));
        mut_sites.push((line_idx, in_entry, false, root, off));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use taut_mir::{BasicBlock, BlockId, BlockParam, MirType};

    fn test_mir_fn(name: &str, params: Vec<(String, String)>, blocks: Vec<BasicBlock>) -> MirFunction {
        let param_types = vec![MirType::Any; params.len()];
        MirFunction {
            name: name.to_string(),
            params,
            param_types,
            inout_params: vec![],
            call_inout_writebacks: BTreeMap::new(),
            ret_ty: "Int".to_string(),
            ret_mir_ty: MirType::Int,
            is_arena: false,
            is_fip: false,
            is_no_heap_alloc: false,
            is_checkfree: false,
            blocks,
            loops: vec![],
            val_types: BTreeMap::new(),
            val_int_widths: BTreeMap::new(),
            val_lines: BTreeMap::new(),
            val_spans: BTreeMap::new(),
            inst_spans: BTreeMap::new(),
            term_spans: BTreeMap::new(),
            val_origins: BTreeMap::new(),
            proved_no_overflow_vals: BTreeSet::new(),
            local_types: BTreeMap::new(),
            local_type_names: BTreeMap::new(),
            last_use_move_nodes: BTreeSet::new(),
            stack_promoted_locals: BTreeSet::new(),
            fbip_reuse_pairs: BTreeMap::new(),
            folded_constants: 0,
            dce_removed: 0,
        }
    }

    #[test]
    fn validator_rejects_missing_rc_inc_after_block_param_merge() {
        let f = test_mir_fn(
            "test_phi_cow",
            vec![("envs".to_string(), "List[List[Box]]".to_string())],
            vec![
                BasicBlock {
                    id: BlockId(0),
                    label: "bb0".to_string(),
                    params: vec![],
                    insts: vec![
                        MirInst::LoadLocal {
                            dst: MirVal(0),
                            name: "envs".to_string(),
                            ty: MirType::Any,
                            is_last_use_move: false,
                            node_id: taut_syntax::NodeId(0),
                        },
                        MirInst::ConstInt { dst: MirVal(1), val: 0 },
                        MirInst::LoadIndex {
                            dst: MirVal(2),
                            target: MirVal(0),
                            index: MirVal(1),
                            proved_in_bounds: true,
                        },
                    ],
                    term: MirTerminator::Jump {
                        target: BlockId(1),
                        args: vec![MirVal(2)],
                    },
                },
                BasicBlock {
                    id: BlockId(1),
                    label: "bb1".to_string(),
                    params: vec![BlockParam {
                        val: MirVal(3),
                        ty: MirType::Any,
                    }],
                    insts: vec![
                        MirInst::StoreLocal {
                            name: "e1".to_string(),
                            val: MirVal(3),
                        },
                        MirInst::StoreIndex {
                            target: "e1".to_string(),
                            index: MirVal(1),
                            val: MirVal(1),
                            proved_in_bounds: true,
                        },
                    ],
                    term: MirTerminator::Return(Some(MirVal(1))),
                },
            ],
        );
        let emitted: Vec<&BasicBlock> = f.blocks.iter().collect();
        let sigs = BTreeMap::new();
        let mut val_ty_names = BTreeMap::new();
        val_ty_names.insert(MirVal(2), "List[Box]".to_string());
        val_ty_names.insert(MirVal(3), "List[Box]".to_string());
        let mut local_ty_names = BTreeMap::new();
        local_ty_names.insert("e1".to_string(), "List[Box]".to_string());
        let mut val_local_origin = BTreeMap::new();
        val_local_origin.insert(MirVal(0), "envs".to_string());
        let val_field_origin = BTreeMap::new();
        let escaping = BTreeSet::new();
        let live_copies = compute_live_local_copies(&f, &escaping);
        let mvs_cow = compute_mvs_cow_info(
            &f,
            &sigs,
            &val_local_origin,
            &val_field_origin,
            &escaping,
            &live_copies,
            &BTreeSet::new(),
            &BTreeSet::new(),
        );
        assert!(
            mvs_cow.val_borrowed_extract.contains(&MirVal(3)),
            "BlockParam %m3 must inherit borrowed COW taint from LoadIndex %m2"
        );

        let bad_kir = "fn @test_phi_cow(ptr<as0>) -> (i64) cc(c) {\n\
            entry(ptr<as0> %p0):\n\
                jmp bb1(%m2)\n\
            bb1(ptr<as0> %m3):\n\
                store %slot0, %m3, align 8\n\
                ret %m1\n\
            }\n";
        let err = validate_fn_kir_soundness(
            bad_kir,
            &f,
            &emitted,
            &sigs,
            &val_ty_names,
            &local_ty_names,
            &val_local_origin,
            &live_copies,
            &mvs_cow,
            &BTreeSet::new(),
            &BTreeSet::new(),
            &BTreeSet::new(),
            &BTreeSet::new(),
            &BTreeMap::new(),
            &BTreeSet::new(),
            None,
            true,
            false,
        )
        .expect_err("validator MUST fail closed when BlockParam COW sink lacks rc_inc");
        assert!(err.contains("MVS/RC validation failed"), "unexpected err: {}", err);

        let good_kir = "fn @test_phi_cow(ptr<as0>) -> (i64) cc(c) {\n\
            entry(ptr<as0> %p0):\n\
                jmp bb1(%m2)\n\
            bb1(ptr<as0> %m3):\n\
                call.void @kova_taut_rc_inc(%m3)\n\
                store %slot0, %m3, align 8\n\
                ret %m1\n\
            }\n";
        validate_fn_kir_soundness(
            good_kir,
            &f,
            &emitted,
            &sigs,
            &val_ty_names,
            &local_ty_names,
            &val_local_origin,
            &live_copies,
            &mvs_cow,
            &BTreeSet::new(),
            &BTreeSet::new(),
            &BTreeSet::new(),
            &BTreeSet::new(),
            &BTreeMap::new(),
            &BTreeSet::new(),
            None,
            true,
            false,
        )
        .expect("validator should accept properly rc_inc'd BlockParam");
    }

    #[test]
    fn validator_rejects_load_invariant_aliased_with_mutable_call_arg() {
        let f = test_mir_fn("test_inv_alias", vec![], vec![]);
        let bad_kir = "fn @test_inv_alias() -> (i64) cc(c) {\n\
            entry():\n\
                %m8 = stack_slot.noescape.ptr<as0> 16, align 8\n\
                %c0 = const.i64 0\n\
                %p0 = ptr_add.ptr<as0> %m8, %c0\n\
                store %p0, %v0, align 8\n\
                %x = load.invariant.ptr<as0> %p0, align 8\n\
                call.void @taut_fn_bump_cow_box(%p0, %c0)\n\
                ret %c0\n\
            }\n";
        let err = validate_fn_kir_soundness(
            bad_kir,
            &f,
            &[],
            &BTreeMap::new(),
            &BTreeMap::new(),
            &BTreeMap::new(),
            &BTreeMap::new(),
            &BTreeSet::new(),
            &MvsCowInfo::default(),
            &BTreeSet::new(),
            &BTreeSet::new(),
            &BTreeSet::new(),
            &BTreeSet::new(),
            &BTreeMap::new(),
            &BTreeSet::new(),
            None,
            false,
            false,
        )
        .expect_err("validator MUST reject load.invariant aliased with mutable call arg");
        assert!(err.contains("load.invariant"), "unexpected err: {}", err);
    }

    #[test]
    fn validator_rejects_uncloned_aliased_field_store() {
        let f = test_mir_fn(
            "test_rec_mvs",
            vec![("funcs".to_string(), "List[KirFunc]".to_string())],
            vec![BasicBlock {
                id: BlockId(0),
                label: "bb0".to_string(),
                params: vec![],
                insts: vec![
                    MirInst::LoadLocal {
                        dst: MirVal(0),
                        name: "funcs".to_string(),
                        ty: MirType::Any,
                        is_last_use_move: false,
                        node_id: taut_syntax::NodeId(0),
                    },
                    MirInst::ConstInt { dst: MirVal(1), val: 0 },
                    MirInst::LoadIndex {
                        dst: MirVal(2),
                        target: MirVal(0),
                        index: MirVal(1),
                        proved_in_bounds: true,
                    },
                    MirInst::StoreLocal {
                        name: "copy_f".to_string(),
                        val: MirVal(2),
                    },
                    MirInst::LoadLocal {
                        dst: MirVal(3),
                        name: "copy_f".to_string(),
                        ty: MirType::Any,
                        is_last_use_move: false,
                        node_id: taut_syntax::NodeId(0),
                    },
                    MirInst::FieldStore {
                        dst: MirVal(4),
                        target: MirVal(3),
                        field: "name".to_string(),
                        val: MirVal(1),
                    },
                ],
                term: MirTerminator::Return(Some(MirVal(1))),
            }],
        );
        let emitted: Vec<&BasicBlock> = f.blocks.iter().collect();
        let mut val_ty_names = BTreeMap::new();
        val_ty_names.insert(MirVal(2), "KirFunc".to_string());
        val_ty_names.insert(MirVal(3), "KirFunc".to_string());
        let mut val_local_origin = BTreeMap::new();
        val_local_origin.insert(MirVal(0), "funcs".to_string());
        val_local_origin.insert(MirVal(3), "copy_f".to_string());

        let bad_kir = "fn @test_rec_mvs(ptr<as0>) -> (i64) cc(c) {\n\
            entry(ptr<as0> %p0):\n\
                store %fptr, %m1, align 8\n\
                %m4 = freeze.ptr<as0> %m3\n\
                ret %m1\n\
            }\n";
        let err = validate_fn_kir_soundness(
            bad_kir,
            &f,
            &emitted,
            &BTreeMap::new(),
            &val_ty_names,
            &BTreeMap::new(),
            &val_local_origin,
            &BTreeSet::new(),
            &MvsCowInfo::default(),
            &BTreeSet::new(),
            &BTreeSet::new(),
            &BTreeSet::new(),
            &BTreeSet::new(),
            &BTreeMap::new(),
            &BTreeSet::new(),
            None,
            true,
            false,
        )
        .expect_err("validator MUST reject uncloned aliased FieldStore fail-closed");
        assert!(err.contains("Record MVS validation failed"), "unexpected err: {}", err);

        let good_kir = "fn @test_rec_mvs(ptr<as0>) -> (i64) cc(c) {\n\
            entry(ptr<as0> %p0):\n\
                %cnw = const.i64 2\n\
                %rcl = call.ptr<as0> @kova_taut_alloc_words(%cnw)\n\
                store %fptr, %m1, align 8\n\
                %m4 = freeze.ptr<as0> %rcl\n\
                ret %m1\n\
            }\n";
        validate_fn_kir_soundness(
            good_kir,
            &f,
            &emitted,
            &BTreeMap::new(),
            &val_ty_names,
            &BTreeMap::new(),
            &val_local_origin,
            &BTreeSet::new(),
            &MvsCowInfo::default(),
            &BTreeSet::new(),
            &BTreeSet::new(),
            &BTreeSet::new(),
            &BTreeSet::new(),
            &BTreeMap::new(),
            &BTreeSet::new(),
            None,
            true,
            false,
        )
        .expect("validator should accept cloned FieldStore backed by @kova_taut_alloc_words");
    }

    #[test]
    fn validator_rejects_fcmp_one_and_spurious_rc_inc_before_readonly() {
        let f = test_mir_fn("test_checks_4_5", vec![], vec![]);
        let bad_fcmp = "fn @test_checks_4_5(f64, f64) -> (i1) cc(c) {\n\
            entry(f64 %p0, f64 %p1):\n\
                %m0 = fcmp.one.i1 %p0, %p1\n\
                ret %m0\n\
            }\n";
        let err4 = validate_fn_kir_soundness(
            bad_fcmp, &f, &[], &BTreeMap::new(), &BTreeMap::new(), &BTreeMap::new(),
            &BTreeMap::new(), &BTreeSet::new(), &MvsCowInfo::default(), &BTreeSet::new(),
            &BTreeSet::new(), &BTreeSet::new(), &BTreeSet::new(), &BTreeMap::new(),
            &BTreeSet::new(), None, false, false,
        )
        .expect_err("Check 4 MUST reject bare fcmp.one");
        assert!(err4.contains("IEEE-754 validation failed"), "unexpected: {}", err4);

        let bad_rc = "fn @test_checks_4_5(ptr<as0>, i64) -> (i64) cc(c) {\n\
            entry(ptr<as0> %p0, i64 %p1):\n\
                call.void @kova_taut_rc_inc(%p0)\n\
                %m0 = call.readonly.i64 @taut_fn___m__Bytes__read_u32_le(%p0, %p1)\n\
                ret %m0\n\
            }\n";
        let err5 = validate_fn_kir_soundness(
            bad_rc, &f, &[], &BTreeMap::new(), &BTreeMap::new(), &BTreeMap::new(),
            &BTreeMap::new(), &BTreeSet::new(), &MvsCowInfo::default(), &BTreeSet::new(),
            &BTreeSet::new(), &BTreeSet::new(), &BTreeSet::new(), &BTreeMap::new(),
            &BTreeSet::new(), None, true, false,
        )
        .expect_err("Check 5 MUST reject spurious rc_inc before scalar call.readonly");
        assert!(err5.contains("RC-conservation validation failed"), "unexpected: {}", err5);
    }
}
