//! Read-Only Local Alias Detection & Tracked-Borrow Early Release (Wave 9).
//!
//! Keeps Perceus/MVS record headers unpoisoned (`hdr = 1` / `hdr = 3`) across:
//! 1. Single-block read-only local aliases `y = LoadLocal(x)` (e.g. compiler argument-spill
//!    temporaries created before evaluating later `inout` arguments for `param_is_non_escaping_ro`
//!    calls), and
//! 2. Exact SSA+slot backward liveness early release of `tracked_borrow_locals` immediately
//!    after their last live use (or at entry to a dead successor block), restoring `hdr: 10 -> 3`
//!    before subsequent container element mutations execute.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use taut_mir::{BasicBlock, BlockId, MirFunction, MirInst, MirTerminator, MirVal};

use super::analysis::flat_pod_list_words_if_enabled;
use super::drop_ir::{ExitDropLiveness, RecordDropGraph, emit_drop_managed_slot};
use super::prep::KovaProgramMeta;
use super::ssa_opt::{BlockChainPlan, ChainStep};
use super::ssa_promote::{inst_dst, visit_inst_uses, visit_term_uses};
use super::types::*;

/// Computes `(direct_slot_extract_vals, tracked_borrow_locals)` for heap records borrowed from
/// boxed container slots or parent record fields (excluding `List[FlatPod]` independent/stack
/// loads which never hold `hdr == 3` slot-owned records).
#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_tracked_borrow_locals(
    f: &MirFunction,
    sigs: &BTreeMap<String, FnSig>,
    val_ty_names: &BTreeMap<MirVal, String>,
    local_ty_names: &BTreeMap<String, String>,
    val_local_origin: &BTreeMap<MirVal, String>,
    mvs_cow: &crate::validate::MvsCowInfo,
    flat_pod_enabled: &BTreeSet<String>,
    flat_pod_boxed_loads: &BTreeSet<MirVal>,
    borrowed_flat_loads: &BTreeSet<MirVal>,
    record_drop_graph: &RecordDropGraph,
    exit_drops: &BTreeMap<String, taut_mir::perceus::MirOwnKind>,
    exit_drop_liveness: &ExitDropLiveness,
    meta: Option<&KovaProgramMeta>,
) -> (BTreeSet<MirVal>, BTreeSet<String>) {
    let direct_slot_extract_vals: BTreeSet<MirVal> = f
        .blocks
        .iter()
        .flat_map(|bb| bb.insts.iter())
        .filter_map(|inst| match inst {
            MirInst::FieldLoad { dst, .. }
                if !mvs_cow.kova_move_out_loads.contains_key(dst) =>
            {
                Some(*dst)
            }
            MirInst::LoadIndex { dst, target, .. }
                if !mvs_cow.kova_move_out_loads.contains_key(dst)
                    && !flat_pod_boxed_loads.contains(dst)
                    && !borrowed_flat_loads.contains(dst)
                    && flat_pod_list_words_if_enabled(
                        val_ty_names.get(target).map(String::as_str),
                        flat_pod_enabled,
                        meta,
                    )
                    .is_none() =>
            {
                Some(*dst)
            }
            _ => None,
        })
        .collect();
    let tracked_borrow_locals: BTreeSet<String> = exit_drops
        .iter()
        .filter_map(|(ln, k)| {
            let is_rec = match k {
                taut_mir::perceus::MirOwnKind::OwnedRecord(rn)
                    if rn != super::drop_ir::FLAT_SHELL_DROP_KEY =>
                {
                    true
                }
                taut_mir::perceus::MirOwnKind::OwnedRecord(_) => record_drop_graph
                    .is_flat_shell_record(local_ty_names.get(ln).map(String::as_str)),
                _ => false,
            };
            if !is_rec {
                return None;
            }
            let has_non_move_out_slot_store = f.blocks.iter().any(|bb| {
                bb.insts.iter().any(|inst| {
                    matches!(inst, MirInst::StoreLocal { name, val }
                        if name == ln && direct_slot_extract_vals.contains(val))
                })
            });
            if !has_non_move_out_slot_store {
                return None;
            }
            let has_live_exit = f.blocks.iter().any(|bb| {
                matches!(bb.term, MirTerminator::Return(_)) && exit_drop_liveness.is_live_at(bb.id, ln)
            });
            let has_live_overwrite = f.blocks.iter().any(|bb| {
                bb.insts.iter().enumerate().any(|(ii, inst)| {
                    matches!(inst, MirInst::StoreLocal { name, .. } if name == ln)
                        && exit_drop_liveness.overwrite_may_be_live(bb.id, ii)
                })
            });
            let has_rec_mut = f.blocks.iter().any(|bb| {
                bb.insts.iter().any(|inst| match inst {
                    MirInst::MethodCall {
                        dst,
                        receiver,
                        method,
                        args,
                        inout_slot,
                        inout_field,
                        ..
                    } => {
                        let mut hit = inout_slot.as_deref() == Some(ln.as_str())
                            || inout_field.as_ref().is_some_and(|(s, _)| s == ln);
                        if !hit {
                            for_each_method_extra_inout_local(
                                f,
                                *dst,
                                *receiver,
                                method,
                                args,
                                sigs,
                                val_ty_names,
                                val_local_origin,
                                |_, s| {
                                    if s == ln.as_str() {
                                        hit = true;
                                    }
                                },
                            );
                        }
                        hit
                    }
                    MirInst::Call { dst, .. } => f
                        .call_inout_writebacks
                        .get(dst)
                        .is_some_and(|ps| ps.iter().any(|(_, s)| s == ln)),
                    MirInst::FieldStore { target, .. } => {
                        val_local_origin.get(target).map(String::as_str) == Some(ln.as_str())
                    }
                    _ => false,
                })
            });
            (has_live_exit || has_live_overwrite || has_rec_mut).then(|| ln.clone())
        })
        .collect();
    (direct_slot_extract_vals, tracked_borrow_locals)
}

/// Identifies single-block read-only local aliases `y = LoadLocal(x)` where:
/// - `y` has a single `StoreLocal(y, v)` in `def_bb` storing `v = LoadLocal(x)` (`x != y`,
///   defined earlier in the same `def_bb`, `val_live_local_copy.contains(v)`),
/// - `y` is non-param, non-escaping, non-`__mir_rmw_*`, and `!may_me.contains(y)`,
/// - every `LoadLocal(y)` and every transitively derived projection stays inside `def_bb`
///   at `ii > def_ii` (never crossing block boundaries or terminators), and
/// - `x` is untouched (no store, load, mutation, `inout` writeback, or value use rooted at `x`)
///   throughout `(load_x_ii + 1)..=max_use` (excluding `def_ii` itself).
#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_ro_local_aliases(
    f: &MirFunction,
    escaping_locals: &BTreeSet<String>,
    may_me: &BTreeSet<String>,
    val_local_origin: &BTreeMap<MirVal, String>,
    val_live_local_copy: &BTreeSet<MirVal>,
    sigs: &BTreeMap<String, FnSig>,
    val_ty_names: &BTreeMap<MirVal, String>,
) -> BTreeSet<String> {
    let mut res = BTreeSet::new();
    let param_names: BTreeSet<&str> = f.params.iter().map(|(n, _)| n.as_str()).collect();
    let mut load_def: BTreeMap<MirVal, (BlockId, usize, &str)> = BTreeMap::new();
    let mut stores_by_local: BTreeMap<&str, Vec<(BlockId, usize, MirVal)>> = BTreeMap::new();
    let mut loads_by_local: BTreeMap<&str, Vec<(BlockId, usize, MirVal)>> = BTreeMap::new();
    let mut blk_by_id: BTreeMap<BlockId, &BasicBlock> = BTreeMap::new();
    let mut val_in_term: BTreeSet<MirVal> = BTreeSet::new();
    let mut val_use_bb: BTreeMap<MirVal, Option<BlockId>> = BTreeMap::new();
    for bb in &f.blocks {
        blk_by_id.insert(bb.id, bb);
        visit_term_uses(&bb.term, |u| {
            val_in_term.insert(u);
        });
        for (ii, inst) in bb.insts.iter().enumerate() {
            visit_inst_uses(inst, |u| {
                val_use_bb
                    .entry(u)
                    .and_modify(|slot| {
                        if *slot != Some(bb.id) {
                            *slot = None;
                        }
                    })
                    .or_insert(Some(bb.id));
            });
            match inst {
                MirInst::LoadLocal { dst, name, .. } => {
                    load_def.insert(*dst, (bb.id, ii, name.as_str()));
                    loads_by_local
                        .entry(name.as_str())
                        .or_default()
                        .push((bb.id, ii, *dst));
                }
                MirInst::StoreLocal { name, val } => {
                    stores_by_local
                        .entry(name.as_str())
                        .or_default()
                        .push((bb.id, ii, *val));
                }
                _ => {}
            }
        }
    }
    for (&y, stores) in &stores_by_local {
        if stores.len() != 1
            || param_names.contains(y)
            || y.starts_with("__mir_rmw_")
            || escaping_locals.contains(y)
            || may_me.contains(y)
        {
            continue;
        }
        let (def_bb, def_ii, v) = stores[0];
        let Some(&(load_bb, load_x_ii, x)) = load_def.get(&v) else {
            continue;
        };
        if load_bb != def_bb
            || load_x_ii >= def_ii
            || x == y
            || escaping_locals.contains(x)
            || !val_live_local_copy.contains(&v)
        {
            continue;
        }
        let Some(loads) = loads_by_local.get(y) else {
            continue;
        };
        if loads.is_empty() || !loads.iter().all(|&(b, u, _)| b == def_bb && u > def_ii) {
            continue;
        }
        let bb = blk_by_id[&def_bb];
        let mut y_vals: BTreeSet<MirVal> = loads.iter().map(|&(_, _, d)| d).collect();
        let mut ch = true;
        while ch {
            ch = false;
            for inst in &bb.insts {
                match inst {
                    MirInst::FieldLoad { dst, target, .. }
                    | MirInst::TupleLoad { dst, target, .. }
                    | MirInst::EnumFieldLoad { dst, target, .. }
                    | MirInst::LoadIndex { dst, target, .. }
                        if y_vals.contains(target) && y_vals.insert(*dst) =>
                    {
                        ch = true;
                    }
                    _ => {}
                }
            }
        }
        let escapes_bb = y_vals.iter().any(|u| {
            val_in_term.contains(u)
                || val_use_bb
                    .get(u)
                    .is_some_and(|only_bb| *only_bb != Some(def_bb))
        });
        if escapes_bb {
            continue;
        }
        let mut max_use = def_ii;
        for (ii, inst) in bb.insts.iter().enumerate() {
            let mut touches_y = inst_dst(inst).is_some_and(|d| y_vals.contains(&d));
            if !touches_y {
                visit_inst_uses(inst, |u| {
                    if y_vals.contains(&u) {
                        touches_y = true;
                    }
                });
            }
            if touches_y && ii > max_use {
                max_use = ii;
            }
        }
        let mut x_touched = false;
        for (ii, inst) in bb.insts.iter().enumerate() {
            if ii <= load_x_ii || ii > max_use || ii == def_ii {
                continue;
            }
            match inst {
                MirInst::StoreLocal { name, .. } | MirInst::LoadLocal { name, .. }
                    if name == x =>
                {
                    x_touched = true;
                }
                MirInst::StoreIndex { target, .. } if target == x => {
                    x_touched = true;
                }
                MirInst::Call { dst, .. } => {
                    if f.call_inout_writebacks
                        .get(dst)
                        .is_some_and(|ps| ps.iter().any(|(_, s)| s == x))
                    {
                        x_touched = true;
                    }
                }
                MirInst::MethodCall {
                    dst,
                    receiver,
                    method,
                    args,
                    inout_slot,
                    inout_field,
                    ..
                } => {
                    if inout_slot.as_deref() == Some(x)
                        || inout_field.as_ref().is_some_and(|(s, _)| s == x)
                        || f.call_inout_writebacks
                            .get(dst)
                            .is_some_and(|ps| ps.iter().any(|(_, s)| s == x))
                    {
                        x_touched = true;
                    }
                    if !x_touched {
                        for_each_method_extra_inout_local(
                            f,
                            *dst,
                            *receiver,
                            method,
                            args,
                            sigs,
                            val_ty_names,
                            val_local_origin,
                            |_, s| {
                                if s == x {
                                    x_touched = true;
                                }
                            },
                        );
                    }
                }
                _ => {}
            }
            if !x_touched {
                visit_inst_uses(inst, |u| {
                    if val_local_origin.get(&u).map(String::as_str) == Some(x) {
                        x_touched = true;
                    }
                });
            }
            if x_touched {
                break;
            }
        }
        if !x_touched {
            res.insert(y.to_string());
        }
    }
    res
}

/// Early-release points for `tracked_borrow_locals`: releases and zeroes a tracked-borrow
/// local slot immediately after its last live use (or at entry to a dead successor block) so
/// the borrowed slot record restores `hdr = 3` before subsequent container mutations run.
#[derive(Default)]
pub(crate) struct TrackedBorrowReleasePlan {
    pub(crate) after_inst: BTreeMap<(BlockId, usize), Vec<String>>,
    pub(crate) at_block_entry: BTreeMap<BlockId, Vec<String>>,
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_tracked_borrow_early_releases(
    f: &MirFunction,
    chain_plan: &BlockChainPlan,
    sigs: &BTreeMap<String, FnSig>,
    val_tys: &BTreeMap<MirVal, KirScalar>,
    val_ty_names: &BTreeMap<MirVal, String>,
    val_local_origin: &BTreeMap<MirVal, String>,
    tracked_borrow_locals: &BTreeSet<String>,
    exit_drops: &BTreeMap<String, taut_mir::perceus::MirOwnKind>,
    exit_drop_liveness: &ExitDropLiveness,
    dead_move_zero_sites: &BTreeSet<MirVal>,
    mvs_cow: &crate::validate::MvsCowInfo,
    escaping_locals: &BTreeSet<String>,
    inout_param_map: &BTreeMap<String, usize>,
    slot_regs: &BTreeMap<String, (String, KirScalar)>,
    uses_taut_rt: bool,
) -> TrackedBorrowReleasePlan {
    let mut plan = TrackedBorrowReleasePlan::default();
    if !uses_taut_rt || tracked_borrow_locals.is_empty() || !mvs_cow.fn_has_mutation {
        return plan;
    }
    let mut block_step_ids: BTreeSet<BlockId> = BTreeSet::new();
    for ch in &chain_plan.chains {
        for step in &ch.steps {
            if let ChainStep::Block(bid) = step {
                block_step_ids.insert(*bid);
            }
        }
    }
    let n_blks = f.blocks.len();
    let mut bid_to_pos: BTreeMap<BlockId, usize> = BTreeMap::new();
    for (bi, bb) in f.blocks.iter().enumerate() {
        bid_to_pos.insert(bb.id, bi);
    }
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n_blks];
    for (bi, bb) in f.blocks.iter().enumerate() {
        match &bb.term {
            MirTerminator::Jump { target, .. } => {
                if let Some(&ti) = bid_to_pos.get(target) {
                    preds[ti].push(bi);
                }
            }
            MirTerminator::Branch {
                then_bb, else_bb, ..
            } => {
                if let Some(&ti) = bid_to_pos.get(then_bb) {
                    preds[ti].push(bi);
                }
                if let Some(&ti) = bid_to_pos.get(else_bb) {
                    preds[ti].push(bi);
                }
            }
            _ => {}
        }
    }

    let inst_reads_local = |inst: &MirInst, lname: &str| -> bool {
        match inst {
            MirInst::LoadLocal { name, .. } => name == lname,
            MirInst::StoreIndex { target, .. } => target == lname,
            MirInst::Call { dst, .. } => f
                .call_inout_writebacks
                .get(dst)
                .is_some_and(|ps| ps.iter().any(|(_, s)| s == lname)),
            MirInst::MethodCall {
                dst,
                receiver,
                method,
                args,
                inout_slot,
                inout_field,
                ..
            } => {
                let mut hit = inout_slot.as_deref() == Some(lname)
                    || inout_field.as_ref().is_some_and(|(s, _)| s == lname)
                    || f.call_inout_writebacks
                        .get(dst)
                        .is_some_and(|ps| ps.iter().any(|(_, s)| s == lname));
                if !hit {
                    for_each_method_extra_inout_local(
                        f,
                        *dst,
                        *receiver,
                        method,
                        args,
                        sigs,
                        val_ty_names,
                        val_local_origin,
                        |_, s| {
                            if s == lname {
                                hit = true;
                            }
                        },
                    );
                }
                hit
            }
            _ => false,
        }
    };

    for ln in tracked_borrow_locals {
        if !exit_drops.contains_key(ln)
            || !slot_regs.contains_key(ln)
            || escaping_locals.contains(ln)
            || inout_param_map.contains_key(ln)
        {
            continue;
        }
        let mut aliased_locals: BTreeSet<String> = BTreeSet::new();
        aliased_locals.insert(ln.clone());
        let mut tracked_vals: BTreeSet<MirVal> = BTreeSet::new();
        let mut ch = true;
        while ch {
            ch = false;
            for bb in &f.blocks {
                for inst in &bb.insts {
                    match inst {
                        MirInst::LoadLocal { dst, name, .. } => {
                            if aliased_locals.contains(name) && tracked_vals.insert(*dst) {
                                ch = true;
                            }
                        }
                        MirInst::FieldLoad { dst, target, .. }
                        | MirInst::TupleLoad { dst, target, .. }
                        | MirInst::EnumFieldLoad { dst, target, .. }
                        | MirInst::LoadIndex { dst, target, .. } => {
                            if tracked_vals.contains(target)
                                && val_tys.get(dst).copied() == Some(KirScalar::Ptr)
                                && tracked_vals.insert(*dst)
                            {
                                ch = true;
                            }
                        }
                        MirInst::FieldStore { dst, target, .. } => {
                            if tracked_vals.contains(target) && tracked_vals.insert(*dst) {
                                ch = true;
                            }
                        }
                        MirInst::Call {
                            dst, callee, args, ..
                        } => {
                            if !sigs.contains_key(callee)
                                && val_tys.get(dst).copied() == Some(KirScalar::Ptr)
                                && args.iter().any(|a| tracked_vals.contains(a))
                                && tracked_vals.insert(*dst)
                            {
                                ch = true;
                            }
                        }
                        MirInst::MethodCall {
                            dst,
                            receiver,
                            method,
                            args,
                            ..
                        } => {
                            if val_tys.get(dst).copied() == Some(KirScalar::Ptr)
                                && (tracked_vals.contains(receiver)
                                    || args.iter().any(|a| tracked_vals.contains(a)))
                                && resolve_method_sig(
                                    sigs,
                                    val_ty_names.get(receiver).map(String::as_str),
                                    method,
                                )
                                .is_none()
                                && tracked_vals.insert(*dst)
                            {
                                ch = true;
                            }
                        }
                        MirInst::CastInt { dst, operand, .. } => {
                            if tracked_vals.contains(operand)
                                && val_tys.get(dst).copied() == Some(KirScalar::Ptr)
                                && tracked_vals.insert(*dst)
                            {
                                ch = true;
                            }
                        }
                        MirInst::StoreLocal { name, val } => {
                            if name != ln
                                && tracked_vals.contains(val)
                                && (mvs_cow.param_borrowed_ro_locals.contains(name)
                                    || mvs_cow.dead_ro_rec_locals.contains(name)
                                    || tracked_borrow_locals.contains(name))
                                && aliased_locals.insert(name.clone())
                            {
                                ch = true;
                            }
                        }
                        _ => {}
                    }
                }
                let mut prop_edge = |target: BlockId, args: &[MirVal]| {
                    if let Some(&ti) = bid_to_pos.get(&target) {
                        for (a, bp) in args.iter().zip(&f.blocks[ti].params) {
                            if tracked_vals.contains(a) && tracked_vals.insert(bp.val) {
                                ch = true;
                            }
                        }
                    }
                };
                match &bb.term {
                    MirTerminator::Jump { target, args } => prop_edge(*target, args),
                    MirTerminator::Branch {
                        then_bb,
                        then_args,
                        else_bb,
                        else_args,
                        ..
                    } => {
                        prop_edge(*then_bb, then_args);
                        prop_edge(*else_bb, else_args);
                    }
                    _ => {}
                }
            }
        }
        // Fail closed if any block touching `ln`, `aliased_locals`, or `tracked_vals` was
        // absorbed out of `ChainStep::Block` (e.g., into a `SelectDiamond`).
        let mut touches_non_block = false;
        for bb in &f.blocks {
            if block_step_ids.contains(&bb.id) {
                continue;
            }
            let mut hit = bb.params.iter().any(|p| tracked_vals.contains(&p.val));
            if !hit {
                visit_term_uses(&bb.term, |u| {
                    if tracked_vals.contains(&u) {
                        hit = true;
                    }
                });
            }
            if !hit {
                for inst in &bb.insts {
                    if inst_dst(inst).is_some_and(|d| tracked_vals.contains(&d)) {
                        hit = true;
                        break;
                    }
                    if let MirInst::StoreLocal { name, .. } = inst
                        && aliased_locals.contains(name)
                    {
                        hit = true;
                        break;
                    }
                    if aliased_locals.iter().any(|an| inst_reads_local(inst, an)) {
                        hit = true;
                        break;
                    }
                    visit_inst_uses(inst, |u| {
                        if tracked_vals.contains(&u) {
                            hit = true;
                        }
                    });
                    if hit {
                        break;
                    }
                }
            }
            if hit {
                touches_non_block = true;
                break;
            }
        }
        if touches_non_block {
            continue;
        }

        let mut local_bit: BTreeMap<&str, usize> = BTreeMap::new();
        for an in &aliased_locals {
            let idx = local_bit.len();
            local_bit.insert(an.as_str(), idx);
        }
        let mut val_bit: BTreeMap<MirVal, usize> = BTreeMap::new();
        for &v in &tracked_vals {
            let idx = local_bit.len() + val_bit.len();
            val_bit.insert(v, idx);
        }
        let n_bits = local_bit.len() + val_bit.len();
        let words = (n_bits + 63) / 64;
        let set_b = |bs: &mut [u64], idx: usize| bs[idx >> 6] |= 1u64 << (idx & 63);
        let clr_b = |bs: &mut [u64], idx: usize| bs[idx >> 6] &= !(1u64 << (idx & 63));
        let tst_b = |bs: &[u64], idx: usize| (bs[idx >> 6] & (1u64 << (idx & 63))) != 0;
        let any_b = |bs: &[u64]| bs.iter().any(|&w| w != 0);

        let step_inst_bwd = |cur: &mut [u64], inst: &MirInst| {
            if let Some(d) = inst_dst(inst)
                && let Some(&vb) = val_bit.get(&d)
            {
                clr_b(cur, vb);
            }
            if let MirInst::StoreLocal { name, .. } = inst
                && let Some(&lb) = local_bit.get(name.as_str())
            {
                clr_b(cur, lb);
            }
            visit_inst_uses(inst, |u| {
                if let Some(&vb) = val_bit.get(&u) {
                    set_b(cur, vb);
                }
            });
            for (&an, &lb) in &local_bit {
                if inst_reads_local(inst, an) {
                    set_b(cur, lb);
                }
            }
        };

        let mut live_in_before: Vec<Vec<u64>> = vec![vec![0u64; words]; n_blks];
        let mut live_in_after: Vec<Vec<u64>> = vec![vec![0u64; words]; n_blks];
        let mut live_out: Vec<Vec<u64>> = vec![vec![0u64; words]; n_blks];
        let mut changed = true;
        while changed {
            changed = false;
            for bi in (0..n_blks).rev() {
                let bb = &f.blocks[bi];
                let mut cur = vec![0u64; words];
                let merge_succ = |cur: &mut [u64], target: BlockId, args: &[MirVal]| {
                    if let Some(&ti) = bid_to_pos.get(&target) {
                        for w in 0..words {
                            cur[w] |= live_in_after[ti][w];
                        }
                        for (a, bp) in args.iter().zip(&f.blocks[ti].params) {
                            if let Some(&pb) = val_bit.get(&bp.val)
                                && tst_b(&live_in_before[ti], pb)
                                && let Some(&ab) = val_bit.get(a)
                            {
                                set_b(cur, ab);
                            }
                        }
                    }
                };
                match &bb.term {
                    MirTerminator::Return(Some(rv)) => {
                        if let Some(&vb) = val_bit.get(rv) {
                            set_b(&mut cur, vb);
                        }
                    }
                    MirTerminator::Jump { target, args } => merge_succ(&mut cur, *target, args),
                    MirTerminator::Branch {
                        cond,
                        then_bb,
                        then_args,
                        else_bb,
                        else_args,
                    } => {
                        if let Some(&vb) = val_bit.get(cond) {
                            set_b(&mut cur, vb);
                        }
                        merge_succ(&mut cur, *then_bb, then_args);
                        merge_succ(&mut cur, *else_bb, else_args);
                    }
                    _ => {}
                }
                if cur != live_out[bi] {
                    live_out[bi] = cur.clone();
                    changed = true;
                }
                for inst in bb.insts.iter().rev() {
                    step_inst_bwd(&mut cur, inst);
                }
                if cur != live_in_before[bi] {
                    live_in_before[bi] = cur.clone();
                    changed = true;
                }
                for bp in &bb.params {
                    if let Some(&pb) = val_bit.get(&bp.val) {
                        clr_b(&mut cur, pb);
                    }
                }
                if cur != live_in_after[bi] {
                    live_in_after[bi] = cur;
                    changed = true;
                }
            }
        }

        for (bi, bb) in f.blocks.iter().enumerate() {
            if !block_step_ids.contains(&bb.id) {
                continue;
            }
            if bi > 0
                && !any_b(&live_in_before[bi])
                && preds[bi].iter().any(|&pi| {
                    any_b(&live_out[pi]) && exit_drop_liveness.is_live_at(f.blocks[pi].id, ln)
                })
            {
                plan.at_block_entry.entry(bb.id).or_default().push(ln.clone());
            }
            let mut cur = live_out[bi].clone();
            for (ii, inst) in bb.insts.iter().enumerate().rev() {
                let alive_after = any_b(&cur);
                step_inst_bwd(&mut cur, inst);
                let alive_before = any_b(&cur);
                if !alive_after && alive_before {
                    let already_zeroed = matches!(
                        inst,
                        MirInst::LoadLocal { dst, name, .. }
                            if name == ln && dead_move_zero_sites.contains(dst)
                    );
                    if !already_zeroed {
                        plan.after_inst
                            .entry((bb.id, ii))
                            .or_default()
                            .push(ln.clone());
                    }
                }
            }
        }
    }
    plan
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_early_release_tracked_borrows(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    extern_decls: &mut BTreeMap<String, String>,
    needed_rec_drop_helpers: &mut BTreeSet<String>,
    record_drop_graph: &RecordDropGraph,
    slot_regs: &BTreeMap<String, (String, KirScalar)>,
    local_ty_names: &BTreeMap<String, String>,
    flat_pod_enabled: &BTreeSet<String>,
    exit_drops: &BTreeMap<String, taut_mir::perceus::MirOwnKind>,
    locals: &[String],
) {
    for ln in locals {
        if let (Some(drop_kind), Some((sreg, _))) = (exit_drops.get(ln), slot_regs.get(ln)) {
            emit_drop_managed_slot(
                body_out,
                next_tmp,
                used_bcast,
                extern_decls,
                needed_rec_drop_helpers,
                record_drop_graph,
                sreg,
                local_ty_names.get(ln).map(String::as_str),
                flat_pod_enabled,
                drop_kind,
                None,
            );
            let zr = next_tmp("tbrz");
            let _ = writeln!(
                body_out,
                "    {} = const.i64 0\n    store {}, {}, align 8",
                zr, sreg, zr
            );
        }
    }
}
