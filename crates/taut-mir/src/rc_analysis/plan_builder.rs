//! Core `MirRcPlan` Builder (`analyze_mir_rc_plan`).
//!
//! Orchestrates slot classification, SSA value ownership classification, owning sink collection,
//! borrow-across-mutation promotion, lexical `DropLocal` auditing, `FreshOwned` move/drop/spill
//! scheduling, Zero-COW slot move-outs, and spilled frontier drops over Typed SSA MIR.

use super::borrow_passes::{
    audit_drop_locals, build_borrowed_children_map, promote_borrows_live_across_slot_mutation,
};
use super::cfg::visit_inst_uses;
use super::move_and_drop::{
    compute_slot_move_outs_and_frontier_drops, schedule_fresh_owned_moves_and_drops,
};
use super::plan_verify::verify_mir_rc_plan;
use super::stack_promote::compute_stack_promoted_and_immortal_slots;
use super::{ConsumeSite, MirRcConfig, MirRcHooks, MirRcPlan, SlotOwnership, ValOwnership};
use crate::verify::MirVerifyError;
use crate::{MirFunction, MirInst, MirTerminator, MirVal};
use std::collections::{BTreeMap, BTreeSet};

/// Finalizes `plan` by unconditionally verifying all 9 Perceus RC invariants across debug, test,
/// and release builds (fail-closed).
pub(crate) fn finalize_verified_rc_plan(
    mfn: &MirFunction,
    reachable: &[usize],
    plan: MirRcPlan,
) -> Result<MirRcPlan, Vec<MirVerifyError>> {
    verify_mir_rc_plan(mfn, reachable, &plan)?;
    Ok(plan)
}

/// Computes the canonical `MirRcPlan` for `mfn` over `reachable` blocks, unconditionally
/// verifying all 9 Perceus ownership, borrow-across-mutation, lexical `DropLocal`, move-out,
/// moving tuple/enum load, and frontier-drop invariants in both debug and release builds.
pub fn analyze_mir_rc_plan(
    mfn: &MirFunction,
    reachable: &[usize],
    hooks: &dyn MirRcHooks,
    config: MirRcConfig<'_>,
) -> Result<MirRcPlan, Vec<MirVerifyError>> {
    let fn_returns_rc = hooks.fn_returns_rc();

    // 1. Collect all local slots & detect mutated params / address-taken slots.
    let mut all_locals: BTreeSet<String> = mfn.local_types.keys().cloned().collect();
    let mut param_names: BTreeSet<String> = BTreeSet::new();
    let mut inout_param_names: BTreeSet<String> = BTreeSet::new();
    for (pname, is_inout) in &config.params {
        all_locals.insert(pname.clone());
        param_names.insert(pname.clone());
        if *is_inout {
            inout_param_names.insert(pname.clone());
        }
    }
    let mut mutated_slots: BTreeSet<String> = BTreeSet::new();
    let mut addr_taken_slots: BTreeSet<String> = BTreeSet::new();
    for &bi in reachable {
        for inst in &mfn.blocks[bi].insts {
            match inst {
                MirInst::LoadLocal { name, .. } | MirInst::DropLocal { name } => {
                    all_locals.insert(name.clone());
                }
                MirInst::StoreLocal { name, .. } => {
                    all_locals.insert(name.clone());
                    mutated_slots.insert(name.clone());
                }
                MirInst::StoreIndex { target, .. } => {
                    all_locals.insert(target.clone());
                    mutated_slots.insert(target.clone());
                }
                MirInst::AddrOfLocal { name, .. } => {
                    all_locals.insert(name.clone());
                    addr_taken_slots.insert(name.clone());
                }
                MirInst::MethodCall {
                    inout_slot,
                    inout_field,
                    ..
                } => {
                    if let Some(s) = inout_slot {
                        all_locals.insert(s.clone());
                        mutated_slots.insert(s.clone());
                    }
                    if let Some((s, _)) = inout_field {
                        all_locals.insert(s.clone());
                        mutated_slots.insert(s.clone());
                    }
                }
                _ => {}
            }
        }
    }
    for (_, wbs) in &mfn.call_inout_writebacks {
        for (_, s) in wbs {
            all_locals.insert(s.clone());
            mutated_slots.insert(s.clone());
        }
    }

    // 2. Classify every local slot.
    let mut slot_ownership: BTreeMap<String, SlotOwnership> = BTreeMap::new();
    let mut exit_drop_slots: Vec<String> = Vec::new();
    for sname in &all_locals {
        let is_rc = hooks.is_slot_rc(sname);
        let is_stack_arr = hooks.is_slot_fixed_array(sname);
        let own = if inout_param_names.contains(sname) {
            SlotOwnership::InoutParam { is_rc }
        } else if is_stack_arr {
            SlotOwnership::StackArray
        } else if hooks.is_stack_promoted_local(sname) {
            SlotOwnership::Scalar
        } else if mfn.async_frame_vars.contains(sname) {
            SlotOwnership::AsyncFrameVar { is_rc }
        } else if !is_rc {
            SlotOwnership::Scalar
        } else if param_names.contains(sname) {
            if mutated_slots.contains(sname) {
                exit_drop_slots.push(sname.clone());
                SlotOwnership::OwnedRc {
                    init_from_param: true,
                }
            } else {
                SlotOwnership::BorrowedParamRc
            }
        } else {
            exit_drop_slots.push(sname.clone());
            SlotOwnership::OwnedRc {
                init_from_param: false,
            }
        };
        slot_ownership.insert(sname.clone(), own);
    }

    // 3. Classify every SSA `MirVal` ownership and defining position.
    let mut val_ownership: BTreeMap<MirVal, ValOwnership> = BTreeMap::new();
    let mut val_def_pos: BTreeMap<MirVal, (u32, Option<usize>)> = BTreeMap::new();
    for &bi in reachable {
        let bb = &mfn.blocks[bi];
        for bp in &bb.params {
            let own = if hooks.is_val_rc(bp.val) {
                ValOwnership::FreshOwned
            } else {
                ValOwnership::NonRc
            };
            val_ownership.insert(bp.val, own);
            val_def_pos.insert(bp.val, (bb.id.0, None));
        }
        for (ii, inst) in bb.insts.iter().enumerate() {
            if let Some((dst, _)) = crate::verify::inst_def(inst) {
                val_def_pos.insert(dst, (bb.id.0, Some(ii)));
                let own = if hooks.is_elided_heap_val(dst) {
                    ValOwnership::NonRc
                } else {
                    match inst {
                        MirInst::ConstText { .. } => ValOwnership::Immortal,
                        MirInst::ConstInt { .. }
                        | MirInst::ConstFloat { .. }
                        | MirInst::ConstBool { .. }
                        | MirInst::ConstCStr { .. }
                        | MirInst::ConstUnit { .. }
                        | MirInst::EnumTagEq { .. }
                        | MirInst::CastInt { .. }
                        | MirInst::AddrOfLocal { .. }
                        | MirInst::MemLoad { .. } => ValOwnership::NonRc,
                        MirInst::AllocEnum {
                            enum_name,
                            variant,
                            fields,
                            ..
                        } => {
                            if fields.is_empty() && hooks.is_immortal_unit_enum(enum_name, variant) {
                                ValOwnership::Immortal
                            } else {
                                ValOwnership::FreshOwned
                            }
                        }
                        MirInst::AllocList { dst: ldst, elems } => {
                            if hooks.is_const_rodata_list(*ldst, elems)
                                || hooks.is_val_fixed_array(*ldst)
                            {
                                ValOwnership::Immortal
                            } else {
                                ValOwnership::FreshOwned
                            }
                        }
                        MirInst::AllocRecord { .. }
                        | MirInst::AllocTuple { .. }
                        | MirInst::FieldStore { .. } => ValOwnership::FreshOwned,
                        MirInst::BinOp { op, .. } => {
                            if op == "Concat" {
                                ValOwnership::FreshOwned
                            } else {
                                ValOwnership::NonRc
                            }
                        }
                        MirInst::UnaryOp { op, .. } => {
                            if op == "Copy" && hooks.is_val_rc(dst) {
                                ValOwnership::Borrowed
                            } else if hooks.is_val_rc(dst) {
                                ValOwnership::FreshOwned
                            } else {
                                ValOwnership::NonRc
                            }
                        }
                        MirInst::LoadLocal { name, .. } => {
                            if hooks.is_stack_promoted_local(name) {
                                ValOwnership::NonRc
                            } else if hooks.is_val_rc(dst) {
                                ValOwnership::Borrowed
                            } else {
                                ValOwnership::NonRc
                            }
                        }
                        MirInst::FieldLoad { target, .. } => {
                            if (hooks.is_rmw_move_out_load(dst) && hooks.is_val_rc(dst))
                                || hooks.is_fresh_field_load(dst, *target)
                            {
                                ValOwnership::FreshOwned
                            } else if hooks.is_val_rc(dst) {
                                ValOwnership::Borrowed
                            } else {
                                ValOwnership::NonRc
                            }
                        }
                        MirInst::LoadIndex { target, index, .. } => {
                            if (hooks.is_rmw_move_out_load(dst) && hooks.is_val_rc(dst))
                                || hooks.is_fresh_index_load(dst, *target, *index)
                            {
                                ValOwnership::FreshOwned
                            } else if hooks.is_val_rc(dst) {
                                ValOwnership::Borrowed
                            } else {
                                ValOwnership::NonRc
                            }
                        }
                        MirInst::TupleLoad { .. } | MirInst::EnumFieldLoad { .. } => {
                            if hooks.is_val_rc(dst) {
                                ValOwnership::Borrowed
                            } else {
                                ValOwnership::NonRc
                            }
                        }
                        MirInst::Call { callee, args, .. } => {
                            if callee == "rc_freeze_immortal" {
                                if hooks.is_val_rc(dst) {
                                    ValOwnership::Immortal
                                } else {
                                    ValOwnership::NonRc
                                }
                            } else if hooks.call_returns_fresh_rc(callee, args.len(), dst) {
                                ValOwnership::FreshOwned
                            } else if callee == "__closure_get" || callee == "__taut_async_slot_get" {
                                if hooks.is_val_rc(dst) {
                                    ValOwnership::Borrowed
                                } else {
                                    ValOwnership::NonRc
                                }
                            } else {
                                ValOwnership::NonRc
                            }
                        }
                        MirInst::MethodCall { .. } => {
                            if hooks.is_val_rc(dst) {
                                ValOwnership::FreshOwned
                            } else {
                                ValOwnership::NonRc
                            }
                        }
                        _ => ValOwnership::NonRc,
                    }
                };
                val_ownership.insert(dst, own);
            }
        }
    }

    // Fail-closed invariant: any value stored into an owned RC cell that wasn't already
    // classified `FreshOwned`/`Immortal`/`Borrowed` MUST be retained (`Borrowed`).
    for &bi in reachable {
        for inst in &mfn.blocks[bi].insts {
            if let MirInst::StoreLocal { name, val } = inst
                && slot_ownership
                    .get(name)
                    .is_some_and(|o| o.is_owned_rc_cell())
                && !hooks.is_val_fixed_array(*val)
                && val_ownership.get(val).copied().unwrap_or(ValOwnership::NonRc)
                    == ValOwnership::NonRc
            {
                val_ownership.insert(*val, ValOwnership::Borrowed);
            }
        }
    }

    let id_to_bb: BTreeMap<u32, usize> = mfn
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id.0, i))
        .collect();

    // 3b. Optional stack-pinned POD promotion & immortal-only slot downgrade.
    let stack_promoted_vals = if config.enable_stack_promotion {
        compute_stack_promoted_and_immortal_slots(
            mfn,
            reachable,
            &id_to_bb,
            hooks,
            &config,
            &addr_taken_slots,
            &mut slot_ownership,
            &mut val_ownership,
            &mut exit_drop_slots,
        )
    } else {
        BTreeSet::new()
    };

    // 3c. Moving `TupleLoad` destructuring (`DEF-211` Gap A): promote distinct-index RC
    // `TupleLoad`s out of non-escaping same-block `FreshOwned` tuples to `FreshOwned` via
    // runtime-uniqueness-checked `taut_rc_take_slot(target, index, 1)`.
    let moving_tuple_loads = compute_moving_tuple_loads(
        mfn,
        reachable,
        hooks,
        &val_def_pos,
        &stack_promoted_vals,
        &mut val_ownership,
    );

    // 4. Collect ALL uses & owning sink sites for every `MirVal`.
    let mut all_uses: BTreeMap<MirVal, Vec<(u32, Option<usize>)>> = BTreeMap::new();
    let mut owning_sinks: BTreeMap<MirVal, Vec<(u32, Option<usize>, ConsumeSite)>> =
        BTreeMap::new();

    for &bi in reachable {
        let bb = &mfn.blocks[bi];
        let bid = bb.id.0;
        for (ii, inst) in bb.insts.iter().enumerate() {
            match inst {
                MirInst::Call {
                    dst, callee, args, ..
                } if mfn.call_inout_writebacks.contains_key(dst) => {
                    let wbs = &mfn.call_inout_writebacks[dst];
                    for (ai, &u) in args.iter().enumerate() {
                        let is_slot_backed_inout = hooks.call_arg_is_slot_backed_inout(callee, ai)
                            && wbs.iter().any(|(pi, _)| *pi == ai);
                        if !is_slot_backed_inout {
                            all_uses.entry(u).or_default().push((bid, Some(ii)));
                        }
                    }
                }
                MirInst::MethodCall {
                    dst,
                    receiver,
                    args,
                    ..
                } if mfn.call_inout_writebacks.contains_key(dst) => {
                    all_uses.entry(*receiver).or_default().push((bid, Some(ii)));
                    let wbs = &mfn.call_inout_writebacks[dst];
                    for (ai, &u) in args.iter().enumerate() {
                        let is_slot_backed_inout = wbs.iter().any(|(pi, _)| *pi == ai + 1);
                        if !is_slot_backed_inout {
                            all_uses.entry(u).or_default().push((bid, Some(ii)));
                        }
                    }
                }
                _ => {
                    visit_inst_uses(inst, |u| {
                        all_uses.entry(u).or_default().push((bid, Some(ii)));
                    });
                }
            }
            match inst {
                MirInst::StoreLocal { name, val } => {
                    if slot_ownership
                        .get(name)
                        .is_some_and(|o| o.is_owned_rc_cell())
                        && hooks.is_val_rc(*val)
                    {
                        owning_sinks.entry(*val).or_default().push((
                            bid,
                            Some(ii),
                            ConsumeSite::Inst(bid, ii, 0),
                        ));
                    }
                }
                MirInst::AllocRecord { record, fields, .. } => {
                    for (fi, (fname, fv)) in fields.iter().enumerate() {
                        if hooks.alloc_record_field_is_rc(record, fname) {
                            owning_sinks.entry(*fv).or_default().push((
                                bid,
                                Some(ii),
                                ConsumeSite::Inst(bid, ii, fi as u8),
                            ));
                        }
                    }
                }
                MirInst::AllocTuple { elems, .. } => {
                    for (ei, ev) in elems.iter().enumerate() {
                        if hooks.is_val_rc(*ev) {
                            owning_sinks.entry(*ev).or_default().push((
                                bid,
                                Some(ii),
                                ConsumeSite::Inst(bid, ii, ei as u8),
                            ));
                        }
                    }
                }
                MirInst::AllocEnum { fields, .. } => {
                    for (ei, fv) in fields.iter().enumerate() {
                        if hooks.is_val_rc(*fv) {
                            owning_sinks.entry(*fv).or_default().push((
                                bid,
                                Some(ii),
                                ConsumeSite::Inst(bid, ii, ei as u8),
                            ));
                        }
                    }
                }
                MirInst::AllocList { dst, elems } => {
                    for (ei, ev) in elems.iter().enumerate() {
                        if hooks.alloc_list_elem_is_rc(*dst, elems, *ev) {
                            owning_sinks.entry(*ev).or_default().push((
                                bid,
                                Some(ii),
                                ConsumeSite::Inst(bid, ii, ei as u8),
                            ));
                        }
                    }
                }
                MirInst::FieldStore {
                    dst,
                    target,
                    field,
                    val,
                } => {
                    if hooks.is_elided_field_store(*dst) {
                        continue;
                    }
                    if hooks.is_val_rc(*target) {
                        owning_sinks.entry(*target).or_default().push((
                            bid,
                            Some(ii),
                            ConsumeSite::Inst(bid, ii, 0),
                        ));
                    }
                    if hooks.field_store_val_is_rc(*target, field) {
                        owning_sinks.entry(*val).or_default().push((
                            bid,
                            Some(ii),
                            ConsumeSite::Inst(bid, ii, 1),
                        ));
                    }
                }
                MirInst::StoreIndex { target, val, .. } => {
                    if hooks.store_index_takes_owned_elem(target, *val) {
                        owning_sinks.entry(*val).or_default().push((
                            bid,
                            Some(ii),
                            ConsumeSite::Inst(bid, ii, 1),
                        ));
                    }
                }
                MirInst::Call { callee, args, .. } => {
                    if hooks.is_consuming_first_arg_call(callee) && !args.is_empty() {
                        owning_sinks.entry(args[0]).or_default().push((
                            bid,
                            Some(ii),
                            ConsumeSite::Inst(bid, ii, 0),
                        ));
                    }
                    if matches!(callee.as_str(), "push" | "list_push") && args.len() == 2 {
                        if hooks.push_elem_is_rc(args[0], args[1]) {
                            owning_sinks.entry(args[1]).or_default().push((
                                bid,
                                Some(ii),
                                ConsumeSite::Inst(bid, ii, 1),
                            ));
                        }
                    } else if callee == "__box_dyn" && args.len() == 3 {
                        if hooks.const_int_val(args[2]).unwrap_or(0) != 0 {
                            owning_sinks.entry(args[0]).or_default().push((
                                bid,
                                Some(ii),
                                ConsumeSite::Inst(bid, ii, 0),
                            ));
                        }
                    } else if callee == "__make_closure" && args.len() >= 2 {
                        let rc_mask = hooks.const_int_val(args[1]).unwrap_or(0);
                        for (k, cap) in args[2..].iter().enumerate() {
                            let bit = 1i64.checked_shl((k + 1) as u32).unwrap_or(0);
                            if (rc_mask & bit) != 0 {
                                owning_sinks.entry(*cap).or_default().push((
                                    bid,
                                    Some(ii),
                                    ConsumeSite::Inst(bid, ii, (k + 2) as u8),
                                ));
                            }
                        }
                    } else if callee == "__taut_async_slot_set_owned" && args.len() == 3 {
                        owning_sinks.entry(args[2]).or_default().push((
                            bid,
                            Some(ii),
                            ConsumeSite::Inst(bid, ii, 2),
                        ));
                    }
                }
                _ => {}
            }
        }
        match &bb.term {
            MirTerminator::Return(Some(v)) => {
                all_uses.entry(*v).or_default().push((bid, None));
                if fn_returns_rc {
                    owning_sinks.entry(*v).or_default().push((
                        bid,
                        None,
                        ConsumeSite::TermReturn(bid),
                    ));
                }
            }
            MirTerminator::Jump { target, args } => {
                if let Some(&tidx) = id_to_bb.get(&target.0) {
                    for (pi, (bp, arg)) in
                        mfn.blocks[tidx].params.iter().zip(args.iter()).enumerate()
                    {
                        if hooks.is_mixed_discard_bp(bp.val) {
                            continue;
                        }
                        all_uses.entry(*arg).or_default().push((bid, None));
                        if hooks.is_val_rc(bp.val) {
                            owning_sinks.entry(*arg).or_default().push((
                                bid,
                                None,
                                ConsumeSite::TermEdge(bid, 0, pi),
                            ));
                        }
                    }
                }
            }
            MirTerminator::Branch {
                cond,
                then_bb,
                then_args,
                else_bb,
                else_args,
            } => {
                all_uses.entry(*cond).or_default().push((bid, None));
                for (edge_idx, (tgt, args)) in
                    [(0u8, (then_bb, then_args)), (1u8, (else_bb, else_args))]
                {
                    if let Some(&tidx) = id_to_bb.get(&tgt.0) {
                        for (pi, (bp, arg)) in
                            mfn.blocks[tidx].params.iter().zip(args.iter()).enumerate()
                        {
                            if hooks.is_mixed_discard_bp(bp.val) {
                                continue;
                            }
                            all_uses.entry(*arg).or_default().push((bid, None));
                            if hooks.is_val_rc(bp.val) {
                                owning_sinks.entry(*arg).or_default().push((
                                    bid,
                                    None,
                                    ConsumeSite::TermEdge(bid, edge_idx, pi),
                                ));
                            }
                        }
                    }
                }
            }
            MirTerminator::Return(None) | MirTerminator::Unreachable => {}
        }
    }

    // 4a. Promote `Borrowed` SSA values live across a mutation of their owning slot.
    let retain_on_def = promote_borrows_live_across_slot_mutation(
        mfn,
        reachable,
        &id_to_bb,
        hooks,
        &slot_ownership,
        &mut val_ownership,
        &val_def_pos,
        &all_uses,
    );

    // 4b. Audit `DropLocal` against live `Borrowed` SSA values derived from that slot.
    let drop_audit = audit_drop_locals(
        mfn,
        reachable,
        &id_to_bb,
        hooks,
        &slot_ownership,
        &addr_taken_slots,
        &mut val_ownership,
        &val_def_pos,
        &all_uses,
    );

    // 4c. Moving `Match` scrutinee `EnumFieldLoad` extraction (`DEF-213`): promote path-exclusive
    // RC `EnumFieldLoad`s out of non-escaping dying `FreshOwned` (including `ZeroOnlyTransfer`
    // from `mem.take(...)`) or dead `OwnedRc` local enum scrutinees to `FreshOwned` via
    // runtime-uniqueness-checked `taut_rc_take_slot(target, index, 1)`.
    let (moving_enum_loads, custom_drop_enum_vals) = compute_moving_enum_loads(
        mfn,
        reachable,
        &id_to_bb,
        hooks,
        &slot_ownership,
        &addr_taken_slots,
        &val_def_pos,
        &all_uses,
        &stack_promoted_vals,
        &mut val_ownership,
    );

    // 5. Build transitive `borrowed_children` AFTER Steps 4a & 4b (`DEF-134`) and schedule
    //    moves / inline drops / synthetic spills for every `FreshOwned` SSA value.
    let borrowed_children = build_borrowed_children_map(mfn, reachable, &val_ownership, hooks);
    let sched = schedule_fresh_owned_moves_and_drops(
        mfn,
        reachable,
        &id_to_bb,
        &val_ownership,
        &val_def_pos,
        &all_uses,
        &owning_sinks,
        &borrowed_children,
        &config,
        &mut exit_drop_slots,
    );

    // 6. Compute Zero-COW slot move-outs and cross-block spilled frontier drops.
    let (slot_move_outs, spilled_frontier_drops) = compute_slot_move_outs_and_frontier_drops(
        mfn,
        reachable,
        &id_to_bb,
        hooks,
        &config,
        &slot_ownership,
        &val_ownership,
        &val_def_pos,
        &all_uses,
        &drop_audit.can_reach,
        &addr_taken_slots,
        &sched.spilled_owned_slots,
        &borrowed_children,
    );

    // 7. Deduplicate `exit_drop_slots` while preserving reverse-declaration order.
    let mut seen_exit = BTreeSet::new();
    exit_drop_slots.retain(|s| seen_exit.insert(s.clone()));
    exit_drop_slots.reverse();

    let plan = MirRcPlan {
        slot_ownership,
        val_ownership,
        spilled_owned_slots: sched.spilled_owned_slots,
        move_sites: sched.move_sites,
        drops_after_inst: sched.drops_after_inst,
        drops_before_term: sched.drops_before_term,
        slot_move_outs,
        exit_drop_slots,
        stack_promoted_vals,
        drop_local_actions: drop_audit.drop_local_actions,
        delayed_slot_drops: drop_audit.delayed_slot_drops,
        drops_after_term_acquire: drop_audit.drops_after_term_acquire,
        spilled_frontier_drops,
        rmw_move_out_loads: config.rmw_move_out_loads,
        moving_tuple_loads,
        moving_enum_loads,
        custom_drop_enum_vals,
        retain_on_def,
        zero_only_transfer_vals: drop_audit.zero_only_transfer_vals,
    };

    finalize_verified_rc_plan(mfn, reachable, plan)
}

/// Identifies RC `MirInst::TupleLoad` instructions unpacking a dying same-block `FreshOwned`
/// tuple where every use of the tuple is a `TupleLoad` in the defining block and each extracted
/// element index is loaded at most once. Runs to fixpoint for nested tuple destructuring.
fn compute_moving_tuple_loads(
    mfn: &MirFunction,
    reachable: &[usize],
    hooks: &dyn MirRcHooks,
    val_def_pos: &BTreeMap<MirVal, (u32, Option<usize>)>,
    stack_promoted_vals: &BTreeSet<MirVal>,
    val_ownership: &mut BTreeMap<MirVal, ValOwnership>,
) -> BTreeSet<MirVal> {
    let mut non_tuple_load_uses: BTreeSet<MirVal> = BTreeSet::new();
    let mut tuple_loads_by_target: BTreeMap<MirVal, Vec<(u32, MirVal, usize)>> = BTreeMap::new();

    for ancs in mfn.inout_move_out_loads.values() {
        for &a in ancs {
            non_tuple_load_uses.insert(a);
        }
    }
    for &bi in reachable {
        let bb = &mfn.blocks[bi];
        let bid = bb.id.0;
        for inst in &bb.insts {
            if let MirInst::TupleLoad {
                dst, target, index, ..
            } = inst
            {
                tuple_loads_by_target
                    .entry(*target)
                    .or_default()
                    .push((bid, *dst, *index));
            } else {
                visit_inst_uses(inst, |u| {
                    non_tuple_load_uses.insert(u);
                });
            }
        }
        super::cfg::visit_term_uses(&bb.term, |u| {
            non_tuple_load_uses.insert(u);
        });
    }

    let mut moving: BTreeSet<MirVal> = BTreeSet::new();
    loop {
        let mut changed = false;
        for (&target, loads) in &tuple_loads_by_target {
            if non_tuple_load_uses.contains(&target)
                || stack_promoted_vals.contains(&target)
                || val_ownership.get(&target) != Some(&ValOwnership::FreshOwned)
            {
                continue;
            }
            let Some(&(def_bb, _)) = val_def_pos.get(&target) else {
                continue;
            };
            if !loads.iter().all(|&(ubb, _, _)| ubb == def_bb) {
                continue;
            }
            let mut seen_indices: BTreeSet<usize> = BTreeSet::new();
            let mut distinct_ok = true;
            for &(_, _, idx) in loads {
                if !seen_indices.insert(idx) {
                    distinct_ok = false;
                    break;
                }
            }
            if !distinct_ok {
                continue;
            }
            for &(_, dst, idx) in loads {
                if idx < 64
                    && val_ownership.get(&dst) == Some(&ValOwnership::Borrowed)
                    && hooks.is_val_rc(dst)
                    && !hooks.is_val_fixed_array(dst)
                    && moving.insert(dst)
                {
                    val_ownership.insert(dst, ValOwnership::FreshOwned);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    moving
}

/// Identifies path-exclusive RC `MirInst::EnumFieldLoad` instructions unpacking a non-escaping
/// dying `FreshOwned` enum (including `AllocEnum`, call returns, `BlockParam`s, and cross-block
/// `ZeroOnlyTransfer` temporaries from `mem.take(...)`) OR a dead non-address-taken `OwnedRc`
/// local enum slot. Runs to fixpoint for nested enum pattern extraction (`Some(Some(x))`).
///
/// Soundness invariants:
/// 1. Every reachable use of `target` is strictly `EnumTagEq` or `EnumFieldLoad` (zero escapes).
/// 2. If `target` is a `Borrowed` `LoadLocal(slot)`, `slot` is an `OwnedRc` local (never a
///    borrowed/inout param or address-taken slot) that is strictly dead after `target`'s load
///    (zero reachable reads before overwrite/drop, zero intervening writes/drops before any
///    `EnumFieldLoad`, and no other live `LoadLocal(slot)` across any `EnumFieldLoad`).
/// 3. Path-exclusivity: NO other `EnumFieldLoad` on `(target, index)` is reachable after
///    `(bb, ii)` without passing through `target`'s defining block (rejecting match-guard
///    fallthrough, nested-pattern fallback fallthrough, and loop re-reads!).
#[allow(clippy::too_many_arguments)]
fn compute_moving_enum_loads(
    mfn: &MirFunction,
    reachable: &[usize],
    id_to_bb: &BTreeMap<u32, usize>,
    hooks: &dyn MirRcHooks,
    slot_ownership: &BTreeMap<String, SlotOwnership>,
    addr_taken_slots: &BTreeSet<String>,
    val_def_pos: &BTreeMap<MirVal, (u32, Option<usize>)>,
    all_uses: &BTreeMap<MirVal, Vec<(u32, Option<usize>)>>,
    stack_promoted_vals: &BTreeSet<MirVal>,
    val_ownership: &mut BTreeMap<MirVal, ValOwnership>,
) -> (BTreeSet<MirVal>, BTreeSet<MirVal>) {
    let mut non_match_uses: BTreeSet<MirVal> = BTreeSet::new();
    // target -> Vec<(bb_id, inst_idx, dst, field_index)>
    let mut enum_loads_by_target: BTreeMap<MirVal, Vec<(u32, usize, MirVal, usize)>> =
        BTreeMap::new();

    for ancs in mfn.inout_move_out_loads.values() {
        for &a in ancs {
            non_match_uses.insert(a);
        }
    }
    for &bi in reachable {
        let bb = &mfn.blocks[bi];
        let bid = bb.id.0;
        for (ii, inst) in bb.insts.iter().enumerate() {
            match inst {
                MirInst::EnumTagEq { .. } => {}
                MirInst::EnumFieldLoad {
                    dst, target, index, ..
                } => {
                    enum_loads_by_target
                        .entry(*target)
                        .or_default()
                        .push((bid, ii, *dst, *index));
                }
                _ => {
                    visit_inst_uses(inst, |u| {
                        non_match_uses.insert(u);
                    });
                }
            }
        }
        super::cfg::visit_term_uses(&bb.term, |u| {
            non_match_uses.insert(u);
        });
    }
    if enum_loads_by_target.is_empty() {
        return (BTreeSet::new(), BTreeSet::new());
    }

    // Precompute per-block slot read-before-kill / kill-before-read for dead local scrutinees.
    let mut slot_use_before_kill: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
    let mut slot_kill_before_use: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
    let mut loads_by_slot: BTreeMap<String, Vec<MirVal>> = BTreeMap::new();
    for (&v, sname) in hooks.load_local_names() {
        loads_by_slot.entry(sname.clone()).or_default().push(v);
    }
    let inst_reads_slot = |inst: &MirInst, sname: &str| -> bool {
        match inst {
            MirInst::LoadLocal { name, .. }
            | MirInst::AddrOfLocal { name, .. }
            | MirInst::StoreIndex { target: name, .. } => name == sname,
            MirInst::Call { dst, .. } => mfn
                .call_inout_writebacks
                .get(dst)
                .is_some_and(|wbs| wbs.iter().any(|(_, s)| s == sname)),
            MirInst::MethodCall {
                dst,
                inout_slot,
                inout_field,
                ..
            } => {
                inout_slot.as_deref() == Some(sname)
                    || inout_field.as_ref().is_some_and(|(s, _)| s == sname)
                    || mfn
                        .call_inout_writebacks
                        .get(dst)
                        .is_some_and(|wbs| wbs.iter().any(|(_, s)| s == sname))
            }
            _ => false,
        }
    };
    let inst_kills_slot = |inst: &MirInst, sname: &str| -> bool {
        matches!(
            inst,
            MirInst::StoreLocal { name, .. } | MirInst::DropLocal { name } if name == sname
        )
    };
    for &bi in reachable {
        let bb = &mfn.blocks[bi];
        let bid = bb.id.0;
        let mut decided: BTreeSet<String> = BTreeSet::new();
        let mut mark = |s: &str, is_kill: bool| {
            if decided.insert(s.to_string()) {
                let map = if is_kill {
                    &mut slot_kill_before_use
                } else {
                    &mut slot_use_before_kill
                };
                map.entry(s.to_string()).or_default().insert(bid);
            }
        };
        for inst in &bb.insts {
            match inst {
                MirInst::StoreLocal { name, .. } | MirInst::DropLocal { name } => {
                    mark(name, true);
                }
                MirInst::LoadLocal { name, .. }
                | MirInst::AddrOfLocal { name, .. }
                | MirInst::StoreIndex { target: name, .. } => {
                    mark(name, false);
                }
                MirInst::Call { dst, .. } => {
                    if let Some(wbs) = mfn.call_inout_writebacks.get(dst) {
                        for (_, s) in wbs {
                            mark(s, false);
                        }
                    }
                }
                MirInst::MethodCall {
                    dst,
                    inout_slot,
                    inout_field,
                    ..
                } => {
                    if let Some(s) = inout_slot {
                        mark(s, false);
                    }
                    if let Some((s, _)) = inout_field {
                        mark(s, false);
                    }
                    if let Some(wbs) = mfn.call_inout_writebacks.get(dst) {
                        for (_, s) in wbs {
                            mark(s, false);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    let slot_live_after_bb = |slot_name: &str, start_bid: u32| -> bool {
        let Some(use_bbs) = slot_use_before_kill.get(slot_name) else {
            return false;
        };
        if use_bbs.is_empty() {
            return false;
        }
        let kill_bbs = slot_kill_before_use.get(slot_name);
        let mut visited: BTreeSet<u32> = BTreeSet::new();
        let mut stack: Vec<u32> = Vec::new();
        if let Some(&sbi) = id_to_bb.get(&start_bid) {
            for (tgt, _) in crate::verify::terminator_edges(&mfn.blocks[sbi].term) {
                stack.push(tgt.0);
            }
        }
        while let Some(cur) = stack.pop() {
            if !visited.insert(cur) {
                continue;
            }
            if use_bbs.contains(&cur) {
                return true;
            }
            if kill_bbs.is_some_and(|ks| ks.contains(&cur)) {
                continue;
            }
            if let Some(&cbi) = id_to_bb.get(&cur) {
                for (tgt, _) in crate::verify::terminator_edges(&mfn.blocks[cbi].term) {
                    stack.push(tgt.0);
                }
            }
        }
        false
    };

    let dead_owned_slot_target = |target: MirVal, def_bb: u32, def_ii_opt: Option<usize>| -> bool {
        let Some(def_ii) = def_ii_opt else {
            return false;
        };
        let Some(slot_name) = hooks.load_local_name(target) else {
            return false;
        };
        if addr_taken_slots.contains(slot_name)
            || !matches!(
                slot_ownership.get(slot_name),
                Some(SlotOwnership::OwnedRc { .. })
            )
        {
            return false;
        }
        let Some(&dbi) = id_to_bb.get(&def_bb) else {
            return false;
        };
        let dbb = &mfn.blocks[dbi];
        // Check remainder of defining block: must not read `slot_name` before overwrite/drop.
        let mut killed_in_def_bb = false;
        for later in &dbb.insts[def_ii + 1..] {
            if inst_kills_slot(later, slot_name) {
                killed_in_def_bb = true;
                break;
            }
            if inst_reads_slot(later, slot_name) {
                return false;
            }
        }
        if !killed_in_def_bb && slot_live_after_bb(slot_name, def_bb) {
            return false;
        }
        // Reject if any other `LoadLocal(slot_name)` could be live at or after `target`'s load.
        if let Some(lvs) = loads_by_slot.get(slot_name) {
            for &ov in lvs {
                if ov == target {
                    continue;
                }
                let Some(ouses) = all_uses.get(&ov) else {
                    continue;
                };
                for &(ubb, uii) in ouses {
                    if ubb == def_bb {
                        if uii.is_none_or(|k| k >= def_ii) {
                            return false;
                        }
                    } else if super::cfg::can_reach_avoiding(def_bb, ubb, def_bb, mfn, id_to_bb) {
                        return false;
                    }
                }
            }
        }
        true
    };

    let mut custom_drop_enum_vals: BTreeSet<MirVal> = BTreeSet::new();
    for &target in enum_loads_by_target.keys() {
        if hooks.enum_val_has_custom_drop(target) {
            custom_drop_enum_vals.insert(target);
        }
    }

    let mut moving: BTreeSet<MirVal> = BTreeSet::new();
    loop {
        let mut changed = false;
        for (&target, loads) in &enum_loads_by_target {
            if non_match_uses.contains(&target)
                || stack_promoted_vals.contains(&target)
                || custom_drop_enum_vals.contains(&target)
            {
                continue;
            }
            let Some(&(def_bb, def_ii_opt)) = val_def_pos.get(&target) else {
                continue;
            };
            let target_ok = match val_ownership.get(&target).copied() {
                Some(ValOwnership::FreshOwned) => true,
                Some(ValOwnership::Borrowed) => dead_owned_slot_target(target, def_bb, def_ii_opt),
                _ => false,
            };
            if !target_ok {
                continue;
            }
            for &(lbb, lii, dst, idx) in loads {
                if idx >= 64
                    || val_ownership.get(&dst) != Some(&ValOwnership::Borrowed)
                    || !hooks.is_val_rc(dst)
                    || hooks.is_val_fixed_array(dst)
                    || moving.contains(&dst)
                    || all_uses.get(&dst).is_none_or(Vec::is_empty)
                {
                    continue;
                }
                // Path-exclusivity: NO other `EnumFieldLoad` on `(target, idx)` may be reachable
                // after `(lbb, lii)` without redefining `target` at `def_bb`.
                let re_read_reachable = loads.iter().any(|&(obb, oii, _, oidx)| {
                    if oidx != idx {
                        return false;
                    }
                    if obb == lbb && oii > lii {
                        return true;
                    }
                    super::cfg::can_reach_avoiding(lbb, obb, def_bb, mfn, id_to_bb)
                });
                if re_read_reachable {
                    continue;
                }
                if moving.insert(dst) {
                    val_ownership.insert(dst, ValOwnership::FreshOwned);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    (moving, custom_drop_enum_vals)
}

