//! Shared `FreshOwned` Move/Drop/Spill Scheduler, Zero-COW Slot Move-Outs, and
//! Cross-Block Spilled Frontier Drops.
//!
//! Single canonical MIR implementation replacing duplicated passes across `taut-llvm` and
//! `taut-codegen`.

use super::borrow_passes::collect_effective_uses;
use super::cfg::{can_reach_avoiding, compute_single_trap_preds, single_trap_chain};
use super::{ConsumeSite, MirRcConfig, MirRcHooks, SlotOwnership, ValOwnership};
use crate::{MirFunction, MirInst, MirTerminator, MirVal};
use std::collections::{BTreeMap, BTreeSet};

/// Output of `schedule_fresh_owned_moves_and_drops`.
pub struct FreshOwnedSchedule {
    pub spilled_owned_slots: BTreeMap<MirVal, String>,
    pub move_sites: BTreeSet<(ConsumeSite, MirVal)>,
    pub drops_after_inst: BTreeMap<(u32, usize), Vec<MirVal>>,
    pub drops_before_term: BTreeMap<u32, Vec<MirVal>>,
}

/// Decides exact move / inline-drop / synthetic-spill strategy for every `ValOwnership::FreshOwned`
/// SSA value across reachable blocks, accounting for all transitive `borrowed_children` uses.
#[allow(clippy::too_many_arguments)]
pub fn schedule_fresh_owned_moves_and_drops(
    mfn: &MirFunction,
    reachable: &[usize],
    id_to_bb: &BTreeMap<u32, usize>,
    val_ownership: &BTreeMap<MirVal, ValOwnership>,
    val_def_pos: &BTreeMap<MirVal, (u32, Option<usize>)>,
    all_uses: &BTreeMap<MirVal, Vec<(u32, Option<usize>)>>,
    owning_sinks: &BTreeMap<MirVal, Vec<(u32, Option<usize>, ConsumeSite)>>,
    borrowed_children: &BTreeMap<MirVal, Vec<MirVal>>,
    config: &MirRcConfig<'_>,
    exit_drop_slots: &mut Vec<String>,
) -> FreshOwnedSchedule {
    let single_trap_pred = if config.enable_single_trap_chains {
        compute_single_trap_preds(mfn, reachable)
    } else {
        BTreeMap::new()
    };

    let mut spilled_owned_slots: BTreeMap<MirVal, String> = BTreeMap::new();
    let mut move_sites: BTreeSet<(ConsumeSite, MirVal)> = BTreeSet::new();
    let mut drops_after_inst: BTreeMap<(u32, usize), Vec<MirVal>> = BTreeMap::new();
    let mut drops_before_term: BTreeMap<u32, Vec<MirVal>> = BTreeMap::new();

    for (&v, &own) in val_ownership {
        if own != ValOwnership::FreshOwned {
            continue;
        }
        let Some(&(def_bb, def_inst_idx)) = val_def_pos.get(&v) else {
            continue;
        };
        let (eff_uses, child_uses) = collect_effective_uses(v, all_uses, borrowed_children);
        let all_same_bb = eff_uses.iter().all(|&(ubb, _)| ubb == def_bb);
        if !all_same_bb {
            if config.enable_single_trap_chains {
                let sinks = owning_sinks.get(&v).map(Vec::as_slice).unwrap_or(&[]);
                if child_uses.is_empty()
                    && eff_uses.len() == 1
                    && sinks.len() == 1
                    && let (sink_bb, sink_ii, sink_site) = sinks[0]
                    && eff_uses[0] == (sink_bb, sink_ii)
                    && sink_bb != def_bb
                    && (matches!(
                        sink_site,
                        ConsumeSite::Inst(_, _, _) | ConsumeSite::TermReturn(_)
                    ) || (matches!(sink_site, ConsumeSite::TermEdge(_, _, _))
                        && id_to_bb.get(&sink_bb).is_some_and(|&sbi| {
                            matches!(mfn.blocks[sbi].term, MirTerminator::Jump { .. })
                        })))
                    && single_trap_chain(&single_trap_pred, def_bb, sink_bb).is_some()
                {
                    move_sites.insert((sink_site, v));
                    continue;
                }
            }
            let sname = format!("__mir_own_{}", v.0);
            spilled_owned_slots.insert(v, sname.clone());
            exit_drop_slots.push(sname);
            continue;
        }

        let sinks = owning_sinks.get(&v).map(Vec::as_slice).unwrap_or(&[]);
        let max_use_pos: Option<usize> = if eff_uses.iter().any(|&(_, ui)| ui.is_none()) {
            None
        } else {
            eff_uses.iter().filter_map(|&(_, ui)| ui).max()
        };
        let branch_edge_sinks = sinks
            .iter()
            .filter(|(_, _, s)| matches!(s, ConsumeSite::TermEdge(_, _, _)))
            .count();
        if branch_edge_sinks > 1 {
            let sname = format!("__mir_own_{}", v.0);
            spilled_owned_slots.insert(v, sname.clone());
            exit_drop_slots.push(sname);
            continue;
        }
        if let Some(&(_, sink_ii, sink_site)) = sinks.last() {
            let sink_is_last_use = match (sink_ii, max_use_pos) {
                (None, None) | (None, Some(_)) => true,
                (Some(si), Some(mu)) => si >= mu,
                (Some(_), None) => false,
            };
            let child_used_at_or_after_sink = child_uses.iter().any(|&(_, cui)| {
                match (sink_ii, cui) {
                    (None, None) => true,
                    (Some(si), Some(ci)) => ci >= si,
                    (Some(_), None) => true,
                    (None, Some(_)) => false,
                }
            });
            if sink_is_last_use && !child_used_at_or_after_sink {
                move_sites.insert((sink_site, v));
                continue;
            }
        }
        if eff_uses.is_empty() {
            if let Some(di) = def_inst_idx {
                drops_after_inst.entry((def_bb, di)).or_default().push(v);
            } else {
                drops_before_term.entry(def_bb).or_default().push(v);
            }
        } else if let Some(last_i) = max_use_pos {
            drops_after_inst.entry((def_bb, last_i)).or_default().push(v);
        } else {
            let sname = format!("__mir_own_{}", v.0);
            spilled_owned_slots.insert(v, sname.clone());
            exit_drop_slots.push(sname);
        }
    }

    FreshOwnedSchedule {
        spilled_owned_slots,
        move_sites,
        drops_after_inst,
        drops_before_term,
    }
}

/// Identifies safe Zero-COW slot move-outs (`xs = push(xs, v)`, `FieldStore`, `StoreIndex`,
/// `StoreLocal` last-use transfers, and RMW writebacks) and exact first-dead frontier drop
/// blocks for cross-block spilled `__mir_own_*` slots.
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub fn compute_slot_move_outs_and_frontier_drops(
    mfn: &MirFunction,
    reachable: &[usize],
    id_to_bb: &BTreeMap<u32, usize>,
    hooks: &dyn MirRcHooks,
    config: &MirRcConfig<'_>,
    slot_ownership: &BTreeMap<String, SlotOwnership>,
    val_ownership: &BTreeMap<MirVal, ValOwnership>,
    val_def_pos: &BTreeMap<MirVal, (u32, Option<usize>)>,
    all_uses: &BTreeMap<MirVal, Vec<(u32, Option<usize>)>>,
    can_reach: &BTreeMap<u32, BTreeSet<u32>>,
    addr_taken_slots: &BTreeSet<String>,
    spilled_owned_slots: &BTreeMap<MirVal, String>,
    borrowed_children: &BTreeMap<MirVal, Vec<MirVal>>,
) -> (
    BTreeMap<(ConsumeSite, MirVal), String>,
    BTreeMap<u32, Vec<String>>,
) {
    let mut slot_use_before_kill: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
    let mut slot_kill_before_use: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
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
    let mut loads_by_slot: BTreeMap<String, Vec<MirVal>> = BTreeMap::new();
    for (&v, sname) in hooks.load_local_names() {
        loads_by_slot.entry(sname.clone()).or_default().push(v);
    }

    let single_trap_pred = if config.enable_single_trap_chains {
        compute_single_trap_preds(mfn, reachable)
    } else {
        BTreeMap::new()
    };

    let mut slot_move_outs: BTreeMap<(ConsumeSite, MirVal), String> = BTreeMap::new();
    let mut moved_slots_at_inst: BTreeSet<(u32, usize, String)> = BTreeSet::new();
    for &bi in reachable {
        let bb = &mfn.blocks[bi];
        let bid = bb.id.0;
        for (ii, inst) in bb.insts.iter().enumerate() {
            let mut cands: Vec<(MirVal, ConsumeSite, Option<&str>)> = Vec::new();
            match inst {
                MirInst::Call { callee, args, .. }
                    if hooks.is_consuming_first_arg_call(callee) && !args.is_empty() =>
                {
                    cands.push((args[0], ConsumeSite::Inst(bid, ii, 0), None));
                }
                MirInst::FieldStore { dst, target, val, .. } => {
                    if !hooks.is_elided_field_store(*dst) {
                        cands.push((*target, ConsumeSite::Inst(bid, ii, 0), None));
                        if *val != *target && hooks.is_val_rc(*val) {
                            cands.push((*val, ConsumeSite::Inst(bid, ii, 1), None));
                        }
                    }
                }
                MirInst::StoreIndex { target, val, .. } => {
                    if hooks.store_index_slot_allows_move_out(target) {
                        cands.push((*val, ConsumeSite::Inst(bid, ii, 1), Some(target.as_str())));
                    }
                }
                MirInst::StoreLocal { name, val } => {
                    if slot_ownership
                        .get(name)
                        .is_some_and(|o| o.is_owned_rc_cell())
                        && hooks.is_val_rc(*val)
                    {
                        cands.push((*val, ConsumeSite::Inst(bid, ii, 0), Some(name.as_str())));
                    }
                }
                _ => {}
            }
            for (arg_v, site, forbid_slot) in cands {
                if val_ownership.get(&arg_v) != Some(&ValOwnership::Borrowed) {
                    continue;
                }
                let Some(slot_name) = hooks.load_local_name(arg_v) else {
                    continue;
                };
                if forbid_slot == Some(slot_name) || addr_taken_slots.contains(slot_name) {
                    continue;
                }
                let Some(&s_own) = slot_ownership.get(slot_name) else {
                    continue;
                };
                if !s_own.is_owned_rc_cell() {
                    continue;
                }
                let uses_v = all_uses.get(&arg_v).map(Vec::as_slice).unwrap_or(&[]);
                let same_inst_uses = uses_v
                    .iter()
                    .filter(|&&(ubb, uii)| ubb == bid && uii == Some(ii))
                    .count();
                let v_used_later = uses_v
                    .iter()
                    .any(|&(ubb, uii)| ubb != bid || uii.is_none_or(|k| k > ii));
                let (_, arg_child_uses) =
                    collect_effective_uses(arg_v, all_uses, borrowed_children);
                let child_live_at_or_after = arg_child_uses.iter().any(|&(ubb, uii)| {
                    if ubb == bid {
                        uii.is_none_or(|k| k >= ii)
                    } else {
                        can_reach_avoiding(bid, ubb, bid, mfn, id_to_bb)
                    }
                });
                if same_inst_uses != 1 || v_used_later || child_live_at_or_after {
                    continue;
                }
                let Some(&(def_bb, Some(def_ii))) = val_def_pos.get(&arg_v) else {
                    continue;
                };
                let is_local_owned_here = matches!(s_own, SlotOwnership::OwnedRc { .. });
                let is_slot_clobber = |mid: &MirInst| -> bool {
                    match mid {
                        MirInst::StoreLocal { name: sn, .. }
                        | MirInst::DropLocal { name: sn }
                        | MirInst::StoreIndex { target: sn, .. } => sn == slot_name,
                        MirInst::Call { dst, .. } => {
                            (config.conservative_inout_call_clobber && !is_local_owned_here)
                                || mfn
                                    .call_inout_writebacks
                                    .get(dst)
                                    .is_some_and(|wbs| wbs.iter().any(|(_, s)| s == slot_name))
                        }
                        MirInst::MethodCall {
                            dst,
                            inout_slot,
                            inout_field,
                            ..
                        } => {
                            (config.conservative_inout_call_clobber && !is_local_owned_here)
                                || inout_slot.as_deref() == Some(slot_name)
                                || inout_field.as_ref().is_some_and(|(s, _)| s == slot_name)
                                || mfn
                                    .call_inout_writebacks
                                    .get(dst)
                                    .is_some_and(|wbs| wbs.iter().any(|(_, s)| s == slot_name))
                        }
                        _ => false,
                    }
                };
                let mut slot_clobbered = false;
                if def_bb == bid {
                    if def_ii >= ii {
                        continue;
                    }
                    slot_clobbered = bb.insts[def_ii + 1..ii].iter().any(is_slot_clobber);
                } else if config.enable_single_trap_chains
                    && let Some(chain) = single_trap_chain(&single_trap_pred, def_bb, bid)
                {
                    'clobber: for (ci, &cbid) in chain.iter().enumerate() {
                        let Some(&cbi) = id_to_bb.get(&cbid) else {
                            slot_clobbered = true;
                            break;
                        };
                        let cbb = &mfn.blocks[cbi];
                        let start_k = if ci == 0 { def_ii + 1 } else { 0 };
                        let end_k = if ci + 1 == chain.len() {
                            ii
                        } else {
                            cbb.insts.len()
                        };
                        if cbb.insts[start_k..end_k].iter().any(is_slot_clobber) {
                            slot_clobbered = true;
                            break 'clobber;
                        }
                    }
                } else {
                    continue;
                }
                if slot_clobbered {
                    continue;
                }
                if moved_slots_at_inst.contains(&(bid, ii, slot_name.to_string())) {
                    continue;
                }
                let other_load_live = loads_by_slot.get(slot_name).is_some_and(|lvs| {
                    lvs.iter().any(|&ov| {
                        if ov == arg_v {
                            return false;
                        }
                        let Some(&(ov_bb, ov_ii)) = val_def_pos.get(&ov) else {
                            return false;
                        };
                        if ov_bb == bid {
                            if ov_ii.is_some_and(|k| k >= ii) {
                                return false;
                            }
                            if let Some(k) = ov_ii
                                && bb.insts[k + 1..ii].iter().any(|mid| {
                                    matches!(mid, MirInst::StoreLocal { name: sn, .. } if sn == slot_name)
                                })
                            {
                                return false;
                            }
                        } else if !can_reach.get(&ov_bb).is_some_and(|rs| rs.contains(&bid)) {
                            return false;
                        }
                        let (ov_eff_uses, _) =
                            collect_effective_uses(ov, all_uses, borrowed_children);
                        ov_eff_uses.iter().any(|&(ubb, uii)| {
                            if ubb == bid {
                                uii.is_none_or(|k| k >= ii)
                            } else {
                                ubb != ov_bb
                                    && can_reach_avoiding(bid, ubb, ov_bb, mfn, id_to_bb)
                            }
                        })
                    })
                });
                if other_load_live {
                    continue;
                }
                let is_local_owned = matches!(s_own, SlotOwnership::OwnedRc { .. });
                let mut next_is_overwrite_or_drop = false;
                let mut read_or_blocked_in_bb = false;
                for later in &bb.insts[ii + 1..] {
                    match later {
                        MirInst::StoreLocal { name, .. } | MirInst::DropLocal { name }
                            if name == slot_name =>
                        {
                            next_is_overwrite_or_drop = true;
                            break;
                        }
                        MirInst::LoadLocal { name, .. }
                        | MirInst::AddrOfLocal { name, .. }
                        | MirInst::StoreIndex { target: name, .. }
                            if name == slot_name =>
                        {
                            read_or_blocked_in_bb = true;
                            break;
                        }
                        MirInst::Call { dst, .. }
                            if mfn
                                .call_inout_writebacks
                                .get(dst)
                                .is_some_and(|wbs| wbs.iter().any(|(_, s)| s == slot_name)) =>
                        {
                            read_or_blocked_in_bb = true;
                            break;
                        }
                        MirInst::MethodCall {
                            dst,
                            inout_slot,
                            inout_field,
                            ..
                        } if inout_slot.as_deref() == Some(slot_name)
                            || inout_field.as_ref().is_some_and(|(s, _)| s == slot_name)
                            || mfn
                                .call_inout_writebacks
                                .get(dst)
                                .is_some_and(|wbs| wbs.iter().any(|(_, s)| s == slot_name)) =>
                        {
                            read_or_blocked_in_bb = true;
                            break;
                        }
                        MirInst::Call { .. } | MirInst::MethodCall { .. } if !is_local_owned => {
                            read_or_blocked_in_bb = true;
                            break;
                        }
                        _ => {}
                    }
                }
                let dead_in_reachable = is_local_owned
                    && !read_or_blocked_in_bb
                    && !next_is_overwrite_or_drop
                    && !slot_live_after_bb(slot_name, bid);
                if next_is_overwrite_or_drop || dead_in_reachable {
                    moved_slots_at_inst.insert((bid, ii, slot_name.to_string()));
                    slot_move_outs.insert((site, arg_v), slot_name.to_string());
                }
            }
        }
    }

    // Compute exact first-dead frontier blocks for cross-block spilled `__mir_own_*` slots.
    let mut preds_by_bb: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    for &bi in reachable {
        let from_bid = mfn.blocks[bi].id.0;
        for (tgt, _) in crate::verify::terminator_edges(&mfn.blocks[bi].term) {
            preds_by_bb.entry(tgt.0).or_default().push(from_bid);
        }
    }
    let mut spilled_frontier_drops: BTreeMap<u32, Vec<String>> = BTreeMap::new();
    for (&v, sname) in spilled_owned_slots {
        let Some(&(def_bb, _)) = val_def_pos.get(&v) else {
            continue;
        };
        let (eff_uses, _) = collect_effective_uses(v, all_uses, borrowed_children);
        let v_use_bbs: BTreeSet<u32> = eff_uses.iter().map(|&(ubb, _)| ubb).collect();
        let mut live_in: BTreeSet<u32> = BTreeSet::new();
        let mut work: Vec<u32> = v_use_bbs.iter().copied().filter(|&u| u != def_bb).collect();
        while let Some(cur) = work.pop() {
            if live_in.insert(cur)
                && let Some(ps) = preds_by_bb.get(&cur)
            {
                for &p in ps {
                    if p != def_bb && !live_in.contains(&p) {
                        work.push(p);
                    }
                }
            }
        }
        for &bi in reachable {
            let bid = mfn.blocks[bi].id.0;
            if bid == def_bb || live_in.contains(&bid) {
                continue;
            }
            let has_live_pred = preds_by_bb
                .get(&bid)
                .is_some_and(|ps| ps.iter().any(|&p| p == def_bb || live_in.contains(&p)));
            if has_live_pred {
                spilled_frontier_drops
                    .entry(bid)
                    .or_default()
                    .push(sname.clone());
            }
        }
    }

    (slot_move_outs, spilled_frontier_drops)
}
