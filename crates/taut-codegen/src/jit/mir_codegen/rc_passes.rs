//! Secondary Perceus RC Passes for Cranelift JIT:
//! - `DropLocal` live-borrow audit & deferral
//! - Zero-COW slot move-outs & cross-block spilled frontier drops
//! - Zero-COW nested `inout`/RMW move-out loads (`taut_rc_take_slot`)

use super::rc::{
    ConsumeSite, DropLocalAction, SlotOwnership, ValOwnership, is_consuming_first_arg_call,
};
use super::types::{MirFnTypeTable, MirValKind};
use std::collections::{BTreeMap, BTreeSet};
use taut_mir::{MirFunction, MirInst, MirTerminator, MirVal};

/// True iff `target_bid` is reachable from `start_bid` via `>= 1` CFG edges WITHOUT ever
/// entering `forbidden_bid`.
pub(super) fn can_reach_avoiding(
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
    let mut stack: Vec<u32> = taut_mir::verify::terminator_edges(&mfn.blocks[start_idx].term)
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
            for (nxt, _) in taut_mir::verify::terminator_edges(&mfn.blocks[cidx].term) {
                if nxt.0 != forbidden_bid && !visited.contains(&nxt.0) {
                    stack.push(nxt.0);
                }
            }
        }
    }
    false
}

/// Returns `Some((dst, parent))` if `inst` produces an SSA value `dst` whose lifetime borrows
/// from `parent` (either an RC `Borrowed` projection/copy OR a raw pointer pointing directly
/// into `parent`'s heap buffer).
pub(super) fn borrowed_projection_source(
    inst: &MirInst,
    val_ownership: &BTreeMap<MirVal, ValOwnership>,
) -> Option<(MirVal, MirVal)> {
    match inst {
        MirInst::FieldLoad { dst, target, .. }
        | MirInst::TupleLoad { dst, target, .. }
        | MirInst::EnumFieldLoad { dst, target, .. }
        | MirInst::LoadIndex { dst, target, .. }
            if val_ownership.get(dst) == Some(&ValOwnership::Borrowed) =>
        {
            Some((*dst, *target))
        }
        MirInst::UnaryOp {
            dst, op, operand, ..
        } if op == "Copy" && val_ownership.get(dst) == Some(&ValOwnership::Borrowed) => {
            Some((*dst, *operand))
        }
        MirInst::Call {
            dst, callee, args, ..
        } if !args.is_empty() => match callee.as_str() {
            "__closure_get" if val_ownership.get(dst) == Some(&ValOwnership::Borrowed) => {
                Some((*dst, args[0]))
            }
            "__mir_bytes_data_ptr"
            | "__mir_text_cstr_ptr"
            | "__mir_list_data_ptr"
            | "bytes_data_ptr"
            | "text_cstr_ptr"
            | "list_data_ptr"
            | "ptr_of"
            | "mut_ptr_of"
            | "__ptr_of"
            | "__mut_ptr_of"
            | "Ptr.of"
            | "MutPtr.of"
            | "__ptr_add" => Some((*dst, args[0])),
            _ => None,
        },
        _ => None,
    }
}

/// Builds a map `parent -> [direct borrowed children]` across all reachable blocks.
pub(super) fn build_borrowed_children_map(
    mfn: &MirFunction,
    reachable: &[usize],
    val_ownership: &BTreeMap<MirVal, ValOwnership>,
) -> BTreeMap<MirVal, Vec<MirVal>> {
    let mut borrowed_children: BTreeMap<MirVal, Vec<MirVal>> = BTreeMap::new();
    for &bi in reachable {
        for inst in &mfn.blocks[bi].insts {
            if let Some((dst, src)) = borrowed_projection_source(inst, val_ownership) {
                borrowed_children.entry(src).or_default().push(dst);
            }
        }
    }
    borrowed_children
}

/// Collects `(all_effective_uses, child_only_uses)` for `root` by traversing `root` and all
/// transitive `borrowed_children` reachable from `root`.
pub(super) fn collect_effective_uses(
    root: MirVal,
    all_uses: &BTreeMap<MirVal, Vec<(u32, Option<usize>)>>,
    borrowed_children: &BTreeMap<MirVal, Vec<MirVal>>,
) -> (Vec<(u32, Option<usize>)>, Vec<(u32, Option<usize>)>) {
    let mut eff = Vec::new();
    let mut child_only = Vec::new();
    let mut seen: BTreeSet<MirVal> = BTreeSet::new();
    let mut work: Vec<MirVal> = vec![root];
    while let Some(cur) = work.pop() {
        if !seen.insert(cur) {
            continue;
        }
        if let Some(us) = all_uses.get(&cur) {
            eff.extend(us.iter().copied());
            if cur != root {
                child_only.extend(us.iter().copied());
            }
        }
        if let Some(ch) = borrowed_children.get(&cur) {
            work.extend(ch.iter().copied());
        }
    }
    (eff, child_only)
}

/// Promotes any `Borrowed` SSA value derived from an owned/inout RC slot that remains live across
/// a mutation of that same slot (`StoreLocal`, `StoreIndex`, `Call`/`MethodCall` inout writeback,
/// consuming first-arg call, or `FieldStore` on a load of that slot) into `FreshOwned` (retaining
/// `+1` right at definition so the mutation cannot free a still-live borrowed handle or raw pointer).
#[allow(clippy::too_many_arguments)]
pub(super) fn promote_borrows_live_across_slot_mutation(
    mfn: &MirFunction,
    reachable: &[usize],
    id_to_bb: &BTreeMap<u32, usize>,
    types: &MirFnTypeTable,
    slot_ownership: &BTreeMap<String, SlotOwnership>,
    val_ownership: &mut BTreeMap<MirVal, ValOwnership>,
    val_def_pos: &BTreeMap<MirVal, (u32, Option<usize>)>,
    all_uses: &BTreeMap<MirVal, Vec<(u32, Option<usize>)>>,
) -> BTreeSet<MirVal> {
    let mut derived_slot: BTreeMap<MirVal, String> = BTreeMap::new();
    for &bi in reachable {
        for inst in &mfn.blocks[bi].insts {
            if let MirInst::LoadLocal { dst, name, .. } = inst
                && slot_ownership
                    .get(name)
                    .is_some_and(|o| o.is_owned_rc_cell())
                && val_ownership.get(dst) == Some(&ValOwnership::Borrowed)
            {
                derived_slot.insert(*dst, name.clone());
            }
        }
    }
    for _ in 0..8 {
        let mut ch = false;
        for &bi in reachable {
            for inst in &mfn.blocks[bi].insts {
                if let Some((dst, src)) = borrowed_projection_source(inst, val_ownership)
                    && !derived_slot.contains_key(&dst)
                    && let Some(sname) = derived_slot.get(&src).cloned()
                {
                    derived_slot.insert(dst, sname);
                    ch = true;
                }
            }
        }
        if !ch {
            break;
        }
    }
    if derived_slot.is_empty() {
        return BTreeSet::new();
    }

    // Build non-RC borrowed children map (pointer borrows) so their uses keep their RC
    // `Borrowed` ancestor promoted across slot mutations!
    let mut non_rc_children: BTreeMap<MirVal, Vec<MirVal>> = BTreeMap::new();
    for &bi in reachable {
        for inst in &mfn.blocks[bi].insts {
            if let Some((dst, src)) = borrowed_projection_source(inst, val_ownership)
                && val_ownership.get(&dst) != Some(&ValOwnership::Borrowed)
            {
                non_rc_children.entry(src).or_default().push(dst);
            }
        }
    }

    // Collect every slot-mutating site: `slot_name -> Vec<(bb_id, inst_idx, is_call_like, skip_self_val)>`.
    let mut mut_sites: BTreeMap<String, Vec<(u32, usize, bool, Option<MirVal>)>> = BTreeMap::new();
    for &bi in reachable {
        let bb = &mfn.blocks[bi];
        let bid = bb.id.0;
        for (ii, inst) in bb.insts.iter().enumerate() {
            match inst {
                MirInst::StoreLocal { name, .. } | MirInst::StoreIndex { target: name, .. } => {
                    if slot_ownership
                        .get(name)
                        .is_some_and(|o| o.is_owned_rc_cell())
                    {
                        mut_sites
                            .entry(name.clone())
                            .or_default()
                            .push((bid, ii, false, None));
                    }
                }
                MirInst::FieldStore { target, .. } => {
                    if let Some(sname) = types.load_local_names.get(target)
                        && slot_ownership
                            .get(sname)
                            .is_some_and(|o| o.is_owned_rc_cell())
                    {
                        mut_sites
                            .entry(sname.clone())
                            .or_default()
                            .push((bid, ii, false, None));
                    }
                }
                MirInst::Call {
                    dst, callee, args, ..
                } => {
                    if let Some(wbs) = mfn.call_inout_writebacks.get(dst) {
                        for (_, s) in wbs {
                            if slot_ownership
                                .get(s)
                                .is_some_and(|o| o.is_owned_rc_cell())
                            {
                                mut_sites
                                    .entry(s.clone())
                                    .or_default()
                                    .push((bid, ii, true, None));
                            }
                        }
                    }
                    if is_consuming_first_arg_call(callee)
                        && !args.is_empty()
                        && let Some(sname) = types.load_local_names.get(&args[0])
                        && slot_ownership
                            .get(sname)
                            .is_some_and(|o| o.is_owned_rc_cell())
                    {
                        mut_sites
                            .entry(sname.clone())
                            .or_default()
                            .push((bid, ii, false, None));
                    }
                }
                MirInst::MethodCall {
                    dst,
                    receiver,
                    inout_slot,
                    inout_field,
                    ..
                } => {
                    if let Some(s) = inout_slot
                        && slot_ownership
                            .get(s)
                            .is_some_and(|o| o.is_owned_rc_cell())
                    {
                        let skip_recv = if types.load_local_names.get(receiver) == Some(s) {
                            Some(*receiver)
                        } else {
                            None
                        };
                        mut_sites
                            .entry(s.clone())
                            .or_default()
                            .push((bid, ii, true, skip_recv));
                    }
                    if let Some((s, _)) = inout_field
                        && slot_ownership
                            .get(s)
                            .is_some_and(|o| o.is_owned_rc_cell())
                    {
                        mut_sites
                            .entry(s.clone())
                            .or_default()
                            .push((bid, ii, true, None));
                    }
                    if let Some(wbs) = mfn.call_inout_writebacks.get(dst) {
                        for (_, s) in wbs {
                            if slot_ownership
                                .get(s)
                                .is_some_and(|o| o.is_owned_rc_cell())
                            {
                                mut_sites
                                    .entry(s.clone())
                                    .or_default()
                                    .push((bid, ii, true, None));
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    let mut retain_on_def = BTreeSet::new();
    for (&v, sname) in &derived_slot {
        // Only RC `Borrowed` values can be retained via `rc_inc`; non-RC pointer borrows
        // are protected by propagating their uses up to their RC `Borrowed` ancestor below.
        if val_ownership.get(&v) != Some(&ValOwnership::Borrowed) {
            continue;
        }
        let Some(sites) = mut_sites.get(sname) else {
            continue;
        };
        let Some(&(def_bb, Some(def_ii))) = val_def_pos.get(&v) else {
            continue;
        };
        let (eff_uses, _) = collect_effective_uses(v, all_uses, &non_rc_children);
        if eff_uses.is_empty() {
            continue;
        }
        let mut crosses_mut = false;
        'outer: for &(mbb, mii, is_call_like, skip_self_val) in sites {
            if mbb == def_bb {
                if mii <= def_ii {
                    continue;
                }
                for &(ubb, uii) in &eff_uses {
                    if ubb == def_bb {
                        if uii.is_none_or(|u| {
                            u > mii || (is_call_like && u == mii && skip_self_val != Some(v))
                        }) {
                            crosses_mut = true;
                            break 'outer;
                        }
                    } else if can_reach_avoiding(def_bb, ubb, def_bb, mfn, id_to_bb) {
                        crosses_mut = true;
                        break 'outer;
                    }
                }
            } else if can_reach_avoiding(def_bb, mbb, def_bb, mfn, id_to_bb) {
                for &(ubb, uii) in &eff_uses {
                    if ubb == mbb {
                        if uii.is_none_or(|u| {
                            u > mii || (is_call_like && u == mii && skip_self_val != Some(v))
                        }) || can_reach_avoiding(mbb, mbb, def_bb, mfn, id_to_bb)
                        {
                            crosses_mut = true;
                            break 'outer;
                        }
                    } else if ubb != def_bb && can_reach_avoiding(mbb, ubb, def_bb, mfn, id_to_bb) {
                        crosses_mut = true;
                        break 'outer;
                    }
                }
            }
        }
        if crosses_mut {
            retain_on_def.insert(v);
            val_ownership.insert(v, ValOwnership::FreshOwned);
        }
    }
    retain_on_def
}

#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub(super) fn audit_drop_locals(
    mfn: &MirFunction,
    reachable: &[usize],
    id_to_bb: &BTreeMap<u32, usize>,
    types: &MirFnTypeTable,
    slot_ownership: &BTreeMap<String, SlotOwnership>,
    val_ownership: &mut BTreeMap<MirVal, ValOwnership>,
    val_def_pos: &BTreeMap<MirVal, (u32, Option<usize>)>,
    all_uses: &BTreeMap<MirVal, Vec<(u32, Option<usize>)>>,
) -> (
    BTreeMap<u32, BTreeSet<u32>>,
    BTreeMap<(u32, usize), DropLocalAction>,
    BTreeMap<(u32, usize), Vec<String>>,
    BTreeMap<u32, Vec<String>>,
    BTreeSet<MirVal>,
) {
    let mut derived_slot: BTreeMap<MirVal, String> = BTreeMap::new();
    for &bi in reachable {
        for inst in &mfn.blocks[bi].insts {
            if let MirInst::LoadLocal { dst, name, .. } = inst
                && matches!(slot_ownership.get(name), Some(SlotOwnership::OwnedRc { .. }))
                && val_ownership.get(dst) == Some(&ValOwnership::Borrowed)
            {
                derived_slot.insert(*dst, name.clone());
            }
        }
    }
    for _ in 0..8 {
        let mut ch = false;
        for &bi in reachable {
            for inst in &mfn.blocks[bi].insts {
                if let Some((dst, src)) = borrowed_projection_source(inst, val_ownership)
                    && !derived_slot.contains_key(&dst)
                    && let Some(sname) = derived_slot.get(&src).cloned()
                {
                    derived_slot.insert(dst, sname);
                    ch = true;
                }
            }
        }
        if !ch {
            break;
        }
    }

    let mut can_reach: BTreeMap<u32, BTreeSet<u32>> = BTreeMap::new();
    for &bi in reachable {
        let start_bid = mfn.blocks[bi].id.0;
        let mut visited: BTreeSet<u32> = BTreeSet::new();
        let mut stack: Vec<u32> = taut_mir::verify::terminator_edges(&mfn.blocks[bi].term)
            .into_iter()
            .map(|(t, _)| t.0)
            .collect();
        while let Some(cur) = stack.pop() {
            if visited.insert(cur)
                && let Some(&cidx) = id_to_bb.get(&cur)
            {
                for (nxt, _) in taut_mir::verify::terminator_edges(&mfn.blocks[cidx].term) {
                    if !visited.contains(&nxt.0) {
                        stack.push(nxt.0);
                    }
                }
            }
        }
        can_reach.insert(start_bid, visited);
    }

    let mut drop_local_actions: BTreeMap<(u32, usize), DropLocalAction> = BTreeMap::new();
    let mut delayed_slot_drops: BTreeMap<(u32, usize), Vec<String>> = BTreeMap::new();
    let mut drops_after_term_acquire: BTreeMap<u32, Vec<String>> = BTreeMap::new();
    let mut zero_only_transfer_vals: BTreeSet<MirVal> = BTreeSet::new();

    for &bi in reachable {
        let bb = &mfn.blocks[bi];
        let bid = bb.id.0;
        for (ii, inst) in bb.insts.iter().enumerate() {
            let MirInst::DropLocal { name } = inst else {
                continue;
            };
            if !matches!(slot_ownership.get(name), Some(SlotOwnership::OwnedRc { .. })) {
                continue;
            }
            let mut live_after: Vec<MirVal> = Vec::new();
            let mut max_same_bb_inst_use: Option<usize> = None;
            let mut used_in_term = false;
            let mut used_in_other_bb = false;
            for (&v, sname) in &derived_slot {
                if sname != name {
                    continue;
                }
                let Some(&(def_bb, def_ii_opt)) = val_def_pos.get(&v) else {
                    continue;
                };
                if def_bb == bid {
                    if def_ii_opt.is_some_and(|dii| dii >= ii) {
                        continue;
                    }
                    if let Some(dii) = def_ii_opt
                        && bb.insts[dii + 1..ii].iter().any(|mid| {
                            matches!(mid, MirInst::StoreLocal { name: sn, .. } if sn == name)
                        })
                    {
                        continue;
                    }
                } else if !can_reach.get(&def_bb).is_some_and(|rs| rs.contains(&bid)) {
                    continue;
                }
                let uses = all_uses.get(&v).map(Vec::as_slice).unwrap_or(&[]);
                let mut v_is_live = false;
                for &(ubb, uii) in uses {
                    if ubb != bid {
                        if ubb != def_bb && can_reach_avoiding(bid, ubb, def_bb, mfn, id_to_bb) {
                            v_is_live = true;
                            used_in_other_bb = true;
                        }
                    } else if let Some(k) = uii {
                        if k > ii {
                            v_is_live = true;
                            max_same_bb_inst_use =
                                Some(max_same_bb_inst_use.map_or(k, |prev| prev.max(k)));
                        } else if def_bb != bid
                            && can_reach_avoiding(bid, bid, def_bb, mfn, id_to_bb)
                        {
                            v_is_live = true;
                            used_in_other_bb = true;
                        }
                    } else {
                        v_is_live = true;
                        used_in_term = true;
                    }
                }
                if v_is_live {
                    live_after.push(v);
                }
            }
            if live_after.is_empty() {
                continue;
            }
            if live_after.len() == 1 {
                let v = live_after[0];
                if val_ownership.get(&v) == Some(&ValOwnership::Borrowed)
                    && types.load_local_names.get(&v) == Some(name)
                    && let Some(&(def_bb, Some(def_ii))) = val_def_pos.get(&v)
                    && def_bb == bid
                    && def_ii < ii
                    && !used_in_other_bb
                    && !bb.insts[def_ii + 1..ii]
                        .iter()
                        .any(|mid| matches!(mid, MirInst::DropLocal { name: sn } if sn == name))
                {
                    val_ownership.insert(v, ValOwnership::FreshOwned);
                    zero_only_transfer_vals.insert(v);
                    drop_local_actions.insert((bid, ii), DropLocalAction::ZeroOnlyTransfer(v));
                    continue;
                }
            }
            drop_local_actions.insert((bid, ii), DropLocalAction::Skip);
            if !used_in_other_bb && !used_in_term {
                if let Some(last_jj) = max_same_bb_inst_use
                    && !bb.insts[ii + 1..=last_jj].iter().any(|mid| {
                        matches!(mid, MirInst::StoreLocal { name: sn, .. } if sn == name)
                    })
                {
                    delayed_slot_drops
                        .entry((bid, last_jj))
                        .or_default()
                        .push(name.clone());
                }
            } else if !used_in_other_bb && used_in_term && !matches!(bb.term, MirTerminator::Return(_)) {
                drops_after_term_acquire
                    .entry(bid)
                    .or_default()
                    .push(name.clone());
            }
        }
    }

    (
        can_reach,
        drop_local_actions,
        delayed_slot_drops,
        drops_after_term_acquire,
        zero_only_transfer_vals,
    )
}

#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub(super) fn compute_slot_move_outs_and_frontier_drops(
    mfn: &MirFunction,
    reachable: &[usize],
    id_to_bb: &BTreeMap<u32, usize>,
    types: &MirFnTypeTable,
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
    let mut slot_read_bbs: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
    for &bi in reachable {
        let bb = &mfn.blocks[bi];
        let bid = bb.id.0;
        for inst in &bb.insts {
            match inst {
                MirInst::LoadLocal { name, .. }
                | MirInst::AddrOfLocal { name, .. }
                | MirInst::StoreIndex { target: name, .. } => {
                    slot_read_bbs.entry(name.clone()).or_default().insert(bid);
                }
                MirInst::Call { dst, .. } => {
                    if let Some(wbs) = mfn.call_inout_writebacks.get(dst) {
                        for (_, s) in wbs {
                            slot_read_bbs.entry(s.clone()).or_default().insert(bid);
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
                        slot_read_bbs.entry(s.clone()).or_default().insert(bid);
                    }
                    if let Some((s, _)) = inout_field {
                        slot_read_bbs.entry(s.clone()).or_default().insert(bid);
                    }
                    if let Some(wbs) = mfn.call_inout_writebacks.get(dst) {
                        for (_, s) in wbs {
                            slot_read_bbs.entry(s.clone()).or_default().insert(bid);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    let mut loads_by_slot: BTreeMap<String, Vec<MirVal>> = BTreeMap::new();
    for (&v, sname) in &types.load_local_names {
        loads_by_slot.entry(sname.clone()).or_default().push(v);
    }

    let mut slot_move_outs: BTreeMap<(ConsumeSite, MirVal), String> = BTreeMap::new();
    let mut moved_slots_at_inst: BTreeSet<(u32, usize, String)> = BTreeSet::new();
    for &bi in reachable {
        let bb = &mfn.blocks[bi];
        let bid = bb.id.0;
        let reach_from_bid = can_reach.get(&bid);
        for (ii, inst) in bb.insts.iter().enumerate() {
            let mut cands: Vec<(MirVal, ConsumeSite, Option<&str>)> = Vec::new();
            match inst {
                MirInst::Call { callee, args, .. }
                    if is_consuming_first_arg_call(callee) && !args.is_empty() =>
                {
                    cands.push((args[0], ConsumeSite::Inst(bid, ii, 0), None));
                }
                MirInst::FieldStore { target, val, .. } => {
                    cands.push((*target, ConsumeSite::Inst(bid, ii, 0), None));
                    if *val != *target && types.is_val_rc(*val) {
                        cands.push((*val, ConsumeSite::Inst(bid, ii, 1), None));
                    }
                }
                MirInst::StoreIndex { target, val, .. } => {
                    if matches!(
                        types.slot_kinds.get(target),
                        Some(MirValKind::List { elem_is_rc: true, .. })
                    ) {
                        cands.push((*val, ConsumeSite::Inst(bid, ii, 1), Some(target.as_str())));
                    }
                }
                MirInst::StoreLocal { name, val } => {
                    if slot_ownership
                        .get(name)
                        .is_some_and(|o| o.is_owned_rc_cell())
                        && types.is_val_rc(*val)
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
                let Some(slot_name) = types.load_local_names.get(&arg_v) else {
                    continue;
                };
                if forbid_slot == Some(slot_name.as_str()) || addr_taken_slots.contains(slot_name) {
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
                if def_bb != bid || def_ii >= ii {
                    continue;
                }
                if bb.insts[def_ii + 1..ii].iter().any(|mid| match mid {
                    MirInst::StoreLocal { name: sn, .. }
                    | MirInst::DropLocal { name: sn }
                    | MirInst::StoreIndex { target: sn, .. } => sn == slot_name,
                    MirInst::Call { dst, .. } => mfn
                        .call_inout_writebacks
                        .get(dst)
                        .is_some_and(|wbs| wbs.iter().any(|(_, s)| s == slot_name)),
                    MirInst::MethodCall {
                        dst,
                        inout_slot,
                        inout_field,
                        ..
                    } => {
                        inout_slot.as_deref() == Some(slot_name.as_str())
                            || inout_field.as_ref().is_some_and(|(s, _)| s == slot_name)
                            || mfn
                                .call_inout_writebacks
                                .get(dst)
                                .is_some_and(|wbs| wbs.iter().any(|(_, s)| s == slot_name))
                    }
                    _ => false,
                }) {
                    continue;
                }
                if moved_slots_at_inst.contains(&(bid, ii, slot_name.clone())) {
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
                        } if inout_slot.as_deref() == Some(slot_name.as_str())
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
                    && !reach_from_bid.is_some_and(|rs| {
                        slot_read_bbs
                            .get(slot_name)
                            .is_some_and(|rbs| rbs.iter().any(|rb| rs.contains(rb)))
                    });
                if next_is_overwrite_or_drop || dead_in_reachable {
                    moved_slots_at_inst.insert((bid, ii, slot_name.clone()));
                    slot_move_outs.insert((site, arg_v), slot_name.clone());
                }
            }
        }
    }

    let mut preds_by_bb: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    for &bi in reachable {
        let from_bid = mfn.blocks[bi].id.0;
        for (tgt, _) in taut_mir::verify::terminator_edges(&mfn.blocks[bi].term) {
            preds_by_bb.entry(tgt.0).or_default().push(from_bid);
        }
    }
    let mut spilled_frontier_drops: BTreeMap<u32, Vec<String>> = BTreeMap::new();
    for (&v, sname) in spilled_owned_slots {
        let Some(&(def_bb, _)) = val_def_pos.get(&v) else {
            continue;
        };
        // Include transitive borrowed descendants (FieldLoad/EnumFieldLoad/TupleLoad/LoadIndex/
        // Copy/pointer borrows) so a cross-block spilled owner (`__mir_own_*`) is NEVER dropped
        // at a frontier block while any borrowed child projected from it is still live!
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

/// Identifies RC `FieldLoad` / `LoadIndex` leaves eligible for zero-CoW `taut_rc_take_slot`.
pub(super) fn find_rmw_move_out_loads(
    mfn: &MirFunction,
    reachable: &[usize],
    types: &MirFnTypeTable,
) -> BTreeMap<MirVal, Vec<MirVal>> {
    let mut out: BTreeMap<MirVal, Vec<MirVal>> = BTreeMap::new();
    let leaf_supported = |inst: &MirInst| -> bool {
        match inst {
            MirInst::FieldLoad { dst, target, .. } => {
                types.is_val_rc(*dst)
                    && !matches!(
                        types.val_kinds.get(target),
                        Some(MirValKind::Record {
                            is_c_struct: true,
                            ..
                        })
                    )
            }
            MirInst::LoadIndex { dst, target, .. } => {
                types.is_val_rc(*dst)
                    && matches!(
                        types.val_kinds.get(target),
                        Some(MirValKind::List { elem_is_rc: true, .. })
                    )
            }
            _ => false,
        }
    };

    // Pass A: Explicit `mfn.inout_move_out_loads`.
    if !mfn.inout_move_out_loads.is_empty() {
        for &bi in reachable {
            for inst in &mfn.blocks[bi].insts {
                if let Some((dst, _)) = taut_mir::verify::inst_def(inst)
                    && let Some(ancs) = mfn.inout_move_out_loads.get(&dst)
                    && leaf_supported(inst)
                {
                    out.insert(dst, ancs.clone());
                }
            }
        }
    }

    // Count uses per value for Pass B/C.
    let mut val_use_counts: BTreeMap<MirVal, usize> = BTreeMap::new();
    let mut val_local_origin: BTreeMap<MirVal, String> = BTreeMap::new();
    let mut has_rmw_tmp = false;
    let mut has_consuming_call = false;
    for &bi in reachable {
        let bb = &mfn.blocks[bi];
        for inst in &bb.insts {
            for u in taut_mir::verify::inst_uses(inst) {
                *val_use_counts.entry(u).or_insert(0) += 1;
            }
            match inst {
                MirInst::LoadLocal { dst, name, .. } => {
                    val_local_origin.insert(*dst, name.clone());
                }
                MirInst::FieldLoad { dst, target, .. }
                | MirInst::LoadIndex { dst, target, .. }
                | MirInst::TupleLoad { dst, target, .. }
                | MirInst::EnumFieldLoad { dst, target, .. } => {
                    if let Some(orig) = val_local_origin.get(target).cloned() {
                        val_local_origin.insert(*dst, orig);
                    }
                }
                MirInst::StoreLocal { name, .. }
                    if name.starts_with("__io_val_") || name.starts_with("__rmw_val_") =>
                {
                    has_rmw_tmp = true;
                }
                MirInst::Call { callee, args, .. }
                    if !args.is_empty() && is_consuming_first_arg_call(callee) =>
                {
                    has_consuming_call = true;
                }
                _ => {}
            }
        }
        match &bb.term {
            MirTerminator::Return(Some(v)) => {
                *val_use_counts.entry(*v).or_insert(0) += 1;
            }
            MirTerminator::Branch {
                cond,
                then_args,
                else_args,
                ..
            } => {
                *val_use_counts.entry(*cond).or_insert(0) += 1;
                for a in then_args.iter().chain(else_args.iter()) {
                    *val_use_counts.entry(*a).or_insert(0) += 1;
                }
            }
            MirTerminator::Jump { args, .. } => {
                for a in args {
                    *val_use_counts.entry(*a).or_insert(0) += 1;
                }
            }
            _ => {}
        }
    }
    if !has_rmw_tmp && !has_consuming_call {
        return out;
    }

    #[derive(Clone)]
    enum LeafKind {
        Field(String),
        Index(MirVal),
    }
    struct Cand {
        leaf_val: MirVal,
        tmp_name: String,
        root_local: String,
        ancestors: Vec<MirVal>,
        leaf_kind: LeafKind,
        i_store: usize,
        i_wb_root: usize,
        i_wb: usize,
    }

    for &bi in reachable {
        let bb = &mfn.blocks[bi];
        let mut def_idx: BTreeMap<MirVal, usize> = BTreeMap::new();
        for (ii, inst) in bb.insts.iter().enumerate() {
            let d_opt = match inst {
                MirInst::ConstInt { dst, .. }
                | MirInst::LoadLocal { dst, .. }
                | MirInst::FieldLoad { dst, .. }
                | MirInst::LoadIndex { dst, .. }
                | MirInst::FieldStore { dst, .. } => Some(*dst),
                _ => None,
            };
            if let Some(d) = d_opt {
                def_idx.insert(d, ii);
            }
        }
        let same_idx = |a: MirVal, b: MirVal| -> bool {
            if a == b {
                return true;
            }
            match (
                def_idx.get(&a).map(|&i| &bb.insts[i]),
                def_idx.get(&b).map(|&i| &bb.insts[i]),
            ) {
                (Some(MirInst::ConstInt { val: x, .. }), Some(MirInst::ConstInt { val: y, .. })) => {
                    x == y
                }
                (Some(MirInst::LoadLocal { name: x, .. }), Some(MirInst::LoadLocal { name: y, .. }))
                    if x == y && (x.starts_with("__io_idx_") || x.starts_with("__rmw_idx_")) =>
                {
                    true
                }
                _ => false,
            }
        };

        // Pass B: `__io_val_*` / `__rmw_val_*` RMW temporaries.
        let mut seen_tmp: BTreeSet<String> = BTreeSet::new();
        let mut cands: Vec<Cand> = Vec::new();
        for (i_store, inst) in bb.insts.iter().enumerate() {
            let MirInst::StoreLocal { name, val } = inst else {
                continue;
            };
            if !(name.starts_with("__io_val_") || name.starts_with("__rmw_val_")) {
                continue;
            }
            if !seen_tmp.insert(name.clone())
                || out.contains_key(val)
                || val_use_counts.get(val).copied().unwrap_or(0) != 1
            {
                continue;
            }
            let Some(&i_load) = def_idx.get(val) else {
                continue;
            };
            if i_load >= i_store || !leaf_supported(&bb.insts[i_load]) {
                continue;
            }
            let (target, leaf_kind) = match &bb.insts[i_load] {
                MirInst::FieldLoad { target, field, .. } => (*target, LeafKind::Field(field.clone())),
                MirInst::LoadIndex { target, index, .. } => (*target, LeafKind::Index(*index)),
                _ => continue,
            };
            let mut rev_chain: Vec<MirVal> = Vec::new();
            let mut cur = target;
            let mut root_local_opt: Option<String> = None;
            for _ in 0..16 {
                let Some(&ci) = def_idx.get(&cur) else {
                    break;
                };
                if ci >= i_load {
                    break;
                }
                match &bb.insts[ci] {
                    MirInst::LoadLocal { name: ln, .. } => {
                        rev_chain.push(cur);
                        root_local_opt = Some(ln.clone());
                        break;
                    }
                    MirInst::FieldLoad { target: t, .. } | MirInst::LoadIndex { target: t, .. } => {
                        rev_chain.push(cur);
                        cur = *t;
                    }
                    _ => break,
                }
            }
            let Some(root_local) = root_local_opt else {
                continue;
            };
            if root_local == *name {
                continue;
            }
            rev_chain.reverse();
            rev_chain.pop();
            let ancestors = rev_chain;

            let mut found_wb: Option<(usize, usize)> = None;
            for (i_wb, winst) in bb.insts.iter().enumerate().skip(i_store + 1) {
                let wb_root_opt = match (&leaf_kind, winst) {
                    (
                        LeafKind::Field(lf),
                        MirInst::FieldStore {
                            target: wb_t,
                            field: wf,
                            val: wb_v,
                            ..
                        },
                    ) if wf == lf => {
                        let v_is_tmp = def_idx.get(wb_v).is_some_and(|&vi| {
                            vi > i_store
                                && vi < i_wb
                                && matches!(&bb.insts[vi], MirInst::LoadLocal { name: ln, .. } if ln == name)
                        });
                        if !v_is_tmp {
                            None
                        } else {
                            let mut c = *wb_t;
                            let mut ridx: Option<usize> = None;
                            for _ in 0..16 {
                                let Some(&ci) = def_idx.get(&c) else {
                                    break;
                                };
                                if ci <= i_store || ci >= i_wb {
                                    break;
                                }
                                match &bb.insts[ci] {
                                    MirInst::LoadLocal { name: ln, .. } if ln == &root_local => {
                                        ridx = Some(ci);
                                        break;
                                    }
                                    MirInst::LoadLocal { name: ln, .. }
                                        if ln.starts_with("__mir_rmw_")
                                            || ln.starts_with("__rmw_val_")
                                            || ln.starts_with("__rmw_cur_") =>
                                    {
                                        if let Some(iv) =
                                            bb.insts[i_store + 1..ci].iter().rev().find_map(|si| {
                                                match si {
                                                    MirInst::StoreLocal { name: sn, val: sv }
                                                        if sn == ln =>
                                                    {
                                                        Some(*sv)
                                                    }
                                                    _ => None,
                                                }
                                            })
                                        {
                                            c = iv;
                                        } else {
                                            break;
                                        }
                                    }
                                    MirInst::FieldLoad { target: t, .. }
                                    | MirInst::LoadIndex { target: t, .. } => c = *t,
                                    _ => break,
                                }
                            }
                            ridx
                        }
                    }
                    (
                        LeafKind::Index(lidx),
                        MirInst::StoreIndex {
                            target: wb_slot,
                            index: widx,
                            val: wb_v,
                            ..
                        },
                    ) if same_idx(*widx, *lidx) => {
                        let v_is_tmp = def_idx.get(wb_v).is_some_and(|&vi| {
                            vi > i_store
                                && vi < i_wb
                                && matches!(&bb.insts[vi], MirInst::LoadLocal { name: ln, .. } if ln == name)
                        });
                        if !v_is_tmp {
                            None
                        } else if wb_slot == &root_local {
                            Some(i_wb)
                        } else if wb_slot.starts_with("__mir_rmw_") {
                            if let Some(mut c) =
                                bb.insts[i_store + 1..i_wb].iter().rev().find_map(|si| match si {
                                    MirInst::StoreLocal { name: sn, val: sv } if sn == wb_slot => {
                                        Some(*sv)
                                    }
                                    _ => None,
                                })
                            {
                                let mut ridx = None;
                                for _ in 0..16 {
                                    let Some(&ci) = def_idx.get(&c) else {
                                        break;
                                    };
                                    if ci <= i_store || ci >= i_wb {
                                        break;
                                    }
                                    match &bb.insts[ci] {
                                        MirInst::LoadLocal { name: ln, .. }
                                            if ln == &root_local =>
                                        {
                                            ridx = Some(ci);
                                            break;
                                        }
                                        MirInst::FieldLoad { target: t, .. }
                                        | MirInst::LoadIndex { target: t, .. } => c = *t,
                                        _ => break,
                                    }
                                }
                                ridx
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                if let Some(i_wb_root) = wb_root_opt {
                    if !bb.insts[i_wb_root..i_wb]
                        .iter()
                        .any(|si| matches!(si, MirInst::Call { .. } | MirInst::MethodCall { .. }))
                    {
                        found_wb = Some((i_wb_root, i_wb));
                    }
                    break;
                }
            }
            if let Some((i_wb_root, i_wb)) = found_wb {
                cands.push(Cand {
                    leaf_val: *val,
                    tmp_name: name.clone(),
                    root_local,
                    ancestors,
                    leaf_kind,
                    i_store,
                    i_wb_root,
                    i_wb,
                });
            }
        }

        for (ci, c) in cands.iter().enumerate() {
            let mut overlap_ok = true;
            if c.tmp_name.starts_with("__io_val_") {
                for (cj, o) in cands.iter().enumerate() {
                    if ci == cj
                        || !o.tmp_name.starts_with("__io_val_")
                        || o.root_local != c.root_local
                    {
                        continue;
                    }
                    if c.i_store < o.i_wb && o.i_store < c.i_wb {
                        match (&c.leaf_kind, &o.leaf_kind) {
                            (LeafKind::Field(f1), LeafKind::Field(f2))
                                if c.ancestors.is_empty()
                                    && o.ancestors.is_empty()
                                    && f1 != f2 => {}
                            _ => {
                                overlap_ok = false;
                                break;
                            }
                        }
                    }
                }
            }
            if !overlap_ok {
                continue;
            }
            let allow_disjoint_field = match &c.leaf_kind {
                LeafKind::Field(lf) if c.ancestors.is_empty() => Some(lf.as_str()),
                _ => None,
            };
            let mut hole_safe = true;
            for k in (c.i_store + 1)..c.i_wb_root {
                match &bb.insts[k] {
                    MirInst::Call { dst, args, .. } => {
                        if mfn
                            .call_inout_writebacks
                            .get(dst)
                            .is_some_and(|ps| ps.iter().any(|(_, s)| s == &c.root_local))
                            || args.iter().any(|a| {
                                val_local_origin.get(a).map(String::as_str)
                                    == Some(c.root_local.as_str())
                            })
                        {
                            hole_safe = false;
                            break;
                        }
                    }
                    MirInst::MethodCall {
                        dst,
                        receiver,
                        args,
                        inout_slot,
                        inout_field,
                        ..
                    } => {
                        if inout_slot.as_deref() == Some(c.root_local.as_str())
                            || inout_field.as_ref().is_some_and(|(s, _)| s == &c.root_local)
                            || mfn
                                .call_inout_writebacks
                                .get(dst)
                                .is_some_and(|ps| ps.iter().any(|(_, s)| s == &c.root_local))
                            || val_local_origin.get(receiver).map(String::as_str)
                                == Some(c.root_local.as_str())
                            || args.iter().any(|a| {
                                val_local_origin.get(a).map(String::as_str)
                                    == Some(c.root_local.as_str())
                            })
                        {
                            hole_safe = false;
                            break;
                        }
                    }
                    MirInst::LoadLocal {
                        dst: ld, name: ln, ..
                    } if ln == &c.root_local => {
                        let Some(lf) = allow_disjoint_field else {
                            hole_safe = false;
                            break;
                        };
                        let ok_use = val_use_counts.get(ld).copied().unwrap_or(0) == 1
                            && bb.insts[k + 1..c.i_wb_root].iter().any(|ui| match ui {
                                MirInst::FieldLoad {
                                    target: t,
                                    field: f2,
                                    ..
                                }
                                | MirInst::FieldStore {
                                    target: t,
                                    field: f2,
                                    ..
                                } => t == ld && f2 != lf,
                                _ => false,
                            });
                        if !ok_use {
                            hole_safe = false;
                            break;
                        }
                    }
                    MirInst::StoreLocal { name: ln, val: sv } if ln == &c.root_local => {
                        let Some(lf) = allow_disjoint_field else {
                            hole_safe = false;
                            break;
                        };
                        let ok_store = def_idx.get(sv).is_some_and(|&si| {
                            si > c.i_store
                                && si < k
                                && matches!(&bb.insts[si], MirInst::FieldStore { field: f2, .. } if f2 != lf)
                        });
                        if !ok_store {
                            hole_safe = false;
                            break;
                        }
                    }
                    MirInst::StoreIndex { target: slot, .. } if slot == &c.root_local => {
                        hole_safe = false;
                        break;
                    }
                    _ => {}
                }
            }
            if hole_safe {
                out.insert(c.leaf_val, c.ancestors.clone());
            }
        }

        // Pass C: Direct consuming field update (`root.f = push(root.f, v)`).
        if has_consuming_call {
            for (i_call, inst) in bb.insts.iter().enumerate() {
                let MirInst::Call {
                    dst: call_dst,
                    callee,
                    args,
                    ..
                } = inst
                else {
                    continue;
                };
                if args.is_empty() || !is_consuming_first_arg_call(callee) {
                    continue;
                }
                let leaf_val = args[0];
                if out.contains_key(&leaf_val)
                    || val_use_counts.get(&leaf_val).copied().unwrap_or(0) != 1
                {
                    continue;
                }
                let Some(&i_load) = def_idx.get(&leaf_val) else {
                    continue;
                };
                if i_load >= i_call || !leaf_supported(&bb.insts[i_load]) {
                    continue;
                }
                let MirInst::FieldLoad { target, field, .. } = &bb.insts[i_load] else {
                    continue;
                };
                let Some(&i_root) = def_idx.get(target) else {
                    continue;
                };
                if i_root >= i_load {
                    continue;
                }
                let MirInst::LoadLocal {
                    name: root_local, ..
                } = &bb.insts[i_root]
                else {
                    continue;
                };
                let mut found_wb: Option<(usize, usize)> = None;
                for (i_wb, winst) in bb.insts.iter().enumerate().skip(i_call + 1) {
                    if let MirInst::FieldStore {
                        dst: fs_dst,
                        target: wb_t,
                        field: wf,
                        val: wb_v,
                    } = winst
                        && wf == field
                        && *wb_v == *call_dst
                        && let Some(&i_wb_root) = def_idx.get(wb_t)
                        && matches!(&bb.insts[i_wb_root], MirInst::LoadLocal { name: ln, .. } if ln == root_local)
                        && bb.insts[i_wb + 1..].iter().take(2).any(|si| {
                            matches!(si, MirInst::StoreLocal { name: sn, val: sv } if sn == root_local && *sv == *fs_dst)
                        })
                    {
                        found_wb = Some((i_wb_root, i_wb));
                        break;
                    }
                }
                let Some((i_wb_root, i_wb)) = found_wb else {
                    continue;
                };
                let mut safe = true;
                for k in (i_load + 1)..i_wb {
                    if k == i_wb_root || k == i_call {
                        continue;
                    }
                    if taut_mir::verify::inst_uses(&bb.insts[k]).contains(target) {
                        safe = false;
                        break;
                    }
                    match &bb.insts[k] {
                        MirInst::LoadLocal { name, .. }
                        | MirInst::StoreLocal { name, .. }
                        | MirInst::AddrOfLocal { name, .. }
                        | MirInst::DropLocal { name }
                        | MirInst::StoreIndex { target: name, .. }
                            if name == root_local =>
                        {
                            safe = false;
                            break;
                        }
                        MirInst::Call { .. } | MirInst::MethodCall { .. } => {
                            safe = false;
                            break;
                        }
                        _ => {}
                    }
                }
                if safe
                    && !args[1..].iter().any(|a| {
                        val_local_origin.get(a).map(String::as_str) == Some(root_local.as_str())
                    })
                {
                    out.insert(leaf_val, Vec::new());
                }
            }
        }
    }
    out
}
