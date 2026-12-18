//! Shared Borrow-Projection, Borrow-Across-Mutation (`retain_on_def`), & `DropLocal` Audit Passes.
//!
//! Single canonical MIR implementation replacing the duplicated passes in `taut-llvm`
//! (`mir_codegen/rc_passes.rs`) and `taut-codegen` (`jit/mir_codegen/rc_passes.rs`).

use super::cfg::{can_reach_avoiding, compute_can_reach};
use super::{DropLocalAction, MirRcHooks, SlotOwnership, ValOwnership};
use crate::{MirFunction, MirInst, MirTerminator, MirVal};
use std::collections::{BTreeMap, BTreeSet};

/// Returns `Some((dst, parent))` if `inst` produces an SSA value `dst` whose lifetime borrows
/// from `parent` (either an RC `Borrowed` projection/copy OR a raw pointer / backend-marked
/// borrowed view pointing directly into `parent`'s heap buffer).
pub fn borrowed_projection_source(
    inst: &MirInst,
    val_ownership: &BTreeMap<MirVal, ValOwnership>,
    hooks: &dyn MirRcHooks,
) -> Option<(MirVal, MirVal)> {
    match inst {
        MirInst::FieldLoad { dst, target, .. }
        | MirInst::TupleLoad { dst, target, .. }
        | MirInst::EnumFieldLoad { dst, target, .. }
            if val_ownership.get(dst) == Some(&ValOwnership::Borrowed) =>
        {
            Some((*dst, *target))
        }
        MirInst::LoadIndex { dst, target, .. }
            if val_ownership.get(dst) == Some(&ValOwnership::Borrowed)
                || hooks.is_extra_borrowed_load_index(*dst) =>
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
pub fn build_borrowed_children_map(
    mfn: &MirFunction,
    reachable: &[usize],
    val_ownership: &BTreeMap<MirVal, ValOwnership>,
    hooks: &dyn MirRcHooks,
) -> BTreeMap<MirVal, Vec<MirVal>> {
    let mut borrowed_children: BTreeMap<MirVal, Vec<MirVal>> = BTreeMap::new();
    for &bi in reachable {
        for inst in &mfn.blocks[bi].insts {
            if let Some((dst, src)) = borrowed_projection_source(inst, val_ownership, hooks) {
                borrowed_children.entry(src).or_default().push(dst);
            }
        }
    }
    borrowed_children
}

/// Collects `(all_effective_uses, child_only_uses)` for `root` by traversing `root` and all
/// transitive `borrowed_children` reachable from `root`.
pub fn collect_effective_uses(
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

/// Collects `val -> root_slot_name` for every `Borrowed` load & transitive borrowed projection
/// rooted at slots matching `slot_pred`.
fn collect_derived_slots(
    mfn: &MirFunction,
    reachable: &[usize],
    slot_ownership: &BTreeMap<String, SlotOwnership>,
    val_ownership: &BTreeMap<MirVal, ValOwnership>,
    hooks: &dyn MirRcHooks,
    slot_pred: impl Fn(SlotOwnership) -> bool,
) -> BTreeMap<MirVal, String> {
    let mut derived_slot: BTreeMap<MirVal, String> = BTreeMap::new();
    for &bi in reachable {
        for inst in &mfn.blocks[bi].insts {
            if let MirInst::LoadLocal { dst, name, .. } = inst
                && slot_ownership.get(name).copied().is_some_and(&slot_pred)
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
                if let Some((dst, src)) = borrowed_projection_source(inst, val_ownership, hooks)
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
    derived_slot
}

/// Promotes any `Borrowed` SSA value derived from an owned/inout RC slot that remains live across
/// a mutation of that same slot (`StoreLocal`, `StoreIndex`, `Call`/`MethodCall` inout writeback,
/// consuming first-arg call, or `FieldStore` on a load of that slot) into `FreshOwned` (retaining
/// `+1` right at definition so the mutation cannot free a still-live borrowed handle or raw pointer).
#[allow(clippy::too_many_arguments)]
pub fn promote_borrows_live_across_slot_mutation(
    mfn: &MirFunction,
    reachable: &[usize],
    id_to_bb: &BTreeMap<u32, usize>,
    hooks: &dyn MirRcHooks,
    slot_ownership: &BTreeMap<String, SlotOwnership>,
    val_ownership: &mut BTreeMap<MirVal, ValOwnership>,
    val_def_pos: &BTreeMap<MirVal, (u32, Option<usize>)>,
    all_uses: &BTreeMap<MirVal, Vec<(u32, Option<usize>)>>,
) -> BTreeSet<MirVal> {
    let derived_slot = collect_derived_slots(
        mfn,
        reachable,
        slot_ownership,
        val_ownership,
        hooks,
        SlotOwnership::is_owned_rc_cell,
    );
    if derived_slot.is_empty() {
        return BTreeSet::new();
    }

    // Build non-RC borrowed children map (pointer borrows & fused flat-POD views) so their uses
    // keep their RC `Borrowed` ancestor promoted across slot mutations!
    let mut non_rc_children: BTreeMap<MirVal, Vec<MirVal>> = BTreeMap::new();
    for &bi in reachable {
        for inst in &mfn.blocks[bi].insts {
            if let Some((dst, src)) = borrowed_projection_source(inst, val_ownership, hooks)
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
                    if let Some(sname) = hooks.load_local_name(*target)
                        && slot_ownership
                            .get(sname)
                            .is_some_and(|o| o.is_owned_rc_cell())
                    {
                        mut_sites
                            .entry(sname.to_string())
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
                    if hooks.is_consuming_first_arg_call(callee)
                        && !args.is_empty()
                        && let Some(sname) = hooks.load_local_name(args[0])
                        && slot_ownership
                            .get(sname)
                            .is_some_and(|o| o.is_owned_rc_cell())
                    {
                        mut_sites
                            .entry(sname.to_string())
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
                        let skip_recv = if hooks.load_local_name(*receiver) == Some(s.as_str()) {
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

/// Output of `audit_drop_locals`.
pub struct DropLocalAuditResult {
    pub can_reach: BTreeMap<u32, BTreeSet<u32>>,
    pub drop_local_actions: BTreeMap<(u32, usize), DropLocalAction>,
    pub delayed_slot_drops: BTreeMap<(u32, usize), Vec<String>>,
    pub drops_after_term_acquire: BTreeMap<u32, Vec<String>>,
    pub zero_only_transfer_vals: BTreeSet<MirVal>,
}

/// Audits `MirInst::DropLocal { name }` against live `Borrowed` SSA values (and raw pointer /
/// fused-POD borrows) loaded or projected from `name`:
/// - Single direct same-block `LoadLocal(name)` live after `DropLocal` -> transfers `+1`
///   ownership directly (`DropLocalAction::ZeroOnlyTransfer(v)`, 0 `rc_inc`, 0 `rc_dec`).
/// - Derived or cross-block borrows live after `DropLocal` -> defers drop (`Skip` +
///   `delayed_slot_drops` / `drops_after_term_acquire` / exit cleanup).
#[allow(clippy::too_many_arguments)]
pub fn audit_drop_locals(
    mfn: &MirFunction,
    reachable: &[usize],
    id_to_bb: &BTreeMap<u32, usize>,
    hooks: &dyn MirRcHooks,
    slot_ownership: &BTreeMap<String, SlotOwnership>,
    addr_taken_slots: &BTreeSet<String>,
    val_ownership: &mut BTreeMap<MirVal, ValOwnership>,
    val_def_pos: &BTreeMap<MirVal, (u32, Option<usize>)>,
    all_uses: &BTreeMap<MirVal, Vec<(u32, Option<usize>)>>,
) -> DropLocalAuditResult {
    let derived_slot = collect_derived_slots(
        mfn,
        reachable,
        slot_ownership,
        val_ownership,
        hooks,
        SlotOwnership::drops_on_scope_exit,
    );
    let can_reach = compute_can_reach(mfn, reachable, id_to_bb);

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
            if !slot_ownership
                .get(name)
                .is_some_and(|o| o.drops_on_scope_exit())
            {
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
            // Case 1: Single direct same-block `LoadLocal(name)` -> zero-cost ownership transfer!
            // Also fires when `v` crosses blocks (e.g. `match mem.take(reg[0].inst, None) { ... }`
            // where `taut-lower` emits `__io_res_N` + `DropLocal` right before `EnumTagEq`/`Branch`),
            // provided `v` has ZERO uses at or before `DropLocal` and `name` is non-address-taken
            // with no later reads in `bb` — transferring `+1` cleanly into `v` (spilled at `DropLocal`
            // and released on the first-dead frontier block instead of keeping `name` alive to exit!).
            if live_after.len() == 1 {
                let v = live_after[0];
                let cross_bb_transfer_ok = !used_in_other_bb
                    || (!addr_taken_slots.contains(name)
                        && all_uses.get(&v).is_none_or(|us| {
                            us.iter().all(|&(ubb, uii)| ubb != bid || uii.is_none_or(|k| k > ii))
                        })
                        && !bb.insts[ii + 1..].iter().any(|mid| {
                            matches!(
                                mid,
                                MirInst::LoadLocal { name: sn, .. }
                                    | MirInst::AddrOfLocal { name: sn, .. }
                                    | MirInst::StoreIndex { target: sn, .. }
                                    if sn == name
                            )
                        }));
                if val_ownership.get(&v) == Some(&ValOwnership::Borrowed)
                    && hooks.load_local_name(v) == Some(name.as_str())
                    && let Some(&(def_bb, Some(def_ii))) = val_def_pos.get(&v)
                    && def_bb == bid
                    && def_ii < ii
                    && cross_bb_transfer_ok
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
            // Case 2: Derived borrow or multiple/cross-block borrows -> defer drop!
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
            } else if !used_in_other_bb
                && used_in_term
                && !matches!(bb.term, MirTerminator::Return(_))
            {
                drops_after_term_acquire
                    .entry(bid)
                    .or_default()
                    .push(name.clone());
            }
        }
    }

    DropLocalAuditResult {
        can_reach,
        drop_local_actions,
        delayed_slot_drops,
        drops_after_term_acquire,
        zero_only_transfer_vals,
    }
}
