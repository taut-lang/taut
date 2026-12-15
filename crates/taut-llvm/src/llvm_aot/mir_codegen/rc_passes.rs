//! Secondary Perceus RC Passes: Stack-Pinned POD Promotion, Immortal-Only Slot Downgrade,
//! Borrow-Across-Mutation Promotion (`retain_on_def`), Zero-COW Slot Move-Outs, and
//! Cross-Block Spilled Frontier Drops.

use super::super::*;
use super::opt_passes::MirOptPlan;
use super::rc::{ConsumeSite, SlotOwnership, ValOwnership, is_consuming_first_arg_call};
use super::types::{ListFlatKind, MirFnTypeTable, MirValKind};
use std::collections::{BTreeMap, BTreeSet};
use taut_mir::{MirFunction, MirInst, MirTerminator, MirVal};

/// Returns `Some((dst, parent))` if `inst` produces an SSA value `dst` whose lifetime borrows
/// from `parent` (either an RC `Borrowed` projection/copy OR a raw pointer / fused flat-POD view
/// pointing directly into `parent`'s heap buffer).
pub(super) fn borrowed_projection_source(
    inst: &MirInst,
    opt: &MirOptPlan,
    val_ownership: &BTreeMap<MirVal, ValOwnership>,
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
                || opt.fused_pod_loads.contains_key(dst) =>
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
    opt: &MirOptPlan,
    val_ownership: &BTreeMap<MirVal, ValOwnership>,
) -> BTreeMap<MirVal, Vec<MirVal>> {
    let mut borrowed_children: BTreeMap<MirVal, Vec<MirVal>> = BTreeMap::new();
    for &bi in reachable {
        for inst in &mfn.blocks[bi].insts {
            if let Some((dst, src)) = borrowed_projection_source(inst, opt, val_ownership) {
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
    opt: &MirOptPlan,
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
                if let Some((dst, src)) = borrowed_projection_source(inst, opt, val_ownership)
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

    // Build non-RC borrowed children map (pointer borrows & fused flat-POD views) so their uses
    // keep their RC `Borrowed` ancestor promoted across slot mutations!
    let mut non_rc_children: BTreeMap<MirVal, Vec<MirVal>> = BTreeMap::new();
    for &bi in reachable {
        for inst in &mfn.blocks[bi].insts {
            if let Some((dst, src)) = borrowed_projection_source(inst, opt, val_ownership)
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
        // Only RC `Borrowed` values can be retained via `@__tn_rc_inc`; non-RC pointer borrows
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
                    } else if super::rc::can_reach_avoiding(def_bb, ubb, def_bb, mfn, id_to_bb) {
                        crosses_mut = true;
                        break 'outer;
                    }
                }
            } else if super::rc::can_reach_avoiding(def_bb, mbb, def_bb, mfn, id_to_bb) {
                for &(ubb, uii) in &eff_uses {
                    if ubb == mbb {
                        if uii.is_none_or(|u| {
                            u > mii || (is_call_like && u == mii && skip_self_val != Some(v))
                        }) || super::rc::can_reach_avoiding(mbb, mbb, def_bb, mfn, id_to_bb)
                        {
                            crosses_mut = true;
                            break 'outer;
                        }
                    } else if ubb != def_bb
                        && super::rc::can_reach_avoiding(mbb, ubb, def_bb, mfn, id_to_bb)
                    {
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

#[allow(clippy::too_many_arguments)]
pub(super) fn compute_stack_promoted_and_immortal_slots(
    mfn: &MirFunction,
    reachable: &[usize],
    id_to_bb: &BTreeMap<u32, usize>,
    types: &MirFnTypeTable,
    opt: &MirOptPlan,
    records: &BTreeMap<String, LlvmRecordLayout>,
    pure_scalar_fns: &BTreeSet<String>,
    stack_promotable_vars: Option<&BTreeSet<String>>,
    addr_taken_slots: &BTreeSet<String>,
    slot_ownership: &mut BTreeMap<String, SlotOwnership>,
    val_ownership: &mut BTreeMap<MirVal, ValOwnership>,
    exit_drop_slots: &mut Vec<String>,
    is_sret_fn: bool,
) -> BTreeSet<MirVal> {
        // 3b. Identify non-escaping scalar-only `AllocTuple`, `AllocEnum`, and POD `AllocRecord`
        //     values outside loops for stack-pinned `alloca [5 + N x i64]` (`rc = -2`, zero
        //     `@taut_rc_alloc`), then downgrade purely-immortal local RC slots to `Scalar` (eliminates
        //     `@taut_rc_alloc` / `@__tn_rc_dec` for e.g. freestanding `let sig = b"..."`).
        let mut loop_block_ids: BTreeSet<u32> = BTreeSet::new();
        for lp in &mfn.loops {
            loop_block_ids.insert(lp.hdr_bb.0);
            for b in &lp.cond_blocks {
                loop_block_ids.insert(b.0);
            }
            for b in &lp.loop_blocks {
                loop_block_ids.insert(b.0);
            }
        }
        let mut stored_to_slots: BTreeMap<MirVal, Vec<String>> = BTreeMap::new();
        for &bi in reachable {
            for inst in &mfn.blocks[bi].insts {
                if let MirInst::StoreLocal { name, val } = inst {
                    stored_to_slots.entry(*val).or_default().push(name.clone());
                }
            }
        }
        let mut stack_candidates: BTreeSet<MirVal> = BTreeSet::new();
        let mut escaped_vals: BTreeSet<MirVal> = BTreeSet::new();
        let mut escaped_slots: BTreeSet<String> = BTreeSet::new();
        for (sname, own) in slot_ownership.iter() {
            if matches!(
                own,
                SlotOwnership::InoutParam { .. } | SlotOwnership::AsyncFrameVar { .. }
            ) {
                escaped_slots.insert(sname.clone());
            }
        }
        for &bi in reachable {
            let bb = &mfn.blocks[bi];
            let in_loop = loop_block_ids.contains(&bb.id.0);
            for inst in &bb.insts {
                match inst {
                    MirInst::AllocTuple { dst, elems } => {
                        if !in_loop && !elems.is_empty() && elems.iter().all(|e| !types.is_val_rc(*e)) {
                            stack_candidates.insert(*dst);
                        }
                        for e in elems {
                            escaped_vals.insert(*e);
                        }
                    }
                    MirInst::AllocEnum { dst, fields, .. } => {
                        if !in_loop && !fields.is_empty() && fields.iter().all(|e| !types.is_val_rc(*e)) {
                            stack_candidates.insert(*dst);
                        }
                        for e in fields {
                            escaped_vals.insert(*e);
                        }
                    }
                    MirInst::AllocRecord {
                        dst,
                        record,
                        fields,
                        ..
                    } => {
                        let loop_safe_verified = stack_promotable_vars.is_some_and(|sp| {
                            stored_to_slots.get(dst).is_some_and(|slots| {
                                !slots.is_empty() && slots.iter().all(|s| sp.contains(s))
                            })
                        });
                        if (!in_loop || loop_safe_verified)
                            && !opt.is_elided_heap_val(*dst)
                            && !fields.is_empty()
                            && fields.len() <= 8
                            && let Some(lay) = records.get(record)
                            && lay.c_layout.is_none()
                            && lay.rc_mask == 0
                            && !lay.has_drop
                        {
                            stack_candidates.insert(*dst);
                        }
                        for (_, fv) in fields {
                            escaped_vals.insert(*fv);
                        }
                    }
                    MirInst::AllocList { elems, .. } => {
                        for e in elems {
                            escaped_vals.insert(*e);
                        }
                    }
                    MirInst::FieldStore { target, val, .. } => {
                        escaped_vals.insert(*target);
                        escaped_vals.insert(*val);
                    }
                    MirInst::StoreIndex { target, val, .. } => {
                        escaped_slots.insert(target.clone());
                        escaped_vals.insert(*val);
                    }
                    MirInst::AddrOfLocal { name, .. } => {
                        escaped_slots.insert(name.clone());
                    }
                    MirInst::Call { callee, args, .. } => {
                        // A `pure` scalar-returning callee with zero `inout` params cannot store,
                        // mutate, or return a borrowed `rc = -2` POD object (e.g. `Span.len(sig)`).
                        if !pure_scalar_fns.contains(callee) {
                            for a in args {
                                escaped_vals.insert(*a);
                            }
                        }
                    }
                    MirInst::MethodCall { receiver, args, .. } => {
                        escaped_vals.insert(*receiver);
                        for a in args {
                            escaped_vals.insert(*a);
                        }
                    }
                    MirInst::MemStore { ptr, val, .. } => {
                        escaped_vals.insert(*ptr);
                        escaped_vals.insert(*val);
                    }
                    MirInst::BinOp { lhs, rhs, .. } => {
                        escaped_vals.insert(*lhs);
                        escaped_vals.insert(*rhs);
                    }
                    MirInst::UnaryOp { operand, .. } | MirInst::CastInt { operand, .. } => {
                        escaped_vals.insert(*operand);
                    }
                    _ => {}
                }
            }
            if !is_sret_fn
                && let MirTerminator::Return(Some(rv)) = &bb.term
            {
                escaped_vals.insert(*rv);
            }
        }
        // Propagate escape backward through arbitrary-length local alias chains and SSA block
        // parameters to an exact fixed point using an O(V + E) worklist (no iteration cap!).
        let mut slot_to_stored_vals: BTreeMap<String, Vec<MirVal>> = BTreeMap::new();
        let mut val_to_loaded_slots: BTreeMap<MirVal, Vec<String>> = BTreeMap::new();
        let mut phi_incoming: BTreeMap<MirVal, Vec<MirVal>> = BTreeMap::new();
        for &bi in reachable {
            let bb = &mfn.blocks[bi];
            for inst in &bb.insts {
                match inst {
                    MirInst::StoreLocal { name, val } => {
                        slot_to_stored_vals.entry(name.clone()).or_default().push(*val);
                    }
                    MirInst::LoadLocal { dst, name, .. } => {
                        val_to_loaded_slots.entry(*dst).or_default().push(name.clone());
                    }
                    _ => {}
                }
            }
            for (tgt, args) in taut_mir::verify::terminator_edges(&bb.term) {
                if let Some(&tidx) = id_to_bb.get(&tgt.0) {
                    for (bp, arg) in mfn.blocks[tidx].params.iter().zip(args.iter()) {
                        phi_incoming.entry(bp.val).or_default().push(*arg);
                    }
                }
            }
        }
        let mut val_queue: std::collections::VecDeque<MirVal> =
            escaped_vals.iter().copied().collect();
        let mut slot_queue: std::collections::VecDeque<String> =
            escaped_slots.iter().cloned().collect();
        while !val_queue.is_empty() || !slot_queue.is_empty() {
            while let Some(v) = val_queue.pop_front() {
                if let Some(slots) = val_to_loaded_slots.get(&v) {
                    for s in slots {
                        if escaped_slots.insert(s.clone()) {
                            slot_queue.push_back(s.clone());
                        }
                    }
                }
                if let Some(srcs) = phi_incoming.get(&v) {
                    for &src in srcs {
                        if escaped_vals.insert(src) {
                            val_queue.push_back(src);
                        }
                    }
                }
            }
            while let Some(s) = slot_queue.pop_front() {
                if let Some(vals) = slot_to_stored_vals.get(&s) {
                    for &v in vals {
                        if escaped_vals.insert(v) {
                            val_queue.push_back(v);
                        }
                    }
                }
            }
        }
        let stack_promoted_vals: BTreeSet<MirVal> = stack_candidates
            .into_iter()
            .filter(|v| !escaped_vals.contains(v))
            .collect();
        for &v in &stack_promoted_vals {
            val_ownership.insert(v, ValOwnership::Immortal);
        }
        // Propagate `ValOwnership::Immortal` to an exact fixed point across SSA block parameters
        // (`phi`s) whose EVERY incoming edge argument is `ValOwnership::Immortal` (e.g. `match`/`if`
        // returning stack-promoted POD `Span`s in an `sret` function — zero `taut_rc_alloc`/`free`!).
        loop {
            let mut ch = false;
            for (phi_v, srcs) in &phi_incoming {
                if val_ownership.get(phi_v) != Some(&ValOwnership::Immortal)
                    && !srcs.is_empty()
                    && srcs
                        .iter()
                        .all(|s| val_ownership.get(s) == Some(&ValOwnership::Immortal))
                {
                    val_ownership.insert(*phi_v, ValOwnership::Immortal);
                    ch = true;
                }
            }
            if !ch {
                break;
            }
        }

        // Downgrade any non-escaped local `OwnedRc` slot whose EVERY `StoreLocal` source is
        // `ValOwnership::Immortal` (e.g. `let sig = b"..."`, `let s = "lit"`, `let o = None`) to
        // `SlotOwnership::Scalar` so no redundant `@__tn_rc_dec` / `@taut_rc_free_obj` is emitted!
        let mut non_immortal_slots: BTreeSet<String> = addr_taken_slots.clone();
        let mut stored_slots: BTreeSet<String> = BTreeSet::new();
        for (_, wbs) in &mfn.call_inout_writebacks {
            for (_, s) in wbs {
                non_immortal_slots.insert(s.clone());
            }
        }
        for &bi in reachable {
            for inst in &mfn.blocks[bi].insts {
                match inst {
                    MirInst::StoreLocal { name, val } => {
                        stored_slots.insert(name.clone());
                        if val_ownership.get(val) != Some(&ValOwnership::Immortal) {
                            non_immortal_slots.insert(name.clone());
                        }
                    }
                    MirInst::StoreIndex { target, .. } => {
                        non_immortal_slots.insert(target.clone());
                    }
                    MirInst::MethodCall {
                        inout_slot,
                        inout_field,
                        ..
                    } => {
                        if let Some(s) = inout_slot {
                            non_immortal_slots.insert(s.clone());
                        }
                        if let Some((s, _)) = inout_field {
                            non_immortal_slots.insert(s.clone());
                        }
                    }
                    _ => {}
                }
            }
        }
        let mut immortal_only_slots: BTreeSet<String> = BTreeSet::new();
        for (sname, own) in slot_ownership.iter_mut() {
            if matches!(*own, SlotOwnership::OwnedRc { init_from_param: false })
                && stored_slots.contains(sname)
                && !non_immortal_slots.contains(sname)
            {
                *own = SlotOwnership::Scalar;
                immortal_only_slots.insert(sname.clone());
            }
        }
        if !immortal_only_slots.is_empty() {
            exit_drop_slots.retain(|s| !immortal_only_slots.contains(s));
        }

        stack_promoted_vals
}

#[allow(clippy::too_many_arguments)]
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
        // 6. Identify safe Zero-COW slot move-outs (`xs = push(xs, v)`, `FieldStore`, `StoreIndex`,
        //    `StoreLocal` last-use transfers, and `__rmw_val_*`/`__io_val_*` writebacks)!
        // Precompute which blocks read/touch each slot so we can safely move out `OwnedRc` locals
        // whose final use is a writeback before a later-block or function-exit `DropLocal`.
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

        let single_trap_pred = super::opt_passes::compute_single_trap_preds(mfn, reachable);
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
                            Some(MirValKind::List {
                                flat: ListFlatKind::RcPtr,
                                ..
                            })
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
                    if forbid_slot == Some(slot_name.as_str()) {
                        continue;
                    }
                    if addr_taken_slots.contains(slot_name) {
                        continue;
                    }
                    let Some(&s_own) = slot_ownership.get(slot_name) else {
                        continue;
                    };
                    if !s_own.is_owned_rc_cell() {
                        continue;
                    }
                    // Must be the ONLY use of `arg_v` at `(bid, ii)` and have ZERO uses (including
                    // transitive borrowed children!) at or after `(bid, ii)`.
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
                            super::rc::can_reach_avoiding(bid, ubb, bid, mfn, id_to_bb)
                        }
                    });
                    if same_inst_uses != 1 || v_used_later || child_live_at_or_after {
                        continue;
                    }
                    // Verify `slot_name` was NOT overwritten, dropped, or inout-mutated between `arg_v`'s LoadLocal and `ii`
                    // (including across pure single-predecessor trap-guard chains, e.g. `xs = push(xs, i as Int32)`).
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
                                !is_local_owned_here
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
                                !is_local_owned_here
                                    || inout_slot.as_deref() == Some(slot_name.as_str())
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
                    } else if let Some(chain) =
                        super::opt_passes::single_trap_chain(&single_trap_pred, def_bb, bid)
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
                    if moved_slots_at_inst.contains(&(bid, ii, slot_name.clone())) {
                        continue;
                    }
                    // Verify no OTHER `LoadLocal(slot_name)` (or any transitive borrowed child of it)
                    // defined BEFORE `(bid, ii)` is still live at/after `ii`.
                    let other_load_live = loads_by_slot
                        .get(slot_name)
                        .is_some_and(|lvs| {
                            lvs.iter().any(|&ov| {
                                if ov == arg_v {
                                    return false;
                                }
                                let Some(&(ov_bb, ov_ii)) = val_def_pos.get(&ov) else {
                                    return false;
                                };
                                // Loads defined AFTER `ii` in the same block, or in a block that
                                // cannot reach `bid` (e.g. a loop exit block `bb_3`), cannot have
                                // executed before `(bid, ii)`!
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
                                } else if !can_reach
                                    .get(&ov_bb)
                                    .is_some_and(|rs| rs.contains(&bid))
                                {
                                    return false;
                                }
                                let (ov_eff_uses, _) =
                                    collect_effective_uses(ov, all_uses, borrowed_children);
                                ov_eff_uses.iter().any(|&(ubb, uii)| {
                                    if ubb == bid {
                                        uii.is_none_or(|k| k >= ii)
                                    } else {
                                        // If `ov` was defined in a different block `ov_bb` (e.g.
                                        // a loop condition `while len(xs) < n`), any path that
                                        // re-enters `ov_bb` freshly redefines `ov`.
                                        ubb != ov_bb
                                            && super::rc::can_reach_avoiding(
                                                bid, ubb, ov_bb, mfn, id_to_bb,
                                            )
                                    }
                                })
                            })
                        });
                    if other_load_live {
                        continue;
                    }
                    // Scan forward in `bb.insts[ii + 1..]`:
                    // - If `slot_name` is overwritten or dropped before any read, moving out is safe!
                    // - For function-local `OwnedRc` (non-address-taken), unrelated calls CANNOT alias it,
                    //   and if we reach end of `bb` with no read in `bb` AND no read in any block reachable
                    //   from `bid`, moving out is also 100% safe!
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
                            MirInst::Call { .. } | MirInst::MethodCall { .. }
                                if !is_local_owned =>
                            {
                                // `InoutParam` / `AsyncFrameVar`: conservative stop on intervening calls!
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

        // Compute exact first-dead frontier blocks for spilled `__mir_own_*` slots so cross-block
        // temps (like `match w.upgrade()` scrutinees) drop immediately upon exiting the match instead
        // of lingering until function exit!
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
            // Backward BFS from `v_use_bbs \ {def_bb}` stopping before `def_bb` computes exact
            // SSA live-in blocks without crossing loop backedges back into `def_bb`.
            let mut live_in: BTreeSet<u32> = BTreeSet::new();
            let mut work: Vec<u32> = v_use_bbs
                .iter()
                .copied()
                .filter(|&u| u != def_bb)
                .collect();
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
