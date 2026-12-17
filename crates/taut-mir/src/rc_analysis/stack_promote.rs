//! Shared Escape-Worklist Stack-Pinned POD Promotion, Immortal Phi Fixed-Point,
//! and Immortal-Only Slot Downgrade Pass.
//!
//! Pure backend-agnostic MIR analysis identifying non-escaping scalar-only `AllocTuple`,
//! `AllocEnum`, and POD `AllocRecord` allocations (`rc = -2` stack slots) and downgrading
//! local RC slots that only ever hold `ValOwnership::Immortal` handles to `SlotOwnership::Scalar`.

use super::{MirRcConfig, MirRcHooks, SlotOwnership, ValOwnership};
use crate::{MirFunction, MirInst, MirTerminator, MirVal};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// Computes stack-promoted POD aggregate SSA values (`rc = -2`), propagates `ValOwnership::Immortal`
/// across SSA block parameters, and downgrades purely-immortal `OwnedRc` slots to `Scalar`.
#[allow(clippy::too_many_arguments)]
pub fn compute_stack_promoted_and_immortal_slots(
    mfn: &MirFunction,
    reachable: &[usize],
    id_to_bb: &BTreeMap<u32, usize>,
    hooks: &dyn MirRcHooks,
    config: &MirRcConfig<'_>,
    addr_taken_slots: &BTreeSet<String>,
    slot_ownership: &mut BTreeMap<String, SlotOwnership>,
    val_ownership: &mut BTreeMap<MirVal, ValOwnership>,
    exit_drop_slots: &mut Vec<String>,
) -> BTreeSet<MirVal> {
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
                    if !in_loop
                        && !elems.is_empty()
                        && elems.iter().all(|e| !hooks.is_val_rc(*e))
                    {
                        stack_candidates.insert(*dst);
                    }
                    for e in elems {
                        escaped_vals.insert(*e);
                    }
                }
                MirInst::AllocEnum { dst, fields, .. } => {
                    if !in_loop
                        && !fields.is_empty()
                        && fields.iter().all(|e| !hooks.is_val_rc(*e))
                    {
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
                    let loop_safe_verified = config.stack_promotable_vars.is_some_and(|sp| {
                        stored_to_slots.get(dst).is_some_and(|slots| {
                            !slots.is_empty() && slots.iter().all(|s| sp.contains(s))
                        })
                    });
                    if (!in_loop || loop_safe_verified)
                        && !hooks.is_elided_heap_val(*dst)
                        && !fields.is_empty()
                        && fields.len() <= 8
                        && hooks.stack_promote_pod_record_ok(record)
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
                    if !hooks.is_pure_scalar_fn(callee) {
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
        if !config.is_sret_fn
            && let MirTerminator::Return(Some(rv)) = &bb.term
        {
            escaped_vals.insert(*rv);
        }
    }

    // O(V + E) backward worklist escape propagation through arbitrary local alias chains & phis.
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
        for (tgt, args) in crate::verify::terminator_edges(&bb.term) {
            if let Some(&tidx) = id_to_bb.get(&tgt.0) {
                for (bp, arg) in mfn.blocks[tidx].params.iter().zip(args.iter()) {
                    phi_incoming.entry(bp.val).or_default().push(*arg);
                }
            }
        }
    }
    let mut val_queue: VecDeque<MirVal> = escaped_vals.iter().copied().collect();
    let mut slot_queue: VecDeque<String> = escaped_slots.iter().cloned().collect();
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

    // Propagate `ValOwnership::Immortal` across block parameters whose every incoming arg is Immortal.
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

    // Downgrade non-escaped local `OwnedRc` slots whose every stored value is `Immortal` to `Scalar`.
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
