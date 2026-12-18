//! Moving `Match` Scrutinee Payload Extraction (`DEF-213`).
//!
//! Identifies `MirInst::EnumFieldLoad` instructions that can move RC payload ownership out of a
//! dying, non-escaping boxed enum scrutinee (including `match mem.take(reg[0].inst, None)`,
//! direct `match make_opt()`, and dead owned local `match opt`) with zero CoW clones when the
//! enum shell is uniquely owned at runtime (`hdr == 1 || hdr == -2`).
//!
//! Runtime codegen (`lower_aggr.rs`) emits a branch (`emo_uniq_*` / `emo_sh_*`) checking
//! `ptr[-8] == 1 || -2`: when unique, it zeroes the extracted payload slot in-place so the
//! subsequent `@__kova_drop_enum_*` skips the moved field while still dropping any unextracted
//! sibling fields; when shared (`rc >= 2`), it fails closed to `rc_inc` without mutating the
//! shared shell.

use std::collections::{BTreeMap, BTreeSet};
use taut_mir::{BlockId, MirFunction, MirInst, MirTerminator, MirVal};

use super::drop_ir::RecordDropGraph;
use super::flat_enum::FlatEnumRegistry;
use super::prep::KovaProgramMeta;
use super::record_cow::is_cow_rc_ty;
use super::types::{KirScalar, LayoutTables};

/// True if `tn_opt` may have a custom user `impl Drop` destructor (fail-closed if type name is
/// missing while `meta.drop_types` is non-empty). Moving-match payload slot-zeroing and raw
/// shell-free MUST NEVER zero or discard payloads of custom-`Drop` enums.
pub(crate) fn ty_has_custom_drop(tn_opt: Option<&str>, meta: Option<&KovaProgramMeta>) -> bool {
    let Some(m) = meta else {
        return false;
    };
    if m.drop_types.is_empty() {
        return false;
    }
    let Some(tn) = tn_opt else {
        return true;
    };
    if m.drop_types.contains(tn) {
        return true;
    }
    let stripped = super::types::strip_type_generics(tn);
    if m.drop_types.contains(&stripped) {
        return true;
    }
    let short = stripped.rsplit('.').next().unwrap_or(&stripped);
    if m.drop_types.contains(short) {
        return true;
    }
    let mono_base = short.split("__mono__").next().unwrap_or(short);
    m.drop_types.contains(mono_base)
}

/// Returns the set of `EnumFieldLoad` `dst` `MirVal`s eligible for slot-zeroing moving extraction.
#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_moving_enum_slot_unwraps(
    f: &MirFunction,
    val_tys: &BTreeMap<MirVal, KirScalar>,
    val_ty_names: &BTreeMap<MirVal, String>,
    escaping_locals: &BTreeSet<String>,
    dead_return_enum_allocs: &BTreeSet<MirVal>,
    moving_tuple_unwraps: &BTreeSet<MirVal>,
    record_drop_graph: &RecordDropGraph,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    flat_enums: &FlatEnumRegistry,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) -> BTreeSet<MirVal> {
    let mut moving: BTreeSet<MirVal> = BTreeSet::new();
    if !uses_taut_rt || f.blocks.is_empty() {
        return moving;
    }

    let is_owned_droppable_enum = |v: MirVal| -> bool {
        if val_tys.get(&v) != Some(&KirScalar::Ptr) {
            return false;
        }
        let Some(tn) = val_ty_names.get(&v).map(String::as_str) else {
            return false;
        };
        super::rec_rc::is_rc_rec_or_enum_ty(
            Some(tn),
            layouts,
            unboxed_scalar_records,
            flat_pod_enabled,
            meta,
        ) && record_drop_graph.enum_drop_key_for(Some(tn)).is_some()
    };

    let is_movable_payload = |v: MirVal| -> bool {
        if val_tys.get(&v) != Some(&KirScalar::Ptr) {
            return false;
        }
        let tn = val_ty_names.get(&v).map(String::as_str);
        is_cow_rc_ty(tn, flat_pod_enabled, meta)
            || super::rec_rc::is_rc_rec_or_enum_ty(
                tn,
                layouts,
                unboxed_scalar_records,
                flat_pod_enabled,
                meta,
            )
    };

    // 1. Build reachable CFG matching `RecRcPlan` & `compute_moving_tuple_unwraps`.
    let reachable = super::reclaim::compute_reachable_block_ids(f);
    let mut succs: BTreeMap<BlockId, Vec<BlockId>> = BTreeMap::new();
    let mut preds: BTreeMap<BlockId, Vec<BlockId>> = BTreeMap::new();
    let mut incoming_bp: BTreeMap<(BlockId, usize), Vec<MirVal>> = BTreeMap::new();
    let mut blk_by_id: BTreeMap<BlockId, &taut_mir::BasicBlock> = BTreeMap::new();
    for bb in &f.blocks {
        blk_by_id.insert(bb.id, bb);
        if !reachable.contains(&bb.id) || super::reclaim::block_always_traps(bb) {
            succs.insert(bb.id, Vec::new());
            continue;
        }
        let ss = match &bb.term {
            MirTerminator::Jump { target, args } => {
                for (k, a) in args.iter().enumerate() {
                    incoming_bp.entry((*target, k)).or_default().push(*a);
                }
                vec![*target]
            }
            MirTerminator::Branch {
                then_bb,
                then_args,
                else_bb,
                else_args,
                ..
            } => {
                for (k, a) in then_args.iter().enumerate() {
                    incoming_bp.entry((*then_bb, k)).or_default().push(*a);
                }
                for (k, a) in else_args.iter().enumerate() {
                    incoming_bp.entry((*else_bb, k)).or_default().push(*a);
                }
                if then_bb == else_bb {
                    vec![*then_bb]
                } else {
                    vec![*then_bb, *else_bb]
                }
            }
            _ => Vec::new(),
        };
        for &s in &ss {
            preds.entry(s).or_default().push(bb.id);
        }
        succs.insert(bb.id, ss);
    }

    let entry = f.blocks[0].id;
    let is_loop_hdr = |hdr: BlockId| -> bool {
        let Some(ps) = preds.get(&hdr) else {
            return false;
        };
        let mut without_hdr = BTreeSet::new();
        if entry != hdr {
            let mut st = vec![entry];
            while let Some(c) = st.pop() {
                if c == hdr || !without_hdr.insert(c) {
                    continue;
                }
                if let Some(ns) = succs.get(&c) {
                    st.extend(ns.iter().copied());
                }
            }
        }
        ps.iter()
            .any(|p| *p == hdr || (reachable.contains(p) && !without_hdr.contains(p)))
    };

    // 2. Collect all owned-origin boxed enum SSA values (and unit enum stores for slot purity).
    let extern_fns = meta.map(|m| &m.extern_fns);
    let dead_bparams = taut_mir::perceus::compute_dead_block_params(f);
    let mut def_loc: BTreeMap<MirVal, (BlockId, Option<usize>)> = BTreeMap::new();
    let mut owned_enum_vals: BTreeSet<MirVal> = BTreeSet::new();
    let mut unit_enum_allocs: BTreeSet<MirVal> = BTreeSet::new();
    let mut load_local_info: BTreeMap<MirVal, (String, BlockId, usize)> = BTreeMap::new();
    let mut loads_by_slot: BTreeMap<String, Vec<MirVal>> = BTreeMap::new();

    for bb in &f.blocks {
        if !reachable.contains(&bb.id) {
            continue;
        }
        let loop_hdr = !bb.params.is_empty() && is_loop_hdr(bb.id);
        if !loop_hdr {
            for (k, bp) in bb.params.iter().enumerate() {
                if !dead_bparams.contains(&bp.val)
                    && is_owned_droppable_enum(bp.val)
                    && incoming_bp
                        .get(&(bb.id, k))
                        .is_some_and(|v| !v.is_empty())
                {
                    def_loc.insert(bp.val, (bb.id, None));
                    owned_enum_vals.insert(bp.val);
                }
            }
        }
        for (ii, inst) in bb.insts.iter().enumerate() {
            match inst {
                MirInst::AllocEnum { dst, fields, .. } if is_owned_droppable_enum(*dst) => {
                    def_loc.insert(*dst, (bb.id, Some(ii)));
                    if fields.is_empty() {
                        unit_enum_allocs.insert(*dst);
                    } else if !dead_return_enum_allocs.contains(dst) {
                        owned_enum_vals.insert(*dst);
                    }
                }
                MirInst::Call { dst, callee, .. }
                    if is_owned_droppable_enum(*dst)
                        && !matches!(callee.as_str(), "__closure_get" | "__cell_get")
                        && extern_fns.is_none_or(|ef| !ef.contains_key(callee)) =>
                {
                    def_loc.insert(*dst, (bb.id, Some(ii)));
                    owned_enum_vals.insert(*dst);
                }
                MirInst::MethodCall { dst, .. } if is_owned_droppable_enum(*dst) => {
                    def_loc.insert(*dst, (bb.id, Some(ii)));
                    owned_enum_vals.insert(*dst);
                }
                MirInst::LoadIndex { dst, target, .. }
                    if is_owned_droppable_enum(*dst)
                        && flat_enums.is_scalar_payload_list(
                            val_ty_names.get(target).map(String::as_str),
                        ) =>
                {
                    def_loc.insert(*dst, (bb.id, Some(ii)));
                    owned_enum_vals.insert(*dst);
                }
                MirInst::TupleLoad { dst, .. }
                    if is_owned_droppable_enum(*dst) && moving_tuple_unwraps.contains(dst) =>
                {
                    def_loc.insert(*dst, (bb.id, Some(ii)));
                    owned_enum_vals.insert(*dst);
                }
                MirInst::LoadLocal { dst, name, .. } if is_owned_droppable_enum(*dst) => {
                    def_loc.insert(*dst, (bb.id, Some(ii)));
                    load_local_info.insert(*dst, (name.clone(), bb.id, ii));
                    loads_by_slot.entry(name.clone()).or_default().push(*dst);
                }
                MirInst::EnumFieldLoad { dst, .. } => {
                    def_loc.insert(*dst, (bb.id, Some(ii)));
                }
                _ => {}
            }
        }
    }

    // 3. Collect all uses & `EnumFieldLoad`s. Every non-`EnumTagEq`/non-`EnumFieldLoad` use
    //    disqualifies `target` as a non-escaping match scrutinee.
    let mut disqualified: BTreeSet<MirVal> = BTreeSet::new();
    // target -> Vec<(bb_id, inst_idx, dst, field_index)>
    let mut enum_loads_by_target: BTreeMap<MirVal, Vec<(BlockId, usize, MirVal, usize)>> =
        BTreeMap::new();
    let mut val_uses: BTreeMap<MirVal, Vec<(BlockId, Option<usize>)>> = BTreeMap::new();
    for bb in &f.blocks {
        if !reachable.contains(&bb.id) {
            continue;
        }
        for (ii, inst) in bb.insts.iter().enumerate() {
            super::ssa_opt::visit_inst_uses(inst, |v| {
                val_uses.entry(v).or_default().push((bb.id, Some(ii)));
            });
            match inst {
                MirInst::EnumTagEq { .. } => {}
                MirInst::EnumFieldLoad {
                    dst, target, index, ..
                } => {
                    enum_loads_by_target
                        .entry(*target)
                        .or_default()
                        .push((bb.id, ii, *dst, *index));
                }
                _ => {
                    super::ssa_opt::visit_inst_uses(inst, |v| {
                        disqualified.insert(v);
                    });
                }
            }
        }
        super::ssa_opt::visit_term_uses(&bb.term, |v| {
            val_uses.entry(v).or_default().push((bb.id, None));
            disqualified.insert(v);
        });
    }
    if enum_loads_by_target.is_empty() {
        return moving;
    }

    // 4. Identify owned non-param, non-escaping local enum slots (e.g., `__io_res_N` from
    //    `mem.take(...)` or local `var opt = Some(...)` / `var opt = make_opt()`).
    let param_names: BTreeSet<&str> = f.params.iter().map(|(n, _)| n.as_str()).collect();
    let mut stores_by_slot: BTreeMap<String, Vec<MirVal>> = BTreeMap::new();
    for bb in &f.blocks {
        if !reachable.contains(&bb.id) {
            continue;
        }
        for inst in &bb.insts {
            if let MirInst::StoreLocal { name, val } = inst {
                stores_by_slot.entry(name.clone()).or_default().push(*val);
            }
        }
    }
    let mut owned_enum_slots: BTreeSet<String> = BTreeSet::new();
    loop {
        let mut changed = false;
        for (slot, vals) in &stores_by_slot {
            if owned_enum_slots.contains(slot)
                || param_names.contains(slot.as_str())
                || escaping_locals.contains(slot)
                || slot.starts_with("__mir_rmw_")
                || vals.is_empty()
            {
                continue;
            }
            let all_owned_origin = vals.iter().all(|v| {
                owned_enum_vals.contains(v)
                    || unit_enum_allocs.contains(v)
                    || load_local_info
                        .get(v)
                        .is_some_and(|(src, _, _)| owned_enum_slots.contains(src))
            });
            if all_owned_origin && owned_enum_slots.insert(slot.clone()) {
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // 5. Exact backward local liveness for `owned_enum_slots` to determine dead `LoadLocal(slot)`.
    let inst_reads_slot = |inst: &MirInst, slot: &str| -> bool {
        match inst {
            MirInst::LoadLocal { name, .. }
            | MirInst::AddrOfLocal { name, .. }
            | MirInst::StoreIndex { target: name, .. } => name == slot,
            MirInst::Call { dst, .. } => f
                .call_inout_writebacks
                .get(dst)
                .is_some_and(|wbs| wbs.iter().any(|(_, s)| s == slot)),
            MirInst::MethodCall {
                dst,
                inout_slot,
                inout_field,
                ..
            } => {
                inout_slot.as_deref() == Some(slot)
                    || inout_field.as_ref().is_some_and(|(s, _)| s == slot)
                    || f.call_inout_writebacks
                        .get(dst)
                        .is_some_and(|wbs| wbs.iter().any(|(_, s)| s == slot))
            }
            _ => false,
        }
    };
    let inst_writes_slot = |inst: &MirInst, slot: &str| -> bool {
        match inst {
            MirInst::StoreLocal { name, .. } => name == slot,
            MirInst::Call { dst, .. } => f
                .call_inout_writebacks
                .get(dst)
                .is_some_and(|wbs| wbs.iter().any(|(_, s)| s == slot)),
            MirInst::MethodCall {
                dst,
                inout_slot,
                inout_field,
                ..
            } => {
                inout_slot.as_deref() == Some(slot)
                    || inout_field.as_ref().is_some_and(|(s, _)| s == slot)
                    || f.call_inout_writebacks
                        .get(dst)
                        .is_some_and(|wbs| wbs.iter().any(|(_, s)| s == slot))
            }
            _ => false,
        }
    };

    let mut use_before_def: BTreeMap<BlockId, BTreeSet<String>> = BTreeMap::new();
    let mut def_before_use: BTreeMap<BlockId, BTreeSet<String>> = BTreeMap::new();
    if !owned_enum_slots.is_empty() {
        for bb in &f.blocks {
            if !reachable.contains(&bb.id) {
                continue;
            }
            let mut ub = BTreeSet::new();
            let mut db = BTreeSet::new();
            for inst in &bb.insts {
                for slot in &owned_enum_slots {
                    if inst_reads_slot(inst, slot) && !db.contains(slot) {
                        ub.insert(slot.clone());
                    }
                    if matches!(inst, MirInst::StoreLocal { name, .. } if name == slot)
                        && !ub.contains(slot)
                    {
                        db.insert(slot.clone());
                    }
                }
            }
            use_before_def.insert(bb.id, ub);
            def_before_use.insert(bb.id, db);
        }
    }
    let mut live_in: BTreeMap<BlockId, BTreeSet<String>> = BTreeMap::new();
    let mut live_out: BTreeMap<BlockId, BTreeSet<String>> = BTreeMap::new();
    if !owned_enum_slots.is_empty() {
        loop {
            let mut changed = false;
            for bb in f.blocks.iter().rev() {
                if !reachable.contains(&bb.id) {
                    continue;
                }
                let mut out_set: BTreeSet<String> = BTreeSet::new();
                if let Some(ss) = succs.get(&bb.id) {
                    for &s in ss {
                        if let Some(sin) = live_in.get(&s) {
                            out_set.extend(sin.iter().cloned());
                        }
                    }
                }
                let mut in_set = use_before_def.get(&bb.id).cloned().unwrap_or_default();
                let db = def_before_use.get(&bb.id);
                for v in &out_set {
                    if db.is_none_or(|d| !d.contains(v)) {
                        in_set.insert(v.clone());
                    }
                }
                if live_out.get(&bb.id) != Some(&out_set) || live_in.get(&bb.id) != Some(&in_set) {
                    live_out.insert(bb.id, out_set);
                    live_in.insert(bb.id, in_set);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }

    // Helper: can `from_bb`'s successors reach `target_bb` without visiting `avoid_bb`?
    let can_reach_avoiding = |from_bb: BlockId, target_bb: BlockId, avoid_bb: BlockId| -> bool {
        if target_bb == avoid_bb {
            return false;
        }
        let mut visited: BTreeSet<BlockId> = BTreeSet::new();
        let mut stack: Vec<BlockId> = succs
            .get(&from_bb)
            .map(|ss| {
                ss.iter()
                    .copied()
                    .filter(|&b| b != avoid_bb)
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();
        while let Some(cur) = stack.pop() {
            if cur == target_bb {
                return true;
            }
            if visited.insert(cur)
                && let Some(ns) = succs.get(&cur)
            {
                for &n in ns {
                    if n != avoid_bb {
                        stack.push(n);
                    }
                }
            }
        }
        false
    };

    // Helper: can a write to `slot` occur on any CFG path from `(def_bb, def_ii + 1)` to any
    // `EnumFieldLoad` of `target` before reaching that load (avoiding re-entering `def_bb`)?
    let slot_written_before_any_load =
        |slot: &str, def_bb: BlockId, def_ii: usize, loads: &[(BlockId, usize, MirVal, usize)]| -> bool {
            let mut loads_by_bb: BTreeMap<BlockId, usize> = BTreeMap::new();
            for &(lbb, lii, _, _) in loads {
                loads_by_bb
                    .entry(lbb)
                    .and_modify(|m| *m = (*m).max(lii))
                    .or_insert(lii);
            }
            let Some(dbb) = blk_by_id.get(&def_bb) else {
                return true;
            };
            let mut saw_write_in_def = false;
            for (k, inst) in dbb.insts.iter().enumerate().skip(def_ii + 1) {
                if loads_by_bb.get(&def_bb).is_some_and(|&max_l| k <= max_l)
                    && saw_write_in_def
                    && loads.iter().any(|&(lbb, lii, _, _)| lbb == def_bb && lii == k)
                {
                    return true;
                }
                if inst_writes_slot(inst, slot) {
                    saw_write_in_def = true;
                }
            }
            // BFS over `(bb_id, saw_write_on_path)` from `succs[def_bb]` avoiding `def_bb`.
            let mut visited: BTreeSet<(BlockId, bool)> = BTreeSet::new();
            let mut stack: Vec<(BlockId, bool)> = succs
                .get(&def_bb)
                .map(|ss| {
                    ss.iter()
                        .copied()
                        .filter(|&b| b != def_bb)
                        .map(|b| (b, saw_write_in_def))
                        .collect()
                })
                .unwrap_or_default();
            while let Some((cur, mut wrote)) = stack.pop() {
                if !visited.insert((cur, wrote)) {
                    continue;
                }
                let Some(cbb) = blk_by_id.get(&cur) else {
                    continue;
                };
                for (k, inst) in cbb.insts.iter().enumerate() {
                    if wrote && loads.iter().any(|&(lbb, lii, _, _)| lbb == cur && lii == k) {
                        return true;
                    }
                    if inst_writes_slot(inst, slot) {
                        wrote = true;
                    }
                }
                if let Some(ns) = succs.get(&cur) {
                    for &n in ns {
                        if n != def_bb {
                            stack.push((n, wrote));
                        }
                    }
                }
            }
            false
        };

    // Collect direct projection children (`EnumFieldLoad`/`FieldLoad`/`TupleLoad`/`LoadIndex`)
    // so `is_dead_owned_slot_target` also rejects when an earlier `LoadLocal(slot)` has a live
    // borrowed child spanning `(def_bb, def_ii)`.
    let mut proj_children: BTreeMap<MirVal, Vec<MirVal>> = BTreeMap::new();
    for bb in &f.blocks {
        if !reachable.contains(&bb.id) {
            continue;
        }
        for inst in &bb.insts {
            match inst {
                MirInst::EnumFieldLoad { dst, target, .. }
                | MirInst::FieldLoad { dst, target, .. }
                | MirInst::TupleLoad { dst, target, .. }
                | MirInst::LoadIndex { dst, target, .. } => {
                    proj_children.entry(*target).or_default().push(*dst);
                }
                _ => {}
            }
        }
    }

    // Helper: is `target = LoadLocal(slot)` a strictly dead owned enum slot?
    let is_dead_owned_slot_target =
        |target: MirVal, loads: &[(BlockId, usize, MirVal, usize)]| -> bool {
            let Some((slot, def_bb, def_ii)) = load_local_info.get(&target) else {
                return false;
            };
            if !owned_enum_slots.contains(slot) {
                return false;
            }
            let Some(dbb) = blk_by_id.get(def_bb) else {
                return false;
            };
            // Check exact local liveness immediately after `(def_bb, def_ii)`.
            let mut is_live = live_out.get(def_bb).is_some_and(|s| s.contains(slot));
            for inst in dbb.insts[*def_ii + 1..].iter().rev() {
                if matches!(inst, MirInst::StoreLocal { name, .. } if name == slot) {
                    is_live = false;
                }
                if inst_reads_slot(inst, slot) {
                    is_live = true;
                }
            }
            if is_live {
                return false;
            }
            // Reject if any other `LoadLocal(slot)` (or a transitive borrowed projection thereof)
            // has a use live at or after `(def_bb, def_ii)`.
            if let Some(lvs) = loads_by_slot.get(slot) {
                let mut check_stack: Vec<MirVal> = Vec::new();
                let mut seen: BTreeSet<MirVal> = BTreeSet::new();
                for &ov in lvs {
                    if ov != target && seen.insert(ov) {
                        check_stack.push(ov);
                    }
                }
                while let Some(cur) = check_stack.pop() {
                    if let Some(ouses) = val_uses.get(&cur) {
                        for &(ubb, uii) in ouses {
                            if ubb == *def_bb {
                                if uii.is_none_or(|k| k >= *def_ii) {
                                    return false;
                                }
                            } else if can_reach_avoiding(*def_bb, ubb, *def_bb) {
                                return false;
                            }
                        }
                    }
                    if let Some(kids) = proj_children.get(&cur) {
                        for &kid in kids {
                            if seen.insert(kid) {
                                check_stack.push(kid);
                            }
                        }
                    }
                }
            }
            // Reject if `slot` could be overwritten (dropping the old enum shell) before any
            // `EnumFieldLoad` of `target`.
            if slot_written_before_any_load(slot, *def_bb, *def_ii, loads) {
                return false;
            }
            true
        };

    // 6. Fixpoint over nested moving enum payload extractions (`Some(Some(x))`).
    loop {
        let mut changed = false;
        for (&target, loads) in &enum_loads_by_target {
            if disqualified.contains(&target)
                || ty_has_custom_drop(val_ty_names.get(&target).map(String::as_str), meta)
            {
                continue;
            }
            let Some(&(def_bb, _)) = def_loc.get(&target) else {
                continue;
            };
            let target_ok =
                owned_enum_vals.contains(&target) || is_dead_owned_slot_target(target, loads);
            if !target_ok {
                continue;
            }
            for &(lbb, lii, dst, idx) in loads {
                if moving.contains(&dst)
                    || !is_movable_payload(dst)
                    || val_uses.get(&dst).is_none_or(Vec::is_empty)
                {
                    continue;
                }
                // Path-exclusivity: NO other `EnumFieldLoad` on `(target, idx)` may be reachable
                // after `(lbb, lii)` without passing through `def_bb` (rejects guard-failure
                // fallthrough, nested fallback fallthrough, and outer-enum loop re-reads!).
                let re_read_reachable = loads.iter().any(|&(obb, oii, _, oidx)| {
                    if oidx != idx {
                        return false;
                    }
                    if obb == lbb && oii > lii {
                        return true;
                    }
                    can_reach_avoiding(lbb, obb, def_bb)
                });
                if re_read_reachable {
                    continue;
                }
                if moving.insert(dst) {
                    changed = true;
                    if is_owned_droppable_enum(dst) {
                        owned_enum_vals.insert(dst);
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    moving
}
