//! Fail-Closed Perceus `MirRcPlan` Static Invariant Verifier.
//!
//! Independently audits any computed `MirRcPlan` before backends emit code, catching:
//! 1. **Double-move of `FreshOwned` SSA values**: every `FreshOwned` `MirVal` has at most one
//!    owning move in `plan.move_sites`.
//! 2. **Move / drop / spill mutual exclusion**: a `FreshOwned` `MirVal` is moved, spilled, OR
//!    dropped inline — never two at once (eliminating use-after-move & double-drop).
//! 3. **Owned-value conservation**: every `FreshOwned` `MirVal` in `plan.val_ownership` is
//!    accounted for by a move, a spill (with matching `exit_drop_slots` entry), or an inline drop
//!    (eliminating leaked temporaries).
//! 4. **Retain-on-def consistency**: every `v` in `plan.retain_on_def` MUST be `FreshOwned`.
//! 5. **`DropLocal` `ZeroOnlyTransfer` consistency**: every `ZeroOnlyTransfer(v)` targets an
//!    actual `MirInst::DropLocal` of an `OwnedRc` slot, and `v` is `FreshOwned` and tracked in
//!    `zero_only_transfer_vals`.
//! 6. **Slot move-out soundness**: every `slot_move_outs` entry moves a `Borrowed` value out of
//!    an `is_owned_rc_cell()` slot, with at most one move-out per `(bb, inst, slot)`.
//! 7. **Exit-drop slot uniqueness & ownership**: `exit_drop_slots` contains no duplicates, and
//!    every non-spilled slot in `exit_drop_slots` is `SlotOwnership::OwnedRc`.
//! 8. **Moving tuple-load soundness**: every `moving_tuple_loads` entry is a reachable `TupleLoad`
//!    whose `dst` and `target` are both `FreshOwned`, taking each `(target, index)` at most once.
//! 9. **Moving enum-load soundness**: every `moving_enum_loads` entry is a reachable `EnumFieldLoad`
//!    whose `dst` is `FreshOwned`, whose `target` has no custom `Drop` impl and is `FreshOwned` or
//!    an `OwnedRc` `LoadLocal`, with no reachable re-read of `(target, index)`.

use super::{ConsumeSite, DropLocalAction, MirRcPlan, SlotOwnership, ValOwnership};
use crate::verify::MirVerifyError;
use crate::{BlockId, MirFunction, MirInst, MirVal};
use std::collections::{BTreeMap, BTreeSet};

/// Independently verifies all 9 Perceus RC soundness invariants on `plan` for `mfn`.
/// Executes unconditionally in debug, test, and release builds (fail-closed).
pub fn verify_mir_rc_plan(
    mfn: &MirFunction,
    reachable: &[usize],
    plan: &MirRcPlan,
) -> Result<(), Vec<MirVerifyError>> {
    let mut errs: Vec<MirVerifyError> = Vec::new();
    let entry_block = mfn.blocks.first().map_or(BlockId(0), |b| b.id);

    let id_to_bb: BTreeMap<u32, usize> = mfn
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id.0, i))
        .collect();
    let reach_set: BTreeSet<usize> = reachable.iter().copied().collect();

    // Index every reachable SSA definition so unreachable/synthetic metadata is checked accurately.
    let mut val_def_bb: BTreeMap<MirVal, BlockId> = BTreeMap::new();
    for &bi in reachable {
        let bb = &mfn.blocks[bi];
        for bp in &bb.params {
            val_def_bb.insert(bp.val, bb.id);
        }
        for inst in &bb.insts {
            if let Some((dst, _)) = crate::verify::inst_def(inst) {
                val_def_bb.insert(dst, bb.id);
            }
        }
    }

    // 1. Check `move_sites`: every moved `MirVal` must be `FreshOwned` and appear at most once.
    let mut move_counts: BTreeMap<MirVal, usize> = BTreeMap::new();
    for &(_site, v) in &plan.move_sites {
        *move_counts.entry(v).or_insert(0) += 1;
        if plan.val_ownership.get(&v) != Some(&ValOwnership::FreshOwned) {
            errs.push(MirVerifyError {
                fn_name: mfn.name.clone(),
                block: val_def_bb.get(&v).copied().unwrap_or(entry_block),
                message: format!(
                    "RC plan error: move_sites contains non-FreshOwned value %{} ({:?})",
                    v.0,
                    plan.val_ownership.get(&v)
                ),
            });
        }
    }
    for (&v, &cnt) in &move_counts {
        if cnt > 1 {
            errs.push(MirVerifyError {
                fn_name: mfn.name.clone(),
                block: val_def_bb.get(&v).copied().unwrap_or(entry_block),
                message: format!(
                    "RC plan error: FreshOwned value %{} moved {} times (use-after-move / double-move)",
                    v.0, cnt
                ),
            });
        }
    }

    // Collect inline drops (`drops_after_inst` + `drops_before_term`) and detect double-drops.
    let mut inline_drop_counts: BTreeMap<MirVal, usize> = BTreeMap::new();
    for (&(bid, _), vals) in &plan.drops_after_inst {
        for &v in vals {
            *inline_drop_counts.entry(v).or_insert(0) += 1;
            if plan.val_ownership.get(&v) != Some(&ValOwnership::FreshOwned) {
                errs.push(MirVerifyError {
                    fn_name: mfn.name.clone(),
                    block: BlockId(bid),
                    message: format!(
                        "RC plan error: drops_after_inst drops non-FreshOwned value %{}",
                        v.0
                    ),
                });
            }
        }
    }
    for (&bid, vals) in &plan.drops_before_term {
        for &v in vals {
            *inline_drop_counts.entry(v).or_insert(0) += 1;
            if plan.val_ownership.get(&v) != Some(&ValOwnership::FreshOwned) {
                errs.push(MirVerifyError {
                    fn_name: mfn.name.clone(),
                    block: BlockId(bid),
                    message: format!(
                        "RC plan error: drops_before_term drops non-FreshOwned value %{}",
                        v.0
                    ),
                });
            }
        }
    }
    for (&v, &cnt) in &inline_drop_counts {
        if cnt > 1 {
            errs.push(MirVerifyError {
                fn_name: mfn.name.clone(),
                block: val_def_bb.get(&v).copied().unwrap_or(entry_block),
                message: format!(
                    "RC plan error: FreshOwned value %{} scheduled for {} inline drops (double-drop)",
                    v.0, cnt
                ),
            });
        }
    }

    // 7. Exit-drop slot uniqueness & ownership validation.
    let mut exit_slot_set: BTreeSet<&str> = BTreeSet::new();
    let spilled_slot_names: BTreeSet<&str> = plan
        .spilled_owned_slots
        .values()
        .map(String::as_str)
        .collect();
    for s in &plan.exit_drop_slots {
        if !exit_slot_set.insert(s.as_str()) {
            errs.push(MirVerifyError {
                fn_name: mfn.name.clone(),
                block: entry_block,
                message: format!("RC plan error: duplicate slot `{}` in exit_drop_slots", s),
            });
        }
        if !spilled_slot_names.contains(s.as_str())
            && !plan
                .slot_ownership
                .get(s)
                .is_some_and(|o| o.drops_on_scope_exit())
        {
            errs.push(MirVerifyError {
                fn_name: mfn.name.clone(),
                block: entry_block,
                message: format!(
                    "RC plan error: exit_drop_slots contains non-OwnedRc slot `{}` ({:?})",
                    s,
                    plan.slot_ownership.get(s)
                ),
            });
        }
    }

    // 2 & 3. Mutual exclusion + conservation across every reachable `FreshOwned` SSA value.
    for (&v, &own) in &plan.val_ownership {
        if own != ValOwnership::FreshOwned || !val_def_bb.contains_key(&v) {
            continue;
        }
        let is_moved = move_counts.contains_key(&v);
        let is_spilled = plan.spilled_owned_slots.contains_key(&v);
        let is_dropped = inline_drop_counts.contains_key(&v);
        let modes = usize::from(is_moved) + usize::from(is_spilled) + usize::from(is_dropped);
        if modes == 0 {
            errs.push(MirVerifyError {
                fn_name: mfn.name.clone(),
                block: val_def_bb[&v],
                message: format!(
                    "RC plan error: FreshOwned value %{} is neither moved, spilled, nor dropped (leak)",
                    v.0
                ),
            });
        } else if modes > 1 {
            errs.push(MirVerifyError {
                fn_name: mfn.name.clone(),
                block: val_def_bb[&v],
                message: format!(
                    "RC plan error: FreshOwned value %{} has conflicting dispositions (moved={}, spilled={}, dropped={})",
                    v.0, is_moved, is_spilled, is_dropped
                ),
            });
        }
        if let Some(sp_name) = plan.spilled_owned_slots.get(&v)
            && !exit_slot_set.contains(sp_name.as_str())
        {
            errs.push(MirVerifyError {
                fn_name: mfn.name.clone(),
                block: val_def_bb[&v],
                message: format!(
                    "RC plan error: spilled slot `{}` for %{} is missing from exit_drop_slots",
                    sp_name, v.0
                ),
            });
        }
    }

    // 4. `retain_on_def` consistency.
    for &v in &plan.retain_on_def {
        if plan.val_ownership.get(&v) != Some(&ValOwnership::FreshOwned) {
            errs.push(MirVerifyError {
                fn_name: mfn.name.clone(),
                block: val_def_bb.get(&v).copied().unwrap_or(entry_block),
                message: format!(
                    "RC plan error: retain_on_def value %{} is not FreshOwned ({:?})",
                    v.0,
                    plan.val_ownership.get(&v)
                ),
            });
        }
    }

    // 5. `DropLocalAction::ZeroOnlyTransfer` consistency.
    for (&(bid, ii), &action) in &plan.drop_local_actions {
        let valid_drop_slot = id_to_bb
            .get(&bid)
            .copied()
            .filter(|bi| reach_set.contains(bi))
            .and_then(|bi| mfn.blocks[bi].insts.get(ii))
            .and_then(|inst| match inst {
                MirInst::DropLocal { name } => Some(name.as_str()),
                _ => None,
            });
        let Some(sname) = valid_drop_slot else {
            errs.push(MirVerifyError {
                fn_name: mfn.name.clone(),
                block: BlockId(bid),
                message: format!(
                    "RC plan error: drop_local_actions entry at (bb{}, #{}) does not target a DropLocal",
                    bid, ii
                ),
            });
            continue;
        };
        if !plan
            .slot_ownership
            .get(sname)
            .is_some_and(|o| o.drops_on_scope_exit())
        {
            errs.push(MirVerifyError {
                fn_name: mfn.name.clone(),
                block: BlockId(bid),
                message: format!(
                    "RC plan error: drop_local_actions on non-OwnedRc slot `{}`",
                    sname
                ),
            });
        }
        if let DropLocalAction::ZeroOnlyTransfer(tv) = action {
            if plan.val_ownership.get(&tv) != Some(&ValOwnership::FreshOwned)
                || !plan.zero_only_transfer_vals.contains(&tv)
            {
                errs.push(MirVerifyError {
                    fn_name: mfn.name.clone(),
                    block: BlockId(bid),
                    message: format!(
                        "RC plan error: ZeroOnlyTransfer(%{}) must be FreshOwned and in zero_only_transfer_vals",
                        tv.0
                    ),
                });
            }
        }
    }

    // 6. `slot_move_outs` soundness.
    let mut moved_slot_at_inst: BTreeSet<(u32, usize, &str)> = BTreeSet::new();
    for (&(site, v), sname) in &plan.slot_move_outs {
        let block = match site {
            ConsumeSite::Inst(b, _, _)
            | ConsumeSite::TermEdge(b, _, _)
            | ConsumeSite::TermReturn(b) => BlockId(b),
        };
        if !plan
            .slot_ownership
            .get(sname)
            .is_some_and(|o| o.is_owned_rc_cell())
        {
            errs.push(MirVerifyError {
                fn_name: mfn.name.clone(),
                block,
                message: format!(
                    "RC plan error: slot_move_outs moves out of non-owned slot `{}` ({:?})",
                    sname,
                    plan.slot_ownership.get(sname)
                ),
            });
        }
        if plan.val_ownership.get(&v) != Some(&ValOwnership::Borrowed) {
            errs.push(MirVerifyError {
                fn_name: mfn.name.clone(),
                block,
                message: format!(
                    "RC plan error: slot_move_outs moves non-Borrowed value %{} ({:?}) from `{}`",
                    v.0,
                    plan.val_ownership.get(&v),
                    sname
                ),
            });
        }
        if let ConsumeSite::Inst(bid, ii, _) = site
            && !moved_slot_at_inst.insert((bid, ii, sname.as_str()))
        {
            errs.push(MirVerifyError {
                fn_name: mfn.name.clone(),
                block,
                message: format!(
                    "RC plan error: slot `{}` moved out twice at instruction (bb{}, #{})",
                    sname, bid, ii
                ),
            });
        }
    }

    // 8. `moving_tuple_loads` soundness: every entry MUST be a `TupleLoad` whose `dst` and
    //    `target` are both `FreshOwned`, with each extracted index taken at most once per tuple.
    if !plan.moving_tuple_loads.is_empty() {
        let mut tuple_load_info: BTreeMap<MirVal, (BlockId, MirVal, usize)> = BTreeMap::new();
        for &bi in reachable {
            let bb = &mfn.blocks[bi];
            for inst in &bb.insts {
                if let MirInst::TupleLoad {
                    dst, target, index, ..
                } = inst
                {
                    tuple_load_info.insert(*dst, (bb.id, *target, *index));
                }
            }
        }
        let mut seen_target_idx: BTreeSet<(MirVal, usize)> = BTreeSet::new();
        for &v in &plan.moving_tuple_loads {
            let Some(&(bb, target, idx)) = tuple_load_info.get(&v) else {
                errs.push(MirVerifyError {
                    fn_name: mfn.name.clone(),
                    block: val_def_bb.get(&v).copied().unwrap_or(entry_block),
                    message: format!(
                        "RC plan error: moving_tuple_loads entry %{} is not a reachable TupleLoad",
                        v.0
                    ),
                });
                continue;
            };
            if plan.val_ownership.get(&v) != Some(&ValOwnership::FreshOwned) {
                errs.push(MirVerifyError {
                    fn_name: mfn.name.clone(),
                    block: bb,
                    message: format!(
                        "RC plan error: moving_tuple_loads dst %{} is not FreshOwned ({:?})",
                        v.0,
                        plan.val_ownership.get(&v)
                    ),
                });
            }
            if plan.val_ownership.get(&target) != Some(&ValOwnership::FreshOwned) {
                errs.push(MirVerifyError {
                    fn_name: mfn.name.clone(),
                    block: bb,
                    message: format!(
                        "RC plan error: moving_tuple_loads target %{} is not FreshOwned ({:?})",
                        target.0,
                        plan.val_ownership.get(&target)
                    ),
                });
            }
            if !seen_target_idx.insert((target, idx)) {
                errs.push(MirVerifyError {
                    fn_name: mfn.name.clone(),
                    block: bb,
                    message: format!(
                        "RC plan error: moving_tuple_loads takes tuple %{} index {} twice",
                        target.0, idx
                    ),
                });
            }
        }
    }

    // 9. `moving_enum_loads` soundness: every entry MUST be a reachable `EnumFieldLoad` whose
    //    `dst` is `FreshOwned`, whose `target` is `FreshOwned` or a `Borrowed` `LoadLocal` of an
    //    `OwnedRc` slot, and where NO `EnumFieldLoad` on `(target, index)` is reachable after
    //    `(bb, ii)` without passing through `target`'s defining block.
    if !plan.moving_enum_loads.is_empty() {
        let mut enum_load_info: BTreeMap<MirVal, (BlockId, usize, MirVal, usize)> = BTreeMap::new();
        let mut loads_by_target: BTreeMap<MirVal, Vec<(u32, usize, usize)>> = BTreeMap::new();
        let mut load_local_slot: BTreeMap<MirVal, &str> = BTreeMap::new();
        for &bi in reachable {
            let bb = &mfn.blocks[bi];
            for (ii, inst) in bb.insts.iter().enumerate() {
                match inst {
                    MirInst::EnumFieldLoad {
                        dst, target, index, ..
                    } => {
                        enum_load_info.insert(*dst, (bb.id, ii, *target, *index));
                        loads_by_target
                            .entry(*target)
                            .or_default()
                            .push((bb.id.0, ii, *index));
                    }
                    MirInst::LoadLocal { dst, name, .. } => {
                        load_local_slot.insert(*dst, name.as_str());
                    }
                    _ => {}
                }
            }
        }
        for &v in &plan.moving_enum_loads {
            let Some(&(bb, ii, target, idx)) = enum_load_info.get(&v) else {
                errs.push(MirVerifyError {
                    fn_name: mfn.name.clone(),
                    block: val_def_bb.get(&v).copied().unwrap_or(entry_block),
                    message: format!(
                        "RC plan error: moving_enum_loads entry %{} is not a reachable EnumFieldLoad",
                        v.0
                    ),
                });
                continue;
            };
            if plan.val_ownership.get(&v) != Some(&ValOwnership::FreshOwned) {
                errs.push(MirVerifyError {
                    fn_name: mfn.name.clone(),
                    block: bb,
                    message: format!(
                        "RC plan error: moving_enum_loads dst %{} is not FreshOwned ({:?})",
                        v.0,
                        plan.val_ownership.get(&v)
                    ),
                });
            }
            if plan.custom_drop_enum_vals.contains(&target) {
                errs.push(MirVerifyError {
                    fn_name: mfn.name.clone(),
                    block: bb,
                    message: format!(
                        "RC plan error: moving_enum_loads %{} targets enum %{} with custom Drop impl",
                        v.0, target.0
                    ),
                });
            }
            let target_ok = match plan.val_ownership.get(&target).copied() {
                Some(ValOwnership::FreshOwned) => true,
                Some(ValOwnership::Borrowed) => load_local_slot.get(&target).is_some_and(|sn| {
                    matches!(
                        plan.slot_ownership.get(*sn),
                        Some(SlotOwnership::OwnedRc { .. })
                    )
                }),
                _ => false,
            };
            if !target_ok {
                errs.push(MirVerifyError {
                    fn_name: mfn.name.clone(),
                    block: bb,
                    message: format!(
                        "RC plan error: moving_enum_loads target %{} is neither FreshOwned nor OwnedRc LoadLocal ({:?})",
                        target.0,
                        plan.val_ownership.get(&target)
                    ),
                });
            }
            let def_bb_id = val_def_bb.get(&target).copied().unwrap_or(entry_block).0;
            if let Some(tloads) = loads_by_target.get(&target) {
                let has_reread = tloads.iter().any(|&(obb, oii, oidx)| {
                    if oidx != idx {
                        return false;
                    }
                    if obb == bb.0 && oii > ii {
                        return true;
                    }
                    super::cfg::can_reach_avoiding(bb.0, obb, def_bb_id, mfn, &id_to_bb)
                });
                if has_reread {
                    errs.push(MirVerifyError {
                        fn_name: mfn.name.clone(),
                        block: bb,
                        message: format!(
                            "RC plan error: moving_enum_loads %{} on enum %{} index {} has reachable re-read",
                            v.0, target.0, idx
                        ),
                    });
                }
            }
        }
    }

    if errs.is_empty() {
        Ok(())
    } else {
        Err(errs)
    }
}
