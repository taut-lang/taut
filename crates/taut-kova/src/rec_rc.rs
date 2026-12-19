//! True Perceus Reference Counting (`ptr[-8] = rc`) for Heap Records & Boxed Enums (`DEF-149`).
//!
//! Computes exact, modular, local-only ownership transfer and temporary reclamation plans for
//! heap-allocated records and boxed ADT enums:
//! - `ptr[-8] == 0`  : static `.rodata` singleton (e.g. `__kova_enum_tag_*`) or dropped sentinel.
//! - `ptr[-8] == -4` : immortal frozen value (`@__kova_freeze_*`).
//! - `ptr[-8] == -2` : non-escaping stack `agg_slots` frame buffer (drops children, never `free`s).
//! - `ptr[-8] == 1`  : uniquely owned heap allocation (MVS in-place fast path; drop frees).
//! - `ptr[-8] >= 2`  : shared heap allocation (`rec_rc_inc` adds 1; drop subtracts 1 in O(1);
//!                     CoW mutation clones to `rc == 1` and decrements old `rc -= 1`).
//!
//! Calling convention invariant (100% modular across direct, indirect, closure, and exported fns):
//! - Every function returning a heap record or boxed enum returns an OWNED (`+1`) value.
//! - Every by-value (non-`inout`) heap record or boxed enum parameter is BORROWED (`+0`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use taut_mir::perceus::MirPerceusPlan;
use taut_mir::{BlockId, MirFunction, MirInst, MirTerminator, MirVal};

use super::analysis::flat_pod_list_words_if_enabled;
use super::drop_ir::{FLAT_SHELL_DROP_KEY, RecordDropGraph};
use super::flat_enum::FlatEnumRegistry;
use super::prep::KovaProgramMeta;
use super::reclaim::{FreeableEnumPlan, block_always_traps, compute_reachable_block_ids};
use super::ssa_opt::{visit_inst_uses, visit_term_uses};
use super::types::*;
use super::validate::{MvsCowInfo, is_cow_rc_ty};

#[path = "rec_rc_emit.rs"]
mod emit;
pub(crate) use emit::*;

/// Per-function Perceus RC ownership & temporary reclamation plan for heap records & boxed enums.
#[derive(Debug, Default)]
pub(crate) struct RecRcPlan {
    /// Heap-record / boxed-enum SSA values carrying `+1` owned ownership (or `.rodata` unit enums)
    /// that have a single dominating owning sink and no later uses (so that sink moves `+1` with
    /// zero `@kova_taut_rec_rc_inc`). Every other heap-record / boxed-enum value is BORROWED (`+0`)
    /// at owning sinks and must emit `@kova_taut_rec_rc_inc`.
    pub(crate) owned_single_move_vals: BTreeSet<MirVal>,
    /// Non-loop `BlockParam`s of heap-record / boxed-enum type whose incoming edges are normalized
    /// to `+1` owned.
    pub(crate) owned_block_params: BTreeSet<MirVal>,
    /// Per-predecessor `Jump` edge values needing `@kova_taut_rec_rc_inc` before `jmp`.
    pub(crate) jump_edge_rec_rc_inc: BTreeMap<BlockId, Vec<MirVal>>,
    /// Per-predecessor `Branch` edge values needing `@kova_taut_rec_rc_inc` on `(then, else)` arms.
    pub(crate) branch_edge_rec_rc_inc: BTreeMap<BlockId, (Vec<MirVal>, Vec<MirVal>)>,
    /// Unconsumed owned heap-record / boxed-enum SSA values with 0 uses dropped right after def.
    pub(crate) after_def_discard: BTreeMap<(BlockId, usize), MirVal>,
    /// Unconsumed (or multi-owning-use) owned heap-record / boxed-enum SSA values dropped right
    /// after their last reachable instruction use.
    pub(crate) after_inst: BTreeMap<(BlockId, usize), Vec<MirVal>>,
    /// Unconsumed owned heap-record / boxed-enum SSA values dropped on sole-predecessor dead-branch
    /// entry (or unused `owned_block_params`).
    pub(crate) on_branch_entry: BTreeMap<BlockId, Vec<MirVal>>,
    /// Unconsumed owned heap-record / boxed-enum SSA values kept alive through a block terminator
    /// (`Return` borrowed sub-extract or multi-use `Return`/`Jump`/`Branch`), dropped AFTER edge/ret
    /// `rec_rc_inc` and BEFORE leaving the block.
    pub(crate) before_term_drops: BTreeMap<BlockId, Vec<MirVal>>,
    /// Unconsumed owned heap-record / boxed-enum SSA values dropped on a `Jump` edge.
    pub(crate) jump_edge_rec_drops: BTreeMap<BlockId, Vec<MirVal>>,
    /// Unconsumed owned heap-record / boxed-enum SSA values dropped on `(then, else)` `Branch`
    /// critical edges (where the dead successor has `pred_count != 1` or equals `def_bb`/`entry`).
    pub(crate) branch_edge_rec_drops: BTreeMap<BlockId, (Vec<MirVal>, Vec<MirVal>)>,
    /// Fail-closed CFG drop-coverage audit diagnostics (must stay empty for every valid plan).
    pub(crate) audit_errors: Vec<String>,
    /// Straight-line in-place `FieldStore` sites `(bb, ii)` consuming a record local's `+1`.
    pub(crate) inplace_unmanaged_field_stores: BTreeSet<(BlockId, usize)>,
    /// Completing `StoreLocal` sites `(bb, si)` whose slot `+1` was consumed by Step 5b.
    pub(crate) inplace_unmanaged_store_locals: BTreeSet<(BlockId, usize)>,
    /// `FieldStore` sites `(bb, ii)` whose inline COW old-field reclaim was suppressed
    /// (MUST NOT consume `target` in-place even when `target` is in `owned_single_move_vals`).
    pub(crate) suppressed_field_store_sites: BTreeSet<(BlockId, usize)>,
    /// Heap-record / boxed-enum SSA values statically known to be immortal (`rc_freeze_immortal`
    /// results with `ptr[-8] == -4`). Included in `owned_single_move_vals` so owning sinks skip
    /// redundant `@kova_taut_rec_rc_inc`, while `field_borrow_promote.rs` still treats them as
    /// non-unique (triggering CoW clone on `FieldStore` because `ptr[-8] == -4 != 1`).
    pub(crate) immortal_vals: BTreeSet<MirVal>,
}

impl RecRcPlan {
    /// True iff `v` is a single-move `+1` owned heap-record/boxed-enum value that does NOT need
    /// `@kova_taut_rec_rc_inc` at an owning sink.
    pub(crate) fn is_owned_move(&self, v: &MirVal) -> bool {
        self.owned_single_move_vals.contains(v)
    }

    /// True iff any post-instruction temp drop blocks tailcall optimization at `(bid, ii)`.
    pub(crate) fn blocks_tailcall_at(&self, bid: BlockId, ii: usize) -> bool {
        self.after_inst.contains_key(&(bid, ii))
            || self.after_def_discard.contains_key(&(bid, ii))
            || self.before_term_drops.contains_key(&bid)
            || self.jump_edge_rec_drops.contains_key(&bid)
    }
}

/// True iff `tn` is a Perceus-RC managed heap record or boxed ADT enum (`ptr[-8] = rc`).
pub(crate) fn is_rc_rec_or_enum_ty(
    tn: Option<&str>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
) -> bool {
    !is_cow_rc_ty(tn, flat_pod_enabled, meta)
        && layouts.is_known_heap_record_or_enum(tn, unboxed_scalar_records)
}

/// Emit a 1-arg Perceus RC drop for a heap-record or boxed-enum register (`@__kova_drop_rec_*`,
/// `@__kova_drop_enum_*`, or `@__kova_drop_flat_shell`), skipping pure-scalar stack `agg_slots`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_drop_rec_or_enum_reg(
    body_out: &mut String,
    needed_rec_drop_helpers: &mut BTreeSet<String>,
    record_drop_graph: &RecordDropGraph,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    reg: &str,
    val_tn: Option<&str>,
    is_stack_slot: bool,
) {
    if let Some(desc) = record_drop_graph.descriptor_for(val_tn) {
        needed_rec_drop_helpers.insert(desc.canonical_name.clone());
        let _ = writeln!(body_out, "    call.void @{}({})", desc.helper_name, reg);
    } else if let Some(ekey) = record_drop_graph.enum_drop_key_for(val_tn)
        && let Some(edesc) = record_drop_graph.enum_descriptors.get(&ekey)
    {
        needed_rec_drop_helpers.insert(ekey);
        let _ = writeln!(body_out, "    call.void @{}({})", edesc.helper_name, reg);
    } else if !is_stack_slot
        && (record_drop_graph.is_flat_shell_record(val_tn)
            || layouts.is_known_heap_record_or_enum(val_tn, unboxed_scalar_records))
    {
        needed_rec_drop_helpers.insert(FLAT_SHELL_DROP_KEY.to_string());
        let _ = writeln!(body_out, "    call.void @__kova_drop_flat_shell({})", reg);
    }
}

/// Computes the complete `RecRcPlan` for function `f`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_rec_rc_plan(
    f: &MirFunction,
    sigs: &BTreeMap<String, FnSig>,
    val_tys: &BTreeMap<MirVal, KirScalar>,
    val_ty_names: &BTreeMap<MirVal, String>,
    local_ty_names: &BTreeMap<String, String>,
    perceus_plan: &MirPerceusPlan,
    mvs_cow: &MvsCowInfo,
    freeable_enum_plan: &FreeableEnumPlan,
    owned_cow_block_params: &BTreeSet<MirVal>,
    field_store_reclaim_sites: &BTreeSet<MirVal>,
    fresh_temp_recs: &BTreeSet<MirVal>,
    fresh_temp_enums: &BTreeSet<MirVal>,
    borrowed_flat_loads: &BTreeSet<MirVal>,
    flat_pod_boxed_loads: &BTreeSet<MirVal>,
    inline_pod_fields: &BTreeMap<MirVal, Vec<MirVal>>,
    agg_slots: &BTreeMap<MirVal, String>,
    stack_array_init_allocs: &BTreeSet<MirVal>,
    stack_only_flat_vals: &BTreeSet<MirVal>,
    record_drop_graph: &RecordDropGraph,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    flat_enums: &FlatEnumRegistry,
    meta: Option<&KovaProgramMeta>,
    uses_taut_rt: bool,
) -> RecRcPlan {
    let mut plan = RecRcPlan::default();
    if !uses_taut_rt || f.blocks.is_empty() {
        return plan;
    }
    let inout_param_names: BTreeSet<&str> = f
        .inout_params
        .iter()
        .filter_map(|&pi| f.params.get(pi).map(|(n, _)| n.as_str()))
        .collect();

    let is_rc_rec_enum_val = |v: MirVal| -> bool {
        if val_tys.get(&v) != Some(&KirScalar::Ptr)
            || borrowed_flat_loads.contains(&v)
            || flat_pod_boxed_loads.contains(&v)
            || inline_pod_fields.contains_key(&v)
        {
            return false;
        }
        is_rc_rec_or_enum_ty(
            val_ty_names.get(&v).map(String::as_str),
            layouts,
            unboxed_scalar_records,
            flat_pod_enabled,
            meta,
        )
    };
    let has_droppable_children = |tn: Option<&str>| -> bool {
        record_drop_graph.descriptor_for(tn).is_some()
            || record_drop_graph.enum_drop_key_for(tn).is_some()
    };

    // Values already reclaimed by `FreeableEnumPlan` or inline flat-POD copy-push.
    let mut already_handled: BTreeSet<MirVal> = BTreeSet::new();
    for bb in &f.blocks {
        for (ii, inst) in bb.insts.iter().enumerate() {
            match inst {
                MirInst::EnumFieldLoad { target, .. }
                    if freeable_enum_plan.after_field_load.contains(&(bb.id, ii)) =>
                {
                    already_handled.insert(*target);
                }
                MirInst::EnumTagEq { target, .. }
                    if freeable_enum_plan.after_tag_eq.contains(&(bb.id, ii)) =>
                {
                    already_handled.insert(*target);
                }
                MirInst::Call { callee, args, .. }
                    if callee == "push"
                        && args.len() == 2
                        && val_ty_names.get(&args[0]).map(String::as_str).is_some_and(|lt| {
                            (flat_pod_list_words_if_enabled(Some(lt), flat_pod_enabled, meta)
                                .is_some()
                                && fresh_temp_recs.contains(&args[1]))
                                || (flat_enums.is_scalar_payload_list(Some(lt))
                                    && fresh_temp_enums.contains(&args[1]))
                        }) =>
                {
                    already_handled.insert(args[1]);
                }
                MirInst::MethodCall {
                    receiver,
                    method,
                    args,
                    ..
                } if method == "push"
                    && args.len() == 1
                    && val_ty_names.get(receiver).map(String::as_str).is_some_and(|lt| {
                        (flat_pod_list_words_if_enabled(Some(lt), flat_pod_enabled, meta).is_some()
                            && fresh_temp_recs.contains(&args[0]))
                            || (flat_enums.is_scalar_payload_list(Some(lt))
                                && fresh_temp_enums.contains(&args[0]))
                    }) =>
                {
                    already_handled.insert(args[0]);
                }
                MirInst::StoreIndex { target, val, .. }
                    if local_ty_names.get(target).map(String::as_str).is_some_and(|lt| {
                        (flat_pod_list_words_if_enabled(Some(lt), flat_pod_enabled, meta).is_some()
                            && fresh_temp_recs.contains(val))
                            || (flat_enums.is_scalar_payload_list(Some(lt))
                                && fresh_temp_enums.contains(val))
                    }) =>
                {
                    already_handled.insert(*val);
                }
                MirInst::AllocList { dst, elems }
                    if val_ty_names.get(dst).map(String::as_str).is_some_and(|lt| {
                        flat_pod_list_words_if_enabled(Some(lt), flat_pod_enabled, meta).is_some()
                            || flat_enums.is_scalar_payload_list(Some(lt))
                    }) =>
                {
                    let is_scalar_enum = val_ty_names
                        .get(dst)
                        .is_some_and(|lt| flat_enums.is_scalar_payload_list(Some(lt.as_str())));
                    for ev in elems {
                        if (!is_scalar_enum && fresh_temp_recs.contains(ev))
                            || (is_scalar_enum && fresh_temp_enums.contains(ev))
                        {
                            already_handled.insert(*ev);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    for vs in freeable_enum_plan.on_branch_entry.values() {
        already_handled.extend(vs.iter().copied());
    }

    // 1. Collect all raw `+1` owned heap-record / boxed-enum definitions.
    let mut raw_owned: BTreeMap<MirVal, (BlockId, Option<usize>)> = BTreeMap::new();
    let mut static_unit_enums: BTreeSet<MirVal> = stack_only_flat_vals.clone();
    let extern_fns = meta.map(|m| &m.extern_fns);
    for bb in &f.blocks {
        for (ii, inst) in bb.insts.iter().enumerate() {
            match inst {
                MirInst::AllocRecord { dst, .. } if is_rc_rec_enum_val(*dst) => {
                    let tn = val_ty_names.get(dst).map(String::as_str);
                    if !agg_slots.contains_key(dst) || has_droppable_children(tn) {
                        raw_owned.insert(*dst, (bb.id, Some(ii)));
                    } else {
                        // Pure-scalar stack `agg_slots` record: never needs `rec_rc_inc` or drop.
                        static_unit_enums.insert(*dst);
                    }
                }
                MirInst::AllocEnum { dst, fields, .. } if is_rc_rec_enum_val(*dst) => {
                    let tn = val_ty_names.get(dst).map(String::as_str);
                    let stack_pod_enum = agg_slots.contains_key(dst)
                        && !super::moving_enum::ty_has_custom_drop(tn, meta)
                        && fields.iter().all(|fv| {
                            val_tys.get(fv) != Some(&KirScalar::Ptr)
                                || stack_only_flat_vals.contains(fv)
                                || static_unit_enums.contains(fv)
                                || (agg_slots.contains_key(fv)
                                    && !has_droppable_children(
                                        val_ty_names.get(fv).map(String::as_str),
                                    ))
                        });
                    if (fields.is_empty() && !super::moving_enum::ty_has_custom_drop(tn, meta))
                        || stack_pod_enum
                    {
                        // Static `.rodata` singleton (`hdr = 0`) or stack-only POD enum: never needs `rec_rc_inc` or drop.
                        static_unit_enums.insert(*dst);
                    } else if !agg_slots.contains_key(dst) || has_droppable_children(tn) {
                        raw_owned.insert(*dst, (bb.id, Some(ii)));
                    } else {
                        static_unit_enums.insert(*dst);
                    }
                }
                MirInst::AllocTuple { dst, .. } if is_rc_rec_enum_val(*dst) => {
                    let tn = val_ty_names.get(dst).map(String::as_str);
                    if !agg_slots.contains_key(dst) || has_droppable_children(tn) {
                        raw_owned.insert(*dst, (bb.id, Some(ii)));
                    } else {
                        static_unit_enums.insert(*dst);
                    }
                }
                MirInst::Call { dst, callee, .. }
                    if is_rc_rec_enum_val(*dst)
                        && !matches!(callee.as_str(), "__closure_get" | "__cell_get")
                        && extern_fns.is_none_or(|ef| !ef.contains_key(callee)) =>
                {
                    if callee == "rc_freeze_immortal"
                        || sigs.get(callee).is_some_and(|s| s.pod_sret.is_some())
                    {
                        // `rc_freeze_immortal` (`ptr[-8] == -4`) or zero-heap `PodSret` stack
                        // out-buffer (`ptr[-8] == 0`): never needs `rec_rc_inc` or drop.
                        static_unit_enums.insert(*dst);
                        plan.immortal_vals.insert(*dst);
                    } else {
                        raw_owned.insert(*dst, (bb.id, Some(ii)));
                    }
                }
                MirInst::MethodCall {
                    dst,
                    receiver,
                    method,
                    ..
                } if is_rc_rec_enum_val(*dst) => {
                    let is_pod_sret = resolve_method_sig(
                        sigs,
                        val_ty_names.get(receiver).map(String::as_str),
                        method,
                    )
                    .is_some_and(|s| s.pod_sret.is_some());
                    if is_pod_sret {
                        static_unit_enums.insert(*dst);
                        plan.immortal_vals.insert(*dst);
                    } else {
                        raw_owned.insert(*dst, (bb.id, Some(ii)));
                    }
                }
                MirInst::FieldStore { dst, .. }
                    if is_rc_rec_enum_val(*dst) && !stack_only_flat_vals.contains(dst) =>
                {
                    raw_owned.insert(*dst, (bb.id, Some(ii)));
                }
                MirInst::LoadLocal { dst, .. }
                    if is_rc_rec_enum_val(*dst)
                        && !stack_only_flat_vals.contains(dst)
                        && perceus_plan.dead_move_zero_sites.contains(dst) =>
                {
                    raw_owned.insert(*dst, (bb.id, Some(ii)));
                }
                MirInst::FieldLoad { dst, .. }
                    if is_rc_rec_enum_val(*dst)
                        && !stack_only_flat_vals.contains(dst)
                        && mvs_cow.kova_move_out_loads.contains_key(dst) =>
                {
                    raw_owned.insert(*dst, (bb.id, Some(ii)));
                }
                MirInst::EnumFieldLoad { dst, .. } if is_rc_rec_enum_val(*dst) => {
                    if stack_only_flat_vals.contains(dst) {
                        static_unit_enums.insert(*dst);
                        plan.immortal_vals.insert(*dst);
                    } else if mvs_cow.moving_enum_unwraps.contains(dst) {
                        raw_owned.insert(*dst, (bb.id, Some(ii)));
                    }
                }
                MirInst::TupleLoad { dst, .. }
                    if is_rc_rec_enum_val(*dst) && mvs_cow.moving_tuple_unwraps.contains(dst) =>
                {
                    raw_owned.insert(*dst, (bb.id, Some(ii)));
                }
                MirInst::LoadIndex { dst, target, .. }
                    if is_rc_rec_enum_val(*dst)
                        && (mvs_cow.kova_move_out_loads.contains_key(dst)
                            || flat_enums
                                .is_scalar_payload_list(val_ty_names.get(target).map(String::as_str))) =>
                {
                    raw_owned.insert(*dst, (bb.id, Some(ii)));
                }
                _ => {}
            }
        }
    }

    // 2. Build CFG graph and identify non-loop `owned_block_params` of heap-record/boxed-enum type.
    let reachable = compute_reachable_block_ids(f);
    let mut succs: BTreeMap<BlockId, Vec<BlockId>> = BTreeMap::new();
    let mut preds: BTreeMap<BlockId, Vec<BlockId>> = BTreeMap::new();
    let mut pred_count: BTreeMap<BlockId, usize> = BTreeMap::new();
    let mut blk_by_id: BTreeMap<BlockId, &taut_mir::BasicBlock> = BTreeMap::new();
    for bb in &f.blocks {
        blk_by_id.insert(bb.id, bb);
    }
    let mut incoming_bp: BTreeMap<(BlockId, usize), Vec<MirVal>> = BTreeMap::new();
    for bb in &f.blocks {
        if !reachable.contains(&bb.id) || block_always_traps(bb) {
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
            *pred_count.entry(s).or_insert(0) += 1;
            preds.entry(s).or_default().push(bb.id);
        }
        succs.insert(bb.id, ss);
    }

    let compute_strictly_dominated = |def_bb: BlockId| -> BTreeSet<BlockId> {
        taut_mir::rc_analysis::compute_strictly_dominated_by_succs(
            f.blocks[0].id,
            def_bb,
            &reachable,
            &succs,
        )
    };

    let dead_bparams = taut_mir::perceus::compute_dead_block_params(f);
    for bb in &f.blocks {
        if !reachable.contains(&bb.id) || bb.params.is_empty() {
            continue;
        }
        // Only skip genuine loop headers (blocks that dominate at least one predecessor, i.e.,
        // have an incoming back-edge). `if`/`match` value-join blocks nested INSIDE loops have
        // zero back-edges and MUST normalize their record/enum `BlockParam`s to `+1` owned!
        let sdom = compute_strictly_dominated(bb.id);
        let is_loop_hdr = preds
            .get(&bb.id)
            .is_some_and(|ps| ps.iter().any(|p| *p == bb.id || sdom.contains(p)));
        if is_loop_hdr {
            continue;
        }
        for (k, bp) in bb.params.iter().enumerate() {
            if !dead_bparams.contains(&bp.val)
                && is_rc_rec_enum_val(bp.val)
                && incoming_bp
                    .get(&(bb.id, k))
                    .is_some_and(|v| !v.is_empty())
            {
                plan.owned_block_params.insert(bp.val);
                raw_owned.insert(bp.val, (bb.id, None));
            }
        }
    }

    // Static `.rodata` unit enums and pure-scalar stack `agg_slots` never need `rec_rc_inc`!
    plan.owned_single_move_vals
        .extend(static_unit_enums.iter().copied());

    if raw_owned.is_empty() && plan.owned_block_params.is_empty() {
        return plan;
    }

    // 3. Track borrowed pointer sub-extracts (`FieldLoad`, `EnumFieldLoad`, `TupleLoad`, `LoadIndex`)
    //    AND unmanaged local / raw-pointer derivations (`StoreLocal` to unmanaged local -> `LoadLocal`
    //    / `AddrOfLocal` -> `ptr_of`/`mut_ptr_of` -> `CastInt`/`Add`/`Sub`) so any fresh owned parent
    //    record/enum stays alive until AFTER every use of its borrowed child or derived pointer
    //    (e.g. `var scratch = FmtScratch32 { ... }; rt_int_to_text_into(mut_ptr_of(scratch), n)`).
    let mut unmanaged_local_stores: BTreeMap<String, Vec<MirVal>> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::StoreLocal { name, val } = inst
                && !perceus_plan.is_managed(name)
                && !inout_param_names.contains(name.as_str())
                && !name.starts_with("__mir_rmw_")
            {
                unmanaged_local_stores
                    .entry(name.clone())
                    .or_default()
                    .push(*val);
            }
        }
    }
    use super::val_map::{MirValMap, MirValSet};
    let mut borrowed_parents: MirValMap<Vec<MirVal>> = MirValMap::new();
    let mut raw_ptr_derived: MirValSet = MirValSet::new();
    let mut raw_ptr_local_stores: BTreeMap<String, Vec<MirVal>> = BTreeMap::new();
    let push_bp = |map: &mut MirValMap<Vec<MirVal>>, dst: MirVal, parent: MirVal| -> bool {
        let e = map.entry(dst).or_default();
        if !e.contains(&parent) {
            e.push(parent);
            true
        } else {
            false
        }
    };
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::FieldLoad { dst, target, .. }
                    if !mvs_cow.kova_move_out_loads.contains_key(dst)
                        && val_tys.get(dst) == Some(&KirScalar::Ptr) =>
                {
                    push_bp(&mut borrowed_parents, *dst, *target);
                }
                MirInst::EnumFieldLoad { dst, target, .. }
                    if !mvs_cow.moving_enum_unwraps.contains(dst)
                        && val_tys.get(dst) == Some(&KirScalar::Ptr) =>
                {
                    push_bp(&mut borrowed_parents, *dst, *target);
                }
                MirInst::TupleLoad { dst, target, .. }
                    if !mvs_cow.moving_tuple_unwraps.contains(dst)
                        && val_tys.get(dst) == Some(&KirScalar::Ptr) =>
                {
                    push_bp(&mut borrowed_parents, *dst, *target);
                }
                MirInst::LoadIndex { dst, target, .. }
                    if !mvs_cow.kova_move_out_loads.contains_key(dst)
                        && !flat_pod_boxed_loads.contains(dst)
                        && !flat_enums
                            .is_scalar_payload_list(val_ty_names.get(target).map(String::as_str))
                        && val_tys.get(dst) == Some(&KirScalar::Ptr) =>
                {
                    push_bp(&mut borrowed_parents, *dst, *target);
                }
                MirInst::LoadLocal { dst, name, .. } => {
                    if let Some(vs) = unmanaged_local_stores.get(name) {
                        for &sv in vs {
                            push_bp(&mut borrowed_parents, *dst, sv);
                        }
                    }
                }
                MirInst::AddrOfLocal { dst, name, .. } => {
                    if let Some(vs) = unmanaged_local_stores.get(name) {
                        for &sv in vs {
                            push_bp(&mut borrowed_parents, *dst, sv);
                        }
                        raw_ptr_derived.insert(*dst);
                    }
                }
                _ => {
                    if !super::borrow_release::is_resolved_user_fn_call(inst, sigs, val_ty_names)
                        && let Some(super::borrow_release::BorrowInstKind::RawPtrDerive {
                            dst,
                            parent,
                        }) = super::borrow_release::classify_borrow_inst(inst)
                    {
                        push_bp(&mut borrowed_parents, dst, parent);
                        raw_ptr_derived.insert(dst);
                    }
                }
            }
        }
    }
    // Fixed-point propagate `raw_ptr_derived` and `borrowed_parents` across pointer arithmetic
    // (`wrapping_add`/`__ptr_add`/`Add`/`Sub`), casts (`CastInt`), raw-pointer-returning wrappers,
    // local aliases, and `BlockParam`s (preserving provenance even through `Int` address reps!).
    let mut rpd_changed = true;
    while rpd_changed {
        rpd_changed = false;
        for bb in &f.blocks {
            for inst in &bb.insts {
                if let Some((dst, ps)) =
                    super::borrow_release::raw_ptr_return_parents(inst, sigs, val_ty_names)
                {
                    for p in ps {
                        if raw_ptr_derived.contains(&p)
                            || raw_owned.contains_key(&p)
                            || borrowed_parents.contains_key(&p)
                        {
                            if raw_ptr_derived.insert(dst) {
                                rpd_changed = true;
                            }
                            if push_bp(&mut borrowed_parents, dst, p) {
                                rpd_changed = true;
                            }
                        }
                    }
                }
                if let MirInst::StoreLocal { name, val } = inst
                    && raw_ptr_derived.contains(val)
                {
                    let e = raw_ptr_local_stores.entry(name.clone()).or_default();
                    if !e.contains(val) {
                        e.push(*val);
                        rpd_changed = true;
                    }
                } else if let MirInst::LoadLocal { dst, name, .. } = inst
                    && let Some(vs) = raw_ptr_local_stores.get(name).cloned()
                {
                    if raw_ptr_derived.insert(*dst) {
                        rpd_changed = true;
                    }
                    for sv in vs {
                        if push_bp(&mut borrowed_parents, *dst, sv) {
                            rpd_changed = true;
                        }
                    }
                } else if let Some(super::borrow_release::BorrowInstKind::PtrArithOrCast {
                    dst,
                    srcs,
                    is_explicit_ptr_op,
                }) = super::borrow_release::classify_borrow_inst(inst)
                {
                    for src in srcs.into_iter().flatten() {
                        let src_raw = raw_ptr_derived.contains(&src);
                        let src_has_prov = src_raw
                            || raw_owned.contains_key(&src)
                            || borrowed_parents.contains_key(&src);
                        let propagate = src_raw
                            || (is_explicit_ptr_op && src_has_prov)
                            || (val_tys.get(&dst) == Some(&KirScalar::Ptr) && src_has_prov);
                        if propagate {
                            if (src_raw || is_explicit_ptr_op) && raw_ptr_derived.insert(dst) {
                                rpd_changed = true;
                            }
                            if push_bp(&mut borrowed_parents, dst, src) {
                                rpd_changed = true;
                            }
                        }
                    }
                }
            }
            match &bb.term {
                MirTerminator::Jump { target, args } => {
                    if let Some(tbb) = blk_by_id.get(target) {
                        for (a, bp) in args.iter().zip(tbb.params.iter()) {
                            let is_raw = raw_ptr_derived.contains(a);
                            if is_raw && raw_ptr_derived.insert(bp.val) {
                                rpd_changed = true;
                            }
                            if (is_raw
                                || (!plan.owned_block_params.contains(&bp.val)
                                    && !owned_cow_block_params.contains(&bp.val)
                                    && val_tys.get(&bp.val) == Some(&KirScalar::Ptr)
                                    && (raw_owned.contains_key(a)
                                        || borrowed_parents.contains_key(a))))
                                && push_bp(&mut borrowed_parents, bp.val, *a)
                            {
                                rpd_changed = true;
                            }
                        }
                    }
                }
                MirTerminator::Branch {
                    then_bb,
                    then_args,
                    else_bb,
                    else_args,
                    ..
                } => {
                    for (tgt, a_list) in [(*then_bb, then_args), (*else_bb, else_args)] {
                        if let Some(tbb) = blk_by_id.get(&tgt) {
                            for (a, bp) in a_list.iter().zip(tbb.params.iter()) {
                                let is_raw = raw_ptr_derived.contains(a);
                                if is_raw && raw_ptr_derived.insert(bp.val) {
                                    rpd_changed = true;
                                }
                                if (is_raw
                                    || (!plan.owned_block_params.contains(&bp.val)
                                        && !owned_cow_block_params.contains(&bp.val)
                                        && val_tys.get(&bp.val) == Some(&KirScalar::Ptr)
                                        && (raw_owned.contains_key(a)
                                            || borrowed_parents.contains_key(a))))
                                    && push_bp(&mut borrowed_parents, bp.val, *a)
                                {
                                    rpd_changed = true;
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
    let collect_owned_ancestors = |seed: MirVal| -> Vec<MirVal> {
        let mut out = Vec::new();
        let mut stack = vec![seed];
        let mut seen = BTreeSet::new();
        seen.insert(seed);
        while let Some(cur) = stack.pop() {
            if let Some(ps) = borrowed_parents.get(&cur) {
                for &p in ps {
                    if !seen.insert(p) {
                        continue;
                    }
                    if raw_owned.contains_key(&p) {
                        out.push(p);
                    }
                    stack.push(p);
                }
            }
        }
        out
    };

    // 4. Record all owning sinks and all uses (inst index `Some(ii)` or terminator `None`).
    let mut owning_sinks: BTreeMap<MirVal, Vec<(BlockId, Option<usize>)>> = BTreeMap::new();
    let mut all_uses: BTreeMap<MirVal, Vec<(BlockId, Option<usize>)>> = BTreeMap::new();
    let mut term_return_uses: BTreeSet<(MirVal, BlockId)> = BTreeSet::new();
    let mut freeze_sites: BTreeMap<MirVal, BTreeSet<(BlockId, usize)>> = BTreeMap::new();

    let mut note_any_use = |v: MirVal, bid: BlockId, ii: Option<usize>, is_ret_term: bool| {
        if raw_owned.contains_key(&v) {
            all_uses.entry(v).or_default().push((bid, ii));
            if is_ret_term {
                term_return_uses.insert((v, bid));
            }
        }
        for anc in collect_owned_ancestors(v) {
            all_uses.entry(anc).or_default().push((bid, ii));
            if is_ret_term {
                term_return_uses.insert((anc, bid));
            }
        }
    };
    let mut note_sink = |v: MirVal, bid: BlockId, ii: Option<usize>| {
        if raw_owned.contains_key(&v) {
            owning_sinks.entry(v).or_default().push((bid, ii));
        }
    };

    let mut load_local_origin: BTreeMap<MirVal, String> = BTreeMap::new();
    let mut load_local_pos: BTreeMap<MirVal, (BlockId, usize)> = BTreeMap::new();
    let mut loads_by_local: BTreeMap<String, Vec<(MirVal, BlockId, usize)>> = BTreeMap::new();
    let mut val_all_use_sites: BTreeMap<MirVal, Vec<(BlockId, Option<usize>)>> = BTreeMap::new();
    for bb in &f.blocks {
        if !reachable.contains(&bb.id) {
            continue;
        }
        for (ii, inst) in bb.insts.iter().enumerate() {
            if let MirInst::LoadLocal { dst, name, .. } = inst {
                load_local_origin.insert(*dst, name.clone());
                load_local_pos.insert(*dst, (bb.id, ii));
                loads_by_local
                    .entry(name.clone())
                    .or_default()
                    .push((*dst, bb.id, ii));
            }
            visit_inst_uses(inst, |v| {
                val_all_use_sites.entry(v).or_default().push((bb.id, Some(ii)));
            });
        }
        visit_term_uses(&bb.term, |v| {
            val_all_use_sites.entry(v).or_default().push((bb.id, None));
        });
    }

    for bb in &f.blocks {
        if !reachable.contains(&bb.id) {
            continue;
        }
        for (ii, inst) in bb.insts.iter().enumerate() {
            super::record_cow::visit_effective_rec_rc_inst_uses(
                f, inst, sigs, val_ty_names, local_ty_names, perceus_plan,
                &inout_param_names, layouts, unboxed_scalar_records, flat_pod_enabled, meta,
                |v| note_any_use(v, bb.id, Some(ii), false),
            );
            match inst {
                MirInst::StoreLocal { name, val } => {
                    if perceus_plan.is_managed(name)
                        || inout_param_names.contains(name.as_str())
                        || name.starts_with("__mir_rmw_")
                    {
                        let tn = local_ty_names
                            .get(name)
                            .or_else(|| val_ty_names.get(val))
                            .map(String::as_str);
                        if is_rc_rec_or_enum_ty(
                            tn,
                            layouts,
                            unboxed_scalar_records,
                            flat_pod_enabled,
                            meta,
                        ) {
                            note_sink(*val, bb.id, Some(ii));
                        }
                    }
                }
                MirInst::AllocRecord { fields, .. } => {
                    for (_, fv) in fields {
                        note_sink(*fv, bb.id, Some(ii));
                    }
                }
                MirInst::AllocEnum { fields, .. } => {
                    for fv in fields {
                        note_sink(*fv, bb.id, Some(ii));
                    }
                }
                MirInst::AllocTuple { elems, .. } => {
                    for ev in elems {
                        note_sink(*ev, bb.id, Some(ii));
                    }
                }
                MirInst::AllocList { dst, elems } => {
                    let is_flat_l = val_ty_names.get(dst).map(String::as_str).is_some_and(|lt| {
                        flat_pod_list_words_if_enabled(Some(lt), flat_pod_enabled, meta).is_some()
                            || flat_enums.is_flat_enum_list(Some(lt))
                    });
                    if !stack_array_init_allocs.contains(dst) && !is_flat_l {
                        for ev in elems {
                            note_sink(*ev, bb.id, Some(ii));
                        }
                    }
                }
                MirInst::FieldStore { dst, target, field, val } => {
                    let suppressed = super::record_cow::field_store_cow_reclaim_suppressed(
                        *dst, val_ty_names.get(target).map(String::as_str), field, *val,
                        &load_local_origin, mvs_cow, val_tys, val_ty_names,
                        field_store_reclaim_sites, layouts, flat_pod_enabled, meta,
                    );
                    if suppressed {
                        plan.suppressed_field_store_sites.insert((bb.id, ii));
                    } else {
                        note_sink(*target, bb.id, Some(ii));
                    }
                    note_sink(*val, bb.id, Some(ii));
                }
                MirInst::StoreIndex { target, val, .. } => {
                    let is_flat_l = local_ty_names.get(target).map(String::as_str).is_some_and(|lt| {
                        flat_pod_list_words_if_enabled(Some(lt), flat_pod_enabled, meta).is_some()
                            || flat_enums.is_flat_enum_list(Some(lt))
                    });
                    if !is_flat_l {
                        note_sink(*val, bb.id, Some(ii));
                    }
                }
                MirInst::Call { callee, args, .. } => match callee.as_str() {
                    "push" | "list_push" if args.len() == 2 => {
                        let is_flat_l =
                            val_ty_names.get(&args[0]).map(String::as_str).is_some_and(|lt| {
                                flat_pod_list_words_if_enabled(Some(lt), flat_pod_enabled, meta)
                                    .is_some()
                                    || flat_enums.is_flat_enum_list(Some(lt))
                            });
                        if !is_flat_l {
                            note_sink(args[1], bb.id, Some(ii));
                        }
                    }
                    "__make_closure" if args.len() > 1 => {
                        for cap in &args[1..] {
                            note_sink(*cap, bb.id, Some(ii));
                        }
                    }
                    "__cell_new" if !args.is_empty() => {
                        note_sink(args[0], bb.id, Some(ii));
                    }
                    "__cell_set" if args.len() == 2 => {
                        note_sink(args[1], bb.id, Some(ii));
                    }
                    "__kova_box_dyn" if args.len() == 3 => {
                        note_sink(args[0], bb.id, Some(ii));
                    }
                    "__kova_dyn_set_data" if args.len() == 2 => {
                        note_sink(args[1], bb.id, Some(ii));
                    }
                    "chan_send" | "chan_try_send" | "taut_chan_send" | "taut_chan_try_send"
                        if args.len() == 2 =>
                    {
                        note_sink(args[1], bb.id, Some(ii));
                    }
                    "rc_freeze_immortal" if args.len() == 1 => {
                        note_sink(args[0], bb.id, Some(ii));
                        if raw_owned.contains_key(&args[0]) {
                            freeze_sites
                                .entry(args[0])
                                .or_default()
                                .insert((bb.id, ii));
                        }
                    }
                    _ => {}
                },
                MirInst::MethodCall {
                    receiver,
                    method,
                    args,
                    ..
                } => {
                    if method == "push" && args.len() == 1 {
                        let is_flat_l =
                            val_ty_names.get(receiver).map(String::as_str).is_some_and(|lt| {
                                flat_pod_list_words_if_enabled(Some(lt), flat_pod_enabled, meta)
                                    .is_some()
                                    || flat_enums.is_flat_enum_list(Some(lt))
                            });
                        if !is_flat_l {
                            note_sink(args[0], bb.id, Some(ii));
                        }
                    }
                }
                MirInst::MemStore { val, .. } => {
                    // Fail closed if a raw pointer to an owned record escapes into raw memory.
                    if raw_owned.contains_key(val) {
                        already_handled.insert(*val);
                    }
                    if raw_ptr_derived.contains(val) {
                        for anc in collect_owned_ancestors(*val) {
                            already_handled.insert(anc);
                        }
                    }
                }
                _ => {}
            }
            // Fail closed if a raw pointer to/from an owned record escapes via `ptr_write`/`write`
            // or a raw-pointer-escaping callee (including passing an owned record or borrowed
            // sub-record directly to a callee that escapes a derived raw pointer!).
            visit_inst_uses(inst, |u| {
                let direct_raw_esc = (raw_owned.contains_key(&u)
                    || borrowed_parents.contains_key(&u))
                    && super::borrow_release::call_arg_escapes_raw_ptr(
                        inst,
                        u,
                        sigs,
                        val_ty_names,
                    );
                let derived_raw_esc = raw_ptr_derived.contains(&u)
                    && super::borrow_release::raw_ptr_escapes_in_call(
                        inst,
                        u,
                        sigs,
                        val_ty_names,
                    );
                if super::borrow_release::inst_stores_raw_ptr(inst, u)
                    || direct_raw_esc
                    || derived_raw_esc
                {
                    if raw_owned.contains_key(&u) {
                        already_handled.insert(u);
                    }
                    if raw_ptr_derived.contains(&u) || direct_raw_esc {
                        for anc in collect_owned_ancestors(u) {
                            already_handled.insert(anc);
                        }
                    }
                }
            });
        }
        let is_ret_t = matches!(bb.term, MirTerminator::Return(Some(_)));
        visit_term_uses(&bb.term, |v| note_any_use(v, bb.id, None, is_ret_t));
        match &bb.term {
            MirTerminator::Return(Some(rv)) => {
                note_sink(*rv, bb.id, None);
            }
            MirTerminator::Jump { target, args } => {
                if let Some(tbb) = blk_by_id.get(target) {
                    for (a, bp) in args.iter().zip(tbb.params.iter()) {
                        if plan.owned_block_params.contains(&bp.val) {
                            note_sink(*a, bb.id, None);
                        }
                    }
                }
            }
            MirTerminator::Branch {
                then_bb,
                then_args,
                else_bb,
                else_args,
                ..
            } => {
                for (tgt, a_list) in [(*then_bb, then_args), (*else_bb, else_args)] {
                    if let Some(tbb) = blk_by_id.get(&tgt) {
                        for (a, bp) in a_list.iter().zip(tbb.params.iter()) {
                            if plan.owned_block_params.contains(&bp.val) {
                                note_sink(*a, bb.id, None);
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }

    // 5. Partition `raw_owned` into single-move consumed vs explicit-drop temporaries.
    let trapping: BTreeSet<BlockId> = f
        .blocks
        .iter()
        .filter(|b| block_always_traps(b))
        .map(|b| b.id)
        .collect();
    let is_straight_line_from = |start_bb: BlockId, target_bb: BlockId| -> bool {
        if start_bb == target_bb {
            return true;
        }
        let mut cur = start_bb;
        for _ in 0..8 {
            let Some(ss) = succs.get(&cur) else {
                break;
            };
            if ss.len() != 1 {
                break;
            }
            cur = ss[0];
            if cur == target_bb {
                return true;
            }
        }
        false
    };
    let mut to_drop: BTreeMap<MirVal, (BlockId, Option<usize>)> = BTreeMap::new();
    for (&v, &(def_bb, def_ii_opt)) in &raw_owned {
        let sinks = owning_sinks.get(&v).map(Vec::as_slice).unwrap_or(&[]);
        let uses = all_uses.get(&v).map(Vec::as_slice).unwrap_or(&[]);
        let single_move_ok = if sinks.len() == 1 {
            let (sbb, sii_opt) = sinks[0];
            if sbb != def_bb {
                // Only move across blocks if EVERY use is in `sbb` and `sbb` is unconditionally
                // reached from `def_bb` (simple straight-line jump chain check).
                let all_in_sbb = uses.iter().all(|&(ub, _)| ub == sbb);
                all_in_sbb
                    && is_straight_line_from(def_bb, sbb)
                    && uses.iter().all(|&(_, uii)| match (uii, sii_opt) {
                        (_, None) => true,
                        (Some(u), Some(s)) => u <= s,
                        (None, Some(_)) => false,
                    })
            } else {
                uses.iter().all(|&(ub, uii)| {
                    ub == sbb
                        && match (uii, sii_opt) {
                            (_, None) => true,
                            (Some(u), Some(s)) => u <= s,
                            (None, Some(_)) => false,
                        }
                })
            }
        } else {
            false
        };
        let uncond_frozen = freeze_sites.get(&v).is_some_and(|fs| {
            fs.iter()
                .any(|&(fbb, _)| !trapping.contains(&fbb) && is_straight_line_from(def_bb, fbb))
        });

        if single_move_ok {
            plan.owned_single_move_vals.insert(v);
        } else if !already_handled.contains(&v) && !uncond_frozen {
            to_drop.insert(v, (def_bb, def_ii_opt));
        }
    }
    // Static `.rodata` unit enums (`hdr = 0`) and pure-scalar stack `agg_slots` never need `rec_rc_inc`.
    plan.owned_single_move_vals
        .extend(static_unit_enums.iter().copied());

    // 5b. Identify straight-line in-place `FieldStore` self-update chains on managed record locals,
    // unmanaged `inout` params, or `__mir_rmw_*` record slots
    // (`%0 = LoadLocal r; ...; %k = FieldStore(%0, ...); StoreLocal(r, %k)`).
    // Track borrowed pointer projections / raw-pointer extractions transitively derived from any
    // `LoadLocal(ln)` with per-field scope (`Whole` vs `Fields({...})`) so:
    // - in-place self-updates NEVER drop an old field while a borrowed descendant of that SAME
    //   field (or the whole record) stays live strictly after `FieldStore` (e.g.
    //   `r = Pair { ..r, a = r.b, b = r.a }`, `r = Outer { ..r, a = r.b.x, b = r.a.x }`, or
    //   cross-block `BlockParam` borrows), while
    // - borrowed reads from strictly DISJOINT fields (e.g. `self.code.call2(..., self.ctx.raw_addr())`,
    //   reading `self.code` across a writeback to `self.ctx`) stay in-place with ZERO forced clone
    //   of `self` (`DEF-215a`)!
    #[derive(Clone, Debug, PartialEq, Eq)]
    enum BorrowFieldScope {
        Whole,
        Fields(BTreeSet<String>),
    }
    impl BorrowFieldScope {
        fn merge_from(&mut self, other: &Self) -> bool {
            match (self, other) {
                (Self::Whole, _) => false,
                (this @ Self::Fields(_), Self::Whole) => {
                    *this = Self::Whole;
                    true
                }
                (Self::Fields(dst), Self::Fields(src)) => {
                    let before = dst.len();
                    dst.extend(src.iter().cloned());
                    dst.len() > before
                }
            }
        }
        fn conflicts_with(&self, written_fields: &BTreeSet<&str>) -> bool {
            match self {
                Self::Whole => true,
                Self::Fields(fs) => fs.iter().any(|f| written_fields.contains(f.as_str())),
            }
        }
    }
    let mut derived_from_local: BTreeMap<
        MirVal,
        (BTreeMap<String, BorrowFieldScope>, BlockId, Option<usize>),
    > = BTreeMap::new();
    let mut derived_is_raw_ptr: BTreeSet<MirVal> = BTreeSet::new();
    let mut derived_raw_ptr_locals: BTreeMap<String, BTreeMap<String, BorrowFieldScope>> =
        BTreeMap::new();
    let merge_scope_maps = |dst: &mut BTreeMap<String, BorrowFieldScope>,
                            src: &BTreeMap<String, BorrowFieldScope>|
     -> bool {
        let mut ch = false;
        for (ln, sc) in src {
            match dst.get_mut(ln) {
                Some(existing) => {
                    if existing.merge_from(sc) {
                        ch = true;
                    }
                }
                None => {
                    dst.insert(ln.clone(), sc.clone());
                    ch = true;
                }
            }
        }
        ch
    };
    let insert_derived = |map: &mut BTreeMap<
                              MirVal,
                              (BTreeMap<String, BorrowFieldScope>, BlockId, Option<usize>),
                          >,
                          dst: MirVal,
                          lns: &BTreeMap<String, BorrowFieldScope>,
                          dbb: BlockId,
                          dii: Option<usize>|
     -> bool {
        let entry = map
            .entry(dst)
            .or_insert_with(|| (BTreeMap::new(), dbb, dii));
        merge_scope_maps(&mut entry.0, lns)
    };
    for (&v, ln) in &load_local_origin {
        if let Some(&(lbb, lii)) = load_local_pos.get(&v) {
            let mut s = BTreeMap::new();
            s.insert(ln.clone(), BorrowFieldScope::Whole);
            derived_from_local.insert(v, (s, lbb, Some(lii)));
        }
    }
    loop {
        let mut changed = false;
        for bb in &f.blocks {
            if !reachable.contains(&bb.id) {
                continue;
            }
            for (ii, inst) in bb.insts.iter().enumerate() {
                if let MirInst::StoreLocal { name, val } = inst
                    && derived_is_raw_ptr.contains(val)
                    && let Some((lns, _, _)) = derived_from_local.get(val).cloned()
                {
                    let e = derived_raw_ptr_locals.entry(name.clone()).or_default();
                    if merge_scope_maps(e, &lns) {
                        changed = true;
                    }
                    continue;
                }
                if let MirInst::LoadLocal { dst, name, .. } = inst
                    && let Some(lns) = derived_raw_ptr_locals.get(name).cloned()
                {
                    if insert_derived(&mut derived_from_local, *dst, &lns, bb.id, Some(ii)) {
                        changed = true;
                    }
                    if derived_is_raw_ptr.insert(*dst) {
                        changed = true;
                    }
                    continue;
                }
                if let Some((dst, ps)) =
                    super::borrow_release::raw_ptr_return_parents(inst, sigs, val_ty_names)
                {
                    for p in ps {
                        if let Some((lns, _, _)) = derived_from_local.get(&p).cloned() {
                            if insert_derived(&mut derived_from_local, dst, &lns, bb.id, Some(ii)) {
                                changed = true;
                            }
                            if derived_is_raw_ptr.insert(dst) {
                                changed = true;
                            }
                        }
                    }
                    continue;
                }
                if let MirInst::FieldLoad {
                    dst,
                    target,
                    field,
                    ..
                } = inst
                {
                    if val_tys.get(dst) == Some(&KirScalar::Ptr)
                        && !mvs_cow.promoted_cow_field_loads.contains(dst)
                        && let Some((lns, _, _)) = derived_from_local.get(target).cloned()
                    {
                        let direct_ln = load_local_origin.get(target).map(String::as_str);
                        let mut narrowed = lns;
                        if let Some(dln) = direct_ln
                            && narrowed.contains_key(dln)
                        {
                            let mut fset = BTreeSet::new();
                            fset.insert(field.clone());
                            narrowed.insert(dln.to_string(), BorrowFieldScope::Fields(fset));
                        }
                        if insert_derived(
                            &mut derived_from_local,
                            *dst,
                            &narrowed,
                            bb.id,
                            Some(ii),
                        ) {
                            changed = true;
                        }
                    }
                    continue;
                }
                match super::borrow_release::classify_borrow_inst(inst) {
                    Some(super::borrow_release::BorrowInstKind::PtrProjection { dst, parent })
                        if val_tys.get(&dst) == Some(&KirScalar::Ptr)
                            && !mvs_cow.promoted_cow_field_loads.contains(&dst) =>
                    {
                        if let Some((lns, _, _)) = derived_from_local.get(&parent).cloned()
                            && insert_derived(&mut derived_from_local, dst, &lns, bb.id, Some(ii))
                        {
                            changed = true;
                        }
                    }
                    Some(super::borrow_release::BorrowInstKind::RawPtrDerive { dst, parent })
                        if !super::borrow_release::is_resolved_user_fn_call(
                            inst,
                            sigs,
                            val_ty_names,
                        ) =>
                    {
                        if let Some((lns, _, _)) = derived_from_local.get(&parent).cloned() {
                            if insert_derived(&mut derived_from_local, dst, &lns, bb.id, Some(ii)) {
                                changed = true;
                            }
                            if derived_is_raw_ptr.insert(dst) {
                                changed = true;
                            }
                        }
                    }
                    Some(super::borrow_release::BorrowInstKind::PtrArithOrCast {
                        dst,
                        srcs,
                        is_explicit_ptr_op,
                    }) => {
                        for src in srcs.into_iter().flatten() {
                            let Some((lns, _, _)) = derived_from_local.get(&src).cloned() else {
                                continue;
                            };
                            let src_raw = derived_is_raw_ptr.contains(&src);
                            if src_raw
                                || is_explicit_ptr_op
                                || val_tys.get(&dst) == Some(&KirScalar::Ptr)
                            {
                                if insert_derived(
                                    &mut derived_from_local,
                                    dst,
                                    &lns,
                                    bb.id,
                                    Some(ii),
                                ) {
                                    changed = true;
                                }
                                if (src_raw || is_explicit_ptr_op) && derived_is_raw_ptr.insert(dst)
                                {
                                    changed = true;
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            let mut prop_edge = |target: BlockId, args: &[MirVal]| {
                if let Some(tbb) = blk_by_id.get(&target) {
                    for (a, bp) in args.iter().zip(tbb.params.iter()) {
                        if plan.owned_block_params.contains(&bp.val)
                            || owned_cow_block_params.contains(&bp.val)
                        {
                            continue;
                        }
                        if let Some((lns, _, _)) = derived_from_local.get(a).cloned() {
                            if insert_derived(
                                &mut derived_from_local,
                                bp.val,
                                &lns,
                                target,
                                None,
                            ) {
                                changed = true;
                            }
                            if derived_is_raw_ptr.contains(a) && derived_is_raw_ptr.insert(bp.val) {
                                changed = true;
                            }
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
        if !changed {
            break;
        }
    }
    let mut borrowed_descendants_by_local: BTreeMap<
        String,
        Vec<(MirVal, BlockId, Option<usize>, BorrowFieldScope)>,
    > = BTreeMap::new();
    for (&v, (lns, dbb, dii)) in &derived_from_local {
        for (ln, scope) in lns {
            if load_local_origin.get(&v).map(String::as_str) != Some(ln.as_str()) {
                borrowed_descendants_by_local
                    .entry(ln.clone())
                    .or_default()
                    .push((v, *dbb, *dii, scope.clone()));
            }
        }
    }
    let val_may_be_live_after = |v: MirVal,
                                 def_bb: BlockId,
                                 def_ii: Option<usize>,
                                 cur_bb: BlockId,
                                 cur_ii: usize|
     -> bool {
        let Some(us) = val_all_use_sites.get(&v) else {
            return false;
        };
        if def_bb == cur_bb {
            def_ii.is_none_or(|d| d < cur_ii)
                && us
                    .iter()
                    .any(|&(ub, uii)| ub != cur_bb || uii.is_none_or(|u| u > cur_ii))
        } else {
            us.iter().any(|&(ub, _)| ub != def_bb)
        }
    };
    for bb in &f.blocks {
        if !reachable.contains(&bb.id) {
            continue;
        }
        for (ii, inst) in bb.insts.iter().enumerate() {
            let MirInst::FieldStore {
                dst,
                target,
                field,
                val,
            } = inst
            else {
                continue;
            };
            if plan.owned_single_move_vals.contains(target)
                || perceus_plan.dead_move_zero_sites.contains(target)
            {
                continue;
            }
            let Some(lname) = load_local_origin.get(target) else {
                continue;
            };
            let is_managed_rec = perceus_plan.is_managed(lname)
                && is_rc_rec_or_enum_ty(
                    local_ty_names
                        .get(lname)
                        .or_else(|| val_ty_names.get(target))
                        .map(String::as_str),
                    layouts,
                    unboxed_scalar_records,
                    flat_pod_enabled,
                    meta,
                );
            let is_unmanaged_slot = !perceus_plan.is_managed(lname)
                && (inout_param_names.contains(lname.as_str()) || lname.starts_with("__mir_rmw_"));
            if !is_managed_rec && !is_unmanaged_slot {
                continue;
            }
            // For managed locals, require `target` to be loaded from `lname` in this same block
            // strictly before `ii` with zero intervening mutation/address-take of `lname`.
            let Some(&(lbb, load_idx)) = load_local_pos.get(target) else {
                continue;
            };
            if is_managed_rec && (lbb != bb.id || load_idx >= ii) {
                continue;
            }
            let mut pre_ok = true;
            if lbb == bb.id && load_idx < ii {
                for pinst in &bb.insts[(load_idx + 1)..ii] {
                    match pinst {
                        MirInst::StoreLocal { name, .. } | MirInst::AddrOfLocal { name, .. }
                            if name == lname =>
                        {
                            pre_ok = false;
                            break;
                        }
                        MirInst::MethodCall {
                            dst: mdst,
                            inout_slot,
                            inout_field,
                            ..
                        } if inout_slot.as_deref() == Some(lname.as_str())
                            || inout_field.as_ref().is_some_and(|(s, _)| s == lname)
                            || f.call_inout_writebacks
                                .get(mdst)
                                .is_some_and(|ps| ps.iter().any(|(_, s)| s == lname)) =>
                        {
                            pre_ok = false;
                            break;
                        }
                        MirInst::Call { dst: cdst, .. }
                            if f.call_inout_writebacks
                                .get(cdst)
                                .is_some_and(|ps| ps.iter().any(|(_, s)| s == lname)) =>
                        {
                            pre_ok = false;
                            break;
                        }
                        _ => {}
                    }
                }
            }
            if !pre_ok {
                continue;
            }
            // `target` must have no uses strictly after `ii` (same-block earlier `FieldLoad`s are fine).
            let target_dead_after = val_all_use_sites
                .get(target)
                .is_none_or(|us| {
                    us.iter().all(|&(ub, uii)| ub == bb.id && uii.is_some_and(|u| u <= ii))
                });
            if !target_dead_after {
                continue;
            }
            // Conservatively skip self-referential field stores (`r.next = r`), and require
            // affirmative old-field reclamation eligibility for ALL non-RMW COW field overwrites
            // (both managed locals AND unmanaged `inout` record params!).
            if val == target
                || load_local_origin.get(val).map(String::as_str) == Some(lname.as_str())
                || super::record_cow::field_store_cow_reclaim_suppressed(
                    *dst,
                    local_ty_names
                        .get(lname)
                        .or_else(|| val_ty_names.get(target))
                        .map(String::as_str),
                    field,
                    *val,
                    &load_local_origin,
                    mvs_cow,
                    val_tys,
                    val_ty_names,
                    field_store_reclaim_sites,
                    layouts,
                    flat_pod_enabled,
                    meta,
                )
            {
                continue;
            }
            // Trace straight-line `FieldStore` chain in `bb` to `StoreLocal { name: lname, val: cur }`
            // while collecting all fields overwritten by the chain for exact disjoint-field checking.
            let mut cur = *dst;
            let mut store_idx: Option<usize> = None;
            let mut ok = true;
            let mut written_fields: BTreeSet<&str> = BTreeSet::new();
            written_fields.insert(field.as_str());
            for (jj, jinst) in bb.insts.iter().enumerate().skip(ii + 1) {
                match jinst {
                    MirInst::LoadLocal { name, .. } if name == lname => {
                        ok = false;
                        break;
                    }
                    MirInst::StoreLocal { name, val: sval } if name == lname => {
                        if *sval == cur
                            && (!is_managed_rec
                                || (plan.owned_single_move_vals.contains(&cur)
                                    && val_all_use_sites.get(&cur).is_some_and(|us| us.len() == 1)))
                        {
                            store_idx = Some(jj);
                        } else {
                            ok = false;
                        }
                        break;
                    }
                    MirInst::FieldStore {
                        dst: ndst,
                        target: ntarget,
                        field: nfield,
                        val: nval,
                    } if *ntarget == cur => {
                        if nval == target
                            || load_local_origin.get(nval).map(String::as_str)
                                == Some(lname.as_str())
                            || super::record_cow::field_store_cow_reclaim_suppressed(
                                *ndst,
                                local_ty_names
                                    .get(lname)
                                    .or_else(|| val_ty_names.get(ntarget))
                                    .map(String::as_str),
                                nfield,
                                *nval,
                                &load_local_origin,
                                mvs_cow,
                                val_tys,
                                val_ty_names,
                                field_store_reclaim_sites,
                                layouts,
                                flat_pod_enabled,
                                meta,
                            )
                            || (is_managed_rec
                                && (!plan.owned_single_move_vals.contains(&cur)
                                    || val_all_use_sites
                                        .get(&cur)
                                        .is_none_or(|us| us.len() != 1)))
                        {
                            ok = false;
                            break;
                        }
                        written_fields.insert(nfield.as_str());
                        cur = *ndst;
                    }
                    MirInst::Call { .. }
                    | MirInst::MethodCall { .. }
                    | MirInst::Trap { .. }
                    | MirInst::Unsupported { .. }
                    | MirInst::AddrOfLocal { .. }
                    | MirInst::MemStore { .. }
                    | MirInst::StoreIndex { .. }
                        if is_managed_rec =>
                    {
                        ok = false;
                        break;
                    }
                    MirInst::Call { .. } | MirInst::MethodCall { .. }
                        if inout_param_names.contains(lname.as_str()) =>
                    {
                        ok = false;
                        break;
                    }
                    _ => {}
                }
            }
            if !ok || store_idx.is_none() {
                continue;
            }
            // No other `LoadLocal(lname)` or conflicting borrowed pointer/raw-pointer descendant
            // of `lname` (whole-record or overlapping any overwritten field in `written_fields`)
            // may stay live strictly after `ii`. Strictly disjoint field reads (e.g. `self.code`
            // live across a writeback to `self.ctx`) stay in-place (`DEF-215a`).
            let is_rmw_val = load_local_origin
                .get(val)
                .is_some_and(|s| s.starts_with("__mir_rmw_"));
            if (is_managed_rec || !is_rmw_val)
                && (loads_by_local.get(lname).is_some_and(|lds| {
                    lds.iter().any(|&(old_ld, obb, oii)| {
                        old_ld != *target
                            && val_may_be_live_after(old_ld, obb, Some(oii), bb.id, ii)
                    })
                }) || borrowed_descendants_by_local.get(lname).is_some_and(|ds| {
                    ds.iter().any(|(dv, dbb, dii, scope)| {
                        scope.conflicts_with(&written_fields)
                            && val_may_be_live_after(*dv, *dbb, *dii, bb.id, ii)
                    })
                }))
            {
                continue;
            }
            if let Some(si) = store_idx {
                plan.inplace_unmanaged_field_stores.insert((bb.id, ii));
                plan.inplace_unmanaged_store_locals.insert((bb.id, si));
            }
        }
    }

    // 6. Populate `jump_edge_rec_rc_inc` and `branch_edge_rec_rc_inc` for `owned_block_params`.
    for bb in &f.blocks {
        if !reachable.contains(&bb.id) || block_always_traps(bb) {
            continue;
        }
        match &bb.term {
            MirTerminator::Jump { target, args } => {
                if let Some(tbb) = blk_by_id.get(target) {
                    for (a, bp) in args.iter().zip(tbb.params.iter()) {
                        if plan.owned_block_params.contains(&bp.val)
                            && !plan.owned_single_move_vals.contains(a)
                        {
                            plan.jump_edge_rec_rc_inc
                                .entry(bb.id)
                                .or_default()
                                .push(*a);
                        }
                    }
                }
            }
            MirTerminator::Branch {
                then_bb,
                then_args,
                else_bb,
                else_args,
                ..
            } => {
                let mut t_incs = Vec::new();
                if let Some(tbb) = blk_by_id.get(then_bb) {
                    for (a, bp) in then_args.iter().zip(tbb.params.iter()) {
                        if plan.owned_block_params.contains(&bp.val)
                            && !plan.owned_single_move_vals.contains(a)
                        {
                            t_incs.push(*a);
                        }
                    }
                }
                let mut e_incs = Vec::new();
                if let Some(ebb) = blk_by_id.get(else_bb) {
                    for (a, bp) in else_args.iter().zip(ebb.params.iter()) {
                        if plan.owned_block_params.contains(&bp.val)
                            && !plan.owned_single_move_vals.contains(a)
                        {
                            e_incs.push(*a);
                        }
                    }
                }
                if !t_incs.is_empty() || !e_incs.is_empty() {
                    plan.branch_edge_rec_rc_inc
                        .insert(bb.id, (t_incs, e_incs));
                }
            }
            _ => {}
        }
    }

    // 7. Schedule drops for every unconsumed/multi-sink value in `to_drop`.
    let entry_bb = f.blocks[0].id;
    let is_live_from = |starts: &[BlockId], def_bb: BlockId, ubs: &BTreeSet<BlockId>| -> bool {
        let mut visited: BTreeSet<BlockId> = BTreeSet::new();
        let mut stack: Vec<BlockId> = starts.to_vec();
        while let Some(cur) = stack.pop() {
            if cur == def_bb || !visited.insert(cur) {
                continue;
            }
            if ubs.contains(&cur) {
                return true;
            }
            if let Some(ns) = succs.get(&cur) {
                stack.extend(ns.iter().copied());
            }
        }
        false
    };
    let push_rec_edge_drop = |plan: &mut RecRcPlan,
                              pred_bb: BlockId,
                              ekind: u8,
                              target_bb: BlockId,
                              def_bb: BlockId,
                              v: MirVal| {
        if trapping.contains(&target_bb) {
            return;
        }
        if target_bb != def_bb
            && target_bb != entry_bb
            && pred_count.get(&target_bb) == Some(&1)
        {
            let e = plan.on_branch_entry.entry(target_bb).or_default();
            if !e.contains(&v) {
                e.push(v);
            }
        } else {
            match ekind {
                0 => {
                    let e = plan.jump_edge_rec_drops.entry(pred_bb).or_default();
                    if !e.contains(&v) {
                        e.push(v);
                    }
                }
                1 => {
                    let e = plan.branch_edge_rec_drops.entry(pred_bb).or_default();
                    if !e.0.contains(&v) {
                        e.0.push(v);
                    }
                }
                _ => {
                    let e = plan.branch_edge_rec_drops.entry(pred_bb).or_default();
                    if !e.1.contains(&v) {
                        e.1.push(v);
                    }
                }
            }
        }
    };

    for (&v, &(def_bb, def_ii_opt)) in &to_drop {
        if !reachable.contains(&def_bb) || trapping.contains(&def_bb) {
            continue;
        }
        let uses = all_uses.get(&v).map(Vec::as_slice).unwrap_or(&[]);
        if uses.is_empty() {
            if let Some(dii) = def_ii_opt {
                plan.after_def_discard.insert((def_bb, dii), v);
            } else {
                let e = plan.on_branch_entry.entry(def_bb).or_default();
                if !e.contains(&v) {
                    e.push(v);
                }
            }
            continue;
        }
        let sdom = compute_strictly_dominated(def_bb);
        let ubs: BTreeSet<BlockId> = uses.iter().map(|&(b, _)| b).collect();
        // Conditional-freeze MUST-frozen dataflow: if `v` is frozen on a subset of branches,
        // suppress drops in freezing blocks and blocks strictly dominated by freeze sites while
        // preserving exact-once drops on all non-freezing paths.
        let mut has_freeze_in_bb: BTreeSet<BlockId> = BTreeSet::new();
        let mut must_frozen_in: BTreeMap<BlockId, bool> = BTreeMap::new();
        if let Some(fsites) = freeze_sites.get(&v) {
            for &(fbb, _) in fsites {
                has_freeze_in_bb.insert(fbb);
            }
            let dom_region = taut_mir::rc_analysis::compute_dom_region_by_succs(
                entry_bb, def_bb, &reachable, &succs,
            );
            for &b in &dom_region {
                must_frozen_in.insert(b, b != def_bb);
            }
            let mut mf_changed = true;
            while mf_changed {
                mf_changed = false;
                for &b in &dom_region {
                    if b == def_bb {
                        continue;
                    }
                    let ps = preds.get(&b).map(Vec::as_slice).unwrap_or(&[]);
                    let new_in = !ps.is_empty()
                        && ps.iter().all(|p| {
                            dom_region.contains(p)
                                && (must_frozen_in.get(p) == Some(&true)
                                    || has_freeze_in_bb.contains(p))
                        });
                    if must_frozen_in.get(&b).copied() != Some(new_in) {
                        must_frozen_in.insert(b, new_in);
                        mf_changed = true;
                    }
                }
            }
        }
        let mut last_inst_in_bb: BTreeMap<BlockId, Option<usize>> = BTreeMap::new();
        for &(ub, uii_opt) in uses {
            let cur = last_inst_in_bb.entry(ub).or_insert(Some(0));
            *cur = match (*cur, uii_opt) {
                (None, _) | (_, None) => None,
                (Some(a), Some(b)) => Some(a.max(b)),
            };
        }
        for bb in &f.blocks {
            if !reachable.contains(&bb.id)
                || trapping.contains(&bb.id)
                || (bb.id != def_bb && !sdom.contains(&bb.id))
            {
                continue;
            }
            if must_frozen_in.get(&bb.id) == Some(&true) || has_freeze_in_bb.contains(&bb.id) {
                continue;
            }
            let ss = succs.get(&bb.id).map(Vec::as_slice).unwrap_or(&[]);
            let live_out = is_live_from(ss, def_bb, &ubs);
            if let Some(&last_opt) = last_inst_in_bb.get(&bb.id) {
                if !live_out {
                    if let Some(last_ii) = last_opt {
                        let e = plan.after_inst.entry((bb.id, last_ii)).or_default();
                        if !e.contains(&v) {
                            e.push(v);
                        }
                    } else {
                        let _ = &term_return_uses;
                        let e = plan.before_term_drops.entry(bb.id).or_default();
                        if !e.contains(&v) {
                            e.push(v);
                        }
                    }
                    continue;
                }
            } else if bb.id != def_bb && !live_out {
                continue;
            }
            // Emit dead-branch drops across BOTH sole-predecessor entries (`on_branch_entry`) AND
            // critical/multi-predecessor or back-edge targets (`branch_edge_rec_drops`), so nested
            // moving-match fallthroughs (`Ok(InnerA(..)) => ..., _ => {}`) never leak (`DEF-226`).
            if let MirTerminator::Branch {
                then_bb, else_bb, ..
            } = &bb.term
                && then_bb != else_bb
            {
                let then_live = is_live_from(&[*then_bb], def_bb, &ubs);
                let else_live = is_live_from(&[*else_bb], def_bb, &ubs);
                if then_live && !else_live {
                    push_rec_edge_drop(&mut plan, bb.id, 2, *else_bb, def_bb, v);
                } else if else_live && !then_live {
                    push_rec_edge_drop(&mut plan, bb.id, 1, *then_bb, def_bb, v);
                }
            }
        }
    }

    if let Err(err) = verify_rec_rc_drop_coverage(
        f,
        &reachable,
        &trapping,
        &succs,
        &to_drop,
        &all_uses,
        &plan,
    ) {
        plan.audit_errors.push(err);
    }

    plan
}

/// Fail-closed abstract-interpretation audit verifying that every `to_drop` value whose uses stay
/// inside `dom_region(def_bb)` is dropped **exact-once** on every non-trapping path (zero leaks
/// on `Return`, zero leaks on back-edges to `def_bb`, zero leaks leaving `dom_region(def_bb)`,
/// zero double-drops, and consistent ownership state at every dominated join block) (`DEF-226`).
pub(crate) fn verify_rec_rc_drop_coverage(
    f: &MirFunction,
    reachable: &BTreeSet<BlockId>,
    trapping: &BTreeSet<BlockId>,
    succs: &BTreeMap<BlockId, Vec<BlockId>>,
    to_drop: &BTreeMap<MirVal, (BlockId, Option<usize>)>,
    all_uses: &BTreeMap<MirVal, Vec<(BlockId, Option<usize>)>>,
    plan: &RecRcPlan,
) -> Result<(), String> {
    if to_drop.is_empty() || f.blocks.is_empty() {
        return Ok(());
    }
    let entry = f.blocks[0].id;
    let blk_by_id: BTreeMap<BlockId, &taut_mir::BasicBlock> =
        f.blocks.iter().map(|b| (b.id, b)).collect();
    let compute_dom_region = |def_bb: BlockId| -> BTreeSet<BlockId> {
        taut_mir::rc_analysis::compute_dom_region_by_succs(entry, def_bb, reachable, &succs)
    };

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum DropAuditState {
        UnfrozenAlive,
        Frozen,
        Dropped,
    }

    for (&v, &(def_bb, def_ii_opt)) in to_drop {
        if !reachable.contains(&def_bb) || trapping.contains(&def_bb) {
            continue;
        }
        let dom_region = compute_dom_region(def_bb);
        let uses = all_uses.get(&v).map(Vec::as_slice).unwrap_or(&[]);
        if !uses.iter().all(|&(ub, _)| dom_region.contains(&ub)) {
            // Skip values with transitive raw-pointer descendants escaping past `dom_region`.
            continue;
        }
        let mut entry_state: BTreeMap<BlockId, DropAuditState> = BTreeMap::new();
        let mut worklist: Vec<(BlockId, DropAuditState)> =
            vec![(def_bb, DropAuditState::UnfrozenAlive)];
        while let Some((bid, mut state)) = worklist.pop() {
            if trapping.contains(&bid) {
                continue;
            }
            let Some(bb) = blk_by_id.get(&bid) else {
                continue;
            };
            let is_def_start = bid == def_bb;
            if !is_def_start || def_ii_opt.is_none() {
                if plan
                    .on_branch_entry
                    .get(&bid)
                    .is_some_and(|vs| vs.contains(&v))
                {
                    if state == DropAuditState::Dropped {
                        return Err(format!(
                            "RecRcPlan double-drop of %{} on branch entry of bb{} in `{}`",
                            v.0, bid.0, f.name
                        ));
                    }
                    state = DropAuditState::Dropped;
                }
            }
            let start_ii = if is_def_start {
                def_ii_opt.unwrap_or(0)
            } else {
                0
            };
            for ii in start_ii..bb.insts.len() {
                if matches!(
                    bb.insts.get(ii),
                    Some(MirInst::Call { callee, args, .. })
                        if callee == "rc_freeze_immortal" && args.len() == 1 && args[0] == v
                ) {
                    if state == DropAuditState::Dropped {
                        return Err(format!(
                            "RecRcPlan freeze-after-drop of %{} at (bb{}, #{}) in `{}`",
                            v.0, bid.0, ii, f.name
                        ));
                    }
                    state = DropAuditState::Frozen;
                }
                if is_def_start
                    && def_ii_opt == Some(ii)
                    && plan.after_def_discard.get(&(bid, ii)) == Some(&v)
                {
                    if state == DropAuditState::Dropped {
                        return Err(format!(
                            "RecRcPlan double-drop of %{} at after_def_discard (bb{}, #{}) in `{}`",
                            v.0, bid.0, ii, f.name
                        ));
                    }
                    state = DropAuditState::Dropped;
                }
                if plan
                    .after_inst
                    .get(&(bid, ii))
                    .is_some_and(|vs| vs.contains(&v))
                {
                    if state == DropAuditState::Dropped {
                        return Err(format!(
                            "RecRcPlan double-drop of %{} at after_inst (bb{}, #{}) in `{}`",
                            v.0, bid.0, ii, f.name
                        ));
                    }
                    state = DropAuditState::Dropped;
                }
            }
            if plan
                .before_term_drops
                .get(&bid)
                .is_some_and(|vs| vs.contains(&v))
            {
                if state == DropAuditState::Dropped {
                    return Err(format!(
                        "RecRcPlan double-drop of %{} at before_term_drops bb{} in `{}`",
                        v.0, bid.0, f.name
                    ));
                }
                state = DropAuditState::Dropped;
            }
            let mut propagate_edge = |target: BlockId,
                                      e_state: DropAuditState,
                                      edge_desc: &str|
             -> Result<(), String> {
                if trapping.contains(&target) {
                    return Ok(());
                }
                if target == def_bb {
                    if e_state == DropAuditState::UnfrozenAlive {
                        return Err(format!(
                            "RecRcPlan leak: %{} crosses {edge_desc} back-edge bb{} -> def bb{} alive in `{}`",
                            v.0, bid.0, target.0, f.name
                        ));
                    }
                } else if dom_region.contains(&target) {
                    match entry_state.get(&target).copied() {
                        Some(prev) if prev == e_state => {}
                        Some(DropAuditState::Frozen) => {
                            entry_state.insert(target, e_state);
                            worklist.push((target, e_state));
                        }
                        Some(_) if e_state == DropAuditState::Frozen => {}
                        Some(prev) => {
                            return Err(format!(
                                "RecRcPlan inconsistent ownership for %{} at join bb{} ({:?} vs {:?}) in `{}`",
                                v.0, target.0, prev, e_state, f.name
                            ));
                        }
                        None => {
                            entry_state.insert(target, e_state);
                            worklist.push((target, e_state));
                        }
                    }
                } else if e_state == DropAuditState::UnfrozenAlive {
                    return Err(format!(
                        "RecRcPlan leak: %{} leaves dom_region(bb{}) alive along {edge_desc} edge bb{} -> bb{} in `{}`",
                        v.0, def_bb.0, bid.0, target.0, f.name
                    ));
                }
                Ok(())
            };
            match &bb.term {
                MirTerminator::Return(_) => {
                    if state == DropAuditState::UnfrozenAlive {
                        return Err(format!(
                            "RecRcPlan leak: %{} reaches Return in bb{} still alive in `{}`",
                            v.0, bid.0, f.name
                        ));
                    }
                }
                MirTerminator::Unreachable => {}
                MirTerminator::Jump { target, .. } => {
                    let mut e_state = state;
                    if plan
                        .jump_edge_rec_drops
                        .get(&bid)
                        .is_some_and(|vs| vs.contains(&v))
                    {
                        if e_state == DropAuditState::Dropped {
                            return Err(format!(
                                "RecRcPlan double-drop of %{} on Jump edge bb{} -> bb{} in `{}`",
                                v.0, bid.0, target.0, f.name
                            ));
                        }
                        e_state = DropAuditState::Dropped;
                    }
                    propagate_edge(*target, e_state, "Jump")?;
                }
                MirTerminator::Branch {
                    then_bb, else_bb, ..
                } => {
                    let bdrops = plan.branch_edge_rec_drops.get(&bid);
                    for (is_then, target) in [(true, *then_bb), (false, *else_bb)] {
                        let mut e_state = state;
                        let edge_drops = bdrops.is_some_and(|(td, ed)| {
                            if is_then {
                                td.contains(&v)
                            } else {
                                ed.contains(&v)
                            }
                        });
                        if edge_drops {
                            if e_state == DropAuditState::Dropped {
                                return Err(format!(
                                    "RecRcPlan double-drop of %{} on Branch edge bb{} -> bb{} in `{}`",
                                    v.0, bid.0, target.0, f.name
                                ));
                            }
                            e_state = DropAuditState::Dropped;
                        }
                        propagate_edge(target, e_state, "Branch")?;
                    }
                }
            }
        }
    }
    Ok(())
}
