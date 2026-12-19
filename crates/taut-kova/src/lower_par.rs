//! Parallel LPT-Scheduled Per-Function Analysis & Post-Emit Soundness Validation for `lower.rs`.
//!
//! Splits the read-only per-function analysis passes (`infer_func_types`, MVS/CoW, Perceus,
//! SSA local promotion, fresh-CoW drop planning, record-RC planning) and post-emit validation
//! (`validate_fn_kir_soundness` + `eliminate_kir_freezes`) across bounded worker threads using
//! Longest-Processing-Time (LPT) ordering while keeping module-level KIR emission strictly
//! deterministic in `0..funcs.len()` order (100% byte-for-byte identical KIR output).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use taut_mir::{BasicBlock, BlockId, MirFunction, MirInst, MirTerminator, MirVal};

use super::analysis::*;
use super::drop_ir::{ExitDropLiveness, RecordDropGraph, build_kova_perceus_plan};
use super::flat_enum::FlatEnumRegistry;
use super::rc_cleanup::FreshCowTempPlan;
use super::rec_rc::RecRcPlan;
use super::reclaim::*;
use super::ssa_opt::*;
use super::stack_arrays::StackArrayPlan;
use super::types::*;
use super::validate::{MvsCowInfo, compute_unique_local_records, validate_fn_kir_soundness};

pub(crate) type InferredFuncTypes = (
    BTreeMap<MirVal, KirScalar>,
    BTreeMap<String, KirScalar>,
    BTreeMap<MirVal, String>,
    BTreeMap<String, String>,
);

impl LayoutTables {
    pub(crate) fn field_slot_checked_ro(
        &self,
        fn_name: &str,
        rec_name: Option<&str>,
        field: &str,
    ) -> Result<usize, String> {
        if let Some(rn) = rec_name {
            let clean = strip_type_generics(rn);
            if let Some(fields) = self.record_fields.get(&clean) {
                if let Some(pos) = fields.iter().position(|(n, _)| n == field) {
                    return Ok(pos);
                }
            }
        }
        let mut candidates: Vec<(&str, usize)> = Vec::new();
        for (rname, fields) in &self.record_fields {
            if let Some(pos) = fields.iter().position(|(n, _)| n == field) {
                candidates.push((rname.as_str(), pos));
            }
        }
        if !candidates.is_empty() {
            let first_idx = candidates[0].1;
            if candidates.iter().all(|(_, idx)| *idx == first_idx) {
                return Ok(first_idx);
            }
            let detail: Vec<String> = candidates
                .iter()
                .map(|(r, idx)| format!("{}.{}=slot{}", r, field, idx))
                .collect();
            return Err(format!(
                "Kova backend fail-closed: ambiguous record field `{}` in `{}` with unresolved receiver type {:?} (candidates: {})",
                field,
                fn_name,
                rec_name,
                detail.join(", ")
            ));
        }
        Ok(self.field_index.get(field).copied().unwrap_or(0))
    }

    pub(crate) fn field_slot_for_ro(&self, rec_name: Option<&str>, field: &str) -> usize {
        if let Some(rn) = rec_name {
            let clean = strip_type_generics(rn);
            if let Some(fields) = self.record_fields.get(&clean) {
                if let Some(pos) = fields.iter().position(|(n, _)| n == field) {
                    return pos;
                }
            }
        }
        let mut unique_idx: Option<usize> = None;
        let mut count = 0usize;
        for fields in self.record_fields.values() {
            if let Some(pos) = fields.iter().position(|(n, _)| n == field) {
                unique_idx = Some(pos);
                count += 1;
            }
        }
        if count == 1 {
            if let Some(idx) = unique_idx {
                return idx;
            }
        }
        self.field_index.get(field).copied().unwrap_or(0)
    }

    pub(crate) fn record_word_count_ro(&self, rec_name: &str, fields: &[(String, MirVal)]) -> usize {
        let clean = strip_type_generics(rec_name);
        let decl_len = self.record_fields.get(&clean).map(|v| v.len()).unwrap_or(0);
        let max_slot = fields
            .iter()
            .map(|(fname, _)| self.field_slot_for_ro(Some(&clean), fname) + 1)
            .max()
            .unwrap_or(1);
        decl_len.max(max_slot).max(1)
    }

    /// Pre-populate fallback field slots across `funcs` so parallel per-function analysis can read
    /// `&LayoutTables` lock-free with identical slot indices to sequential lowering.
    pub(crate) fn prewarm_record_layouts(&mut self, funcs: &[&MirFunction]) {
        for f in funcs {
            for bb in &f.blocks {
                for inst in &bb.insts {
                    match inst {
                        MirInst::AllocRecord { record, fields, .. } => {
                            let _ = self.record_word_count(record, fields);
                        }
                        MirInst::FieldLoad { field, .. } | MirInst::FieldStore { field, .. } => {
                            let _ = self.field_slot_for(None, field);
                        }
                        _ => {}
                    }
                }
            }
        }
    }
}

/// Resolve bounded worker count for read-only parallel KIR analysis/validation passes.
/// Honors explicit `TAUT_KOVA_JOBS=N` override; defaults to `min(cpus, 8)` when `num_items >= 8`.
pub(crate) fn resolve_kir_emit_workers(num_items: usize) -> usize {
    if num_items < 8 {
        return 1;
    }
    let env_override = std::env::var("TAUT_KOVA_JOBS")
        .ok()
        .and_then(|s| s.trim().parse::<usize>().ok())
        .filter(|&n| n >= 1);
    let cpus = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(2);
    let desired = env_override.unwrap_or_else(|| cpus.clamp(1, 8));
    desired.min(num_items).max(1)
}

/// Parallel LPT-scheduled `infer_func_types` across all reachable functions.
pub(crate) fn infer_all_func_types_par(
    funcs: &[&MirFunction],
    sigs: &BTreeMap<String, FnSig>,
    layouts: &LayoutTables,
    meta: Option<&super::prep::KovaProgramMeta>,
) -> Vec<InferredFuncTypes> {
    let n = funcs.len();
    let workers = resolve_kir_emit_workers(n);
    if workers <= 1 {
        return funcs
            .iter()
            .map(|f| infer_func_types(f, sigs, layouts, meta))
            .collect();
    }
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&a, &b| {
        funcs[b]
            .blocks
            .len()
            .cmp(&funcs[a].blocks.len())
            .then_with(|| a.cmp(&b))
    });
    let next_pos = AtomicUsize::new(0);
    let slots: Vec<std::sync::Mutex<Option<InferredFuncTypes>>> =
        (0..n).map(|_| std::sync::Mutex::new(None)).collect();
    std::thread::scope(|s| {
        let order_ref = &order;
        let pos_ref = &next_pos;
        let slots_ref = &slots;
        for _ in 0..workers {
            s.spawn(move || loop {
                let p = pos_ref.fetch_add(1, Ordering::Relaxed);
                if p >= order_ref.len() {
                    break;
                }
                let fi = order_ref[p];
                let res = infer_func_types(funcs[fi], sigs, layouts, meta);
                *slots_ref[fi].lock().unwrap_or_else(|e| e.into_inner()) = Some(res);
            });
        }
    });
    slots
        .into_iter()
        .map(|m| m.into_inner().unwrap_or_else(|e| e.into_inner()).unwrap())
        .collect()
}

/// Shared read-only module context passed to parallel per-function pre-emit analysis.
pub(crate) struct ParallelAnalysisCtx<'a> {
    pub(crate) sigs: &'a BTreeMap<String, FnSig>,
    pub(crate) layouts: &'a LayoutTables,
    pub(crate) flat_pod_enabled: &'a BTreeSet<String>,
    pub(crate) flat_i32_enabled: &'a BTreeSet<String>,
    pub(crate) flat_enums: &'a FlatEnumRegistry,
    pub(crate) unboxed_scalar_records: &'a BTreeSet<String>,
    pub(crate) fresh_record_return_fns: &'a BTreeSet<String>,
    pub(crate) inout_preserves_unique: &'a BTreeMap<String, BTreeSet<usize>>,
    pub(crate) dead_return_fns: &'a BTreeSet<String>,
    pub(crate) fresh_enum_return_fns: &'a BTreeSet<String>,
    pub(crate) fresh_cow_return_fns: &'a BTreeSet<String>,
    pub(crate) record_drop_graph: &'a RecordDropGraph,
    pub(crate) opts: &'a KirEmitOptions,
    pub(crate) uses_taut_rt: bool,
}

/// Complete read-only per-function analysis bundle computed in parallel before deterministic KIR emission.
pub(crate) struct FnPreEmitPlan {
    pub(crate) val_tys: BTreeMap<MirVal, KirScalar>,
    pub(crate) local_tys: BTreeMap<String, KirScalar>,
    pub(crate) val_ty_names: BTreeMap<MirVal, String>,
    pub(crate) local_ty_names: BTreeMap<String, String>,
    pub(crate) const_str_only_meta_vals: BTreeSet<MirVal>,
    pub(crate) const_text_vals: BTreeMap<MirVal, String>,
    pub(crate) val_field_origin: BTreeMap<MirVal, (MirVal, String)>,
    pub(crate) val_local_origin: BTreeMap<MirVal, String>,
    pub(crate) escaping_locals: BTreeSet<String>,
    pub(crate) escaping_f32_locals: BTreeSet<String>,
    pub(crate) escaping_narrow_locals: BTreeMap<String, (u8, bool)>,
    pub(crate) val_live_local_copy: BTreeSet<MirVal>,
    pub(crate) len_mutated_locals: BTreeSet<String>,
    pub(crate) inout_param_map: BTreeMap<String, usize>,
    pub(crate) unique_local_records: BTreeSet<String>,
    pub(crate) local_alloc_recs: BTreeSet<MirVal>,
    pub(crate) dead_return_enum_allocs: BTreeSet<MirVal>,
    pub(crate) freeable_enum_plan: FreeableEnumPlan,
    pub(crate) freeable_tuple_loads: BTreeMap<(BlockId, usize), BTreeSet<usize>>,
    pub(crate) mvs_cow: MvsCowInfo,
    pub(crate) unique_local_lists: BTreeSet<String>,
    pub(crate) entry_unique_inout_lists: BTreeSet<String>,
    pub(crate) immutable_record_locals: BTreeSet<String>,
    pub(crate) switch_plans: BTreeMap<BlockId, SwitchPlan>,
    pub(crate) chain_plan: BlockChainPlan,
    pub(crate) stack_arrays: StackArrayPlan,
    pub(crate) stack_array_locals: BTreeSet<String>,
    pub(crate) first_bb_is_targeted: bool,
    pub(crate) escaped_vals: BTreeSet<MirVal>,
    pub(crate) call_passed_vals: BTreeSet<MirVal>,
    pub(crate) borrowed_flat_loads: BTreeSet<MirVal>,
    pub(crate) borrowed_flat_field_targets: BTreeSet<MirVal>,
    pub(crate) flat_pod_boxed_loads: BTreeSet<MirVal>,
    pub(crate) perceus_plan: taut_mir::perceus::MirPerceusPlan,
    pub(crate) mutated_borrowed_rec_params: Vec<String>,
    pub(crate) managed_perceus_locals: BTreeSet<String>,
    pub(crate) has_managed_record_drops: bool,
    pub(crate) ssa_locals: BTreeMap<String, SsaLocalMode>,
    pub(crate) field_store_reclaim_sites: BTreeSet<MirVal>,
    pub(crate) exit_drops: BTreeMap<String, taut_mir::perceus::MirOwnKind>,
    pub(crate) exit_drop_liveness: ExitDropLiveness,
    pub(crate) tracked_borrow_locals: BTreeSet<String>,
    pub(crate) inline_pod_plan: InlinePodPlan,
    pub(crate) agg_slots: BTreeMap<MirVal, String>,
    pub(crate) flat_load_slots: BTreeMap<MirVal, (String, usize)>,
    pub(crate) agg_slot_ir: String,
    pub(crate) non_invariant_ptr_vals: BTreeSet<MirVal>,
    pub(crate) fresh_temp_recs: BTreeSet<MirVal>,
    pub(crate) fresh_temp_lists: BTreeSet<MirVal>,
    pub(crate) fresh_temp_enums: BTreeSet<MirVal>,
    pub(crate) fresh_cow_temp_plan: FreshCowTempPlan,
    pub(crate) rec_rc: RecRcPlan,
    pub(crate) unused_owned_block_params: BTreeMap<BlockId, Vec<(MirVal, String)>>,
}

/// Minimal post-emit soundness validation payload retained only until parallel validation finishes.
pub(crate) struct FnPostEmitValidate {
    pub(crate) fn_idx: usize,
    pub(crate) fn_kir: String,
    pub(crate) chain_plan: BlockChainPlan,
    pub(crate) val_ty_names: BTreeMap<MirVal, String>,
    pub(crate) local_ty_names: BTreeMap<String, String>,
    pub(crate) val_local_origin: BTreeMap<MirVal, String>,
    pub(crate) val_live_local_copy: BTreeSet<MirVal>,
    pub(crate) mvs_cow: MvsCowInfo,
    pub(crate) unique_local_lists: BTreeSet<String>,
    pub(crate) unique_local_records: BTreeSet<String>,
    pub(crate) dead_return_enum_allocs: BTreeSet<MirVal>,
    pub(crate) inline_alloc_fields: BTreeMap<MirVal, Vec<MirVal>>,
    pub(crate) stack_array_locals: BTreeSet<String>,
    pub(crate) first_bb_is_targeted: bool,
}

/// Read-only check matching `kir_bridge::try_emit_list_pop_rec_fn` so list-pop-rec fast-path
/// helpers skip redundant general analysis.
fn is_list_pop_rec_fast_path(f: &MirFunction, sig: &FnSig, ctx: &ParallelAnalysisCtx<'_>) -> bool {
    if !ctx.uses_taut_rt
        || !(f.name.starts_with("__m__List__pop__") || f.name.starts_with("__tn_bi_List_pop__"))
        || sig.params.len() != 1
        || sig.params[0] != KirScalar::Ptr
        || !sig.inout_indices.contains(&0)
        || sig.ret != KirRet::Scalar(KirScalar::Ptr)
        || strip_type_generics(&sig.ret_ty_name) != "Option"
    {
        return false;
    }
    let list_tn = sig.param_ty_names.first().map(String::as_str);
    let Some(ek) = ctx
        .record_drop_graph
        .list_elem_rec_key(list_tn, ctx.flat_pod_enabled)
    else {
        return false;
    };
    if ek.starts_with(super::drop_ir::LIST_DROP_KEY_PREFIX)
        || ek.starts_with(super::drop_ir::CHAN_DROP_KEY_PREFIX)
    {
        return false;
    }
    ctx.layouts.variant_tag.contains_key("None") && ctx.layouts.variant_tag.contains_key("Some")
}

/// Compute all read-only per-function analysis structures for `f`.
fn analyze_single_fn(
    f: &MirFunction,
    sig: &FnSig,
    inferred: InferredFuncTypes,
    ctx: &ParallelAnalysisCtx<'_>,
) -> Result<FnPreEmitPlan, String> {
    let (val_tys, local_tys, val_ty_names, local_ty_names) = inferred;
    let sigs = ctx.sigs;
    let layouts = ctx.layouts;
    let flat_pod_enabled = ctx.flat_pod_enabled;
    let flat_i32_enabled = ctx.flat_i32_enabled;
    let flat_enums = ctx.flat_enums;
    let unboxed_scalar_records = ctx.unboxed_scalar_records;
    let fresh_record_return_fns = ctx.fresh_record_return_fns;
    let inout_preserves_unique = ctx.inout_preserves_unique;
    let dead_return_fns = ctx.dead_return_fns;
    let fresh_enum_return_fns = ctx.fresh_enum_return_fns;
    let fresh_cow_return_fns = ctx.fresh_cow_return_fns;
    let record_drop_graph = ctx.record_drop_graph;
    let opts = ctx.opts;
    let uses_taut_rt = ctx.uses_taut_rt;

    let const_str_only_meta_vals = collect_const_str_only_meta_vals(f);
    let mut const_text_vals: BTreeMap<MirVal, String> = BTreeMap::new();
    let mut val_field_origin: BTreeMap<MirVal, (MirVal, String)> = BTreeMap::new();
    let mut val_local_origin: BTreeMap<MirVal, String> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::ConstText { dst, val } => {
                    const_text_vals.insert(*dst, val.clone());
                }
                MirInst::FieldLoad { dst, target, field, .. } => {
                    val_field_origin.insert(*dst, (*target, field.clone()));
                }
                MirInst::LoadLocal { dst, name, .. } => {
                    val_local_origin.insert(*dst, name.clone());
                }
                _ => {}
            }
        }
    }
    let mut escaping_locals: BTreeSet<String> = BTreeSet::new();
    let mut escaping_f32_locals: BTreeSet<String> = BTreeSet::new();
    let mut escaping_narrow_locals: BTreeMap<String, (u8, bool)> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::AddrOfLocal {
                    name,
                    width_bytes,
                    signed,
                    is_float,
                    ..
                } => {
                    escaping_locals.insert(name.clone());
                    if *is_float && *width_bytes == 4 {
                        escaping_f32_locals.insert(name.clone());
                    } else if !*is_float && matches!(*width_bytes, 1 | 2 | 4) {
                        escaping_narrow_locals.insert(name.clone(), (*width_bytes, *signed));
                    }
                }
                MirInst::Call { callee, args, .. }
                    if matches!(callee.as_str(), "ptr_of" | "mut_ptr_of")
                        && args.len() == 1 =>
                {
                    if let Some(lname) = val_local_origin.get(&args[0]) {
                        escaping_locals.insert(lname.clone());
                    }
                }
                _ => {}
            }
        }
    }
    let val_live_local_copy = compute_live_local_copies(
        f,
        &escaping_locals,
        Some(sig),
        Some(&val_tys),
        Some(sigs),
        Some(&val_ty_names),
    );
    let (_mutated_locals, len_mutated_locals) =
        collect_mutated_locals(f, sigs, &val_local_origin, &escaping_locals);
    let mut inout_param_map: BTreeMap<String, usize> = BTreeMap::new();
    for (pi, (pname, _)) in f.params.iter().enumerate() {
        if sig.inout_indices.contains(&pi) {
            inout_param_map.insert(pname.clone(), pi);
        }
    }
    let unique_local_records = compute_unique_local_records(
        f,
        sigs,
        &val_ty_names,
        &local_ty_names,
        &val_local_origin,
        &escaping_locals,
        &inout_param_map,
        fresh_record_return_fns,
        inout_preserves_unique,
        layouts,
        unboxed_scalar_records,
    );
    let mut local_alloc_recs: BTreeSet<MirVal> = BTreeSet::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::AllocRecord { dst, .. } = inst {
                local_alloc_recs.insert(*dst);
            }
        }
    }
    let dead_return_enum_allocs =
        compute_dead_return_enum_allocs(f, dead_return_fns.contains(&f.name));
    let freeable_enum_plan = compute_freeable_enum_plan(
        f,
        &val_tys,
        &val_ty_names,
        &dead_return_enum_allocs,
        fresh_enum_return_fns,
        flat_enums,
        opts.meta.as_ref(),
        uses_taut_rt,
    );
    let freeable_tuple_loads: BTreeMap<(BlockId, usize), BTreeSet<usize>> = BTreeMap::new();
    let moving_tuple_unwraps = super::record_cow::compute_moving_tuple_unwraps(
        f,
        &val_tys,
        &val_ty_names,
        record_drop_graph,
        layouts,
        unboxed_scalar_records,
        flat_pod_enabled,
        opts.meta.as_ref(),
        uses_taut_rt,
    );
    let moving_enum_slot_unwraps = super::moving_enum::compute_moving_enum_slot_unwraps(
        f,
        sigs,
        &val_tys,
        &val_ty_names,
        &escaping_locals,
        &dead_return_enum_allocs,
        &moving_tuple_unwraps,
        record_drop_graph,
        layouts,
        unboxed_scalar_records,
        flat_pod_enabled,
        flat_enums,
        opts.meta.as_ref(),
        uses_taut_rt,
    );
    let mut mvs_cow = compute_mvs_cow_info(
        f,
        sigs,
        &val_ty_names,
        &val_local_origin,
        &val_field_origin,
        &escaping_locals,
        &val_live_local_copy,
        &unique_local_records,
        &freeable_enum_plan.after_field_load,
        moving_tuple_unwraps,
        moving_enum_slot_unwraps,
        flat_pod_enabled,
        flat_enums,
        layouts,
        unboxed_scalar_records,
        opts.meta.as_ref(),
    );
    super::record_cow::apply_kova_move_out_loads(
        &mut mvs_cow,
        f,
        &val_tys,
        &val_ty_names,
        &val_local_origin,
        layouts,
        unboxed_scalar_records,
        flat_pod_enabled,
        flat_i32_enabled,
        flat_enums,
        opts.meta.as_ref(),
        uses_taut_rt,
    );
    let (mut unique_local_lists, mut exit_free_lists) = compute_unique_local_lists(
        f,
        &local_ty_names,
        &val_local_origin,
        &val_live_local_copy,
        &mvs_cow.val_borrowed_extract,
        flat_pod_enabled,
        &escaping_locals,
        opts.meta.as_ref(),
        uses_taut_rt,
    );
    let entry_unique_inout_lists = compute_entry_unique_inout_lists(
        f,
        &local_ty_names,
        &val_local_origin,
        flat_pod_enabled,
        &escaping_locals,
        opts.meta.as_ref(),
        uses_taut_rt,
    );
    for ln in &entry_unique_inout_lists {
        unique_local_lists.insert(ln.clone());
    }
    let immutable_record_locals = collect_immutable_record_locals(
        f,
        &val_local_origin,
        &val_field_origin,
        &escaping_locals,
        sigs,
    );
    let reachable = reachable_block_ids(f);
    let switch_plans = detect_switch_plans(f, &reachable, &val_tys);
    let mut switch_absorbed: BTreeSet<BlockId> = BTreeSet::new();
    for sp in switch_plans.values() {
        for &ab in &sp.absorbed_blocks {
            switch_absorbed.insert(ab);
        }
    }
    let Some(first_bb) = f.blocks.first() else {
        return Err(format!("MIR function `{}` has no basic blocks", f.name));
    };
    if !first_bb.params.is_empty() {
        return Err(format!(
            "MIR function `{}` entry block unexpectedly has {} block params",
            f.name,
            first_bb.params.len()
        ));
    }

    let chain_plan = build_block_chains(
        f,
        &reachable,
        &switch_plans,
        &switch_absorbed,
        &val_tys,
        &local_tys,
        &local_ty_names,
        &escaping_locals,
        &inout_param_map,
        opts.checked_overflow,
        uses_taut_rt,
    );
    let stack_arrays = super::containers::compute_stack_arrays(
        f,
        &chain_plan,
        &escaping_locals,
        opts.meta.as_ref(),
    );
    let stack_array_locals: BTreeSet<String> = stack_arrays.locals.keys().cloned().collect();
    for ln in &stack_array_locals {
        unique_local_lists.remove(ln);
        exit_free_lists.remove(ln);
    }
    let first_bb_is_targeted = chain_plan.chains.iter().any(|ch| {
        if let Some(ov) = ch.override_jump {
            return ov == first_bb.id;
        }
        if let Some(sp) = switch_plans.get(&ch.tail_block) {
            if sp.default_bb == first_bb.id
                || sp.cases.iter().any(|(_, tb)| *tb == first_bb.id)
            {
                return true;
            }
        }
        let tail_bb = f.blocks.iter().find(|b| b.id == ch.tail_block);
        tail_bb.is_some_and(|bb| match &bb.term {
            MirTerminator::Jump { target, .. } => *target == first_bb.id,
            MirTerminator::Branch {
                then_bb, else_bb, ..
            } => *then_bb == first_bb.id || *else_bb == first_bb.id,
            _ => false,
        })
    });
    if first_bb_is_targeted {
        exit_free_lists.clear();
    }
    let closure_cell_caps = super::closure_rc::compute_closure_or_cell_captured_vals(f);
    let fn_loop_blocks = super::pod_sret::compute_loop_blocks_for_fn(f, &reachable);
    let stack_promoted_ptr_of_pod_locals =
        super::pod_sret::compute_stack_promoted_ptr_of_pod_locals(
            f,
            &local_ty_names,
            &escaping_locals,
            &inout_param_map,
            &fn_loop_blocks,
            layouts,
            unboxed_scalar_records,
            opts.meta.as_ref(),
        );
    let (escaped_vals, call_passed_vals) = compute_escaped_vals(
        f,
        sigs,
        &val_ty_names,
        &local_ty_names,
        flat_pod_enabled,
        &escaping_locals,
        &inout_param_map,
        sig.pod_sret.is_some(),
        &stack_promoted_ptr_of_pod_locals,
    );
    let borrowed_esc: BTreeSet<MirVal> = escaped_vals.union(&call_passed_vals).copied().collect();
    let (borrowed_flat_loads, borrowed_flat_field_targets) = compute_borrowed_flat_loads(
        f,
        &val_ty_names,
        flat_pod_enabled,
        &borrowed_esc,
        opts.meta.as_ref(),
        uses_taut_rt,
    );
    let flat_pod_boxed_loads: BTreeSet<MirVal> = if uses_taut_rt {
        f.blocks
            .iter()
            .flat_map(|bb| bb.insts.iter())
            .filter_map(|inst| match inst {
                MirInst::LoadIndex { dst, target, .. }
                    if escaped_vals.contains(dst)
                        && !borrowed_flat_loads.contains(dst)
                        && flat_pod_list_words_if_enabled(
                            val_ty_names.get(target).map(String::as_str),
                            flat_pod_enabled,
                            opts.meta.as_ref(),
                        )
                        .is_some() =>
                {
                    Some(*dst)
                }
                _ => None,
            })
            .collect()
    } else {
        BTreeSet::new()
    };
    // DEF-208: A single function-frame stack `agg_slot` (`ptr[-8] == -2`) CANNOT safely hold an
    // aggregate with droppable children (`AllocRecord` / `AllocEnum` / `AllocTuple`) inside a CFG
    // loop when stored into a local slot or used across blocks: on iteration k+1, re-executing the
    // constructor overwrites the same stack address BEFORE `StoreLocal`'s overwrite drop runs
    // (leaking iteration k's children) and `StoreLocal` then sees `old == new == %mK` and drops
    // iteration k+1's freshly written children! Heap-allocate those loop aggregates instead so
    // each iteration gets a distinct Perceus RC (`hdr = 1`) allocation.
    // Compute this before `stack_only_flat_vals` so heap-allocated loop enums are never
    // misclassified as zero-heap stack-only values.
    let disallowed_loop_agg_slots: BTreeSet<MirVal> = if uses_taut_rt {
        let mut cfg_succs: BTreeMap<BlockId, Vec<BlockId>> = BTreeMap::new();
        for bb in &f.blocks {
            let ss = match &bb.term {
                MirTerminator::Jump { target, .. } => vec![*target],
                MirTerminator::Branch {
                    then_bb, else_bb, ..
                } => {
                    if then_bb == else_bb {
                        vec![*then_bb]
                    } else {
                        vec![*then_bb, *else_bb]
                    }
                }
                _ => Vec::new(),
            };
            cfg_succs.insert(bb.id, ss);
        }
        let mut loop_blocks: BTreeSet<BlockId> = BTreeSet::new();
        for bb in &f.blocks {
            let mut seen: BTreeSet<BlockId> = BTreeSet::new();
            let mut stack: Vec<BlockId> = cfg_succs.get(&bb.id).cloned().unwrap_or_default();
            while let Some(cur) = stack.pop() {
                if cur == bb.id {
                    loop_blocks.insert(bb.id);
                    break;
                }
                if seen.insert(cur)
                    && let Some(ns) = cfg_succs.get(&cur)
                {
                    stack.extend(ns.iter().copied());
                }
            }
        }
        if loop_blocks.is_empty() {
            BTreeSet::new()
        } else {
            let mut local_stored_vals: BTreeSet<MirVal> = BTreeSet::new();
            for bb in &f.blocks {
                for inst in &bb.insts {
                    if let MirInst::StoreLocal { val, .. } = inst {
                        local_stored_vals.insert(*val);
                    }
                }
            }
            let mut changed = true;
            while changed {
                changed = false;
                for bb in &f.blocks {
                    for inst in &bb.insts {
                        if let MirInst::FieldStore { dst, target, .. } = inst
                            && local_stored_vals.contains(dst)
                            && local_stored_vals.insert(*target)
                        {
                            changed = true;
                        }
                    }
                }
            }
            let mut val_def_bb: BTreeMap<MirVal, BlockId> = BTreeMap::new();
            let mut droppable_loop_allocs: BTreeSet<MirVal> = BTreeSet::new();
            for bb in &f.blocks {
                if !loop_blocks.contains(&bb.id) {
                    continue;
                }
                for inst in &bb.insts {
                    match inst {
                        MirInst::AllocRecord { dst, record, .. } => {
                            let tn = val_ty_names
                                .get(dst)
                                .map(String::as_str)
                                .or(Some(record.as_str()));
                            if record_drop_graph.descriptor_for(tn).is_some() {
                                val_def_bb.insert(*dst, bb.id);
                                droppable_loop_allocs.insert(*dst);
                            }
                        }
                        MirInst::AllocEnum { dst, fields, .. } if !fields.is_empty() => {
                            let tn = val_ty_names.get(dst).map(String::as_str);
                            if record_drop_graph.enum_drop_key_for(tn).is_some() {
                                val_def_bb.insert(*dst, bb.id);
                                droppable_loop_allocs.insert(*dst);
                            }
                        }
                        MirInst::AllocTuple { dst, .. } => {
                            let tn = val_ty_names.get(dst).map(String::as_str);
                            if record_drop_graph.descriptor_for(tn).is_some() {
                                val_def_bb.insert(*dst, bb.id);
                                droppable_loop_allocs.insert(*dst);
                            }
                        }
                        _ => {}
                    }
                }
            }
            let mut used_outside_def_bb: BTreeSet<MirVal> = BTreeSet::new();
            if !droppable_loop_allocs.is_empty() {
                for bb in &f.blocks {
                    for inst in &bb.insts {
                        visit_inst_uses(inst, |v| {
                            if let Some(&dbb) = val_def_bb.get(&v)
                                && dbb != bb.id
                            {
                                used_outside_def_bb.insert(v);
                            }
                        });
                    }
                    visit_term_uses(&bb.term, |v| {
                        if let Some(&dbb) = val_def_bb.get(&v)
                            && dbb != bb.id
                        {
                            used_outside_def_bb.insert(v);
                        }
                    });
                }
            }
            droppable_loop_allocs
                .into_iter()
                .filter(|v| local_stored_vals.contains(v) || used_outside_def_bb.contains(v))
                .collect()
        }
    } else {
        BTreeSet::new()
    };
    let mut stack_only_flat_vals: BTreeSet<MirVal> = if uses_taut_rt {
        f.blocks
            .iter()
            .flat_map(|bb| bb.insts.iter())
            .filter_map(|inst| match inst {
                MirInst::LoadIndex { dst, target, .. }
                    if !escaped_vals.contains(dst)
                        && flat_pod_list_words_if_enabled(
                            val_ty_names.get(target).map(String::as_str),
                            flat_pod_enabled,
                            opts.meta.as_ref(),
                        )
                        .is_some() =>
                {
                    Some(*dst)
                }
                MirInst::AllocRecord {
                    dst,
                    record,
                    stack_promoted,
                    ..
                } if (!escaped_vals.contains(dst)
                    || (*stack_promoted && !closure_cell_caps.contains(dst)))
                    && !disallowed_loop_agg_slots.contains(dst)
                    && record_drop_graph.is_flat_shell_record(Some(record.as_str())) =>
                {
                    Some(*dst)
                }
                // Only fieldless `.rodata` unit enums without custom `Drop` are unconditionally
                // stack/static-only; payload-bearing `AllocEnum`s are verified in
                // `extend_stack_only_flat_vals_with_pod_sret` once all payload origins are known.
                MirInst::AllocEnum { dst, fields, .. }
                    if fields.is_empty()
                        && !super::moving_enum::ty_has_custom_drop(
                            val_ty_names.get(dst).map(String::as_str),
                            opts.meta.as_ref(),
                        ) =>
                {
                    Some(*dst)
                }
                _ => None,
            })
            .collect()
    } else {
        BTreeSet::new()
    };
    if uses_taut_rt {
        super::pod_sret::extend_stack_only_flat_vals_with_pod_sret(
            f,
            sigs,
            &val_tys,
            &val_ty_names,
            &escaped_vals,
            &disallowed_loop_agg_slots,
            &dead_return_enum_allocs,
            record_drop_graph,
            flat_pod_enabled,
            opts.meta.as_ref(),
            &mut stack_only_flat_vals,
        );
    }
    super::record_cow::promote_conflicting_cow_field_loads(
        f,
        layouts,
        sigs,
        &val_tys,
        &val_ty_names,
        &local_ty_names,
        &val_local_origin,
        &val_live_local_copy,
        &borrowed_flat_loads,
        &escaping_locals,
        &inout_param_map,
        &mut mvs_cow,
        flat_pod_enabled,
        opts.meta.as_ref(),
        uses_taut_rt,
    );
    let pre_stack_arr_init_set: BTreeSet<MirVal> =
        stack_arrays.init_allocs.keys().copied().collect();
    let pre_promoted_cow_bparams = super::rc_cleanup::promote_mixed_cow_block_params(
        f,
        sig,
        &val_tys,
        &val_ty_names,
        &val_live_local_copy,
        &mut mvs_cow,
        fresh_cow_return_fns,
        &pre_stack_arr_init_set,
        flat_pod_enabled,
        opts.meta.as_ref(),
        uses_taut_rt,
    );
    let (mut perceus_plan, mutated_borrowed_rec_params) = build_kova_perceus_plan(
        f,
        sigs,
        &chain_plan,
        &local_tys,
        &local_ty_names,
        &val_ty_names,
        &stack_arrays,
        &escaping_locals,
        &exit_free_lists,
        &entry_unique_inout_lists,
        &val_live_local_copy,
        &mvs_cow,
        &pre_promoted_cow_bparams,
        layouts,
        unboxed_scalar_records,
        flat_pod_enabled,
        flat_enums,
        record_drop_graph,
        fresh_enum_return_fns,
        &flat_pod_boxed_loads,
        &stack_only_flat_vals,
        first_bb_is_targeted,
        !sig.uses_borrowed_cow_params,
        opts.meta.as_ref(),
        uses_taut_rt,
    )?;
    let extra_cow_exit_drops = super::drop_ir::collect_safe_non_escaping_cow_local_exit_drops(
        f,
        sigs,
        &local_ty_names,
        &val_ty_names,
        &perceus_plan,
        &exit_free_lists,
        &inout_param_map,
        &escaping_locals,
        &stack_arrays,
        &entry_unique_inout_lists,
        &mvs_cow.param_borrowed_ro_locals,
        fresh_cow_return_fns,
        flat_pod_enabled,
        opts.meta.as_ref(),
        first_bb_is_targeted,
        uses_taut_rt,
    );
    let mut managed_perceus_locals = perceus_plan.all_managed_locals();
    managed_perceus_locals.extend(extra_cow_exit_drops.iter().cloned());
    let has_managed_record_drops = perceus_plan
        .overwrite_drop_locals
        .iter()
        .chain(perceus_plan.exit_drop_locals.iter())
        .any(|(ln, k)| {
            matches!(k, taut_mir::perceus::MirOwnKind::OwnedRecord(_))
                || record_drop_graph
                    .list_elem_rec_key(
                        local_ty_names.get(ln).map(String::as_str),
                        flat_pod_enabled,
                    )
                    .is_some()
                || record_drop_graph
                    .chan_elem_drop_key(
                        local_ty_names.get(ln).map(String::as_str),
                        flat_pod_enabled,
                    )
                    .is_some()
        })
        || exit_free_lists.iter().any(|ln| {
            record_drop_graph
                .list_elem_rec_key(
                    local_ty_names.get(ln).map(String::as_str),
                    flat_pod_enabled,
                )
                .is_some()
                || record_drop_graph
                    .chan_elem_drop_key(
                        local_ty_names.get(ln).map(String::as_str),
                        flat_pod_enabled,
                    )
                    .is_some()
        });
    let mut no_ssa_locals = exit_free_lists.clone();
    no_ssa_locals.extend(managed_perceus_locals.iter().cloned());
    let mut ssa_locals = compute_ssa_locals(
        f,
        &chain_plan,
        &switch_plans,
        &local_tys,
        &escaping_locals,
        &inout_param_map,
        &no_ssa_locals,
        sigs,
        &val_ty_names,
        &val_local_origin,
    );
    for ln in &stack_array_locals {
        ssa_locals.remove(ln);
    }
    if opts.debug && !f.is_naked {
        ssa_locals.retain(|ln, mode| {
            matches!(mode, SsaLocalMode::ReadOnlyParam(_))
                || user_debug_var_display_name(ln).is_none()
        });
    }
    let field_store_reclaim_sites = compute_field_store_reclaim_sites(
        f,
        layouts,
        sigs,
        &val_tys,
        &val_ty_names,
        &local_ty_names,
        &val_local_origin,
        &mvs_cow.val_borrowed_extract,
        &mvs_cow.param_borrowed_ro_locals,
        &mvs_cow.field_rmw_call_dsts,
        &mvs_cow.field_rmw_guarded_parent,
        flat_pod_enabled,
        opts.meta.as_ref(),
        uses_taut_rt,
    );
    super::record_cow::prune_unreclaimed_cow_field_store_moves(
        f,
        &mut perceus_plan.dead_move_zero_sites,
        &val_local_origin,
        &mvs_cow,
        &local_ty_names,
        &val_tys,
        &val_ty_names,
        &field_store_reclaim_sites,
        layouts,
        flat_pod_enabled,
        opts.meta.as_ref(),
        uses_taut_rt,
    );
    let mut exit_drops: BTreeMap<String, taut_mir::perceus::MirOwnKind> = BTreeMap::new();
    for lname in &exit_free_lists {
        exit_drops.insert(lname.clone(), taut_mir::perceus::MirOwnKind::CowContainer);
    }
    for lname in &extra_cow_exit_drops {
        exit_drops.insert(lname.clone(), taut_mir::perceus::MirOwnKind::CowContainer);
    }
    if !first_bb_is_targeted {
        for (lname, kind) in &perceus_plan.exit_drop_locals {
            if !inout_param_map.contains_key(lname) {
                exit_drops.insert(lname.clone(), kind.clone());
            }
        }
        for (lname, kind) in super::drop_ir::collect_safe_non_escaping_record_exit_drops(
            f,
            sigs,
            &val_ty_names,
            &perceus_plan,
            &inout_param_map,
            &escaping_locals,
            first_bb_is_targeted,
        ) {
            exit_drops.insert(lname, kind);
        }
    }
    let exit_drop_liveness = ExitDropLiveness::compute(
        f,
        &exit_drops,
        &perceus_plan.overwrite_drop_locals,
        &inout_param_map,
        &perceus_plan.dead_move_zero_sites,
    );
    let tracked_borrow_locals: BTreeSet<String> = BTreeSet::new();

    let inline_pod_plan = compute_inline_pod_allocs(
        f,
        &val_ty_names,
        &local_ty_names,
        &val_local_origin,
        &escaped_vals,
        &borrowed_flat_loads,
        &unique_local_lists,
        flat_pod_enabled,
        unboxed_scalar_records,
        layouts,
        opts.meta.as_ref(),
        uses_taut_rt,
    );
    let blk_by_id: BTreeMap<BlockId, &BasicBlock> = f.blocks.iter().map(|b| (b.id, b)).collect();
    let emitted_blocks: Vec<&BasicBlock> = chain_plan
        .chains
        .iter()
        .flat_map(|ch| ch.steps.iter())
        .filter_map(|step| match step {
            ChainStep::Block(bid) => blk_by_id.get(bid).copied(),
            ChainStep::SelectDiamond { .. } => None,
        })
        .collect();
    let mut agg_slots: BTreeMap<MirVal, String> = BTreeMap::new();
    let mut flat_load_slots: BTreeMap<MirVal, (String, usize)> = BTreeMap::new();
    let mut agg_slot_ir = String::new();
    for &bb in &emitted_blocks {
        for inst in &bb.insts {
            if !uses_taut_rt {
                // Soundness guard: NEVER place an escaping aggregate in a function-local stack slot
                // (prevents use-after-return), and omit `.noescape` whenever its address is passed
                // to a callee or taken via `Ptr.of`/`MutPtr.of`!
                let slot_bytes = match inst {
                    MirInst::AllocTuple { dst, elems } if !escaped_vals.contains(dst) => {
                        Some((*dst, elems.len().max(1) * 8))
                    }
                    MirInst::AllocRecord {
                        dst,
                        record,
                        fields,
                        ..
                    } if !escaped_vals.contains(dst)
                        && !is_unboxed_scalar_rec(record, unboxed_scalar_records) =>
                    {
                        let words = layouts.record_word_count_ro(record, fields);
                        Some((*dst, words * 8))
                    }
                    MirInst::AllocEnum { dst, fields, .. } if !escaped_vals.contains(dst) => {
                        Some((*dst, (fields.len() + 1) * 8))
                    }
                    _ => None,
                };
                if let Some((dst, nbytes)) = slot_bytes {
                    let sname = reg_name(dst);
                    let attr = if call_passed_vals.contains(&dst) {
                        ""
                    } else {
                        ".noescape"
                    };
                    let _ = writeln!(
                        agg_slot_ir,
                        "    {} = stack_slot{}.ptr<as0> {}, align 8",
                        sname, attr, nbytes
                    );
                    agg_slots.insert(dst, sname);
                }
            } else {
                let emit_hdr_slot =
                    |out: &mut String, pfx: &str, id: u32, words: usize, noesc: bool| {
                        let attr = if noesc { ".noescape" } else { "" };
                        let raw = format!("%{}raw_{}", pfx, id);
                        let sname = format!("%m{}", id);
                        let _ = writeln!(
                            out,
                            "    {} = stack_slot{}.ptr<as0> {}, align 8",
                            raw,
                            attr,
                            (words + 1) * 8
                        );
                        let _ = writeln!(out, "    %{}1_{} = const.i64 -2", pfx, id);
                        let _ = writeln!(out, "    store {}, %{}1_{}, align 8", raw, pfx, id);
                        let _ = writeln!(out, "    %{}8_{} = const.i64 8", pfx, id);
                        let _ = writeln!(
                            out,
                            "    {} = ptr_add.ptr<as0> {}, %{}8_{}",
                            sname, raw, pfx, id
                        );
                        sname
                    };
                match inst {
                    MirInst::AllocRecord {
                        dst,
                        record,
                        fields,
                        stack_promoted,
                        ..
                    } if (!escaped_vals.contains(dst)
                        || (*stack_promoted && !closure_cell_caps.contains(dst)))
                        && !disallowed_loop_agg_slots.contains(dst)
                        && !super::moving_enum::ty_has_custom_drop(
                            Some(record.as_str()),
                            opts.meta.as_ref(),
                        )
                        && !is_unboxed_scalar_rec(record, unboxed_scalar_records)
                        && !inline_pod_plan.inline_alloc_fields.contains_key(dst) =>
                    {
                        let words = layouts.record_word_count_ro(record, fields);
                        let noesc = !*stack_promoted
                            && !escaped_vals.contains(dst)
                            && !call_passed_vals.contains(dst);
                        let sname = emit_hdr_slot(&mut agg_slot_ir, "agg", dst.0, words, noesc);
                        agg_slots.insert(*dst, sname);
                    }
                    MirInst::AllocEnum { dst, fields, .. }
                        if !escaped_vals.contains(dst)
                            && !disallowed_loop_agg_slots.contains(dst)
                            && !dead_return_enum_allocs.contains(dst)
                            && !super::moving_enum::ty_has_custom_drop(
                                val_ty_names.get(dst).map(String::as_str),
                                opts.meta.as_ref(),
                            )
                            && !fields.is_empty() =>
                    {
                        let sname = emit_hdr_slot(
                            &mut agg_slot_ir,
                            "agg",
                            dst.0,
                            fields.len() + 1,
                            !call_passed_vals.contains(dst),
                        );
                        agg_slots.insert(*dst, sname);
                    }
                    MirInst::AllocTuple { dst, elems }
                        if !escaped_vals.contains(dst)
                            && !disallowed_loop_agg_slots.contains(dst) =>
                    {
                        let sname = emit_hdr_slot(
                            &mut agg_slot_ir,
                            "agg",
                            dst.0,
                            elems.len().max(1),
                            !call_passed_vals.contains(dst),
                        );
                        agg_slots.insert(*dst, sname);
                    }
                    MirInst::LoadIndex { dst, target, .. }
                        if !escaped_vals.contains(dst) && !borrowed_flat_loads.contains(dst) =>
                    {
                        let ttn = val_ty_names.get(target).map(String::as_str);
                        if let Some(nw) =
                            flat_pod_list_words_if_enabled(ttn, flat_pod_enabled, opts.meta.as_ref())
                        {
                            let sname = emit_hdr_slot(
                                &mut agg_slot_ir,
                                "fl",
                                dst.0,
                                nw,
                                !call_passed_vals.contains(dst),
                            );
                            flat_load_slots.insert(*dst, (sname, nw));
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    let mut non_invariant_ptr_vals = collect_non_invariant_ptr_vals(
        f,
        sigs,
        &agg_slots,
        &flat_load_slots,
        &escaping_locals,
        &stack_array_locals,
    );
    // `PodSret` call stack out-buffers (and their unwrapped payloads / locals) are written by
    // callees (possibly across loop iterations), so never mark loads from them `.invariant`!
    non_invariant_ptr_vals.extend(stack_only_flat_vals.iter().copied());
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::Call { dst, callee, .. }
                    if sigs.get(callee).is_some_and(|s| s.pod_sret.is_some()) =>
                {
                    non_invariant_ptr_vals.insert(*dst);
                }
                MirInst::MethodCall {
                    dst,
                    receiver,
                    method,
                    ..
                } if resolve_method_sig(
                    sigs,
                    val_ty_names.get(receiver).map(String::as_str),
                    method,
                )
                .is_some_and(|s| s.pod_sret.is_some()) =>
                {
                    non_invariant_ptr_vals.insert(*dst);
                }
                _ => {}
            }
        }
    }
    if !mvs_cow.moving_enum_slot_unwraps.is_empty() {
        for bb in &f.blocks {
            for inst in &bb.insts {
                if let MirInst::EnumFieldLoad { dst, target, .. } = inst
                    && mvs_cow.moving_enum_slot_unwraps.contains(dst)
                {
                    non_invariant_ptr_vals.insert(*target);
                }
            }
        }
    }
    let val_use_counts = super::record_cow::compute_val_use_counts(f);
    let (fresh_temp_recs, fresh_temp_lists, fresh_temp_enums) =
        super::record_cow::compute_fresh_temp_vals(
            f,
            &val_ty_names,
            &val_local_origin,
            &val_use_counts,
            &val_live_local_copy,
            &mvs_cow,
            &borrowed_flat_loads,
            &flat_pod_boxed_loads,
            &inline_pod_plan.inline_alloc_fields,
            &agg_slots,
            &stack_arrays,
            layouts,
            unboxed_scalar_records,
            uses_taut_rt,
        );
    let stack_arr_init_set: BTreeSet<MirVal> = stack_arrays.init_allocs.keys().copied().collect();
    let fresh_cow_temp_plan = super::rc_cleanup::compute_fresh_cow_temp_plan(
        f,
        sigs,
        &val_tys,
        &val_ty_names,
        &mut mvs_cow,
        &pre_promoted_cow_bparams,
        &perceus_plan.dead_move_zero_sites,
        fresh_cow_return_fns,
        fresh_enum_return_fns,
        &freeable_enum_plan,
        &fresh_temp_lists,
        &stack_arr_init_set,
        &escaping_locals,
        record_drop_graph,
        flat_pod_enabled,
        opts.meta.as_ref(),
        uses_taut_rt,
    );
    let rec_rc = super::rec_rc::compute_rec_rc_plan(
        f,
        sigs,
        &val_tys,
        &val_ty_names,
        &local_ty_names,
        &perceus_plan,
        &mvs_cow,
        &freeable_enum_plan,
        &fresh_cow_temp_plan.owned_block_params,
        &field_store_reclaim_sites,
        &fresh_temp_recs,
        &fresh_temp_enums,
        &borrowed_flat_loads,
        &flat_pod_boxed_loads,
        &inline_pod_plan.inline_alloc_fields,
        &agg_slots,
        &stack_arr_init_set,
        &stack_only_flat_vals,
        record_drop_graph,
        layouts,
        unboxed_scalar_records,
        flat_pod_enabled,
        flat_enums,
        opts.meta.as_ref(),
        uses_taut_rt,
    );
    if !rec_rc.audit_errors.is_empty() {
        return Err(format!(
            "Kova backend: RecRcPlan drop-coverage audit failed in `{}`: {}",
            f.name,
            rec_rc.audit_errors.join("; ")
        ));
    }
    super::field_borrow_promote::prune_forced_clone_field_rmw_guards(
        f,
        &mut mvs_cow,
        &rec_rc,
        &local_alloc_recs,
        uses_taut_rt,
    );
    let unused_owned_block_params = super::record_cow::compute_unused_owned_block_params(
        f,
        &val_tys,
        &val_ty_names,
        &val_live_local_copy,
        &mvs_cow,
        &perceus_plan,
        &fresh_temp_recs,
        record_drop_graph,
        flat_pod_enabled,
        uses_taut_rt,
    );

    Ok(FnPreEmitPlan {
        val_tys,
        local_tys,
        val_ty_names,
        local_ty_names,
        const_str_only_meta_vals,
        const_text_vals,
        val_field_origin,
        val_local_origin,
        escaping_locals,
        escaping_f32_locals,
        escaping_narrow_locals,
        val_live_local_copy,
        len_mutated_locals,
        inout_param_map,
        unique_local_records,
        local_alloc_recs,
        dead_return_enum_allocs,
        freeable_enum_plan,
        freeable_tuple_loads,
        mvs_cow,
        unique_local_lists,
        entry_unique_inout_lists,
        immutable_record_locals,
        switch_plans,
        chain_plan,
        stack_arrays,
        stack_array_locals,
        first_bb_is_targeted,
        escaped_vals,
        call_passed_vals,
        borrowed_flat_loads,
        borrowed_flat_field_targets,
        flat_pod_boxed_loads,
        perceus_plan,
        mutated_borrowed_rec_params,
        managed_perceus_locals,
        has_managed_record_drops,
        ssa_locals,
        field_store_reclaim_sites,
        exit_drops,
        exit_drop_liveness,
        tracked_borrow_locals,
        inline_pod_plan,
        agg_slots,
        flat_load_slots,
        agg_slot_ir,
        non_invariant_ptr_vals,
        fresh_temp_recs,
        fresh_temp_lists,
        fresh_temp_enums,
        fresh_cow_temp_plan,
        rec_rc,
        unused_owned_block_params,
    })
}

/// Analyze all reachable functions in parallel (LPT-ordered by basic-block count).
/// Returns `Ok(plans)` with `plans.len() == funcs.len()` (`None` for list-pop-rec fast-path fns).
pub(crate) fn analyze_all_fns_par(
    funcs: &[&MirFunction],
    inferred_funcs: Vec<InferredFuncTypes>,
    ctx: &ParallelAnalysisCtx<'_>,
) -> Result<Vec<Option<FnPreEmitPlan>>, String> {
    let n = funcs.len();
    let workers = resolve_kir_emit_workers(n);
    if workers <= 1 {
        let mut out = Vec::with_capacity(n);
        for (fi, (f, inf)) in funcs.iter().zip(inferred_funcs.into_iter()).enumerate() {
            let sig = &ctx.sigs[&f.name];
            if is_list_pop_rec_fast_path(f, sig, ctx) {
                out.push(None);
            } else {
                out.push(Some(analyze_single_fn(f, sig, inf, ctx)?));
            }
            let _ = fi;
        }
        return Ok(out);
    }

    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&a, &b| {
        funcs[b]
            .blocks
            .len()
            .cmp(&funcs[a].blocks.len())
            .then_with(|| a.cmp(&b))
    });
    let inf_slots: Vec<std::sync::Mutex<Option<InferredFuncTypes>>> = inferred_funcs
        .into_iter()
        .map(|inf| std::sync::Mutex::new(Some(inf)))
        .collect();
    let out_slots: Vec<std::sync::Mutex<Option<Result<Option<FnPreEmitPlan>, String>>>> =
        (0..n).map(|_| std::sync::Mutex::new(None)).collect();
    let next_pos = AtomicUsize::new(0);
    let abort = AtomicBool::new(false);

    std::thread::scope(|s| {
        let order_ref = &order;
        let inf_ref = &inf_slots;
        let out_ref = &out_slots;
        let pos_ref = &next_pos;
        let abort_ref = &abort;
        for _ in 0..workers {
            s.spawn(move || loop {
                if abort_ref.load(Ordering::Acquire) {
                    break;
                }
                let p = pos_ref.fetch_add(1, Ordering::Relaxed);
                if p >= order_ref.len() {
                    break;
                }
                let fi = order_ref[p];
                let inf = inf_ref[fi]
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .take()
                    .unwrap();
                let f = funcs[fi];
                let sig = &ctx.sigs[&f.name];
                let res = if is_list_pop_rec_fast_path(f, sig, ctx) {
                    Ok(None)
                } else {
                    analyze_single_fn(f, sig, inf, ctx).map(Some)
                };
                if res.is_err() {
                    abort_ref.store(true, Ordering::Release);
                }
                *out_ref[fi].lock().unwrap_or_else(|e| e.into_inner()) = Some(res);
            });
        }
    });

    let mut plans = Vec::with_capacity(n);
    let mut first_err: Option<String> = None;
    for slot in out_slots {
        match slot.into_inner().unwrap_or_else(|e| e.into_inner()) {
            Some(Ok(plan_opt)) => plans.push(plan_opt),
            Some(Err(e)) => {
                if first_err.is_none() {
                    first_err = Some(e);
                }
            }
            None => {}
        }
    }
    if let Some(err) = first_err {
        return Err(err);
    }
    Ok(plans)
}

/// Run `validate_fn_kir_soundness` + `eliminate_kir_freezes` in parallel across all emitted
/// function bodies, returning cleaned function KIR strings in exact original order.
pub(crate) fn validate_and_clean_fn_kir_par(
    funcs: &[&MirFunction],
    mut items: Vec<Option<FnPostEmitValidate>>,
    sigs: &BTreeMap<String, FnSig>,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    opts: &KirEmitOptions,
    uses_taut_rt: bool,
) -> Result<Vec<Option<String>>, String> {
    let validate_one = |mut item: FnPostEmitValidate| -> Result<String, String> {
        let f = funcs[item.fn_idx];
        let blk_by_id: BTreeMap<BlockId, &BasicBlock> =
            f.blocks.iter().map(|b| (b.id, b)).collect();
        let emitted_blocks: Vec<&BasicBlock> = item
            .chain_plan
            .chains
            .iter()
            .flat_map(|ch| ch.steps.iter())
            .filter_map(|step| match step {
                ChainStep::Block(bid) => blk_by_id.get(bid).copied(),
                ChainStep::SelectDiamond { .. } => None,
            })
            .collect();
        validate_fn_kir_soundness(
            &item.fn_kir,
            f,
            &emitted_blocks,
            sigs,
            &item.val_ty_names,
            &item.local_ty_names,
            &item.val_local_origin,
            &item.val_live_local_copy,
            &item.mvs_cow,
            &item.unique_local_lists,
            &item.unique_local_records,
            unboxed_scalar_records,
            flat_pod_enabled,
            &item.dead_return_enum_allocs,
            &item.inline_alloc_fields,
            &item.stack_array_locals,
            opts.meta.as_ref(),
            uses_taut_rt,
            item.first_bb_is_targeted,
        )?;
        if item.fn_kir.contains(" = freeze.") {
            item.fn_kir = eliminate_kir_freezes(&item.fn_kir);
        }
        // Always-on release-mode independent emitted-KIR RC/drop balance & CFG verifier (`Phase 4.2b`).
        crate::rc_verify::verify_emitted_kir_rc_balance(&item.fn_kir)?;
        Ok(item.fn_kir)
    };

    let n = items.len();
    let workers = resolve_kir_emit_workers(n);
    if workers <= 1 {
        let mut out = Vec::with_capacity(n);
        for item_opt in items {
            match item_opt {
                Some(it) => out.push(Some(validate_one(it)?)),
                None => out.push(None),
            }
        }
        return Ok(out);
    }

    let mut order: Vec<usize> = (0..n).filter(|&i| items[i].is_some()).collect();
    order.sort_by(|&a, &b| {
        let la = items[a].as_ref().map(|x| x.fn_kir.len()).unwrap_or(0);
        let lb = items[b].as_ref().map(|x| x.fn_kir.len()).unwrap_or(0);
        lb.cmp(&la).then_with(|| a.cmp(&b))
    });
    let in_slots: Vec<std::sync::Mutex<Option<FnPostEmitValidate>>> =
        items.drain(..).map(std::sync::Mutex::new).collect();
    let out_slots: Vec<std::sync::Mutex<Option<Result<String, String>>>> =
        (0..n).map(|_| std::sync::Mutex::new(None)).collect();
    let next_pos = AtomicUsize::new(0);
    let abort = AtomicBool::new(false);

    std::thread::scope(|s| {
        let order_ref = &order;
        let in_ref = &in_slots;
        let out_ref = &out_slots;
        let pos_ref = &next_pos;
        let abort_ref = &abort;
        let val_ref = &validate_one;
        for _ in 0..workers {
            s.spawn(move || loop {
                if abort_ref.load(Ordering::Acquire) {
                    break;
                }
                let p = pos_ref.fetch_add(1, Ordering::Relaxed);
                if p >= order_ref.len() {
                    break;
                }
                let idx = order_ref[p];
                let Some(it) = in_ref[idx]
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .take()
                else {
                    continue;
                };
                let res = val_ref(it);
                if res.is_err() {
                    abort_ref.store(true, Ordering::Release);
                }
                *out_ref[idx].lock().unwrap_or_else(|e| e.into_inner()) = Some(res);
            });
        }
    });

    let mut out = Vec::with_capacity(n);
    let mut first_err: Option<String> = None;
    for slot in out_slots {
        match slot.into_inner().unwrap_or_else(|e| e.into_inner()) {
            Some(Ok(s)) => out.push(Some(s)),
            Some(Err(e)) => {
                if first_err.is_none() {
                    first_err = Some(e);
                }
                out.push(None);
            }
            None => out.push(None),
        }
    }
    if let Some(err) = first_err {
        return Err(err);
    }
    Ok(out)
}
