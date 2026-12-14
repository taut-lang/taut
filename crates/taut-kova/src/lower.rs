//! Taut SSA MIR -> Kova KIR v0.1 Core Lowering Orchestrator.
//!
//! Companion modules:
//!   - `types.rs` : KIR scalar/layout tables, fail-closed `field_slot_checked`, type inference, switch planning
//!   - `calls.rs` : `MirInst::Call` / `MirInst::MethodCall` builtins, syscalls & `TautObj` closures
//!   - `kbc.rs`   : Compact `.kbc` v1 binary wire encoder matching Kova's `ir/binary.taut`
//!   - `ffi_bridge.rs` : Zero-subprocess in-process `libkova` dynamic FFI loader

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use taut_mir::{BasicBlock, BlockId, MirInst, MirProgram, MirTerminator, MirVal};

use super::analysis::*;
use super::calls::{emit_call_or_method, CallEmitCtx};
use super::containers::{emit_container_inst, ContainerEmitCtx};
use super::microkernel::MicrokernelSet;
use super::drop_ir::{RecordDropGraph, build_kova_perceus_plan, emit_drop_managed_slot};
use super::flat_enum::{
    compute_flat_enum_registry, compute_freeable_tuple_load_sites, compute_fresh_tuple_return_fns,
    compute_packed_pod_layouts,
};
use super::lower_aggr::{AggregateEmitCtx, emit_aggregate_inst};
use super::lower_ops::{emit_scalar_or_mem_inst, ScalarOpCtx};
use super::reclaim::*;
use super::ssa_opt::*;
pub use super::types::{KirEmitOptions, KirModuleOutput};
use super::types::*;
use super::validate::{
    compute_fresh_record_return_fns, compute_unique_local_records, emit_mark_record_shared,
    is_non_escaping_readonly_sig, validate_fn_kir_soundness,
};

pub fn emit_kir_from_mir(
    mir: &MirProgram,
    opts: &KirEmitOptions,
) -> Result<KirModuleOutput, String> {
    let funcs = select_reachable_functions(mir, opts.root_fns.as_deref());
    if funcs.is_empty() {
        return Err("Kova backend: no reachable MIR functions to emit".to_string());
    }
    if let Some(meta) = &opts.meta {
        for f in &funcs {
            if meta.async_fns.contains(&f.name) {
                return Err(format!(
                    "Kova backend: reachable `async fn` `{}` requires stackless coroutine frame lowering (not yet modeled in MIR)",
                    f.name
                ));
            }
        }
        // Fail closed when `@ffi.repr(C)` / `@ffi.packed` / `@ffi.align` structs cross reachable
        // `extern "C"` boundaries by value (or via pointers whose layout Taut accesses directly),
        // while allowing strictly opaque `Ptr[Opaque]` / `MutPtr[Opaque]` handle boundaries.
        validate_c_repr_extern_boundaries(&funcs, meta)?;
    }

    let mut uses_taut_rt = detect_uses_taut_rt(&funcs)
        || funcs.iter().any(|f| !f.text_cmp_vals.is_empty())
        || (!opts.no_runtime && !mir.static_globals.is_empty())
        || opts
            .meta
            .as_ref()
            .is_some_and(|m| !m.extern_fns.is_empty() || !m.c_sources.is_empty());
    let mut layouts = LayoutTables::collect(&funcs, opts.meta.as_ref());

    // Build signature table for all selected functions first
    let mut sigs: BTreeMap<String, FnSig> = BTreeMap::new();
    let mut entry_fn: Option<String> = None;
    let mut entry_returns_unit = false;
    let mut entry_returns_bool = false;
    let mut entry_returns_float = false;

    for f in &funcs {
        let inout_indices: BTreeSet<usize> = f.inout_params.iter().copied().collect();
        let kir_name = kir_fn_symbol_name(
            &f.name,
            opts.rename_main_for_c_entry,
            opts.meta.as_ref(),
        );
        let mut params = Vec::with_capacity(f.param_types.len());
        for (idx, pty) in f.param_types.iter().enumerate() {
            if inout_indices.contains(&idx) {
                params.push(KirScalar::Ptr);
            } else {
                params.push(mir_ty_to_kir_scalar(*pty));
            }
        }
        let ret = mir_ty_to_kir_ret(f.ret_mir_ty);
        if f.name == "main" {
            entry_fn = Some(kir_name.clone());
            entry_returns_unit = ret == KirRet::Void;
            entry_returns_bool = ret == KirRet::Scalar(KirScalar::I1);
            entry_returns_float = ret == KirRet::Scalar(KirScalar::F64);
        }
        let param_ty_names: Vec<String> = f.params.iter().map(|(_, t)| t.trim().to_string()).collect();
        let mir_ret_tn = f.ret_ty.trim().to_string();
        let meta_ret_tn = opts
            .meta
            .as_ref()
            .and_then(|m| m.fn_ret_tys.get(&f.name))
            .cloned()
            .unwrap_or_default();
        let ret_ty_name = if ty_specificity(&meta_ret_tn) > ty_specificity(&mir_ret_tn) {
            meta_ret_tn
        } else {
            mir_ret_tn
        };
        sigs.insert(
            f.name.clone(),
            FnSig {
                kir_name,
                params,
                param_ty_names,
                inout_indices,
                ret,
                ret_ty_name,
                is_pure_readonly: false,
                non_escaping_ro_param_mask: 0,
                shell_non_escaping_ro_mask: 0,
            },
        );
    }

    compute_pure_readonly_sigs(&funcs, &mut sigs, opts.meta.as_ref());

    // Run per-function type inference once so module-wide analyses (`flat_pod_enabled`,
    // `unboxed_scalar_records`, `dead_return_fns`) and lowering share identical inferred types.
    let mut inferred_funcs: Vec<(
        BTreeMap<MirVal, KirScalar>,
        BTreeMap<String, KirScalar>,
        BTreeMap<MirVal, String>,
        BTreeMap<String, String>,
    )> = funcs
        .iter()
        .map(|f| infer_func_types(f, &sigs, &layouts, opts.meta.as_ref()))
        .collect();

    let flat_pod_enabled = compute_flat_pod_enabled(
        &funcs,
        &inferred_funcs,
        &sigs,
        opts.meta.as_ref(),
        uses_taut_rt,
    );
    let flat_i32_enabled =
        compute_flat_i32_enabled(&funcs, &inferred_funcs, &sigs, uses_taut_rt);
    let mut flat_enums = compute_flat_enum_registry(
        &funcs,
        &inferred_funcs,
        &sigs,
        &layouts,
        opts.meta.as_ref(),
        uses_taut_rt,
    );
    let packed_pod_layouts = compute_packed_pod_layouts(&flat_pod_enabled, opts.meta.as_ref());
    let unboxed_scalar_records = compute_unboxed_scalar_records(
        &funcs,
        &inferred_funcs,
        &sigs,
        &layouts,
        &flat_pod_enabled,
        opts.meta.as_ref(),
        uses_taut_rt,
    );
    if !unboxed_scalar_records.is_empty() {
        for r in &unboxed_scalar_records {
            layouts.int_scalar_types.insert(r.clone());
        }
        for sig in sigs.values_mut() {
            for (pi, ptn) in sig.param_ty_names.iter().enumerate() {
                if !sig.inout_indices.contains(&pi)
                    && is_unboxed_scalar_rec(ptn, &unboxed_scalar_records)
                {
                    sig.params[pi] = KirScalar::I64;
                }
            }
            if is_unboxed_scalar_rec(&sig.ret_ty_name, &unboxed_scalar_records) {
                sig.ret = KirRet::Scalar(KirScalar::I64);
            }
        }
        inferred_funcs.clear();
        inferred_funcs.shrink_to_fit();
        inferred_funcs = funcs
            .iter()
            .map(|f| infer_func_types(f, &sigs, &layouts, opts.meta.as_ref()))
            .collect();
    }
    compute_params_non_escaping_ro(
        &funcs,
        &inferred_funcs,
        &mut sigs,
        &flat_pod_enabled,
        &flat_enums,
        opts.meta.as_ref(),
    );
    let (fresh_tuple_direct_fns, fresh_tuple_wrapped_fns) =
        compute_fresh_tuple_return_fns(&funcs, uses_taut_rt);
    let fresh_record_return_fns = compute_fresh_record_return_fns(
        &funcs,
        &inferred_funcs,
        &sigs,
        &layouts,
        &unboxed_scalar_records,
    );
    // If a pure non-RT module performs an aliased/non-unique heap record mutation (`FieldStore` or
    // `inout` record call), upgrade `uses_taut_rt = true` so `@kova_taut_alloc_words` is available
    // for sound MVS record cloning (even inside loops!).
    if !uses_taut_rt {
        'rt_scan: for (f_idx, f) in funcs.iter().enumerate() {
            let (_, _, val_ty_names, local_ty_names) = &inferred_funcs[f_idx];
            let mut val_local_origin: BTreeMap<MirVal, String> = BTreeMap::new();
            let mut escaping_locals: BTreeSet<String> = BTreeSet::new();
            let mut alloc_recs: BTreeSet<MirVal> = BTreeSet::new();
            for bb in &f.blocks {
                for inst in &bb.insts {
                    match inst {
                        MirInst::LoadLocal { dst, name, .. } => {
                            val_local_origin.insert(*dst, name.clone());
                        }
                        MirInst::AllocRecord { dst, .. } => {
                            alloc_recs.insert(*dst);
                        }
                        MirInst::Call { callee, args, .. }
                            if matches!(callee.as_str(), "ptr_of" | "mut_ptr_of")
                                && !args.is_empty() =>
                        {
                            if let Some(ln) = val_local_origin.get(&args[0]) {
                                escaping_locals.insert(ln.clone());
                            }
                        }
                        _ => {}
                    }
                }
            }
            let mut inout_param_map: BTreeMap<String, usize> = BTreeMap::new();
            for (pi, (pname, _)) in f.params.iter().enumerate() {
                if sigs[&f.name].inout_indices.contains(&pi) {
                    inout_param_map.insert(pname.clone(), pi);
                }
            }
            let uniq_recs = compute_unique_local_records(
                f,
                &sigs,
                val_ty_names,
                local_ty_names,
                &val_local_origin,
                &escaping_locals,
                &inout_param_map,
                &fresh_record_return_fns,
                &layouts,
                &unboxed_scalar_records,
            );
            for bb in &f.blocks {
                for inst in &bb.insts {
                    if let MirInst::FieldStore { target, .. } = inst {
                        let rec_tn = val_ty_names.get(target).map(String::as_str);
                        if !rec_tn
                            .is_some_and(|tn| is_unboxed_scalar_rec(tn, &unboxed_scalar_records))
                            && !alloc_recs.contains(target)
                            && !val_local_origin
                                .get(target)
                                .is_some_and(|ln| uniq_recs.contains(ln))
                        {
                            uses_taut_rt = true;
                            break 'rt_scan;
                        }
                    } else if let MirInst::Call { dst, callee, args, .. } = inst
                        && let Some(csig) = sigs.get(callee)
                        && !csig.inout_indices.is_empty()
                    {
                        let wb_map: BTreeMap<usize, String> = f
                            .call_inout_writebacks
                            .get(dst)
                            .map(|ps| ps.iter().cloned().collect())
                            .unwrap_or_default();
                        for (ai, a) in args.iter().enumerate() {
                            if csig.inout_indices.contains(&ai)
                                && let Some(sn) = wb_map.get(&ai).or_else(|| val_local_origin.get(a))
                                && !uniq_recs.contains(sn)
                                && layouts.is_known_heap_record(
                                    local_ty_names
                                        .get(sn)
                                        .or_else(|| val_ty_names.get(a))
                                        .map(String::as_str),
                                    &unboxed_scalar_records,
                                )
                            {
                                uses_taut_rt = true;
                                break 'rt_scan;
                            }
                        }
                    } else if let MirInst::MethodCall { dst, receiver, method, args, .. } = inst {
                        let mut needs_rt = false;
                        for_each_method_extra_inout_local(
                            f,
                            *dst,
                            *receiver,
                            method,
                            args,
                            &sigs,
                            val_ty_names,
                            &val_local_origin,
                            |pidx, sn| {
                                let a_tn = pidx
                                    .checked_sub(1)
                                    .and_then(|ai| args.get(ai))
                                    .and_then(|a| val_ty_names.get(a))
                                    .map(String::as_str);
                                if !uniq_recs.contains(sn)
                                    && layouts.is_known_heap_record(
                                        local_ty_names.get(sn).map(String::as_str).or(a_tn),
                                        &unboxed_scalar_records,
                                    )
                                {
                                    needs_rt = true;
                                }
                            },
                        );
                        if needs_rt {
                            uses_taut_rt = true;
                            break 'rt_scan;
                        }
                    }
                }
            }
        }
    }
    let dead_return_fns = compute_dead_return_fns(
        &funcs,
        &inferred_funcs,
        &sigs,
        opts.meta.as_ref(),
        uses_taut_rt,
    );
    let fresh_enum_return_fns = compute_fresh_enum_return_fns(&funcs, &sigs, &dead_return_fns);
    let inline_int_ord_cmp = funcs.iter().any(|f| is_standard_int_ord_cmp(f));

    let record_drop_graph = RecordDropGraph::build(
        opts.meta.as_ref(),
        &flat_pod_enabled,
        &layouts,
        &unboxed_scalar_records,
    );
    let mut needed_rec_drop_helpers: BTreeSet<String> = BTreeSet::new();
    let mut needed_rec_freeze_helpers: BTreeSet<String> = BTreeSet::new();
    let mut extern_decls: BTreeMap<String, String> = BTreeMap::new();
    let mut microkernels = MicrokernelSet::default();
    let mut data_blobs: Vec<(String, Vec<u8>)> = Vec::new();
    let mut str_blob_cache: BTreeMap<String, String> = BTreeMap::new();
    let mut cstr_blob_cache: BTreeMap<Vec<u8>, String> = BTreeMap::new();
    let mut rodata_arr_syms: BTreeMap<String, String> = BTreeMap::new();
    let mut used_statics: BTreeSet<String> = BTreeSet::new();
    let mut enum_tag_blob_cache: BTreeMap<i64, String> = BTreeMap::new();
    let mut body_out = String::with_capacity(mir.functions.len().saturating_mul(2048));
    let mut emitted_fns = Vec::new();
    let mut nsw_ops = 0usize;
    let mut ovf_ops = 0usize;
    let mut tailcalls = 0usize;
    let mut switches = 0usize;

    for (f_idx, f) in funcs.iter().enumerate() {
        let sig = sigs[&f.name].clone();
        if super::kir_bridge::try_emit_list_pop_rec_fn(
            f,
            &sig,
            &layouts,
            &record_drop_graph,
            &flat_pod_enabled,
            &mut enum_tag_blob_cache,
            &mut data_blobs,
            &mut extern_decls,
            &mut body_out,
            uses_taut_rt,
        ) {
            emitted_fns.push(sig.kir_name);
            continue;
        }
        let (val_tys, local_tys, val_ty_names, local_ty_names) =
            std::mem::take(&mut inferred_funcs[f_idx]);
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
        let val_live_local_copy = compute_live_local_copies(f, &escaping_locals);
        let (_mutated_locals, len_mutated_locals) =
            collect_mutated_locals(f, &sigs, &val_local_origin, &escaping_locals);
        // Map `inout` param names directly to their incoming `ptr<as0>` parameter before record
        // uniqueness analysis so uniquely-owned `inout` params stay zero-alloc in-place.
        let mut inout_param_map: BTreeMap<String, usize> = BTreeMap::new();
        for (pi, (pname, _)) in f.params.iter().enumerate() {
            if sig.inout_indices.contains(&pi) {
                inout_param_map.insert(pname.clone(), pi);
            }
        }
        let unique_local_records = compute_unique_local_records(
            f,
            &sigs,
            &val_ty_names,
            &local_ty_names,
            &val_local_origin,
            &escaping_locals,
            &inout_param_map,
            &fresh_record_return_fns,
            &layouts,
            &unboxed_scalar_records,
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
            &val_ty_names,
            &dead_return_enum_allocs,
            &fresh_enum_return_fns,
            &flat_enums,
            uses_taut_rt,
        );
        let mut mvs_cow = compute_mvs_cow_info(
            f,
            &sigs,
            &val_ty_names,
            &val_local_origin,
            &val_field_origin,
            &escaping_locals,
            &val_live_local_copy,
            &unique_local_records,
            &freeable_enum_plan.after_field_load,
            &flat_pod_enabled,
            &flat_enums,
            opts.meta.as_ref(),
        );
        super::record_cow::apply_kova_move_out_loads(
            &mut mvs_cow,
            f,
            &val_tys,
            &val_ty_names,
            &val_local_origin,
            &layouts,
            &unboxed_scalar_records,
            &flat_pod_enabled,
            &flat_i32_enabled,
            &flat_enums,
            opts.meta.as_ref(),
            uses_taut_rt,
        );
        let (mut unique_local_lists, mut exit_free_lists) = compute_unique_local_lists(
            f,
            &local_ty_names,
            &val_local_origin,
            &flat_pod_enabled,
            &escaping_locals,
            opts.meta.as_ref(),
            uses_taut_rt,
        );
        let entry_unique_inout_lists = compute_entry_unique_inout_lists(
            f,
            &local_ty_names,
            &val_local_origin,
            &flat_pod_enabled,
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
            &sigs,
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

        // `inout_param_map` computed above alongside `unique_local_records`.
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
        let mut all_absorbed = switch_absorbed;
        for &ab in &chain_plan.absorbed_blocks {
            all_absorbed.insert(ab);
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
        let (escaped_vals, call_passed_vals) = if uses_taut_rt {
            compute_escaped_vals(
                f, &sigs, &val_ty_names, &local_ty_names,
                &flat_pod_enabled, &escaping_locals, &inout_param_map,
            )
        } else {
            (BTreeSet::new(), BTreeSet::new())
        };
        let borrowed_esc: BTreeSet<MirVal> = escaped_vals.union(&call_passed_vals).copied().collect();
        let (borrowed_flat_loads, borrowed_flat_field_targets) = compute_borrowed_flat_loads(
            f, &val_ty_names, &flat_pod_enabled, &borrowed_esc, opts.meta.as_ref(), uses_taut_rt,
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
                                &flat_pod_enabled,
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
        // Non-escaping flat-shell values guaranteed to NEVER allocate a heap shell:
        // - Non-escaping flat-POD `LoadIndex` (direct borrowed `&xs[i]` OR `flat_load_slots`
        //   `stack_slot.noescape` with `hdr = 5`)
        // - Non-escaping `AllocRecord` of a 0-COW leaf record (unboxed, `inline_pod_plan`, or
        //   `agg_slots` `stack_slot.noescape` with `hdr = 5`)
        // - Fieldless `.rodata` (`hdr = 0`) or non-escaping `agg_slots` (`hdr = 5`) `AllocEnum`
        // Excluding locals whose ONLY stores come from these values avoids emitting no-op
        // `@__kova_drop_flat_shell` calls that would otherwise block SSA promotion and escape
        // `stack_slot.noescape` slots (killing Kova SROA & LICM in hot interpreter loops).
        let stack_only_flat_vals: BTreeSet<MirVal> = if uses_taut_rt {
            f.blocks
                .iter()
                .flat_map(|bb| bb.insts.iter())
                .filter_map(|inst| match inst {
                    MirInst::LoadIndex { dst, target, .. }
                        if !escaped_vals.contains(dst)
                            && flat_pod_list_words_if_enabled(
                                val_ty_names.get(target).map(String::as_str),
                                &flat_pod_enabled,
                                opts.meta.as_ref(),
                            )
                            .is_some() =>
                    {
                        Some(*dst)
                    }
                    MirInst::AllocRecord { dst, record, stack_promoted, .. }
                        if (!escaped_vals.contains(dst) || *stack_promoted)
                            && record_drop_graph.is_flat_shell_record(Some(record.as_str())) =>
                    {
                        Some(*dst)
                    }
                    MirInst::AllocEnum { dst, fields, .. }
                        if fields.is_empty() || !escaped_vals.contains(dst) =>
                    {
                        Some(*dst)
                    }
                    _ => None,
                })
                .collect()
        } else {
            BTreeSet::new()
        };
        let perceus_plan = build_kova_perceus_plan(
            f,
            &sigs,
            &chain_plan,
            &local_tys,
            &local_ty_names,
            &val_ty_names,
            &stack_arrays,
            &escaping_locals,
            &unique_local_lists,
            &entry_unique_inout_lists,
            &val_live_local_copy,
            &mvs_cow,
            &flat_pod_enabled,
            &flat_enums,
            &record_drop_graph,
            &fresh_enum_return_fns,
            &flat_pod_boxed_loads,
            &stack_only_flat_vals,
            first_bb_is_targeted,
            opts.meta.as_ref(),
            uses_taut_rt,
        )?;
        let extra_cow_exit_drops = super::drop_ir::collect_safe_non_escaping_cow_local_exit_drops(
            f,
            &sigs,
            &local_ty_names,
            &val_ty_names,
            &perceus_plan,
            &exit_free_lists,
            &inout_param_map,
            &escaping_locals,
            &stack_arrays,
            &entry_unique_inout_lists,
            &mvs_cow.param_borrowed_ro_locals,
            &flat_pod_enabled,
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
                        .list_elem_rec_key(local_ty_names.get(ln).map(String::as_str), &flat_pod_enabled)
                        .is_some()
            })
            || exit_free_lists.iter().any(|ln| {
                record_drop_graph
                    .list_elem_rec_key(local_ty_names.get(ln).map(String::as_str), &flat_pod_enabled)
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
            &sigs,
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
        let (rmw_cell_store_origins, rmw_cell_locals) = compute_rmw_cell_origins(
            f, &val_local_origin, &val_field_origin, uses_taut_rt,
        );
        let field_store_reclaim_sites = compute_field_store_reclaim_sites(
            f, &layouts, &sigs, &val_tys, &val_ty_names, &local_ty_names, &val_local_origin,
            &mvs_cow.val_borrowed_extract, &mvs_cow.param_borrowed_ro_locals,
            &mvs_cow.field_rmw_call_dsts, &mvs_cow.field_rmw_guarded_parent,
            &flat_pod_enabled, opts.meta.as_ref(), uses_taut_rt,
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
                &sigs,
                &val_ty_names,
                &perceus_plan,
                &inout_param_map,
                &escaping_locals,
                first_bb_is_targeted,
            ) {
                exit_drops.insert(lname, kind);
            }
        }

        let exit_drop_liveness = super::drop_ir::ExitDropLiveness::compute(
            f,
            &exit_drops,
            &perceus_plan.overwrite_drop_locals,
            &inout_param_map,
            &perceus_plan.dead_move_zero_sites,
        );
        let (direct_slot_extract_vals, tracked_borrow_locals) =
            super::borrow_release::compute_tracked_borrow_locals(
                f,
                &sigs,
                &val_ty_names,
                &local_ty_names,
                &val_local_origin,
                &mvs_cow,
                &flat_pod_enabled,
                &flat_pod_boxed_loads,
                &borrowed_flat_loads,
                &record_drop_graph,
                &exit_drops,
                &exit_drop_liveness,
                opts.meta.as_ref(),
            );

        let param_list: Vec<&str> = sig.params.iter().map(|s| s.kir_name()).collect();
        let ret_str = match sig.ret {
            KirRet::Void => String::new(),
            KirRet::Scalar(s) => s.kir_name().to_string(),
        };
        let fn_start_pos = body_out.len();
        let mut fn_kw = String::from("fn");
        if f.is_naked {
            fn_kw.push_str(".naked");
        }
        if f.is_used {
            fn_kw.push_str(".used");
        }
        let sec_clause = match &f.link_section {
            Some(sec) => format!(
                " section \"{}\"",
                sec.replace('\\', "\\\\").replace('"', "\\\"")
            ),
            None => String::new(),
        };
        let _ = writeln!(
            body_out,
            "\n{}{} @{}({}) -> ({}) cc(c) {{",
            fn_kw,
            sec_clause,
            sig.kir_name,
            param_list.join(", "),
            ret_str
        );

        let entry_params: Vec<String> = sig
            .params
            .iter()
            .enumerate()
            .map(|(i, s)| {
                if sig.inout_indices.contains(&i) {
                    format!("noalias {} %p{}", s.kir_name(), i)
                } else {
                    format!("{} %p{}", s.kir_name(), i)
                }
            })
            .collect();
        let _ = writeln!(body_out, "entry({}):", entry_params.join(", "));

        let emit_dbg = opts.debug && !f.is_naked;
        let fn_dbg_line = if emit_dbg { fn_decl_source_line(f) } else { 1 };
        let mut emitted_dbg_names: BTreeSet<String> = BTreeSet::new();
        let mut param_idx_by_name: BTreeMap<&str, usize> = BTreeMap::new();
        if emit_dbg {
            for (pi, (pname, pty_name)) in f.params.iter().enumerate() {
                param_idx_by_name.insert(pname.as_str(), pi);
                let uses_param_reg = sig.inout_indices.contains(&pi)
                    || ssa_locals.get(pname) == Some(&SsaLocalMode::ReadOnlyParam(pi));
                if uses_param_reg
                    && let Some(disp) = user_debug_var_display_name(pname)
                    && emitted_dbg_names.insert(disp.to_string())
                {
                    let dty = if sig.inout_indices.contains(&pi) {
                        "ptr<as0>"
                    } else {
                        kir_dbg_type_name(Some(pty_name.as_str()), sig.params[pi])
                    };
                    let _ = writeln!(
                        body_out,
                        "    dbg.var \"{}\" {} %p{} param line {}",
                        disp, dty, pi, fn_dbg_line
                    );
                }
            }
        }

        let mut slot_regs: BTreeMap<String, (String, KirScalar)> = BTreeMap::new();
        for (slot_idx, (lname, &lty)) in local_tys.iter().enumerate() {
            if let Some(&spec) = stack_arrays.locals.get(lname) {
                let sreg = format!("%sarr_{}", slot_idx);
                let ne_flag = if emit_dbg || escaping_locals.contains(lname) {
                    ""
                } else {
                    ".noescape"
                };
                let _ = writeln!(
                    body_out,
                    "    {} = stack_slot{}.ptr<as0> {}, align 8",
                    sreg,
                    ne_flag,
                    spec.aligned_bytes()
                );
                if emit_dbg
                    && let Some(disp) = user_debug_var_display_name(lname)
                    && emitted_dbg_names.insert(disp.to_string())
                {
                    let ln = local_def_source_line(f, lname, fn_dbg_line);
                    let _ = writeln!(
                        body_out,
                        "    dbg.var \"{}\" ptr<as0> {} local line {}",
                        disp, sreg, ln
                    );
                }
                slot_regs.insert(lname.clone(), (sreg, KirScalar::Ptr));
            } else if let Some(&pi) = inout_param_map.get(lname) {
                slot_regs.insert(lname.clone(), (format!("%p{}", pi), lty));
            } else if ssa_locals.contains_key(lname) {
                // Pure SSA local (ReadOnlyParam / SingleChain / DominatedSingleStore / ArmPrivate):
                // ZERO `stack_slot` emitted!
            } else {
                let sreg = format!("%slot{}", slot_idx);
                if emit_dbg || escaping_locals.contains(lname) {
                    // Address taken via `ptr_of`/`mut_ptr_of`, or `-g` debug frame pin: MUST NOT be `.noescape`!
                    let _ = writeln!(body_out, "    {} = stack_slot.ptr<as0> 8, align 8", sreg);
                } else {
                    let _ = writeln!(body_out, "    {} = stack_slot.noescape.ptr<as0> 8, align 8", sreg);
                }
                if emit_dbg
                    && let Some(disp) = user_debug_var_display_name(lname)
                    && emitted_dbg_names.insert(disp.to_string())
                {
                    let is_param = param_idx_by_name.contains_key(lname.as_str());
                    let nominal = if let Some(&pi) = param_idx_by_name.get(lname.as_str()) {
                        Some(f.params[pi].1.as_str())
                    } else {
                        local_ty_names.get(lname).map(String::as_str)
                    };
                    let dty = kir_dbg_type_name(nominal, lty);
                    let kind = if is_param { "param" } else { "local" };
                    let ln = if is_param {
                        fn_dbg_line
                    } else {
                        local_def_source_line(f, lname, fn_dbg_line)
                    };
                    let _ = writeln!(
                        body_out,
                        "    dbg.var \"{}\" {} {} {} line {}",
                        disp, dty, sreg, kind, ln
                    );
                }
                slot_regs.insert(lname.clone(), (sreg, lty));
            }
        }
        let bcast_insert_pos = body_out.len();
        let mut used_bcast = false;
        let mut tmp_counter = 0usize;
        let mut next_tmp = |prefix: &str| -> String {
            let id = tmp_counter;
            tmp_counter += 1;
            format!("%{}_{}", prefix, id)
        };
        let mut ssa_local_vals: BTreeMap<String, (String, KirScalar)> = BTreeMap::new();
        for lname in &managed_perceus_locals {
            if !inout_param_map.contains_key(lname) && let Some((sreg, _)) = slot_regs.get(lname) {
                let zr = next_tmp("orz");
                let _ = writeln!(body_out, "    {} = const.i64 0\n    store {}, {}, align 8", zr, sreg, zr);
            }
        }
        for (pi, (pname, _)) in f.params.iter().enumerate() {
            if !sig.inout_indices.contains(&pi) {
                if ssa_locals.get(pname) == Some(&SsaLocalMode::ReadOnlyParam(pi)) {
                    ssa_local_vals.insert(pname.clone(), (format!("%p{}", pi), sig.params[pi]));
                    continue;
                }
                let (sreg, lty) = &slot_regs[pname];
                let is_esc_f32 = escaping_f32_locals.contains(pname)
                    || (escaping_locals.contains(pname)
                        && local_ty_names
                            .get(pname)
                            .and_then(|tn| scalar_ty_name_to_read_suffix(tn))
                            == Some("f32"));
                if is_esc_f32 {
                    let f32_v = next_tmp("f32p");
                    let _ = writeln!(body_out, "    {} = ftrunc.f32 %p{}", f32_v, pi);
                    let _ = writeln!(body_out, "    store {}, {}, align 4", sreg, f32_v);
                } else {
                    let _ = writeln!(body_out, "    store {}, %p{}, align {}", sreg, pi, lty.align());
                }
            }
        }
        // Entry-uniquify handles pinned after `stack_slot` declarations (below) with inline
        // Biased-RC fast path (`rc == 4294967297` -> zero `bl` and zero `[%p0]` store!).
        let mut pinned_inout_handles: BTreeMap<String, String> = BTreeMap::new();

        let inline_pod_plan = compute_inline_pod_allocs(
            f,
            &val_ty_names,
            &local_ty_names,
            &val_local_origin,
            &escaped_vals,
            &borrowed_flat_loads,
            &unique_local_lists,
            &flat_pod_enabled,
            &unboxed_scalar_records,
            &mut layouts,
            opts.meta.as_ref(),
            uses_taut_rt,
        );
        let blk_by_id: BTreeMap<BlockId, &BasicBlock> =
            f.blocks.iter().map(|b| (b.id, b)).collect();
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
        for &bb in &emitted_blocks {
            for inst in &bb.insts {
                if !uses_taut_rt {
                    let slot_bytes = match inst {
                        MirInst::AllocTuple { dst, elems } => Some((*dst, elems.len().max(1) * 8)),
                        MirInst::AllocRecord { dst, record, fields, .. } => {
                            let words = layouts.record_word_count(record, fields);
                            Some((*dst, words * 8))
                        }
                        MirInst::AllocEnum { dst, fields, .. } => {
                            Some((*dst, (fields.len() + 1) * 8))
                        }
                        _ => None,
                    };
                    if let Some((dst, nbytes)) = slot_bytes {
                        let sname = reg_name(dst);
                        let _ = writeln!(
                            body_out,
                            "    {} = stack_slot.noescape.ptr<as0> {}, align 8",
                            sname, nbytes
                        );
                        agg_slots.insert(dst, sname);
                    }
                } else {
                    let emit_hdr_slot = |out: &mut String, pfx: &str, id: u32, words: usize, noesc: bool| {
                        let attr = if noesc { ".noescape" } else { "" };
                        let raw = format!("%{}raw_{}", pfx, id);
                        let sname = format!("%m{}", id);
                        let _ = writeln!(out, "    {} = stack_slot{}.ptr<as0> {}, align 8", raw, attr, (words + 1) * 8);
                        let _ = writeln!(out, "    %{}1_{} = const.i64 5", pfx, id);
                        let _ = writeln!(out, "    store {}, %{}1_{}, align 8", raw, pfx, id);
                        let _ = writeln!(out, "    %{}8_{} = const.i64 8", pfx, id);
                        let _ = writeln!(out, "    {} = ptr_add.ptr<as0> {}, %{}8_{}", sname, raw, pfx, id);
                        sname
                    };
                    match inst {
                        MirInst::AllocRecord { dst, record, fields, stack_promoted, .. }
                            if (!escaped_vals.contains(dst) || *stack_promoted)
                                && !is_unboxed_scalar_rec(record, &unboxed_scalar_records)
                                && !inline_pod_plan.inline_alloc_fields.contains_key(dst) =>
                        {
                            let words = layouts.record_word_count(record, fields);
                            let noesc = !*stack_promoted
                                && !escaped_vals.contains(dst)
                                && !call_passed_vals.contains(dst);
                            let sname = emit_hdr_slot(&mut body_out, "agg", dst.0, words, noesc);
                            agg_slots.insert(*dst, sname);
                        }
                        MirInst::AllocEnum { dst, fields, .. }
                            if !escaped_vals.contains(dst)
                                && !dead_return_enum_allocs.contains(dst)
                                && !fields.is_empty() =>
                        {
                            let sname = emit_hdr_slot(&mut body_out, "agg", dst.0, fields.len() + 1, !call_passed_vals.contains(dst));
                            agg_slots.insert(*dst, sname);
                        }
                        MirInst::AllocTuple { dst, elems } if !escaped_vals.contains(dst) => {
                            let sname = emit_hdr_slot(&mut body_out, "agg", dst.0, elems.len().max(1), !call_passed_vals.contains(dst));
                            agg_slots.insert(*dst, sname);
                        }
                        MirInst::LoadIndex { dst, target, .. }
                            if !escaped_vals.contains(dst) && !borrowed_flat_loads.contains(dst) =>
                        {
                            let ttn = val_ty_names.get(target).map(String::as_str);
                            if let Some(nw) = flat_pod_list_words_if_enabled(
                                ttn,
                                &flat_pod_enabled,
                                opts.meta.as_ref(),
                            ) {
                                let sname = emit_hdr_slot(&mut body_out, "fl", dst.0, nw, !call_passed_vals.contains(dst));
                                flat_load_slots.insert(*dst, (sname, nw));
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        let non_invariant_ptr_vals = collect_non_invariant_ptr_vals(
            f, &sigs, &agg_slots, &flat_load_slots, &escaping_locals, &stack_array_locals,
        );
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
                &layouts,
                &unboxed_scalar_records,
                uses_taut_rt,
            );
        let freeable_tuple_loads = compute_freeable_tuple_load_sites(
            f,
            &fresh_tuple_direct_fns,
            &fresh_tuple_wrapped_fns,
            &val_ty_names,
            &agg_slots,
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
            &record_drop_graph,
            &flat_pod_enabled,
            uses_taut_rt,
        );

        let inout_spill_slots = super::calls_method::emit_inout_spill_slots(
            f,
            &emitted_blocks,
            &sigs,
            &val_ty_names,
            &val_local_origin,
            &val_field_origin,
            &slot_regs,
            &mut body_out,
        );

        let mut ptr_of_spill_slots: BTreeMap<MirVal, String> = BTreeMap::new();
        for &bb in &emitted_blocks {
            for inst in &bb.insts {
                if let MirInst::Call { dst, callee, args, .. } = inst
                    && matches!(callee.as_str(), "ptr_of" | "mut_ptr_of")
                    && args.len() == 1
                    && !val_local_origin.contains_key(&args[0])
                    && !val_field_origin.contains_key(&args[0])
                {
                    let sname = format!("%ptrof_{}", dst.0);
                    let _ = writeln!(body_out, "    {} = stack_slot.ptr<as0> 8, align 8", sname);
                    ptr_of_spill_slots.insert(*dst, sname);
                }
            }
        }

        let arena_mark_slot: Option<String> = if uses_taut_rt && f.is_arena {
            let ms = "%arena_mark_slot".to_string();
            let _ = writeln!(body_out, "    {} = stack_slot.noescape.ptr<as0> 8, align 8", ms);
            extern_decls.insert(
                "kova_taut_arena_enter".to_string(),
                "extern fn @kova_taut_arena_enter() -> (i64) cc(c)".to_string(),
            );
            let mk = next_tmp("amk");
            let _ = writeln!(body_out, "    {} = call.i64 @kova_taut_arena_enter()", mk);
            let _ = writeln!(body_out, "    store {}, {}, align 8", ms, mk);
            Some(ms)
        } else {
            None
        };
        if uses_taut_rt && !opts.no_runtime && f.is_no_cow {
            let sym = if let Some(existing) = str_blob_cache.get(&f.name) {
                existing.clone()
            } else {
                let dname = format!("str_{}", data_blobs.len());
                let mut bytes = f.name.as_bytes().to_vec();
                bytes.push(0);
                data_blobs.push((dname.clone(), bytes));
                str_blob_cache.insert(f.name.clone(), dname.clone());
                dname
            };
            extern_decls.insert(
                "kova_taut_no_cow_enter".to_string(),
                "extern fn @kova_taut_no_cow_enter(ptr<as0>) -> () cc(c)".to_string(),
            );
            let fp = next_tmp("ncfn");
            let _ = writeln!(body_out, "    {} = sym_addr.ptr<as0> @{}", fp, sym);
            let _ = writeln!(body_out, "    call.void @kova_taut_no_cow_enter({})", fp);
        }
        if !entry_unique_inout_lists.is_empty() {
            let cold_eu = microkernels.require("__kova_cold_ensure_unique");
            for (eui, pname) in entry_unique_inout_lists.iter().enumerate() {
                if let Some((sreg, _)) = slot_regs.get(pname) {
                    let uraw = next_tmp("uraw");
                    let urc = next_tmp("urc");
                    let uc = next_tmp("uc");
                    let unot = next_tmp("unot");
                    let ucl = next_tmp("ucl");
                    let upin = next_tmp("upin");
                    let ok_lbl = format!("eu_ok_{}", eui);
                    let slow_lbl = format!("eu_slow_{}", eui);
                    let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", uraw, sreg);
                    let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", urc, uraw);
                    let _ = writeln!(body_out, "    {} = const.i64 4294967297", uc);
                    let _ = writeln!(body_out, "    {} = icmp.ne.i1 {}, {}", unot, urc, uc);
                    let _ = writeln!(body_out, "    br.cold {}, {}(), {}({})", unot, slow_lbl, ok_lbl, uraw);
                    let _ = writeln!(body_out, "{}():", slow_lbl);
                    let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({})", ucl, cold_eu, uraw);
                    let _ = writeln!(body_out, "    store {}, {}, align 8", sreg, ucl);
                    let _ = writeln!(body_out, "    jmp {}({})", ok_lbl, ucl);
                    let _ = writeln!(body_out, "{}(ptr<as0> {}):", ok_lbl, upin);
                    pinned_inout_handles.insert(pname.clone(), upin);
                }
            }
        }
        let pinned_handle_names: BTreeSet<String> = pinned_inout_handles.keys().cloned().collect();
        let push_loops = super::containers::compute_unique_push_loops(
            f,
            &chain_plan,
            &switch_plans,
            &blk_by_id,
            &val_tys,
            &local_ty_names,
            &unique_local_lists,
            &pinned_handle_names,
            &slot_regs,
            &flat_pod_enabled,
            &flat_i32_enabled,
            &flat_enums,
            &packed_pod_layouts,
            opts.meta.as_ref(),
            uses_taut_rt,
        );
        let mut promoted_push_cur: BTreeMap<(taut_mir::BlockId, usize), (String, String, String)> =
            BTreeMap::new();
        if first_bb_is_targeted {
            let _ = writeln!(body_out, "    jmp {}()", blk_label(first_bb.id));
        }
        let mut split_counter = 0usize;
        let mut emitted_tys: BTreeMap<MirVal, KirScalar> = val_tys.clone();
        let mut val_const_ints: BTreeMap<MirVal, i64> = BTreeMap::new();
        let mut int_cmp_origins: BTreeMap<MirVal, (MirVal, MirVal)> = BTreeMap::new();
        for bb in &f.blocks {
            for bp in &bb.params {
                let kt = val_tys.get(&bp.val).copied().unwrap_or(KirScalar::I64);
                emitted_tys.insert(bp.val, kt);
            }
        }

        let tb_release_plan = super::borrow_release::compute_tracked_borrow_early_releases(
            f,
            &chain_plan,
            &sigs,
            &val_tys,
            &val_ty_names,
            &val_local_origin,
            &tracked_borrow_locals,
            &exit_drops,
            &exit_drop_liveness,
            &perceus_plan.dead_move_zero_sites,
            &mvs_cow,
            &escaping_locals,
            &inout_param_map,
            &slot_regs,
            uses_taut_rt,
        );

        // DEF-139: Forbid `tailcall` when any escaping `stack_slot` lives in the caller frame.
        let has_escaping_stack_slot = !escaping_locals.is_empty()
            || !ptr_of_spill_slots.is_empty()
            || !inout_spill_slots.is_empty()
            || (!uses_taut_rt && !agg_slots.is_empty())
            || agg_slots.keys().any(|v| call_passed_vals.contains(v) || escaped_vals.contains(v))
            || flat_load_slots.keys().any(|v| call_passed_vals.contains(v) || escaped_vals.contains(v))
            || f.blocks.iter().any(|b| b.insts.iter().any(|i| {
                matches!(i, MirInst::AddrOfLocal { .. } | MirInst::AllocRecord { stack_promoted: true, .. })
                    || matches!(i, MirInst::Call { callee, .. } if matches!(callee.as_str(), "ptr_of" | "mut_ptr_of"))
            }));

        for chain in &chain_plan.chains {
            let head_blk = blk_by_id[&chain.head_bb];
            if first_bb_is_targeted || chain.head_bb != first_bb.id {
                let mut bparams: Vec<String> = head_blk
                    .params
                    .iter()
                    .map(|bp| {
                        let kt = val_tys.get(&bp.val).copied().unwrap_or(KirScalar::I64);
                        format!("{} {}", kt.kir_name(), reg_name(bp.val))
                    })
                    .collect();
                if let Some(ploop) = push_loops.by_hdr.get(&chain.head_bb) {
                    for pl in &ploop.lists {
                        bparams.push(format!("ptr<as0> {}", pl.p_param));
                        bparams.push(format!("i64 {}", pl.len_param));
                        bparams.push(format!("i64 {}", pl.cap_param));
                    }
                }
                let _ = writeln!(body_out, "{}({}):", blk_label(chain.head_bb), bparams.join(", "));
            }
            let mut local_cmp_origin: BTreeMap<String, (MirVal, MirVal)> = BTreeMap::new();
            let mut emitted_tail = false;

            for (step_idx, step) in chain.steps.iter().enumerate() {
                let bb = match step {
                    ChainStep::SelectDiamond {
                        cond,
                        invert_cond,
                        then_bb,
                        else_bb,
                        live_written,
                        needs_old_val,
                    } => {
                        emit_select_diamond(
                            &mut body_out,
                            &mut next_tmp,
                            &mut used_bcast,
                            &blk_by_id,
                            &val_tys,
                            &local_tys,
                            &mut emitted_tys,
                            &slot_regs,
                            &mut ssa_local_vals,
                            &ssa_locals,
                            &mut local_cmp_origin,
                            &mut nsw_ops,
                            *cond,
                            *invert_cond,
                            *then_bb,
                            *else_bb,
                            live_written,
                            needs_old_val,
                        )?;
                        continue;
                    }
                    ChainStep::Block(bid) => blk_by_id[bid],
                };
                let is_final_step =
                    step_idx + 1 == chain.steps.len() && chain.override_jump.is_none();

                // Detect tail-call opportunity (never tailcall across inout params, exit frees, escaping stack slots, `@mem.no_cow`/`@mem.arena` epilogues, or stack-arg calls!)
                let tailcall_idx: Option<usize> = if is_final_step
                    && !has_escaping_stack_slot
                    && !(uses_taut_rt && ((!opts.no_runtime && f.is_no_cow) || f.is_arena))
                {
                    bb.insts
                        .iter()
                        .rposition(|inst| !matches!(inst, MirInst::RcMove { .. } | MirInst::DropLocal { .. }))
                        .filter(|&idx| {
                            if let MirInst::Call { dst, callee, args, .. } = &bb.insts[idx] {
                                args.len() <= opts.max_tailcall_args
                                    && sig.inout_indices.is_empty()
                                    && exit_drop_liveness.is_empty_at(bb.id)
                                    && !(callee == "__i__Int__Ord__cmp" && inline_int_ord_cmp)
                                    && sigs.get(callee).is_some_and(|csig| {
                                        csig.inout_indices.is_empty()
                                            && csig.ret == sig.ret
                                            && is_kir_tailcall_chain(bb, idx, *dst, sig.ret, &blk_by_id)
                                    })
                            } else {
                                false
                            }
                        })
                } else {
                    None
                };

                if uses_taut_rt
                    && step_idx == 0
                    && let Some(dead_params) = unused_owned_block_params.get(&bb.id)
                {
                    for (pv, dk) in dead_params {
                        used_bcast = true;
                        let z = next_tmp("bpz");
                        let np = next_tmp("bpnp");
                        if let Some(ek) = dk.strip_prefix(super::drop_ir::LIST_DROP_KEY_PREFIX) {
                            needed_rec_drop_helpers.insert(dk.clone());
                            let lhelper = RecordDropGraph::list_drop_helper_name(ek);
                            let _ = writeln!(
                                body_out,
                                "    {} = const.i64 0\n    store %bcast, {}, align 8\n    {} = load.ptr<as0> %bcast, align 8\n    call.void @{}({}, {})",
                                z, z, np, lhelper, reg_name(*pv), np
                            );
                        } else if let Some(desc) = record_drop_graph.descriptors.get(dk) {
                            needed_rec_drop_helpers.insert(dk.clone());
                            let c0 = next_tmp("bpc0");
                            let _ = writeln!(
                                body_out,
                                "    {} = const.i64 0\n    store %bcast, {}, align 8\n    {} = load.ptr<as0> %bcast, align 8\n    {} = const.i64 0\n    call.void @{}({}, {}, {})",
                                z, z, np, c0, desc.helper_name, reg_name(*pv), np, c0
                            );
                        }
                    }
                }
                if uses_taut_rt
                    && let Some(to_free) = freeable_enum_plan.on_branch_entry.get(&bb.id)
                {
                    for &fv in to_free {
                        if !agg_slots.contains_key(&fv) {
                            extern_decls.insert(
                                "kova_taut_free_words".to_string(),
                                "extern fn @kova_taut_free_words(ptr<as0>) -> () cc(c)".to_string(),
                            );
                            let freg = coerce_reg(
                                &mut body_out,
                                &mut next_tmp,
                                &mut used_bcast,
                                reg_name(fv),
                                emitted_tys.get(&fv).copied().unwrap_or(KirScalar::Ptr),
                                KirScalar::Ptr,
                            );
                            let _ = writeln!(body_out, "    call.void @kova_taut_free_words({})", freg);
                        }
                    }
                }

                if uses_taut_rt
                    && let Some(tb_entry_locals) = tb_release_plan.at_block_entry.get(&bb.id)
                {
                    super::borrow_release::emit_early_release_tracked_borrows(
                        &mut body_out,
                        &mut next_tmp,
                        &mut used_bcast,
                        &mut extern_decls,
                        &mut needed_rec_drop_helpers,
                        &record_drop_graph,
                        &slot_regs,
                        &local_ty_names,
                        &flat_pod_enabled,
                        &exit_drops,
                        tb_entry_locals,
                    );
                }

            for (ii, inst) in bb.insts.iter().enumerate() {
                if tailcall_idx == Some(ii) {
                    if let MirInst::Call { callee, args, .. } = inst {
                        let csig = &sigs[callee];
                        let mut arg_s = Vec::with_capacity(args.len());
                        for (ai, a) in args.iter().enumerate() {
                            let have = emitted_tys.get(a).copied().unwrap_or(KirScalar::I64);
                            let want = csig.params.get(ai).copied().unwrap_or(have);
                            let coerced = coerce_reg(
                                &mut body_out,
                                &mut next_tmp,
                                &mut used_bcast,
                                reg_name(*a),
                                have,
                                want,
                            );
                            if uses_taut_rt
                                && !is_non_escaping_readonly_sig(csig)
                                && want == KirScalar::Ptr
                                && (val_live_local_copy.contains(a)
                                    || mvs_cow.val_borrowed_extract.contains(a))
                            {
                                let atn = val_ty_names.get(a).map(String::as_str);
                                emit_cow_rc_inc(
                                    &mut body_out,
                                    &mut extern_decls,
                                    &coerced,
                                    atn,
                                    &flat_pod_enabled,
                                    opts.meta.as_ref(),
                                );
                                if !borrowed_flat_loads.contains(a)
                                    && !inline_pod_plan.inline_alloc_fields.contains_key(a)
                                {
                                    emit_mark_record_shared(
                                        &mut body_out,
                                        &mut extern_decls,
                                        &coerced,
                                        atn,
                                        &layouts,
                                        &unboxed_scalar_records,
                                        uses_taut_rt,
                                    );
                                }
                            }
                            arg_s.push(coerced);
                        }
                        let _ = writeln!(
                            body_out,
                            "    tailcall @{}({})",
                            csig.kir_name,
                            arg_s.join(", ")
                        );
                        tailcalls += 1;
                        emitted_tail = true;
                        break;
                    }
                }

                match inst {
                    MirInst::ConstInt { dst, val } => {
                        let _ = writeln!(body_out, "    {} = const.i64 {}", reg_name(*dst), val);
                        val_const_ints.insert(*dst, *val);
                    }
                    MirInst::ConstFloat { dst, val } => {
                        let bits = val.to_bits() as i64;
                        let _ = writeln!(body_out, "    {} = const.f64 {}", reg_name(*dst), bits);
                    }
                    MirInst::ConstBool { dst, val } => {
                        let _ = writeln!(
                            body_out,
                            "    {} = const.i1 {}",
                            reg_name(*dst),
                            if *val { 1 } else { 0 }
                        );
                    }
                    MirInst::ConstText { dst, val } => {
                        if const_str_only_meta_vals.contains(dst) {
                            continue;
                        }
                        let raw = val.as_bytes();
                        if uses_taut_rt {
                            let sym = if let Some(existing) = str_blob_cache.get(val) {
                                existing.clone()
                            } else {
                                let name = format!("str_{}", data_blobs.len());
                                let mut payload = raw.to_vec();
                                payload.push(0); // NUL terminator for safe C interop
                                data_blobs.push((name.clone(), payload));
                                str_blob_cache.insert(val.clone(), name.clone());
                                name
                            };
                            extern_decls.insert(
                                "kova_taut_text_new".to_string(),
                                "extern fn @kova_taut_text_new(ptr<as0>, i64) -> (ptr<as0>) cc(c)".to_string(),
                            );
                            let raw_p = next_tmp("tptr");
                            let len_r = next_tmp("tlen");
                            let _ = writeln!(body_out, "    {} = sym_addr.ptr<as0> @{}", raw_p, sym);
                            let _ = writeln!(body_out, "    {} = const.i64 {}", len_r, raw.len());
                            let _ = writeln!(
                                body_out,
                                "    {} = call.ptr<as0> @kova_taut_text_new({}, {})",
                                reg_name(*dst),
                                raw_p,
                                len_r
                            );
                        } else {
                            let sym = if let Some(existing) = str_blob_cache.get(val) {
                                existing.clone()
                            } else {
                                let name = format!("str_{}", data_blobs.len());
                                let mut payload = Vec::with_capacity(8 + raw.len());
                                payload.extend_from_slice(&(raw.len() as u64).to_le_bytes());
                                payload.extend_from_slice(raw);
                                data_blobs.push((name.clone(), payload));
                                str_blob_cache.insert(val.clone(), name.clone());
                                name
                            };
                            let _ = writeln!(
                                body_out,
                                "    {} = sym_addr.ptr<as0> @{}",
                                reg_name(*dst),
                                sym
                            );
                        }
                    }
                    MirInst::ConstCStr { dst, bytes } => {
                        let sym = if let Some(existing) = cstr_blob_cache.get(bytes) {
                            existing.clone()
                        } else {
                            let name = format!("cstr_{}", data_blobs.len());
                            data_blobs.push((name.clone(), bytes.clone()));
                            cstr_blob_cache.insert(bytes.clone(), name.clone());
                            name
                        };
                        let _ = writeln!(
                            body_out,
                            "    {} = sym_addr.ptr<as0> @{}",
                            reg_name(*dst),
                            sym
                        );
                        emitted_tys.insert(*dst, KirScalar::Ptr);
                    }
                    MirInst::ConstUnit { dst } => {
                        if !f.is_naked || mvs_cow.used_vals.contains(dst) {
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                        }
                    }
                    MirInst::LoadLocal { dst, name, .. } => {
                        if stack_arrays.locals.contains_key(name) {
                            let sreg = &slot_regs[name].0;
                            let _ = writeln!(body_out, "    {} = freeze.ptr<as0> {}", reg_name(*dst), sreg);
                            emitted_tys.insert(*dst, KirScalar::Ptr);
                        } else if let Some(pl_p) = push_loops.load_aliases.get(dst) {
                            let _ = writeln!(body_out, "    {} = freeze.ptr<as0> {}", reg_name(*dst), pl_p);
                            emitted_tys.insert(*dst, KirScalar::Ptr);
                        } else if let Some(upin) = pinned_inout_handles.get(name) {
                            let dty = val_tys.get(dst).copied().unwrap_or(KirScalar::Ptr);
                            let co = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, upin.clone(), KirScalar::Ptr, dty);
                            let _ = writeln!(body_out, "    {} = freeze.{} {}", reg_name(*dst), dty.kir_name(), co);
                            emitted_tys.insert(*dst, dty);
                        } else if ssa_locals.contains_key(name) {
                            let Some((cur_reg, lty)) = ssa_local_vals.get(name).cloned() else {
                                return Err(format!("Kova backend: uninitialized SSA local `{}` in `{}`", name, f.name));
                            };
                            let dty = val_tys.get(dst).copied().unwrap_or(lty);
                            let co = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, cur_reg, lty, dty);
                            let _ = writeln!(body_out, "    {} = freeze.{} {}", reg_name(*dst), dty.kir_name(), co);
                            emitted_tys.insert(*dst, dty);
                            if let Some(&pair) = local_cmp_origin.get(name) {
                                int_cmp_origins.insert(*dst, pair);
                            }
                        } else {
                        let Some((sreg, lty)) = slot_regs.get(name) else {
                            return Err(format!(
                                "Kova backend: undeclared local `{}` in `{}`",
                                name, f.name
                            ));
                        };
                        let dty = val_tys.get(dst).copied().unwrap_or(*lty);
                        let esc_suf = if escaping_f32_locals.contains(name) {
                            Some("f32")
                        } else if let Some(&(wb, sgn)) = escaping_narrow_locals.get(name) {
                            match (wb, sgn) {
                                (1, true) => Some("i8"),
                                (1, false) => Some("u8"),
                                (2, true) => Some("i16"),
                                (2, false) => Some("u16"),
                                (4, true) => Some("i32"),
                                (4, false) => Some("u32"),
                                _ => None,
                            }
                        } else if escaping_locals.contains(name) {
                            local_ty_names
                                .get(name)
                                .and_then(|tn| scalar_ty_name_to_read_suffix(tn))
                        } else {
                            None
                        };
                        if esc_suf == Some("f32") {
                            let raw_f = next_tmp("f32l");
                            let _ = writeln!(body_out, "    {} = load.f32 {}, align 4", raw_f, sreg);
                            let _ = writeln!(body_out, "    {} = fext.f64 {}", reg_name(*dst), raw_f);
                            emitted_tys.insert(*dst, KirScalar::F64);
                        } else if matches!(
                            esc_suf,
                            Some("u8" | "i8" | "u16" | "i16" | "u32" | "i32")
                        ) && *lty == KirScalar::I64
                            && dty == KirScalar::I64
                        {
                            let raw_v = next_tmp("escl");
                            let (bits, align, ext_op) = match esc_suf.unwrap() {
                                "u8" => (8, 1, "zext"),
                                "i8" => (8, 1, "sext"),
                                "u16" => (16, 2, "zext"),
                                "i16" => (16, 2, "sext"),
                                "u32" => (32, 4, "zext"),
                                _ => (32, 4, "sext"),
                            };
                            let _ = writeln!(body_out, "    {} = load.i{} {}, align {}", raw_v, bits, sreg, align);
                            let _ = writeln!(body_out, "    {} = {}.i64 {}", reg_name(*dst), ext_op, raw_v);
                            emitted_tys.insert(*dst, KirScalar::I64);
                        } else if *lty == dty {
                            let inv_flag = if entry_unique_inout_lists.contains(name) {
                                ".invariant"
                            } else {
                                ""
                            };
                            let _ = writeln!(
                                body_out,
                                "    {} = load{}.{} {}, align {}",
                                reg_name(*dst),
                                inv_flag,
                                lty.kir_name(),
                                sreg,
                                lty.align()
                            );
                            emitted_tys.insert(*dst, dty);
                            if let Some(&pair) = local_cmp_origin.get(name) {
                                int_cmp_origins.insert(*dst, pair);
                            }
                        } else {
                            let raw_v = next_tmp("ll");
                            let _ = writeln!(
                                body_out,
                                "    {} = load.{} {}, align {}",
                                raw_v,
                                lty.kir_name(),
                                sreg,
                                lty.align()
                            );
                            let co = coerce_reg(
                                &mut body_out,
                                &mut next_tmp,
                                &mut used_bcast,
                                raw_v,
                                *lty,
                                dty,
                            );
                            let _ = writeln!(
                                body_out,
                                "    {} = freeze.{} {}",
                                reg_name(*dst),
                                dty.kir_name(),
                                co
                            );
                            emitted_tys.insert(*dst, dty);
                        }
                        if perceus_plan.dead_move_zero_sites.contains(dst) {
                            let zr = next_tmp("dmz");
                            let _ = writeln!(body_out, "    {} = const.i64 0\n    store {}, {}, align 8", zr, sreg, zr);
                        }
                        }
                    }
                    MirInst::StoreLocal { name, val } => {
                        if push_loops.skip_store_locals.contains(&(bb.id, ii)) {
                            continue;
                        }
                        if let Some(&spec) = stack_arrays.locals.get(name) {
                            if !stack_arrays.init_allocs.contains_key(val)
                                && !stack_arrays.init_fills.contains_key(val)
                                && let Some(src_ln) = stack_arrays.val_to_local.get(val)
                                && src_ln != name
                            {
                                let dst_sreg = &slot_regs[name].0;
                                let src_sreg = &slot_regs[src_ln].0;
                                super::containers::emit_stack_array_copy(
                                    &mut body_out,
                                    &mut next_tmp,
                                    &mut split_counter,
                                    bb.id.0,
                                    dst_sreg,
                                    src_sreg,
                                    spec,
                                );
                            }
                            continue;
                        }
                        let is_unzeroed_tracked_copy = val_local_origin
                            .get(val)
                            .is_some_and(|src| src != name && tracked_borrow_locals.contains(src))
                            && !perceus_plan.dead_move_zero_sites.contains(val);
                        let is_aliased_cow = uses_taut_rt
                            && !mvs_cow.param_borrowed_ro_locals.contains(name)
                            && (((val_live_local_copy.contains(val) || is_unzeroed_tracked_copy)
                                && val_local_origin.get(val).is_some_and(|src| src != name))
                                || (mvs_cow.val_borrowed_extract.contains(val)
                                    && !flat_pod_boxed_loads.contains(val)
                                    && !name.starts_with("__mir_rmw_")
                                    && (mvs_cow.may_mutate_or_escape_locals.contains(name)
                                        || mvs_cow.fn_has_mutation
                                        || has_managed_record_drops)));
                        if ssa_locals.contains_key(name) {
                            let lty = local_tys.get(name).copied().unwrap_or(KirScalar::I64);
                            let have = emitted_tys.get(val).copied().unwrap_or(KirScalar::I64);
                            let vreg = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(*val), have, lty);
                            if is_aliased_cow && lty == KirScalar::Ptr {
                                let tn_opt = local_ty_names.get(name).or_else(|| val_ty_names.get(val)).map(String::as_str);
                                emit_cow_rc_inc(&mut body_out, &mut extern_decls, &vreg, tn_opt, &flat_pod_enabled, opts.meta.as_ref());
                                if !borrowed_flat_loads.contains(val)
                                    && !flat_load_slots.contains_key(val)
                                    && !inline_pod_plan.inline_alloc_fields.contains_key(val)
                                    && (val_live_local_copy.contains(val)
                                        || is_unzeroed_tracked_copy
                                        || !mvs_cow.dead_ro_rec_locals.contains(name))
                                {
                                    emit_store_local_record_share_guard(
                                        &mut body_out, &mut extern_decls, &mut next_tmp, &mut used_bcast,
                                        rmw_cell_store_origins.get(&(bb.id, ii)).copied(), false,
                                        &vreg, tn_opt, &layouts, &unboxed_scalar_records, uses_taut_rt,
                                    );
                                }
                            }
                            ssa_local_vals.insert(name.clone(), (vreg, lty));
                        } else {
                        let Some((sreg, lty)) = slot_regs.get(name) else {
                            return Err(format!(
                                "Kova backend: undeclared local `{}` in `{}`",
                                name, f.name
                            ));
                        };
                        let have = emitted_tys.get(val).copied().unwrap_or(KirScalar::I64);
                        let is_esc_f32 = escaping_f32_locals.contains(name)
                            || (escaping_locals.contains(name)
                                && local_ty_names
                                    .get(name)
                                    .and_then(|tn| scalar_ty_name_to_read_suffix(tn))
                                    == Some("f32"));
                        if is_esc_f32 {
                            let fval = coerce_reg(
                                &mut body_out,
                                &mut next_tmp,
                                &mut used_bcast,
                                reg_name(*val),
                                have,
                                KirScalar::F64,
                            );
                            let f32_v = next_tmp("f32s");
                            let _ = writeln!(body_out, "    {} = ftrunc.f32 {}", f32_v, fval);
                            let _ = writeln!(body_out, "    store {}, {}, align 4", sreg, f32_v);
                        } else {
                            let vreg = coerce_reg(
                                &mut body_out,
                                &mut next_tmp,
                                &mut used_bcast,
                                reg_name(*val),
                                have,
                                *lty,
                            );
                            if is_aliased_cow && *lty == KirScalar::Ptr {
                                let tn_opt = local_ty_names.get(name).or_else(|| val_ty_names.get(val)).map(String::as_str);
                                emit_cow_rc_inc(&mut body_out, &mut extern_decls, &vreg, tn_opt, &flat_pod_enabled, opts.meta.as_ref());
                                if !borrowed_flat_loads.contains(val)
                                    && !flat_load_slots.contains_key(val)
                                    && !inline_pod_plan.inline_alloc_fields.contains_key(val)
                                    && (val_live_local_copy.contains(val)
                                        || is_unzeroed_tracked_copy
                                        || !mvs_cow.dead_ro_rec_locals.contains(name))
                                {
                                    let use_tb = !val_live_local_copy.contains(val)
                                        && !is_unzeroed_tracked_copy
                                        && direct_slot_extract_vals.contains(val)
                                        && tracked_borrow_locals.contains(name);
                                    emit_store_local_record_share_guard(
                                        &mut body_out, &mut extern_decls, &mut next_tmp, &mut used_bcast,
                                        rmw_cell_store_origins.get(&(bb.id, ii)).copied(), use_tb,
                                        &vreg, tn_opt, &layouts, &unboxed_scalar_records, uses_taut_rt,
                                    );
                                }
                            }
                            if let Some(drop_kind) = perceus_plan.overwrite_drop_locals.get(name)
                                && *lty == KirScalar::Ptr
                                && val_local_origin.get(val).map(String::as_str) != Some(name.as_str())
                                && exit_drop_liveness.overwrite_may_be_live(bb.id, ii)
                            {
                                emit_drop_managed_slot(
                                    &mut body_out,
                                    &mut next_tmp,
                                    &mut used_bcast,
                                    &mut extern_decls,
                                    &mut needed_rec_drop_helpers,
                                    &record_drop_graph,
                                    sreg,
                                    local_ty_names.get(name).map(String::as_str),
                                    &flat_pod_enabled,
                                    drop_kind,
                                    Some(&vreg),
                                );
                            }
                            let _ = writeln!(
                                body_out,
                                "    store {}, {}, align {}",
                                sreg,
                                vreg,
                                lty.align()
                            );
                        }
                        }
                        if let Some(&pair) = int_cmp_origins.get(val) {
                            local_cmp_origin.insert(name.clone(), pair);
                        } else {
                            local_cmp_origin.remove(name);
                        }
                    }
                    MirInst::AllocTuple { .. }
                    | MirInst::TupleLoad { .. }
                    | MirInst::AllocRecord { .. }
                    | MirInst::FieldLoad { .. }
                    | MirInst::FieldStore { .. }
                    | MirInst::AllocEnum { .. }
                    | MirInst::EnumTagEq { .. }
                    | MirInst::EnumFieldLoad { .. } => {
                        let mut actx = AggregateEmitCtx {
                            f,
                            bb,
                            ii,
                            opts,
                            uses_taut_rt,
                            layouts: &mut layouts,
                            val_tys: &val_tys,
                            val_ty_names: &val_ty_names,
                            emitted_tys: &mut emitted_tys,
                            val_local_origin: &val_local_origin,
                            val_live_local_copy: &val_live_local_copy,
                            mvs_cow: &mvs_cow,
                            agg_slots: &agg_slots,
                            local_alloc_recs: &local_alloc_recs,
                            unique_local_records: &unique_local_records,
                            immutable_record_locals: &immutable_record_locals,
                            non_invariant_ptr_vals: &non_invariant_ptr_vals,
                            tracked_borrow_locals: &tracked_borrow_locals,
                            unboxed_scalar_records: &unboxed_scalar_records,
                            flat_pod_enabled: &flat_pod_enabled,
                            inline_pod_plan: &inline_pod_plan,
                            borrowed_flat_loads: &borrowed_flat_loads,
                            borrowed_flat_field_targets: &borrowed_flat_field_targets,
                            packed_pod_layouts: &packed_pod_layouts,
                            freeable_tuple_loads: &freeable_tuple_loads,
                            dead_return_enum_allocs: &dead_return_enum_allocs,
                            field_store_reclaim_sites: &field_store_reclaim_sites,
                            freeable_enum_plan: &freeable_enum_plan,
                            enum_tag_blob_cache: &mut enum_tag_blob_cache,
                            data_blobs: &mut data_blobs,
                            extern_decls: &mut extern_decls,
                            body_out: &mut body_out,
                            next_tmp: &mut next_tmp,
                            split_counter: &mut split_counter,
                            used_bcast: &mut used_bcast,
                        };
                        emit_aggregate_inst(&mut actx, inst)?;
                    }
                    MirInst::AllocList { .. }
                    | MirInst::LoadIndex { .. }
                    | MirInst::StoreIndex { .. } => {
                        let mut cctx = ContainerEmitCtx {
                            f,
                            bb,
                            ii,
                            opts,
                            uses_taut_rt,
                            layouts: &mut layouts,
                            val_tys: &val_tys,
                            val_ty_names: &val_ty_names,
                            local_ty_names: &local_ty_names,
                            emitted_tys: &mut emitted_tys,
                            val_live_local_copy: &val_live_local_copy,
                            mvs_cow: &mvs_cow,
                            rmw_cell_locals: &rmw_cell_locals,
                            len_mutated_locals: &len_mutated_locals,
                            non_invariant_ptr_vals: &non_invariant_ptr_vals,
                            unique_local_lists: &unique_local_lists,
                            unboxed_scalar_records: &unboxed_scalar_records,
                            flat_pod_enabled: &flat_pod_enabled,
                            flat_i32_enabled: &flat_i32_enabled,
                            flat_enums: &mut flat_enums,
                            packed_pod_layouts: &packed_pod_layouts,
                            record_drop_graph: &record_drop_graph,
                            needed_rec_drop_helpers: &mut needed_rec_drop_helpers,
                            inline_pod_plan: &inline_pod_plan,
                            stack_arrays: &stack_arrays,
                            borrowed_flat_loads: &borrowed_flat_loads,
                            borrowed_flat_field_targets: &borrowed_flat_field_targets,
                            flat_load_slots: &flat_load_slots,
                            fresh_temp_recs: &fresh_temp_recs,
                            fresh_temp_enums: &fresh_temp_enums,
                            dead_move_zero_sites: &perceus_plan.dead_move_zero_sites,
                            pinned_inout_handles: &pinned_inout_handles,
                            val_local_origin: &val_local_origin,
                            slot_regs: &slot_regs,
                            extern_decls: &mut extern_decls,
                            microkernels: &mut microkernels,
                            body_out: &mut body_out,
                            next_tmp: &mut next_tmp,
                            split_counter: &mut split_counter,
                            used_bcast: &mut used_bcast,
                        };
                        emit_container_inst(&mut cctx, inst)?;
                    }
                    MirInst::UnaryOp { .. }
                    | MirInst::BinOp { .. }
                    | MirInst::CastInt { .. }
                    | MirInst::AddrOfLocal { .. }
                    | MirInst::MemLoad { .. }
                    | MirInst::MemStore { .. } => {
                        let mut sctx = ScalarOpCtx {
                            f,
                            opts,
                            uses_taut_rt,
                            val_tys: &val_tys,
                            val_ty_names: &val_ty_names,
                            val_const_ints: &val_const_ints,
                            int_cmp_origins: &int_cmp_origins,
                            slot_regs: &slot_regs,
                            emitted_tys: &mut emitted_tys,
                            extern_decls: &mut extern_decls,
                            body_out: &mut body_out,
                            next_tmp: &mut next_tmp,
                            split_counter: &mut split_counter,
                            used_bcast: &mut used_bcast,
                            nsw_ops: &mut nsw_ops,
                            ovf_ops: &mut ovf_ops,
                        };
                        emit_scalar_or_mem_inst(&mut sctx, inst)?;
                    }
                    MirInst::Call { .. } | MirInst::MethodCall { .. } => {
                        let mut cctx = CallEmitCtx {
                            f,
                            bb,
                            ii,
                            sigs: &sigs,
                            layouts: &mut layouts,
                            opts,
                            uses_taut_rt,
                            fn_is_pure_readonly: sig.is_pure_readonly,
                            val_tys: &val_tys,
                            val_ty_names: &val_ty_names,
                            local_ty_names: &local_ty_names,
                            emitted_tys: &mut emitted_tys,
                            const_text_vals: &const_text_vals,
                            val_field_origin: &val_field_origin,
                            val_local_origin: &val_local_origin,
                            val_live_local_copy: &val_live_local_copy,
                            mvs_cow: &mvs_cow,
                            mutated_locals: &len_mutated_locals,
                            unique_local_lists: &unique_local_lists,
                            unique_local_records: &unique_local_records,
                            tracked_borrow_locals: &tracked_borrow_locals,
                            record_drop_graph: &record_drop_graph,
                            needed_rec_drop_helpers: &mut needed_rec_drop_helpers,
                            needed_rec_freeze_helpers: &mut needed_rec_freeze_helpers,
                            unboxed_scalar_records: &unboxed_scalar_records,
                            borrowed_flat_loads: &borrowed_flat_loads,
                            borrowed_flat_field_targets: &borrowed_flat_field_targets,
                            flat_pod_enabled: &flat_pod_enabled,
                            flat_i32_enabled: &flat_i32_enabled,
                            flat_enums: &mut flat_enums,
                            packed_pod_layouts: &packed_pod_layouts,
                            inline_pod_fields: &inline_pod_plan.inline_alloc_fields,
                            fresh_enum_return_fns: &fresh_enum_return_fns,
                            fresh_temp_recs: &fresh_temp_recs,
                            fresh_temp_lists: &fresh_temp_lists,
                            fresh_temp_enums: &fresh_temp_enums,
                            push_loops: &push_loops,
                            stack_arrays: &stack_arrays,
                            rodata_arrays: &mir.rodata_arrays,
                            rodata_arr_syms: &mut rodata_arr_syms,
                            static_globals: &mir.static_globals,
                            used_statics: &mut used_statics,
                            val_const_ints: &val_const_ints,
                            data_blobs: &mut data_blobs,
                            promoted_push_cur: &mut promoted_push_cur,
                            inline_int_ord_cmp,
                            int_cmp_origins: &mut int_cmp_origins,
                            slot_regs: &slot_regs,
                            inout_spill_slots: &inout_spill_slots,
                            ptr_of_spill_slots: &ptr_of_spill_slots,
                            extern_decls: &mut extern_decls,
                            microkernels: &mut microkernels,
                            body_out: &mut body_out,
                            next_tmp: &mut next_tmp,
                            split_counter: &mut split_counter,
                            used_bcast: &mut used_bcast,
                        };
                        emit_call_or_method(&mut cctx, inst)?;
                    }
                    MirInst::RcMove { .. } | MirInst::DropLocal { .. } => {}
                    MirInst::Trap { .. } => {
                        let _ = writeln!(body_out, "    trap 3");
                        emitted_tail = true;
                        break;
                    }
                    MirInst::Unsupported { reason, .. }
                        if reason == "non-exhaustive match fallthrough" =>
                    {
                        // `taut-verify` already statically proved Maranget exhaustiveness;
                        // emit a fail-closed hardware trap terminating this unreachable path!
                        let _ = writeln!(body_out, "    trap 3");
                        emitted_tail = true;
                        break;
                    }
                    MirInst::Unsupported { reason, .. } => {
                        return Err(format!(
                            "Kova backend: MIR contains unsupported construct in `{}`: {}",
                            f.name, reason
                        ));
                    }
                }
                if uses_taut_rt
                    && !emitted_tail
                    && let Some(tb_after_locals) = tb_release_plan.after_inst.get(&(bb.id, ii))
                {
                    super::borrow_release::emit_early_release_tracked_borrows(
                        &mut body_out,
                        &mut next_tmp,
                        &mut used_bcast,
                        &mut extern_decls,
                        &mut needed_rec_drop_helpers,
                        &record_drop_graph,
                        &slot_regs,
                        &local_ty_names,
                        &flat_pod_enabled,
                        &exit_drops,
                        tb_after_locals,
                    );
                }
                }
                if emitted_tail {
                    break;
                }
            }

            if !emitted_tail {
                emit_chain_terminator(
                    &mut body_out,
                    &mut next_tmp,
                    &mut used_bcast,
                    &mut extern_decls,
                    &mut switches,
                    chain,
                    &switch_plans,
                    &blk_by_id,
                    &val_tys,
                    &val_ty_names,
                    &local_ty_names,
                    &emitted_tys,
                    &slot_regs,
                    &exit_drops,
                    &exit_drop_liveness,
                    &record_drop_graph,
                    &mut needed_rec_drop_helpers,
                    &val_live_local_copy,
                    &mvs_cow,
                    &layouts,
                    &unboxed_scalar_records,
                    &borrowed_flat_loads,
                    &flat_pod_enabled,
                    opts.meta.as_ref(),
                    uses_taut_rt,
                    sig.ret,
                    &push_loops,
                    &promoted_push_cur,
                    f.is_no_cow && !opts.no_runtime,
                    arena_mark_slot.as_deref(),
                );
            }
        }

        if used_bcast {
            // When any local has its address taken (`Ptr.of`/`MutPtr.of`), `%bcast` carries that
            // escaping pointer across `Ptr <-> I64`; omit `.noescape` to keep slot alias edges intact.
            let bcast_decl = if escaping_locals.is_empty() {
                "    %bcast = stack_slot.noescape.ptr<as0> 8, align 8\n"
            } else {
                "    %bcast = stack_slot.ptr<as0> 8, align 8\n"
            };
            body_out.insert_str(bcast_insert_pos, bcast_decl);
        }
        let _ = writeln!(body_out, "}}");
        validate_fn_kir_soundness(
            &body_out[fn_start_pos..],
            f,
            &emitted_blocks,
            &sigs,
            &val_ty_names,
            &local_ty_names,
            &val_local_origin,
            &val_live_local_copy,
            &mvs_cow,
            &unique_local_records,
            &unboxed_scalar_records,
            &flat_pod_enabled,
            &dead_return_enum_allocs,
            &inline_pod_plan.inline_alloc_fields,
            &stack_array_locals,
            opts.meta.as_ref(),
            uses_taut_rt,
            first_bb_is_targeted,
        )?;
        if body_out[fn_start_pos..].contains(" = freeze.") {
            let cleaned_fn = eliminate_kir_freezes(&body_out[fn_start_pos..]);
            body_out.truncate(fn_start_pos);
            body_out.push_str(&cleaned_fn);
        }
        emitted_fns.push(sig.kir_name);
    }
    drop(inferred_funcs);

    // Emit all referenced `cc(fast)` merged KIR runtime microkernels, pure-KIR recursive
    // record drop/freeze helpers, on-demand pure-KIR runtime bridge shims (Wave 6C De-C),
    // and flat `List[Enum]` data tables BEFORE assembling module header.
    flat_enums.emit_data_blobs(&mut data_blobs);
    record_drop_graph.emit_needed_helpers(&needed_rec_drop_helpers, &mut extern_decls, &mut body_out);
    record_drop_graph.emit_needed_freeze_helpers(&needed_rec_freeze_helpers, &mut extern_decls, &mut body_out);
    microkernels.emit_definitions(&mut extern_decls, &mut body_out);
    super::kir_bridge::emit_needed_kir_bridge_helpers(&mut extern_decls, &mut body_out);

    let mut static_global_decls: Vec<String> = Vec::new();
    super::lower_ops::emit_static_global_decls_and_accessors(
        &mir.static_globals,
        &used_statics,
        &mut static_global_decls,
        &mut body_out,
    );
    let mut header = String::with_capacity(4096);
    let _ = writeln!(header, "module \"{}\"", opts.module_name);
    let has_rodata = !data_blobs.is_empty() || !static_global_decls.is_empty();
    for (dname, payload) in &data_blobs {
        let _ = writeln!(
            header,
            "data @{} = \"{}\", align 8",
            dname,
            escape_kir_bytes(payload)
        );
    }
    for decl in &static_global_decls {
        let _ = writeln!(header, "{}", decl);
    }
    drop(data_blobs);
    let mut defined_syms: BTreeSet<&str> = emitted_fns.iter().map(|s| s.as_str()).collect();
    for line in body_out.lines() {
        let trimmed = line.trim_start();
        if !trimmed.starts_with("extern ") && trimmed.contains("fn ") {
            if let Some(at) = trimmed.find("fn @").or_else(|| trimmed.find(" @")) {
                let after = &trimmed[at..];
                if let Some(a2) = after.find('@') {
                    let rest = &after[a2 + 1..];
                    if let Some(lp) = rest.find('(') {
                        defined_syms.insert(&rest[..lp]);
                    }
                }
            }
        }
    }
    let mut extern_fns = Vec::with_capacity(extern_decls.len());
    for (name, decl) in extern_decls {
        if defined_syms.contains(name.as_str()) {
            continue;
        }
        let _ = writeln!(header, "{}", decl);
        extern_fns.push(name);
    }
    body_out.insert_str(0, &header);
    drop(header);
    let kir_text = body_out;
    super::validate::validate_module_extern_call_sigs(&kir_text)?;

    Ok(KirModuleOutput {
        kir_text,
        entry_fn,
        entry_returns_unit,
        entry_returns_bool,
        entry_returns_float,
        has_rodata,
        uses_taut_rt,
        emitted_fns,
        extern_fns,
        nsw_ops,
        ovf_ops,
        tailcalls,
        switches,
    })
}
