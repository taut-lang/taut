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
use super::reclaim::*;
use super::ssa_opt::*;
pub use super::types::{KirEmitOptions, KirModuleOutput};
use super::types::*;
use super::validate::{
    compute_fresh_record_return_fns, compute_unique_local_records, emit_drop_exclusive_rec_cows,
    emit_ensure_unique_record, emit_mark_list_records_shared_if_needed, emit_mark_record_shared,
    emit_mark_record_slot_owned, emit_promote_record_slot_to_local, is_non_escaping_readonly_sig,
    record_cow_mask_from_meta, validate_fn_kir_soundness,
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
        // Fail closed when `@ffi.repr(C)` / `@ffi.packed` / `@ffi.align` structs cross an `extern "C"`
        // boundary (by value or pointer), since Kova lays out records in uniform 8-byte word slots
        // while C expects byte-packed/aligned struct offsets (auto-backend cleanly routes to LLVM).
        if !meta.c_repr_records.is_empty() {
            let mentions_c_rec = |ty_name: &str| -> bool {
                let t = ty_name.trim();
                let inner = t
                    .strip_prefix("Ptr[")
                    .or_else(|| t.strip_prefix("MutPtr["))
                    .and_then(|s| s.strip_suffix(']'))
                    .map(str::trim)
                    .unwrap_or(t);
                let short = strip_type_generics(inner);
                meta.c_repr_records.contains(inner) || meta.c_repr_records.contains(&short)
            };
            for (ename, (eparams, eret)) in &meta.extern_fns {
                if eparams.iter().any(|p| mentions_c_rec(p))
                    || eret.as_deref().is_some_and(mentions_c_rec)
                {
                    return Err(format!(
                        "Kova backend: `extern \"C\" fn {}` crosses a byte-packed `@ffi.repr(C)/@ffi.packed/@ffi.align` struct boundary (requires LLVM backend)",
                        ename
                    ));
                }
            }
        }
    }

    let mut uses_taut_rt = detect_uses_taut_rt(&funcs)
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
        inferred_funcs = funcs
            .iter()
            .map(|f| infer_func_types(f, &sigs, &layouts, opts.meta.as_ref()))
            .collect();
    }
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
                                && let Some(sn) = wb_map.get(&ai)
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
    compute_params_non_escaping_ro(&funcs, &inferred_funcs, &mut sigs);
    let fresh_enum_return_fns = compute_fresh_enum_return_fns(&funcs, &sigs, &dead_return_fns);
    let inline_int_ord_cmp = funcs.iter().any(|f| is_standard_int_ord_cmp(f));

    let mut extern_decls: BTreeMap<String, String> = BTreeMap::new();
    let mut microkernels = MicrokernelSet::default();
    let mut data_blobs: Vec<(String, Vec<u8>)> = Vec::new();
    let mut str_blob_cache: BTreeMap<String, String> = BTreeMap::new();
    let mut enum_tag_blob_cache: BTreeMap<i64, String> = BTreeMap::new();
    let mut body_out = String::new();
    let mut emitted_fns = Vec::new();
    let mut nsw_ops = 0usize;
    let mut ovf_ops = 0usize;
    let mut tailcalls = 0usize;
    let mut switches = 0usize;

    for (f_idx, f) in funcs.iter().enumerate() {
        let sig = sigs[&f.name].clone();
        let (val_tys, local_tys, val_ty_names, local_ty_names) = inferred_funcs[f_idx].clone();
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
        let freeable_enum_load_sites = compute_freeable_enum_load_sites(
            f, &val_ty_names, &dead_return_enum_allocs, &fresh_enum_return_fns, uses_taut_rt,
        );
        let mvs_cow = compute_mvs_cow_info(
            f,
            &sigs,
            &val_local_origin,
            &val_field_origin,
            &escaping_locals,
            &val_live_local_copy,
            &unique_local_records,
            &freeable_enum_load_sites,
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
        let mut ssa_locals = compute_ssa_locals(
            f,
            &chain_plan,
            &switch_plans,
            &local_tys,
            &escaping_locals,
            &inout_param_map,
            &exit_free_lists,
            &sigs,
        );
        for ln in &stack_array_locals {
            ssa_locals.remove(ln);
        }
        let (rmw_cell_store_origins, rmw_cell_locals) = compute_rmw_cell_origins(
            f, &val_local_origin, &val_field_origin, uses_taut_rt,
        );
        let field_store_reclaim_sites = compute_field_store_reclaim_sites(
            f, &layouts, &sigs, &val_ty_names, &local_ty_names, &val_local_origin,
            &mvs_cow.field_rmw_call_dsts, &mvs_cow.field_rmw_guarded_parent,
            &flat_pod_enabled, opts.meta.as_ref(), uses_taut_rt,
        );
        let overwrite_reclaim = compute_reclaim_overwrite_locals(
            f, &sigs, &chain_plan, &local_tys, &local_ty_names, &ssa_locals, &stack_arrays,
            &escaping_locals, &inout_param_map, &unique_local_lists, &entry_unique_inout_lists,
            &val_live_local_copy, &mvs_cow, &flat_pod_enabled, opts.meta.as_ref(), uses_taut_rt,
        );
        if !first_bb_is_targeted {
            for lname in &overwrite_reclaim.locals {
                if !inout_param_map.contains_key(lname) {
                    exit_free_lists.insert(lname.clone());
                }
            }
        }

        let param_list: Vec<&str> = sig.params.iter().map(|s| s.kir_name()).collect();
        let ret_str = match sig.ret {
            KirRet::Void => String::new(),
            KirRet::Scalar(s) => s.kir_name().to_string(),
        };
        let fn_start_pos = body_out.len();
        let _ = writeln!(
            body_out,
            "\nfn @{}({}) -> ({}) cc(c) {{",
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

        let mut slot_regs: BTreeMap<String, (String, KirScalar)> = BTreeMap::new();
        for (slot_idx, (lname, &lty)) in local_tys.iter().enumerate() {
            if let Some(&spec) = stack_arrays.locals.get(lname) {
                let sreg = format!("%sarr_{}", slot_idx);
                let _ = writeln!(
                    body_out,
                    "    {} = stack_slot.noescape.ptr<as0> {}, align 8",
                    sreg,
                    spec.aligned_bytes()
                );
                slot_regs.insert(lname.clone(), (sreg, KirScalar::Ptr));
            } else if let Some(&pi) = inout_param_map.get(lname) {
                slot_regs.insert(lname.clone(), (format!("%p{}", pi), lty));
            } else if ssa_locals.contains_key(lname) {
                // Pure SSA local (ReadOnlyParam / SingleChain / DominatedSingleStore / ArmPrivate):
                // ZERO `stack_slot` emitted!
            } else {
                let sreg = format!("%slot{}", slot_idx);
                if escaping_locals.contains(lname) {
                    // Address taken via `ptr_of`/`mut_ptr_of`: MUST NOT be `.noescape`!
                    let _ = writeln!(body_out, "    {} = stack_slot.ptr<as0> 8, align 8", sreg);
                } else {
                    let _ = writeln!(body_out, "    {} = stack_slot.noescape.ptr<as0> 8, align 8", sreg);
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
        for lname in &overwrite_reclaim.locals {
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

        // Pre-allocate entry-block stack slots for POD aggregates when NOT using heap runtime,
        // AND for proven non-escaping `AllocRecord`s / flat-POD `LoadIndex` values even when
        // `uses_taut_rt == true` (eliminating millions of temporary `calloc`s in `List[PodRec]` loops!).
        let escaped_vals = if uses_taut_rt {
            compute_escaped_vals(
                f,
                &val_ty_names,
                &local_ty_names,
                &flat_pod_enabled,
                &escaping_locals,
                &inout_param_map,
            )
        } else {
            BTreeSet::new()
        };
        let borrowed_flat_loads = compute_borrowed_flat_loads(
            f,
            &val_ty_names,
            &flat_pod_enabled,
            &escaped_vals,
            opts.meta.as_ref(),
            uses_taut_rt,
        );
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
                    match inst {
                        MirInst::AllocRecord { dst, record, fields, .. }
                            if !escaped_vals.contains(dst)
                                && !is_unboxed_scalar_rec(record, &unboxed_scalar_records)
                                && !inline_pod_plan.inline_alloc_fields.contains_key(dst) =>
                        {
                            let words = layouts.record_word_count(record, fields);
                            let raw = format!("%aggraw_{}", dst.0);
                            let sname = reg_name(*dst);
                            let _ = writeln!(
                                body_out,
                                "    {} = stack_slot.noescape.ptr<as0> {}, align 8",
                                raw,
                                (words + 1) * 8
                            );
                            let _ = writeln!(body_out, "    %agg1_{} = const.i64 1", dst.0);
                            let _ = writeln!(body_out, "    store {}, %agg1_{}, align 8", raw, dst.0);
                            let _ = writeln!(body_out, "    %agg8_{} = const.i64 8", dst.0);
                            let _ = writeln!(
                                body_out,
                                "    {} = ptr_add.ptr<as0> {}, %agg8_{}",
                                sname, raw, dst.0
                            );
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
                                let raw = format!("%flraw_{}", dst.0);
                                let sname = reg_name(*dst);
                                let _ = writeln!(
                                    body_out,
                                    "    {} = stack_slot.noescape.ptr<as0> {}, align 8",
                                    raw,
                                    (nw + 1) * 8
                                );
                                let _ = writeln!(body_out, "    %fl1_{} = const.i64 1", dst.0);
                                let _ = writeln!(body_out, "    store {}, %fl1_{}, align 8", raw, dst.0);
                                let _ = writeln!(body_out, "    %fl8_{} = const.i64 8", dst.0);
                                let _ = writeln!(
                                    body_out,
                                    "    {} = ptr_add.ptr<as0> {}, %fl8_{}",
                                    sname, raw, dst.0
                                );
                                flat_load_slots.insert(*dst, (sname, nw));
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        let mut inout_spill_slots: BTreeMap<(MirVal, usize), String> = BTreeMap::new();
        for &bb in &emitted_blocks {
            for inst in &bb.insts {
                if let MirInst::Call { dst, callee, args, .. } = inst {
                    if let Some(csig) = sigs.get(callee) {
                        let wb_map: BTreeMap<usize, String> = f
                            .call_inout_writebacks
                            .get(dst)
                            .map(|pairs| pairs.iter().cloned().collect())
                            .unwrap_or_default();
                        for (ai, a) in args.iter().enumerate() {
                            if csig.inout_indices.contains(&ai)
                                && !wb_map.contains_key(&ai)
                                && !val_field_origin.contains_key(a)
                            {
                                let sname = format!("%iosp_{}_{}", dst.0, ai);
                                let _ = writeln!(
                                    body_out,
                                    "    {} = stack_slot.noescape.ptr<as0> 8, align 8",
                                    sname
                                );
                                inout_spill_slots.insert((*dst, ai), sname);
                            }
                        }
                    }
                }
            }
        }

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

                // Detect tail-call opportunity (never tailcall across inout params, exit frees, or stack-arg calls!)
                let tailcall_idx: Option<usize> = if is_final_step {
                    bb.insts
                        .iter()
                        .rposition(|inst| !matches!(inst, MirInst::RcMove { .. }))
                        .filter(|&idx| {
                            if let MirInst::Call { dst, callee, args, .. } = &bb.insts[idx] {
                                args.len() <= 8
                                    && sig.inout_indices.is_empty()
                                    && exit_free_lists.is_empty()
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
                                        &mut next_tmp,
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
                    MirInst::ConstUnit { dst } => {
                        let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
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
                        if overwrite_reclaim.locals.contains(name)
                            && !val_live_local_copy.contains(dst)
                            && !overwrite_reclaim.readonly_only_loads.contains(dst)
                        {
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
                        let is_aliased_cow = uses_taut_rt
                            && ((val_live_local_copy.contains(val)
                                && val_local_origin.get(val).is_some_and(|src| src != name))
                                || (mvs_cow.val_borrowed_extract.contains(val)
                                    && !name.starts_with("__mir_rmw_")
                                    && (mvs_cow.may_mutate_or_escape_locals.contains(name)
                                        || mvs_cow.fn_has_mutation)));
                        if ssa_locals.contains_key(name) {
                            let lty = local_tys.get(name).copied().unwrap_or(KirScalar::I64);
                            let have = emitted_tys.get(val).copied().unwrap_or(KirScalar::I64);
                            let vreg = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(*val), have, lty);
                            if is_aliased_cow && lty == KirScalar::Ptr {
                                let tn_opt = local_ty_names.get(name).or_else(|| val_ty_names.get(val)).map(String::as_str);
                                emit_cow_rc_inc(&mut body_out, &mut extern_decls, &vreg, tn_opt, &flat_pod_enabled, opts.meta.as_ref());
                                if !borrowed_flat_loads.contains(val)
                                    && !inline_pod_plan.inline_alloc_fields.contains_key(val)
                                    && (val_live_local_copy.contains(val)
                                        || !mvs_cow.dead_ro_rec_locals.contains(name))
                                {
                                    emit_store_local_record_share_guard(
                                        &mut body_out, &mut extern_decls, &mut next_tmp, &mut used_bcast,
                                        rmw_cell_store_origins.get(&(bb.id, ii)).copied(),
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
                                    && !inline_pod_plan.inline_alloc_fields.contains_key(val)
                                    && (val_live_local_copy.contains(val)
                                        || !mvs_cow.dead_ro_rec_locals.contains(name))
                                {
                                    emit_store_local_record_share_guard(
                                        &mut body_out, &mut extern_decls, &mut next_tmp, &mut used_bcast,
                                        rmw_cell_store_origins.get(&(bb.id, ii)).copied(),
                                        &vreg, tn_opt, &layouts, &unboxed_scalar_records, uses_taut_rt,
                                    );
                                }
                            }
                            if overwrite_reclaim.locals.contains(name)
                                && *lty == KirScalar::Ptr
                                && val_local_origin.get(val).map(String::as_str) != Some(name.as_str())
                            {
                                extern_decls.insert(
                                    "kova_taut_rc_dec".to_string(),
                                    "extern fn @kova_taut_rc_dec(ptr<as0>) -> () cc(c)".to_string(),
                                );
                                let old_s = next_tmp("olds");
                                let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8\n    call.void @kova_taut_rc_dec({})", old_s, sreg, old_s);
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
                    MirInst::AllocTuple { dst, elems } => {
                        let sname = if uses_taut_rt {
                            extern_decls.insert(
                                "kova_taut_alloc_words".to_string(),
                                "extern fn @kova_taut_alloc_words(i64) -> (ptr<as0>) cc(c)".to_string(),
                            );
                            let nw = next_tmp("nw");
                            let base = next_tmp("hagg");
                            let _ = writeln!(body_out, "    {} = const.i64 {}", nw, elems.len().max(1));
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_alloc_words({})", base, nw);
                            base
                        } else {
                            agg_slots[dst].clone()
                        };
                        for (ei, ev) in elems.iter().enumerate() {
                            let off = next_tmp("toff");
                            let ptr = next_tmp("tptr");
                            let ety = val_tys.get(ev).copied().unwrap_or(KirScalar::I64);
                            if uses_taut_rt && ety == KirScalar::Ptr {
                                let etn = val_ty_names.get(ev).map(String::as_str);
                                if val_live_local_copy.contains(ev) || mvs_cow.val_borrowed_extract.contains(ev) {
                                    emit_cow_rc_inc(&mut body_out, &mut extern_decls, &reg_name(*ev), etn, &flat_pod_enabled, opts.meta.as_ref());
                                }
                                if !borrowed_flat_loads.contains(ev)
                                    && !inline_pod_plan.inline_alloc_fields.contains_key(ev)
                                {
                                    emit_mark_record_shared(&mut body_out, &mut next_tmp, &reg_name(*ev), etn, &layouts, &unboxed_scalar_records, uses_taut_rt);
                                }
                            }
                            let _ = writeln!(body_out, "    {} = const.i64 {}", off, ei * 8);
                            let _ = writeln!(
                                body_out,
                                "    {} = ptr_add.ptr<as0> {}, {}",
                                ptr, sname, off
                            );
                            let _ = writeln!(
                                body_out,
                                "    store {}, {}, align {}",
                                ptr,
                                reg_name(*ev),
                                ety.align()
                            );
                        }
                        if uses_taut_rt {
                            let _ = writeln!(body_out, "    {} = freeze.ptr<as0> {}", reg_name(*dst), sname);
                        }
                        emitted_tys.insert(*dst, KirScalar::Ptr);
                    }
                    MirInst::TupleLoad { dst, target, index, .. } => {
                        let dty = val_tys.get(dst).copied().unwrap_or(KirScalar::I64);
                        let treg = coerce_reg(
                            &mut body_out,
                            &mut next_tmp,
                            &mut used_bcast,
                            reg_name(*target),
                            emitted_tys.get(target).copied().unwrap_or(KirScalar::Ptr),
                            KirScalar::Ptr,
                        );
                        let off = next_tmp("toff");
                        let ptr = next_tmp("tptr");
                        let _ = writeln!(body_out, "    {} = const.i64 {}", off, index * 8);
                        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", ptr, treg, off);
                        let _ = writeln!(
                            body_out,
                            "    {} = load.{} {}, align {}",
                            reg_name(*dst),
                            dty.kir_name(),
                            ptr,
                            dty.align()
                        );
                        emitted_tys.insert(*dst, dty);
                    }
                    MirInst::AllocRecord { dst, record, fields, .. } => {
                        if is_unboxed_scalar_rec(record, &unboxed_scalar_records) {
                            let fv = fields[0].1;
                            let fty = emitted_tys.get(&fv).copied().unwrap_or(KirScalar::I64);
                            let co = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(fv), fty, KirScalar::I64);
                            let _ = writeln!(body_out, "    {} = freeze.i64 {}", reg_name(*dst), co);
                            emitted_tys.insert(*dst, KirScalar::I64);
                        } else if inline_pod_plan.inline_alloc_fields.contains_key(dst) {
                            // Zero-slot inline flat-POD record: fields stay in registers until
                            // directly written by `push` or uniquely owned `StoreIndex`!
                            emitted_tys.insert(*dst, KirScalar::Ptr);
                        } else {
                        let from_slot = agg_slots.contains_key(dst);
                        let sname = if let Some(slot) = agg_slots.get(dst) {
                            if uses_taut_rt {
                                // Reset pre-header uniqueness flag on slot reuse (e.g. inside loops).
                                let rm8 = next_tmp("rm8");
                                let rhp = next_tmp("rhp");
                                let rc1 = next_tmp("rc1");
                                let _ = writeln!(body_out, "    {} = const.i64 -8", rm8);
                                let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", rhp, slot, rm8);
                                let _ = writeln!(body_out, "    {} = const.i64 1", rc1);
                                let _ = writeln!(body_out, "    store {}, {}, align 8", rhp, rc1);
                            }
                            slot.clone()
                        } else {
                            extern_decls.insert(
                                "kova_taut_alloc_words".to_string(),
                                "extern fn @kova_taut_alloc_words(i64) -> (ptr<as0>) cc(c)".to_string(),
                            );
                            let nwords = layouts.record_word_count(record, fields);
                            let nw = next_tmp("nw");
                            let base = next_tmp("hagg");
                            let _ = writeln!(body_out, "    {} = const.i64 {}", nw, nwords);
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_alloc_words({})", base, nw);
                            base
                        };
                        for (fname, fv) in fields {
                            let slot = layouts.field_slot_for(Some(record), fname);
                            let off = next_tmp("foff");
                            let ptr = next_tmp("fptr");
                            let fty = val_tys.get(fv).copied().unwrap_or(KirScalar::I64);
                            if uses_taut_rt && fty == KirScalar::Ptr {
                                let ftn = val_ty_names.get(fv).map(String::as_str);
                                let is_aliased = val_live_local_copy.contains(fv) || mvs_cow.val_borrowed_extract.contains(fv);
                                if is_aliased {
                                    emit_cow_rc_inc(&mut body_out, &mut extern_decls, &reg_name(*fv), ftn, &flat_pod_enabled, opts.meta.as_ref());
                                }
                                if !borrowed_flat_loads.contains(fv)
                                    && !inline_pod_plan.inline_alloc_fields.contains_key(fv)
                                {
                                    if is_aliased {
                                        emit_mark_record_shared(&mut body_out, &mut next_tmp, &reg_name(*fv), ftn, &layouts, &unboxed_scalar_records, uses_taut_rt);
                                    } else {
                                        emit_mark_record_slot_owned(&mut body_out, &mut extern_decls, &mut next_tmp, &reg_name(*fv), ftn, &layouts, &unboxed_scalar_records, &flat_pod_enabled, opts.meta.as_ref(), uses_taut_rt);
                                    }
                                }
                            }
                            let _ = writeln!(body_out, "    {} = const.i64 {}", off, slot * 8);
                            let _ = writeln!(
                                body_out,
                                "    {} = ptr_add.ptr<as0> {}, {}",
                                ptr, sname, off
                            );
                            let _ = writeln!(
                                body_out,
                                "    store {}, {}, align {}",
                                ptr,
                                reg_name(*fv),
                                fty.align()
                            );
                        }
                        if !from_slot {
                            let _ = writeln!(body_out, "    {} = freeze.ptr<as0> {}", reg_name(*dst), sname);
                        }
                        emitted_tys.insert(*dst, KirScalar::Ptr);
                        }
                    }
                    MirInst::FieldLoad { dst, target, field, .. } => {
                        if inline_pod_plan.dead_field_loads.contains(dst) {
                            emitted_tys.insert(*dst, val_tys.get(dst).copied().unwrap_or(KirScalar::I64));
                        } else {
                        let rec_tn = val_ty_names.get(target).map(|s| s.as_str());
                        if rec_tn.is_some_and(|tn| is_unboxed_scalar_rec(tn, &unboxed_scalar_records)) {
                            let treg = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(*target), emitted_tys.get(target).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                            let _ = writeln!(body_out, "    {} = freeze.i64 {}", reg_name(*dst), treg);
                            emitted_tys.insert(*dst, KirScalar::I64);
                        } else {
                        let slot = layouts.field_slot_checked(&f.name, rec_tn, field)?;
                        let dty = val_tys.get(dst).copied().unwrap_or(KirScalar::I64);
                        let treg = coerce_reg(
                            &mut body_out,
                            &mut next_tmp,
                            &mut used_bcast,
                            reg_name(*target),
                            emitted_tys.get(target).copied().unwrap_or(KirScalar::Ptr),
                            KirScalar::Ptr,
                        );
                        let is_inv_field = val_local_origin
                            .get(target)
                            .is_some_and(|ln| immutable_record_locals.contains(ln));
                        let off = next_tmp("foff");
                        let ptr = next_tmp("fptr");
                        let _ = writeln!(body_out, "    {} = const.i64 {}", off, slot * 8);
                        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", ptr, treg, off);
                        let _ = writeln!(
                            body_out,
                            "    {} = load{}.{} {}, align {}",
                            reg_name(*dst),
                            if is_inv_field { ".invariant" } else { "" },
                            dty.kir_name(),
                            ptr,
                            dty.align()
                        );
                        emitted_tys.insert(*dst, dty);
                        }
                        }
                    }
                    MirInst::FieldStore { dst, target, field, val } => {
                        let rec_tn = val_ty_names.get(target).map(|s| s.as_str());
                        if rec_tn.is_some_and(|tn| is_unboxed_scalar_rec(tn, &unboxed_scalar_records)) {
                            let vty = emitted_tys.get(val).copied().unwrap_or(KirScalar::I64);
                            let co = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(*val), vty, KirScalar::I64);
                            let _ = writeln!(body_out, "    {} = freeze.i64 {}", reg_name(*dst), co);
                            emitted_tys.insert(*dst, KirScalar::I64);
                        } else {
                        let slot = layouts.field_slot_checked(&f.name, rec_tn, field)?;
                        let vty = emitted_tys.get(val).copied().unwrap_or(KirScalar::I64);
                        let treg = coerce_reg(
                            &mut body_out,
                            &mut next_tmp,
                            &mut used_bcast,
                            reg_name(*target),
                            emitted_tys.get(target).copied().unwrap_or(KirScalar::Ptr),
                            KirScalar::Ptr,
                        );
                        let orig_treg = treg.clone();
                        let is_unique_in_place = local_alloc_recs.contains(target)
                            || val_local_origin
                                .get(target)
                                .is_some_and(|ln| unique_local_records.contains(ln));
                        let base_reg = if is_unique_in_place {
                            treg
                        } else {
                            let (nwords, field_tys) = layouts
                                .record_layout_for_clone(rec_tn, Some(field))
                                .ok_or_else(|| {
                                    format!(
                                        "Kova backend: cannot determine exact record layout for MVS FieldStore `.{}` in `{}` (inferred receiver `{:?}`)",
                                        field, f.name, rec_tn
                                    )
                                })?;
                            emit_ensure_unique_record(
                                &mut body_out,
                                &mut extern_decls,
                                &mut next_tmp,
                                &mut split_counter,
                                bb.id.0,
                                &treg,
                                nwords,
                                &field_tys,
                                Some(slot),
                                None,
                                &layouts,
                                &unboxed_scalar_records,
                                &flat_pod_enabled,
                                opts.meta.as_ref(),
                                uses_taut_rt,
                            )
                        };
                        let off = next_tmp("foff");
                        let ptr = next_tmp("fptr");
                        let _ = writeln!(body_out, "    {} = const.i64 {}", off, slot * 8);
                        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", ptr, base_reg, off);
                        if uses_taut_rt && vty == KirScalar::Ptr {
                            let vtn = val_ty_names.get(val).map(String::as_str);
                            let is_rmw = val_local_origin.get(val).is_some_and(|s| s.starts_with("__mir_rmw_"));
                            let is_aliased = !is_rmw && (val_live_local_copy.contains(val) || mvs_cow.val_borrowed_extract.contains(val));
                            if is_aliased {
                                emit_cow_rc_inc(&mut body_out, &mut extern_decls, &reg_name(*val), vtn, &flat_pod_enabled, opts.meta.as_ref());
                            }
                            if !borrowed_flat_loads.contains(val)
                                && !inline_pod_plan.inline_alloc_fields.contains_key(val)
                            {
                                if is_aliased || is_rmw {
                                    emit_mark_record_shared(&mut body_out, &mut next_tmp, &reg_name(*val), vtn, &layouts, &unboxed_scalar_records, uses_taut_rt);
                                } else {
                                    emit_mark_record_slot_owned(&mut body_out, &mut extern_decls, &mut next_tmp, &reg_name(*val), vtn, &layouts, &unboxed_scalar_records, &flat_pod_enabled, opts.meta.as_ref(), uses_taut_rt);
                                }
                            }
                        }
                        if uses_taut_rt && field_store_reclaim_sites.contains(dst) {
                            extern_decls.insert(
                                "kova_taut_rc_dec_if_rec_unique".to_string(),
                                "extern fn @kova_taut_rc_dec_if_rec_unique(ptr<as0>, ptr<as0>, ptr<as0>) -> () cc(c)".to_string(),
                            );
                            let oldf = next_tmp("oldf");
                            let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", oldf, ptr);
                            let _ = writeln!(body_out, "    call.void @kova_taut_rc_dec_if_rec_unique({}, {}, {})", orig_treg, oldf, reg_name(*val));
                        } else if uses_taut_rt
                            && vty == KirScalar::Ptr
                            && mvs_cow.safe_cow_overwrite_sites.contains(&(bb.id, ii))
                        {
                            let field_tn = layouts
                                .field_type_name(rec_tn, field)
                                .or_else(|| val_ty_names.get(val).cloned());
                            if let Some(mask) = record_cow_mask_from_meta(
                                field_tn.as_deref(),
                                &flat_pod_enabled,
                                opts.meta.as_ref(),
                            ) {
                                emit_drop_exclusive_rec_cows(
                                    &mut body_out,
                                    &mut extern_decls,
                                    &mut next_tmp,
                                    Some(&orig_treg),
                                    &ptr,
                                    &reg_name(*val),
                                    mask,
                                );
                            }
                        }
                        let _ = writeln!(
                            body_out,
                            "    store {}, {}, align {}",
                            ptr,
                            reg_name(*val),
                            vty.align()
                        );
                        let _ = writeln!(
                            body_out,
                            "    {} = freeze.ptr<as0> {}",
                            reg_name(*dst),
                            base_reg
                        );
                        emitted_tys.insert(*dst, KirScalar::Ptr);
                        }
                    }
                    MirInst::AllocEnum { dst, variant, fields, .. } => {
                        let tag = layouts.tag_for(variant);
                        if uses_taut_rt && (fields.is_empty() || dead_return_enum_allocs.contains(dst)) {
                            let use_tag = if dead_return_enum_allocs.contains(dst) { 0 } else { tag };
                            // Zero-allocation immutable static `.rodata` singleton for fieldless enum variants
                            // (or payload enums returned to callers that discard the return value)!
                            let sym = if let Some(existing) = enum_tag_blob_cache.get(&use_tag) {
                                existing.clone()
                            } else {
                                let name = format!("__kova_enum_tag_{}", use_tag);
                                data_blobs.push((name.clone(), use_tag.to_le_bytes().to_vec()));
                                enum_tag_blob_cache.insert(use_tag, name.clone());
                                name
                            };
                            let _ = writeln!(
                                body_out,
                                "    {} = sym_addr.ptr<as0> @{}",
                                reg_name(*dst),
                                sym
                            );
                            emitted_tys.insert(*dst, KirScalar::Ptr);
                        } else {
                            let sname = if uses_taut_rt {
                                extern_decls.insert(
                                    "kova_taut_alloc_words".to_string(),
                                    "extern fn @kova_taut_alloc_words(i64) -> (ptr<as0>) cc(c)".to_string(),
                                );
                                let nw = next_tmp("nw");
                                let base = next_tmp("hagg");
                                let _ = writeln!(body_out, "    {} = const.i64 {}", nw, fields.len() + 1);
                                let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_alloc_words({})", base, nw);
                                base
                            } else {
                                agg_slots[dst].clone()
                            };
                            let tag_reg = next_tmp("etag");
                            let _ = writeln!(body_out, "    {} = const.i64 {}", tag_reg, tag);
                            let _ = writeln!(body_out, "    store {}, {}, align 8", sname, tag_reg);
                            for (ei, ev) in fields.iter().enumerate() {
                                let off = next_tmp("eoff");
                                let ptr = next_tmp("eptr");
                                let ety = val_tys.get(ev).copied().unwrap_or(KirScalar::I64);
                                if uses_taut_rt && ety == KirScalar::Ptr {
                                    let etn = val_ty_names.get(ev).map(String::as_str);
                                    let is_aliased = val_live_local_copy.contains(ev) || mvs_cow.val_borrowed_extract.contains(ev);
                                    if is_aliased {
                                        emit_cow_rc_inc(&mut body_out, &mut extern_decls, &reg_name(*ev), etn, &flat_pod_enabled, opts.meta.as_ref());
                                    } else {
                                        emit_mark_list_records_shared_if_needed(&mut body_out, &mut extern_decls, &reg_name(*ev), etn, &flat_pod_enabled, opts.meta.as_ref());
                                    }
                                    if !borrowed_flat_loads.contains(ev)
                                        && !inline_pod_plan.inline_alloc_fields.contains_key(ev)
                                    {
                                        if is_aliased {
                                            emit_mark_record_shared(&mut body_out, &mut next_tmp, &reg_name(*ev), etn, &layouts, &unboxed_scalar_records, uses_taut_rt);
                                        } else {
                                            emit_mark_record_slot_owned(&mut body_out, &mut extern_decls, &mut next_tmp, &reg_name(*ev), etn, &layouts, &unboxed_scalar_records, &flat_pod_enabled, opts.meta.as_ref(), uses_taut_rt);
                                        }
                                    }
                                }
                                let _ = writeln!(body_out, "    {} = const.i64 {}", off, (ei + 1) * 8);
                                let _ = writeln!(
                                    body_out,
                                    "    {} = ptr_add.ptr<as0> {}, {}",
                                    ptr, sname, off
                                );
                                let _ = writeln!(
                                    body_out,
                                    "    store {}, {}, align {}",
                                    ptr,
                                    reg_name(*ev),
                                    ety.align()
                                );
                            }
                            if uses_taut_rt {
                                let _ = writeln!(body_out, "    {} = freeze.ptr<as0> {}", reg_name(*dst), sname);
                            }
                            emitted_tys.insert(*dst, KirScalar::Ptr);
                        }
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
                            unique_local_lists: &unique_local_lists,
                            unboxed_scalar_records: &unboxed_scalar_records,
                            flat_pod_enabled: &flat_pod_enabled,
                            flat_i32_enabled: &flat_i32_enabled,
                            inline_pod_plan: &inline_pod_plan,
                            stack_arrays: &stack_arrays,
                            borrowed_flat_loads: &borrowed_flat_loads,
                            flat_load_slots: &flat_load_slots,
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
                    MirInst::EnumTagEq { dst, target, variant } => {
                        let tag = layouts.tag_for(variant);
                        let treg = coerce_reg(
                            &mut body_out,
                            &mut next_tmp,
                            &mut used_bcast,
                            reg_name(*target),
                            emitted_tys.get(target).copied().unwrap_or(KirScalar::Ptr),
                            KirScalar::Ptr,
                        );
                        let loaded = next_tmp("ltag");
                        let want = next_tmp("wtag");
                        let _ = writeln!(body_out, "    {} = load.invariant.i64 {}, align 8", loaded, treg);
                        let _ = writeln!(body_out, "    {} = const.i64 {}", want, tag);
                        let _ = writeln!(
                            body_out,
                            "    {} = icmp.eq.i1 {}, {}",
                            reg_name(*dst),
                            loaded,
                            want
                        );
                        emitted_tys.insert(*dst, KirScalar::I1);
                    }
                    MirInst::EnumFieldLoad { dst, target, index, .. } => {
                        let dty = val_tys.get(dst).copied().unwrap_or(KirScalar::I64);
                        let treg = coerce_reg(
                            &mut body_out,
                            &mut next_tmp,
                            &mut used_bcast,
                            reg_name(*target),
                            emitted_tys.get(target).copied().unwrap_or(KirScalar::Ptr),
                            KirScalar::Ptr,
                        );
                        let off = next_tmp("eoff");
                        let ptr = next_tmp("eptr");
                        let _ = writeln!(body_out, "    {} = const.i64 {}", off, (index + 1) * 8);
                        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", ptr, treg, off);
                        let _ = writeln!(
                            body_out,
                            "    {} = load.invariant.{} {}, align {}",
                            reg_name(*dst),
                            dty.kir_name(),
                            ptr,
                            dty.align()
                        );
                        if uses_taut_rt
                            && dty == KirScalar::Ptr
                            && mvs_cow.moving_enum_unwraps.contains(dst)
                        {
                            let dtn = val_ty_names.get(dst).map(String::as_str);
                            emit_promote_record_slot_to_local(
                                &mut body_out,
                                &mut extern_decls,
                                &reg_name(*dst),
                                dtn,
                                &layouts,
                                &unboxed_scalar_records,
                                &flat_pod_enabled,
                                opts.meta.as_ref(),
                                uses_taut_rt,
                            );
                        }
                        if uses_taut_rt && freeable_enum_load_sites.contains(&(bb.id, ii)) {
                            extern_decls.insert(
                                "kova_taut_free_words".to_string(),
                                "extern fn @kova_taut_free_words(ptr<as0>) -> () cc(c)".to_string(),
                            );
                            let _ = writeln!(body_out, "    call.void @kova_taut_free_words({})", treg);
                        }
                        emitted_tys.insert(*dst, dty);
                    }
                    MirInst::UnaryOp { dst, op, operand, .. } => match op.as_str() {
                        "Neg" => {
                            let is_fp = val_tys.get(dst) == Some(&KirScalar::F64)
                                || emitted_tys.get(operand) == Some(&KirScalar::F64);
                            if is_fp {
                                let oreg = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(*operand), emitted_tys.get(operand).copied().unwrap_or(KirScalar::F64), KirScalar::F64);
                                let _ = writeln!(body_out, "    {} = fneg.f64 {}", reg_name(*dst), oreg);
                                emitted_tys.insert(*dst, KirScalar::F64);
                            } else {
                                let oreg = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(*operand), emitted_tys.get(operand).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                                let use_nsw = !opts.checked_overflow || f.proved_no_overflow_vals.contains(dst);
                                if use_nsw {
                                    nsw_ops += 1;
                                    let _ = writeln!(body_out, "    {} = neg.nsw.i64 {}", reg_name(*dst), oreg);
                                } else {
                                    ovf_ops += 1;
                                    let _ = writeln!(body_out, "    {} = neg.ovf.i64 {}", reg_name(*dst), oreg);
                                }
                                emitted_tys.insert(*dst, KirScalar::I64);
                            }
                        }
                        "Not" => {
                            let oreg = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(*operand), emitted_tys.get(operand).copied().unwrap_or(KirScalar::I1), KirScalar::I1);
                            let one = next_tmp("one");
                            let _ = writeln!(body_out, "    {} = const.i1 1", one);
                            let _ = writeln!(body_out, "    {} = xor.i1 {}, {}", reg_name(*dst), oreg, one);
                            emitted_tys.insert(*dst, KirScalar::I1);
                        }
                        "BitNot" => {
                            let oreg = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(*operand), emitted_tys.get(operand).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                            let m1 = next_tmp("m1");
                            let _ = writeln!(body_out, "    {} = const.i64 -1", m1);
                            let _ = writeln!(body_out, "    {} = xor.i64 {}, {}", reg_name(*dst), oreg, m1);
                            emitted_tys.insert(*dst, KirScalar::I64);
                        }
                        other => {
                            return Err(format!("Kova backend: unsupported unary op `{}` in `{}`", other, f.name));
                        }
                    },
                    MirInst::BinOp {
                        dst,
                        op,
                        lhs,
                        rhs,
                        proved_no_overflow,
                        ..
                    } => {
                        let lreg = reg_name(*lhs);
                        let rreg = reg_name(*rhs);
                        let dreg = reg_name(*dst);
                        let lt_em = emitted_tys.get(lhs).copied().unwrap_or(KirScalar::I64);
                        let rt_em = emitted_tys.get(rhs).copied().unwrap_or(KirScalar::I64);
                        let is_fp = lt_em == KirScalar::F64 || rt_em == KirScalar::F64;
                        let use_nsw = !opts.checked_overflow || *proved_no_overflow;
                        match op.as_str() {
                            "Add" | "Sub" | "Mul" | "Div" if is_fp => {
                                let mnem = match op.as_str() {
                                    "Add" => "fadd",
                                    "Sub" => "fsub",
                                    "Mul" => "fmul",
                                    _ => "fdiv",
                                };
                                let lc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, lreg, lt_em, KirScalar::F64);
                                let rc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, rreg, rt_em, KirScalar::F64);
                                let is_f32 = val_ty_names.get(dst).is_some_and(|t| t == "Float32")
                                    || (val_ty_names.get(lhs).is_some_and(|t| t == "Float32")
                                        && !val_ty_names.get(rhs).is_some_and(|t| matches!(t.as_str(), "Float" | "Float64")))
                                    || (val_ty_names.get(rhs).is_some_and(|t| t == "Float32")
                                        && !val_ty_names.get(lhs).is_some_and(|t| matches!(t.as_str(), "Float" | "Float64")));
                                if is_f32 {
                                    let lf = next_tmp("f32l");
                                    let rf = next_tmp("f32r");
                                    let df = next_tmp("f32d");
                                    let _ = writeln!(body_out, "    {} = ftrunc.f32 {}", lf, lc);
                                    let _ = writeln!(body_out, "    {} = ftrunc.f32 {}", rf, rc);
                                    let _ = writeln!(body_out, "    {} = {}.f32 {}, {}", df, mnem, lf, rf);
                                    let _ = writeln!(body_out, "    {} = fext.f64 {}", dreg, df);
                                } else {
                                    let _ = writeln!(body_out, "    {} = {}.f64 {}, {}", dreg, mnem, lc, rc);
                                }
                                emitted_tys.insert(*dst, KirScalar::F64);
                            }
                            "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" if is_fp => {
                                let lc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, lreg, lt_em, KirScalar::F64);
                                let rc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, rreg, rt_em, KirScalar::F64);
                                if op == "Ne" {
                                    // IEEE-754 `!=` is unordered (`une`), i.e. `NaN != x` is `true`.
                                    // Kova KIR `fcmp` only encodes ordered predicates (`oeq/one/olt/...`),
                                    // so lower `!=` as `!(oeq(lc, rc))`, exact for all finite/Inf/NaN pairs.
                                    let eq_r = next_tmp("feq");
                                    let one_r = next_tmp("fone");
                                    let _ = writeln!(body_out, "    {} = fcmp.oeq.i1 {}, {}", eq_r, lc, rc);
                                    let _ = writeln!(body_out, "    {} = const.i1 1", one_r);
                                    let _ = writeln!(body_out, "    {} = xor.i1 {}, {}", dreg, eq_r, one_r);
                                } else {
                                    let pred = match op.as_str() {
                                        "Eq" => "oeq",
                                        "Lt" => "olt",
                                        "Le" => "ole",
                                        "Gt" => "ogt",
                                        _ => "oge",
                                    };
                                    let _ = writeln!(body_out, "    {} = fcmp.{}.i1 {}, {}", dreg, pred, lc, rc);
                                }
                                emitted_tys.insert(*dst, KirScalar::I1);
                            }
                            "Add" | "Sub" | "Mul" => {
                                let mnem = match op.as_str() {
                                    "Add" => "add",
                                    "Sub" => "sub",
                                    _ => "mul",
                                };
                                let flag = if use_nsw { nsw_ops += 1; "nsw" } else { ovf_ops += 1; "ovf" };
                                let lc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, lreg, lt_em, KirScalar::I64);
                                let rc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, rreg, rt_em, KirScalar::I64);
                                let _ = writeln!(body_out, "    {} = {}.{}.i64 {}, {}", dreg, mnem, flag, lc, rc);
                                emitted_tys.insert(*dst, KirScalar::I64);
                            }
                            "Div" | "UDiv" | "Mod" | "UMod" | "Shl" | "Shr" | "UShr" => {
                                let mnem = match op.as_str() {
                                    "Div" => "sdiv",
                                    "UDiv" => "udiv",
                                    "Mod" => "srem",
                                    "UMod" => "urem",
                                    "Shl" => "shl",
                                    "Shr" => "ashr",
                                    _ => "lshr",
                                };
                                let lc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, lreg, lt_em, KirScalar::I64);
                                let rc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, rreg, rt_em, KirScalar::I64);
                                let _ = writeln!(body_out, "    {} = {}.i64 {}, {}", dreg, mnem, lc, rc);
                                emitted_tys.insert(*dst, KirScalar::I64);
                            }
                            "BitAnd" | "BitOr" | "BitXor" => {
                                let mnem = match op.as_str() {
                                    "BitAnd" => "and",
                                    "BitOr" => "or",
                                    _ => "xor",
                                };
                                let bty = if lt_em == KirScalar::I1 && rt_em == KirScalar::I1 { KirScalar::I1 } else { KirScalar::I64 };
                                let lc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, lreg, lt_em, bty);
                                let rc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, rreg, rt_em, bty);
                                let _ = writeln!(body_out, "    {} = {}.{} {}, {}", dreg, mnem, bty.kir_name(), lc, rc);
                                emitted_tys.insert(*dst, bty);
                            }
                            "And" | "Or" => {
                                let mnem = if op == "And" { "and" } else { "or" };
                                let lc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, lreg, lt_em, KirScalar::I1);
                                let rc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, rreg, rt_em, KirScalar::I1);
                                let _ = writeln!(body_out, "    {} = {}.i1 {}, {}", dreg, mnem, lc, rc);
                                emitted_tys.insert(*dst, KirScalar::I1);
                            }
                            "Implies" => {
                                let lc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, lreg, lt_em, KirScalar::I1);
                                let rc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, rreg, rt_em, KirScalar::I1);
                                let one = next_tmp("one");
                                let nl = next_tmp("notl");
                                let _ = writeln!(body_out, "    {} = const.i1 1", one);
                                let _ = writeln!(body_out, "    {} = xor.i1 {}, {}", nl, lc, one);
                                let _ = writeln!(body_out, "    {} = or.i1 {}, {}", dreg, nl, rc);
                                emitted_tys.insert(*dst, KirScalar::I1);
                            }
                            "Concat" => {
                                extern_decls.insert(
                                    "kova_taut_text_concat".to_string(),
                                    "extern fn @kova_taut_text_concat(ptr<as0>, ptr<as0>) -> (ptr<as0>) cc(c)".to_string(),
                                );
                                let lco = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, lreg, emitted_tys.get(lhs).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                                let rco = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, rreg, emitted_tys.get(rhs).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                                let _ = writeln!(
                                    body_out,
                                    "    {} = call.ptr<as0> @kova_taut_text_concat({}, {})",
                                    dreg, lco, rco
                                );
                                emitted_tys.insert(*dst, KirScalar::Ptr);
                            }
                            "Eq" | "Ne"
                                if uses_taut_rt
                                    && emitted_tys.get(lhs) == Some(&KirScalar::Ptr)
                                    && emitted_tys.get(rhs) == Some(&KirScalar::Ptr) =>
                            {
                                extern_decls.insert(
                                    "kova_taut_ptr_eq".to_string(),
                                    "extern fn @kova_taut_ptr_eq(ptr<as0>, ptr<as0>) -> (i64) cc(c)".to_string(),
                                );
                                let lco = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, lreg, emitted_tys.get(lhs).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                                let rco = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, rreg, emitted_tys.get(rhs).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                                let eq_v = next_tmp("peq");
                                let zero = next_tmp("pz");
                                let _ = writeln!(body_out, "    {} = call.readonly.i64 @kova_taut_ptr_eq({}, {})", eq_v, lco, rco);
                                let _ = writeln!(body_out, "    {} = const.i64 0", zero);
                                let pred = if op == "Eq" { "ne" } else { "eq" };
                                let _ = writeln!(body_out, "    {} = icmp.{}.i1 {}, {}", dreg, pred, eq_v, zero);
                                emitted_tys.insert(*dst, KirScalar::I1);
                            }
                            "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" | "ULt" | "ULe" | "UGt"
                            | "UGe" => {
                                // Direct `Int::Ord::cmp(a, b) <op> 0` -> single `icmp.<pred>.i1 a, b` fusion!
                                let fused_cmp = if matches!(op.as_str(), "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge") {
                                    if let Some(&(ca, cb)) = int_cmp_origins.get(lhs)
                                        && val_const_ints.get(rhs) == Some(&0)
                                    {
                                        let p = match op.as_str() {
                                            "Eq" => "eq",
                                            "Ne" => "ne",
                                            "Lt" => "slt",
                                            "Le" => "sle",
                                            "Gt" => "sgt",
                                            _ => "sge",
                                        };
                                        Some((ca, cb, p))
                                    } else if let Some(&(ca, cb)) = int_cmp_origins.get(rhs)
                                        && val_const_ints.get(lhs) == Some(&0)
                                    {
                                        let p = match op.as_str() {
                                            "Eq" => "eq",
                                            "Ne" => "ne",
                                            "Lt" => "sgt",
                                            "Le" => "sge",
                                            "Gt" => "slt",
                                            _ => "sle",
                                        };
                                        Some((ca, cb, p))
                                    } else {
                                        None
                                    }
                                } else {
                                    None
                                };
                                if let Some((ca, cb, pred)) = fused_cmp {
                                    let ca_r = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(ca), emitted_tys.get(&ca).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                                    let cb_r = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(cb), emitted_tys.get(&cb).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                                    let _ = writeln!(body_out, "    {} = icmp.{}.i1 {}, {}", dreg, pred, ca_r, cb_r);
                                    emitted_tys.insert(*dst, KirScalar::I1);
                                } else {
                                    let pred = match op.as_str() {
                                        "Eq" => "eq",
                                        "Ne" => "ne",
                                        "Lt" => "slt",
                                        "Le" => "sle",
                                        "Gt" => "sgt",
                                        "Ge" => "sge",
                                        "ULt" => "ult",
                                        "ULe" => "ule",
                                        "UGt" => "ugt",
                                        _ => "uge",
                                    };
                                    let lt = emitted_tys.get(lhs).copied().unwrap_or(KirScalar::I64);
                                    let rt = emitted_tys.get(rhs).copied().unwrap_or(KirScalar::I64);
                                    let cmp_ty = if lt == KirScalar::I1 && rt == KirScalar::I1 && matches!(op.as_str(), "Eq" | "Ne") {
                                        KirScalar::I1
                                    } else {
                                        KirScalar::I64
                                    };
                                    let lco = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, lreg, lt, cmp_ty);
                                    let rco = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, rreg, rt, cmp_ty);
                                    let _ = writeln!(
                                        body_out,
                                        "    {} = icmp.{}.i1 {}, {}",
                                        dreg, pred, lco, rco
                                    );
                                    emitted_tys.insert(*dst, KirScalar::I1);
                                }
                            }
                            other => {
                                return Err(format!(
                                    "Kova backend: unsupported binop `{}` in `{}`",
                                    other, f.name
                                ));
                            }
                        }
                    }
                    MirInst::CastInt {
                        dst,
                        operand,
                        bits,
                        signed,
                    } => {
                        let dreg = reg_name(*dst);
                        let oty = emitted_tys.get(operand).copied().unwrap_or(KirScalar::I64);
                        if oty == KirScalar::F64 {
                            if !*signed && *bits == 64 {
                                extern_decls.insert(
                                    "kova_taut_f64_to_u64".to_string(),
                                    "extern fn @kova_taut_f64_to_u64(f64) -> (i64) cc(c)".to_string(),
                                );
                                let _ = writeln!(
                                    body_out,
                                    "    {} = call.readonly.i64 @kova_taut_f64_to_u64({})",
                                    dreg,
                                    reg_name(*operand)
                                );
                            } else if *bits == 64 {
                                let _ = writeln!(body_out, "    {} = fptosi.i64 {}", dreg, reg_name(*operand));
                            } else {
                                let fi = next_tmp("f2i");
                                let tr = next_tmp("tr");
                                let ext_op = if *signed { "sext" } else { "zext" };
                                let _ = writeln!(body_out, "    {} = fptosi.i64 {}", fi, reg_name(*operand));
                                let _ = writeln!(body_out, "    {} = trunc.i{} {}", tr, bits, fi);
                                let _ = writeln!(body_out, "    {} = {}.i64 {}", dreg, ext_op, tr);
                            }
                        } else {
                            let oreg = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(*operand), oty, KirScalar::I64);
                            match *bits {
                                64 => {
                                    let _ = writeln!(body_out, "    {} = freeze.i64 {}", dreg, oreg);
                                }
                                8 | 16 | 32 => {
                                    let tr = next_tmp("tr");
                                    let ext_op = if *signed { "sext" } else { "zext" };
                                    let _ = writeln!(body_out, "    {} = trunc.i{} {}", tr, bits, oreg);
                                    let _ = writeln!(body_out, "    {} = {}.i64 {}", dreg, ext_op, tr);
                                }
                                other => {
                                    return Err(format!("Kova backend: unsupported CastInt bit width {} in `{}`", other, f.name));
                                }
                            }
                        }
                        emitted_tys.insert(*dst, KirScalar::I64);
                    }
                    MirInst::AddrOfLocal { dst, name, .. } => {
                        let Some((sreg, _)) = slot_regs.get(name) else {
                            return Err(format!(
                                "Kova backend: AddrOfLocal on unknown local `{}` in `{}`",
                                name, f.name
                            ));
                        };
                        let _ = writeln!(
                            body_out,
                            "    {} = freeze.ptr<as0> {}",
                            reg_name(*dst),
                            sreg
                        );
                        emitted_tys.insert(*dst, KirScalar::Ptr);
                    }
                    MirInst::MemLoad {
                        dst,
                        ptr,
                        width_bytes,
                        signed,
                        is_float,
                        is_bool,
                        volatile,
                    } => {
                        emit_mem_load_kir(
                            &mut body_out,
                            &mut next_tmp,
                            &mut used_bcast,
                            &mut emitted_tys,
                            *dst,
                            *ptr,
                            *width_bytes,
                            *signed,
                            *is_float,
                            *is_bool,
                            *volatile,
                        );
                    }
                    MirInst::MemStore {
                        ptr,
                        val,
                        width_bytes,
                        is_float,
                        volatile,
                    } => {
                        emit_mem_store_kir(
                            &mut body_out,
                            &mut next_tmp,
                            &mut used_bcast,
                            &emitted_tys,
                            *ptr,
                            *val,
                            *width_bytes,
                            *is_float,
                            *volatile,
                        );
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
                            unboxed_scalar_records: &unboxed_scalar_records,
                            borrowed_flat_loads: &borrowed_flat_loads,
                            flat_pod_enabled: &flat_pod_enabled,
                            flat_i32_enabled: &flat_i32_enabled,
                            inline_pod_fields: &inline_pod_plan.inline_alloc_fields,
                            fresh_enum_return_fns: &fresh_enum_return_fns,
                            push_loops: &push_loops,
                            stack_arrays: &stack_arrays,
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
                    MirInst::RcMove { .. } => {}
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
                    &emitted_tys,
                    &slot_regs,
                    &exit_free_lists,
                    &val_live_local_copy,
                    &mvs_cow,
                    &flat_pod_enabled,
                    opts.meta.as_ref(),
                    uses_taut_rt,
                    sig.ret,
                    &push_loops,
                    &promoted_push_cur,
                );
            }
        }

        if used_bcast {
            body_out.insert_str(
                bcast_insert_pos,
                "    %bcast = stack_slot.noescape.ptr<as0> 8, align 8\n",
            );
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
        let cleaned_fn = eliminate_kir_freezes(&body_out[fn_start_pos..]);
        body_out.truncate(fn_start_pos);
        body_out.push_str(&cleaned_fn);
        emitted_fns.push(sig.kir_name);
    }

    // Emit all referenced `cc(fast)` merged KIR runtime microkernels and register their slow-path externs
    // BEFORE assembling the module header (`extern_decls`).
    microkernels.emit_definitions(&mut extern_decls, &mut body_out);

    let mut kir_text = String::with_capacity(body_out.len() + 256);
    let _ = writeln!(kir_text, "module \"{}\"", opts.module_name);
    let has_rodata = !data_blobs.is_empty();
    for (dname, payload) in &data_blobs {
        let _ = writeln!(
            kir_text,
            "data @{} = \"{}\", align 8",
            dname,
            escape_kir_bytes(payload)
        );
    }
    let mut extern_fns = Vec::new();
    for (name, decl) in &extern_decls {
        let _ = writeln!(kir_text, "{}", decl);
        extern_fns.push(name.clone());
    }
    kir_text.push_str(&body_out);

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
