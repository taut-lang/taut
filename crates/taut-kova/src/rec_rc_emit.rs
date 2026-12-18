//! KIR Emission Helpers for Perceus Reference Counting (`rec_rc_emit.rs`).
//!
//! Separated from `rec_rc.rs` (analysis pass `compute_rec_rc_plan`) per `D-23` modularity cap.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use taut_mir::{BlockId, MirFunction, MirInst, MirVal};

use super::{RecRcPlan, emit_drop_rec_or_enum_reg, is_rc_rec_or_enum_ty};
use crate::drop_ir::{LIST_DROP_KEY_PREFIX, RecordDropGraph};
use crate::prep::KovaProgramMeta;
use crate::rc_cleanup::{
    EnumDropDescriptor, FreshCowTempPlan, emit_drop_fresh_cow_val, enum_drop_key,
};
use crate::ssa_opt::is_unboxed_scalar_rec;
use crate::types::*;
use crate::validate::{compute_unique_local_records, is_cow_rc_ty};

/// Emit post-instruction Perceus RC drops for `RecRcPlan` at `(bid, ii)`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_post_inst_rec_rc_drops(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    needed_rec_drop_helpers: &mut BTreeSet<String>,
    record_drop_graph: &RecordDropGraph,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    val_ty_names: &BTreeMap<MirVal, String>,
    emitted_tys: &BTreeMap<MirVal, KirScalar>,
    agg_slots: &BTreeMap<MirVal, String>,
    rec_rc: &RecRcPlan,
    bid: BlockId,
    ii: usize,
) {
    if let Some(&dv) = rec_rc.after_def_discard.get(&(bid, ii)) {
        let reg = coerce_reg(
            body_out,
            &mut |p| next_tmp(p),
            used_bcast,
            reg_name(dv),
            emitted_tys.get(&dv).copied().unwrap_or(KirScalar::Ptr),
            KirScalar::Ptr,
        );
        emit_drop_rec_or_enum_reg(
            body_out,
            needed_rec_drop_helpers,
            record_drop_graph,
            layouts,
            unboxed_scalar_records,
            &reg,
            val_ty_names.get(&dv).map(String::as_str),
            agg_slots.contains_key(&dv),
        );
    }
    if let Some(vals) = rec_rc.after_inst.get(&(bid, ii)) {
        for &rv in vals {
            let reg = coerce_reg(
                body_out,
                &mut |p| next_tmp(p),
                used_bcast,
                reg_name(rv),
                emitted_tys.get(&rv).copied().unwrap_or(KirScalar::Ptr),
                KirScalar::Ptr,
            );
            emit_drop_rec_or_enum_reg(
                body_out,
                needed_rec_drop_helpers,
                record_drop_graph,
                layouts,
                unboxed_scalar_records,
                &reg,
                val_ty_names.get(&rv).map(String::as_str),
                agg_slots.contains_key(&rv),
            );
        }
    }
}

/// Returns true iff a pure non-RT module performs an aliased/non-unique heap record mutation
/// (`FieldStore` or `inout` record call) requiring `@kova_taut_alloc_words` for sound MVS cloning.
#[allow(clippy::too_many_arguments)]
pub(crate) fn detect_aliased_heap_rec_needs_rt(
    funcs: &[&MirFunction],
    inferred_funcs: &[(
        BTreeMap<MirVal, KirScalar>,
        BTreeMap<String, KirScalar>,
        BTreeMap<MirVal, String>,
        BTreeMap<String, String>,
    )],
    sigs: &BTreeMap<String, FnSig>,
    fresh_record_return_fns: &BTreeSet<String>,
    inout_preserves_unique: &BTreeMap<String, BTreeSet<usize>>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
) -> bool {
    for (f_idx, f) in funcs.iter().enumerate() {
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
            sigs,
            val_ty_names,
            local_ty_names,
            &val_local_origin,
            &escaping_locals,
            &inout_param_map,
            fresh_record_return_fns,
            inout_preserves_unique,
            layouts,
            unboxed_scalar_records,
        );
        for bb in &f.blocks {
            for inst in &bb.insts {
                if let MirInst::FieldStore { target, .. } = inst {
                    let rec_tn = val_ty_names.get(target).map(String::as_str);
                    if !rec_tn
                        .is_some_and(|tn| is_unboxed_scalar_rec(tn, unboxed_scalar_records))
                        && !alloc_recs.contains(target)
                        && !val_local_origin
                            .get(target)
                            .is_some_and(|ln| uniq_recs.contains(ln))
                    {
                        return true;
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
                                unboxed_scalar_records,
                            )
                        {
                            return true;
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
                        sigs,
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
                                    unboxed_scalar_records,
                                )
                            {
                                needs_rt = true;
                            }
                        },
                    );
                    if needs_rt {
                        return true;
                    }
                }
            }
        }
    }
    false
}

/// Emit a 1-arg drop call for a non-escaped enum register `enum_reg` (`ptr<as0>`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_drop_enum_reg(
    body_out: &mut String,
    _next_tmp: &mut dyn FnMut(&str) -> String,
    _used_bcast: &mut bool,
    extern_decls: &mut BTreeMap<String, String>,
    needed_rec_drop_helpers: &mut BTreeSet<String>,
    enum_descs: &BTreeMap<String, EnumDropDescriptor>,
    enum_reg: &str,
    val_tn: Option<&str>,
    is_stack_slot: bool,
) {
    if let Some(tn) = val_tn {
        let ekey = enum_drop_key(tn);
        if let Some(edesc) = enum_descs.get(&ekey) {
            needed_rec_drop_helpers.insert(ekey);
            let _ = writeln!(body_out, "    call.void @{}({})", edesc.helper_name, enum_reg);
            return;
        }
    }
    if !is_stack_slot {
        extern_decls.insert(
            "kova_taut_free_words".to_string(),
            "extern fn @kova_taut_free_words(ptr<as0>) -> () cc(c)".to_string(),
        );
        let _ = writeln!(body_out, "    call.void @kova_taut_free_words({})", enum_reg);
    }
}

/// Allocate and zero-initialize entry carrier slots `%cow_own_<v>` for branch-local fresh COW
/// temps whose derived raw pointers cross a non-dominating join.
pub(crate) fn emit_cow_carrier_slot_inits(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    plan: &FreshCowTempPlan,
) {
    for &cv in &plan.carrier_slots {
        let sp = format!("%cow_own_{}", cv.0);
        let zr = next_tmp("csl0");
        let _ = writeln!(
            body_out,
            "    {} = stack_slot.noescape.ptr<as0> 8, align 8\n    {} = const.i64 0\n    store {}, {}, align 8",
            sp, zr, sp, zr
        );
    }
}

/// Consolidated block-entry drops (`unused_owned_block_params`, `freeable_enum_plan.on_branch_entry`,
/// `fresh_cow_temp_plan.on_branch_entry*`, and `rec_rc.on_branch_entry`), plus carrier-slot stores
/// for `BlockParam`-defined carrier temps.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_block_entry_drops(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    extern_decls: &mut BTreeMap<String, String>,
    needed_rec_drop_helpers: &mut BTreeSet<String>,
    record_drop_graph: &RecordDropGraph,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    val_ty_names: &BTreeMap<MirVal, String>,
    emitted_tys: &BTreeMap<MirVal, KirScalar>,
    agg_slots: &BTreeMap<MirVal, String>,
    unused_owned_block_params: &BTreeMap<BlockId, Vec<(MirVal, String)>>,
    freeable_enum_on_entry: Option<&Vec<MirVal>>,
    fresh_cow_temp_plan: &FreshCowTempPlan,
    rec_rc_on_entry: Option<&Vec<MirVal>>,
    bid: BlockId,
    step_idx: usize,
) {
    if let Some(store_vals) = fresh_cow_temp_plan.carrier_store_on_entry.get(&bid) {
        for &cv in store_vals {
            let preg = coerce_reg(
                body_out,
                &mut |p| next_tmp(p),
                used_bcast,
                reg_name(cv),
                emitted_tys.get(&cv).copied().unwrap_or(KirScalar::Ptr),
                KirScalar::Ptr,
            );
            let _ = writeln!(body_out, "    store %cow_own_{}, {}, align 8", cv.0, preg);
        }
    }
    if step_idx == 0
        && let Some(dead_params) = unused_owned_block_params.get(&bid)
    {
        for (pv, dk) in dead_params {
            if let Some(ek) = dk.strip_prefix(LIST_DROP_KEY_PREFIX) {
                needed_rec_drop_helpers.insert(dk.clone());
                let lhelper = RecordDropGraph::list_drop_helper_name(ek);
                let _ = writeln!(body_out, "    call.void @{}({})", lhelper, reg_name(*pv));
            }
        }
    }
    if let Some(to_free) = freeable_enum_on_entry {
        for &fv in to_free {
            let freg = coerce_reg(
                body_out,
                &mut |p| next_tmp(p),
                used_bcast,
                reg_name(fv),
                emitted_tys.get(&fv).copied().unwrap_or(KirScalar::Ptr),
                KirScalar::Ptr,
            );
            emit_drop_enum_reg(
                body_out,
                next_tmp,
                used_bcast,
                extern_decls,
                needed_rec_drop_helpers,
                &record_drop_graph.enum_descriptors,
                &freg,
                val_ty_names.get(&fv).map(String::as_str),
                agg_slots.contains_key(&fv),
            );
        }
    }
    if let Some(cow_vals) = fresh_cow_temp_plan.on_branch_entry.get(&bid) {
        for &cv in cow_vals {
            emit_drop_fresh_cow_val(
                body_out,
                next_tmp,
                used_bcast,
                extern_decls,
                needed_rec_drop_helpers,
                record_drop_graph,
                flat_pod_enabled,
                emitted_tys,
                cv,
                val_ty_names.get(&cv).map(String::as_str),
                fresh_cow_temp_plan.carrier_slots.contains(&cv),
            );
        }
    }
    if let Some(enum_vals) = fresh_cow_temp_plan.on_branch_entry_enums.get(&bid) {
        for &ev in enum_vals {
            let ereg = coerce_reg(
                body_out,
                &mut |p| next_tmp(p),
                used_bcast,
                reg_name(ev),
                emitted_tys.get(&ev).copied().unwrap_or(KirScalar::Ptr),
                KirScalar::Ptr,
            );
            emit_drop_enum_reg(
                body_out,
                next_tmp,
                used_bcast,
                extern_decls,
                needed_rec_drop_helpers,
                &record_drop_graph.enum_descriptors,
                &ereg,
                val_ty_names.get(&ev).map(String::as_str),
                agg_slots.contains_key(&ev),
            );
        }
    }
    if let Some(rec_entry_drops) = rec_rc_on_entry {
        for &rv in rec_entry_drops {
            let reg = coerce_reg(
                body_out,
                &mut |p| next_tmp(p),
                used_bcast,
                reg_name(rv),
                emitted_tys.get(&rv).copied().unwrap_or(KirScalar::Ptr),
                KirScalar::Ptr,
            );
            emit_drop_rec_or_enum_reg(
                body_out,
                needed_rec_drop_helpers,
                record_drop_graph,
                layouts,
                unboxed_scalar_records,
                &reg,
                val_ty_names.get(&rv).map(String::as_str),
                agg_slots.contains_key(&rv),
            );
        }
    }
}

/// Consolidated post-instruction RC cleanup for fresh SSA COW temporaries (`after_def_discard`
/// and `after_inst`) and RO-only fresh non-POD enums (`after_inst_enums`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_post_inst_fresh_cow_drops(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    extern_decls: &mut BTreeMap<String, String>,
    needed_rec_drop_helpers: &mut BTreeSet<String>,
    record_drop_graph: &RecordDropGraph,
    flat_pod_enabled: &BTreeSet<String>,
    val_ty_names: &BTreeMap<MirVal, String>,
    emitted_tys: &BTreeMap<MirVal, KirScalar>,
    agg_slots: &BTreeMap<MirVal, String>,
    plan: &FreshCowTempPlan,
    bid: BlockId,
    ii: usize,
) {
    if let Some(&sv) = plan.carrier_store_after_inst.get(&(bid, ii)) {
        let preg = coerce_reg(
            body_out,
            &mut |p| next_tmp(p),
            used_bcast,
            reg_name(sv),
            emitted_tys.get(&sv).copied().unwrap_or(KirScalar::Ptr),
            KirScalar::Ptr,
        );
        let _ = writeln!(body_out, "    store %cow_own_{}, {}, align 8", sv.0, preg);
    }
    if let Some(&dv) = plan.after_def_discard.get(&(bid, ii)) {
        emit_drop_fresh_cow_val(
            body_out,
            next_tmp,
            used_bcast,
            extern_decls,
            needed_rec_drop_helpers,
            record_drop_graph,
            flat_pod_enabled,
            emitted_tys,
            dv,
            val_ty_names.get(&dv).map(String::as_str),
            false,
        );
    }
    if let Some(vals) = plan.after_inst.get(&(bid, ii)) {
        for &cv in vals {
            emit_drop_fresh_cow_val(
                body_out,
                next_tmp,
                used_bcast,
                extern_decls,
                needed_rec_drop_helpers,
                record_drop_graph,
                flat_pod_enabled,
                emitted_tys,
                cv,
                val_ty_names.get(&cv).map(String::as_str),
                plan.carrier_slots.contains(&cv),
            );
        }
    }
    if let Some(evals) = plan.after_inst_enums.get(&(bid, ii)) {
        for &ev in evals {
            let ereg = coerce_reg(
                body_out,
                &mut |p| next_tmp(p),
                used_bcast,
                reg_name(ev),
                emitted_tys.get(&ev).copied().unwrap_or(KirScalar::Ptr),
                KirScalar::Ptr,
            );
            emit_drop_enum_reg(
                body_out,
                next_tmp,
                used_bcast,
                extern_decls,
                needed_rec_drop_helpers,
                &record_drop_graph.enum_descriptors,
                &ereg,
                val_ty_names.get(&ev).map(String::as_str),
                agg_slots.contains_key(&ev),
            );
        }
    }
}

/// Retain `val` once per slot (`n` times) before `kova_taut_list_filled_ptr(n, val)` when the
/// outer list uses custom drop (`elem_is_rc = 0`): bumps `val[-8] += n` for Kova heap records/enums
/// and calls `@kova_taut_rc_inc_n(val, n)` for custom-drop nested COW lists (`List[HeapRecord]`, etc.).
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_list_filled_elem_retain(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    split_counter: &mut usize,
    extern_decls: &mut BTreeMap<String, String>,
    emitted_tys: &BTreeMap<MirVal, KirScalar>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&KovaProgramMeta>,
    bid: BlockId,
    n_val: MirVal,
    elem_val: MirVal,
    vtn: Option<&str>,
) {
    let nreg = coerce_reg(
        body_out,
        &mut |p| next_tmp(p),
        used_bcast,
        reg_name(n_val),
        emitted_tys.get(&n_val).copied().unwrap_or(KirScalar::I64),
        KirScalar::I64,
    );
    let vreg = reg_name(elem_val);
    if is_rc_rec_or_enum_ty(vtn, layouts, unboxed_scalar_records, flat_pod_enabled, meta) {
        let sid = *split_counter;
        *split_counter += 1;
        let nz_lbl = format!("lfill_nz_{}_{}", bid.0, sid);
        let inc_lbl = format!("lfill_inc_{}_{}", bid.0, sid);
        let dn_lbl = format!("lfill_dn_{}_{}", bid.0, sid);
        let vi = coerce_reg(
            body_out,
            &mut |p| next_tmp(p),
            used_bcast,
            vreg.clone(),
            KirScalar::Ptr,
            KirScalar::I64,
        );
        let z0 = next_tmp("lfz");
        let pos_n = next_tmp("lfpn");
        let nn = next_tmp("lfnn");
        let ok1 = next_tmp("lfok");
        let _ = writeln!(body_out, "    {} = const.i64 0", z0);
        let _ = writeln!(body_out, "    {} = icmp.sgt.i1 {}, {}", pos_n, nreg, z0);
        let _ = writeln!(body_out, "    {} = icmp.ne.i1 {}, {}", nn, vi, z0);
        let _ = writeln!(body_out, "    {} = and.i1 {}, {}", ok1, pos_n, nn);
        let _ = writeln!(body_out, "    br {}, {}(), {}()", ok1, nz_lbl, dn_lbl);
        let _ = writeln!(body_out, "{}():", nz_lbl);
        let cm8 = next_tmp("lfcm8");
        let hp = next_tmp("lfhp");
        let h = next_tmp("lfh");
        let hpos = next_tmp("lfhpos");
        let _ = writeln!(body_out, "    {} = const.i64 -8", cm8);
        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", hp, vreg, cm8);
        let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", h, hp);
        let _ = writeln!(body_out, "    {} = icmp.sgt.i1 {}, {}", hpos, h, z0);
        let _ = writeln!(body_out, "    br {}, {}(), {}()", hpos, inc_lbl, dn_lbl);
        let _ = writeln!(body_out, "{}():", inc_lbl);
        let hn = next_tmp("lfhn");
        let _ = writeln!(body_out, "    {} = add.i64 {}, {}", hn, h, nreg);
        let _ = writeln!(body_out, "    store {}, {}, align 8", hp, hn);
        let _ = writeln!(body_out, "    jmp {}()", dn_lbl);
        let _ = writeln!(body_out, "{}():", dn_lbl);
    } else if is_cow_rc_ty(vtn, flat_pod_enabled, meta) {
        extern_decls.insert(
            "kova_taut_rc_inc_n".to_string(),
            "extern fn @kova_taut_rc_inc_n(ptr<as0>, i64) -> () cc(c)".to_string(),
        );
        let _ = writeln!(
            body_out,
            "    call.void @kova_taut_rc_inc_n({}, {})",
            vreg, nreg
        );
    }
}

/// Conditional failure-path release for `chan_send`/`chan_try_send`: if enqueue returned `false`,
/// release the un-transferred `+1` payload reference using its typed Perceus drop helper.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_chan_send_fail_release(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    split_counter: &mut usize,
    extern_decls: &mut BTreeMap<String, String>,
    needed_rec_drop_helpers: &mut BTreeSet<String>,
    record_drop_graph: &RecordDropGraph,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    emitted_tys: &BTreeMap<MirVal, KirScalar>,
    meta: Option<&KovaProgramMeta>,
    bid: BlockId,
    ok_reg: &str,
    payload: MirVal,
    payload_tn: Option<&str>,
) {
    let is_rec_enum = is_rc_rec_or_enum_ty(
        payload_tn,
        layouts,
        unboxed_scalar_records,
        flat_pod_enabled,
        meta,
    );
    let is_cow = !is_rec_enum && is_cow_rc_ty(payload_tn, flat_pod_enabled, meta);
    if !is_rec_enum && !is_cow {
        return;
    }
    let sid = *split_counter;
    *split_counter += 1;
    let fail_lbl = format!("chsend_fail_{}_{}", bid.0, sid);
    let ok_lbl = format!("chsend_ok_{}_{}", bid.0, sid);
    let _ = writeln!(body_out, "    br {}, {}(), {}()", ok_reg, ok_lbl, fail_lbl);
    let _ = writeln!(body_out, "{}():", fail_lbl);
    if is_rec_enum {
        let preg = coerce_reg(
            body_out,
            &mut |p| next_tmp(p),
            used_bcast,
            reg_name(payload),
            emitted_tys.get(&payload).copied().unwrap_or(KirScalar::Ptr),
            KirScalar::Ptr,
        );
        emit_drop_rec_or_enum_reg(
            body_out,
            needed_rec_drop_helpers,
            record_drop_graph,
            layouts,
            unboxed_scalar_records,
            &preg,
            payload_tn,
            false,
        );
    } else {
        emit_drop_fresh_cow_val(
            body_out,
            next_tmp,
            used_bcast,
            extern_decls,
            needed_rec_drop_helpers,
            record_drop_graph,
            flat_pod_enabled,
            emitted_tys,
            payload,
            payload_tn,
            false,
        );
    }
    let _ = writeln!(body_out, "    jmp {}()", ok_lbl);
    let _ = writeln!(body_out, "{}():", ok_lbl);
}

/// Emit custom-drop `list_clear` for `List[BoxedRec/Enum/List[BoxedRec]]`: drops elements if
/// uniquely owned (or decrements list RC if shared) via 1-arg `@__kova_drop_list_*`, then returns
/// a fresh empty list handle.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_custom_list_clear(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    extern_decls: &mut BTreeMap<String, String>,
    needed_rec_drop_helpers: &mut BTreeSet<String>,
    emitted_tys: &mut BTreeMap<MirVal, KirScalar>,
    dst: MirVal,
    arg0: MirVal,
    elem_key: &str,
) {
    let p0 = coerce_reg(
        body_out,
        &mut |p| next_tmp(p),
        used_bcast,
        reg_name(arg0),
        emitted_tys.get(&arg0).copied().unwrap_or(KirScalar::Ptr),
        KirScalar::Ptr,
    );
    needed_rec_drop_helpers.insert(RecordDropGraph::list_drop_root_key(elem_key));
    let lhelper = RecordDropGraph::list_drop_helper_name(elem_key);
    let _ = writeln!(body_out, "    call.void @{}({})", lhelper, p0);
    extern_decls.insert(
        "kova_taut_list_new".to_string(),
        "extern fn @kova_taut_list_new(i64) -> (ptr<as0>) cc(c)".to_string(),
    );
    let cap4 = next_tmp("clrcap");
    let _ = writeln!(body_out, "    {} = const.i64 4", cap4);
    let _ = writeln!(
        body_out,
        "    {} = call.ptr<as0> @kova_taut_list_new({})",
        reg_name(dst),
        cap4
    );
    emitted_tys.insert(dst, KirScalar::Ptr);
}

/// Resolved custom `impl ops.Drop` invocation metadata attached to a `RecordDropDescriptor`
/// or `EnumDropDescriptor` (sourced canonically from `MirProgram::drop_impls` / `VerifiedHir`).
#[derive(Debug, Clone)]
pub(crate) struct CustomDropCall {
    pub(crate) kir_sym: String,
    pub(crate) is_inout_self: bool,
    pub(crate) ret: KirRet,
}

/// Build the lookup map `type_key -> CustomDropCall` from `MirProgram::drop_impls` (and
/// `KovaProgramMeta::drop_impls` fallback) filtered to functions present in `sigs`.
pub(crate) fn resolve_custom_drop_calls(
    mir_drop_impls: &[taut_syntax::ResolvedDropImpl],
    meta: Option<&crate::prep::KovaProgramMeta>,
    sigs: &BTreeMap<String, FnSig>,
) -> BTreeMap<String, CustomDropCall> {
    let mut out: BTreeMap<String, CustomDropCall> = BTreeMap::new();
    let mut register = |ds: &taut_syntax::ResolvedDropImpl| {
        let Some(sig) = sigs.get(&ds.fn_name) else {
            return;
        };
        let call = CustomDropCall {
            kir_sym: sig.kir_name.clone(),
            is_inout_self: ds.is_inout_self,
            ret: sig.ret,
        };
        let target = ds.target_type.trim();
        let norm = crate::drop_ir::normalize_drop_ty_name(target);
        let short = target.rsplit('.').next().unwrap_or(target);
        out.insert(target.to_string(), call.clone());
        out.entry(norm).or_insert_with(|| call.clone());
        out.entry(short.to_string()).or_insert(call);
    };
    for ds in mir_drop_impls {
        register(ds);
    }
    if let Some(m) = meta {
        for ds in m.drop_impls.values() {
            register(ds);
        }
    }
    out
}

/// Emit the custom `ops.Drop::drop` invocation hook at the start of `do_drop:` inside
/// `@__kova_drop_rec_*` or `@__kova_drop_enum_*`. Preserves `%hp == 1` during user `drop`
/// execution (so in-place field writes inside `drop(inout self)` avoid CoW cloning), handles
/// `*self = replacement` slot writes and resurrection (`%hdr_post > 1`), and concludes in
/// `do_drop_children:` with `store %hp, %z, align 8`.
pub(crate) fn emit_custom_drop_hook(
    cd: &CustomDropCall,
    helper_name: &str,
    extern_decls: &mut BTreeMap<String, String>,
    out: &mut String,
) {
    let ret_sig = match cd.ret {
        KirRet::Void => "()".to_string(),
        KirRet::Scalar(sc) => format!("({})", sc.kir_name()),
    };
    extern_decls
        .entry(cd.kir_sym.clone())
        .or_insert_with(|| format!("extern fn @{}(ptr<as0>) -> {} cc(c)", cd.kir_sym, ret_sig));
    let emit_call = |arg_reg: &str, out: &mut String| match cd.ret {
        KirRet::Void => {
            let _ = writeln!(out, "    call.void @{}({})", cd.kir_sym, arg_reg);
        }
        KirRet::Scalar(sc) => {
            let _ = writeln!(
                out,
                "    %_cd_ret = call.{} @{}({})",
                sc.kir_name(),
                cd.kir_sym,
                arg_reg
            );
        }
    };
    if cd.is_inout_self {
        out.push_str(
            "    %dslot = stack_slot.ptr<as0> 8, align 8\n\
             \x20   store %dslot, %p, align 8\n",
        );
        emit_call("%dslot", out);
        let _ = writeln!(
            out,
            "    %dp_i = load.i64 %dslot, align 8\n\
             \x20   %dp_ne_p = icmp.ne.i1 %dp_i, %pi\n\
             \x20   %dp_nz = icmp.ne.i1 %dp_i, %z\n\
             \x20   %dp_drop = and.i1 %dp_ne_p, %dp_nz\n\
             \x20   br %dp_drop, drop_replaced(), chk_resurrect()\n\
             drop_replaced():\n\
             \x20   %dp_ptr = load.ptr<as0> %dslot, align 8\n\
             \x20   call.void @{}(%dp_ptr)\n\
             \x20   jmp chk_resurrect()",
            helper_name
        );
    } else {
        emit_call("%p", out);
        out.push_str("    jmp chk_resurrect()\n");
    }
    out.push_str(
        "chk_resurrect():\n\
         \x20   %hdr_post = load.i64 %hp, align 8\n\
         \x20   %post_gt1 = icmp.sgt.i1 %hdr_post, %c1\n\
         \x20   %resurrect = and.i1 %is1, %post_gt1\n\
         \x20   br %resurrect, dec_resurrect(), do_drop_children()\n\
         dec_resurrect():\n\
         \x20   %nh_res = sub.i64 %hdr_post, %c1\n\
         \x20   store %hp, %nh_res, align 8\n\
         \x20   jmp done()\n\
         do_drop_children():\n\
         \x20   store %hp, %z, align 8\n",
    );
}

/// Reachability selector for Kova KIR emission: starts from `root_fns` and runs a fixpoint over
/// `mir.drop_impls` (and `meta.drop_impls`) so every reachable custom-`Drop` record/enum retains
/// its destructor without pulling in unused std/package destructors.
pub(crate) fn select_reachable_functions<'a>(
    mir: &'a taut_mir::MirProgram,
    root_fns: Option<&[String]>,
    meta: Option<&crate::prep::KovaProgramMeta>,
) -> Vec<&'a taut_mir::MirFunction> {
    let Some(roots) = root_fns else {
        return mir.functions.iter().collect();
    };
    let mut root_set: BTreeSet<String> = roots.iter().cloned().collect();
    let fn_names: BTreeSet<&str> = mir.functions.iter().map(|f| f.name.as_str()).collect();
    let mut all_drops: Vec<&taut_syntax::ResolvedDropImpl> = mir.drop_impls.iter().collect();
    if all_drops.is_empty()
        && let Some(m) = meta
    {
        all_drops.extend(m.drop_impls.values());
    }
    let mut variant_to_enums: BTreeMap<String, Vec<String>> = BTreeMap::new();
    if let Some(m) = meta {
        for (ename, vname) in m.enum_variant_fields.keys() {
            variant_to_enums
                .entry(vname.clone())
                .or_default()
                .push(ename.clone());
            variant_to_enums
                .entry(format!("{}.{}", ename, vname))
                .or_default()
                .push(ename.clone());
            let eshort = ename.rsplit('.').next().unwrap_or(ename.as_str());
            variant_to_enums
                .entry(format!("{}.{}", eshort, vname))
                .or_default()
                .push(ename.clone());
        }
    }
    let push_type_tokens = |raw: &str, out: &mut BTreeSet<String>| {
        let mut tok = String::new();
        let mut flush = |tok: &mut String| {
            if !tok.is_empty() {
                let s = tok.rsplit('.').next().unwrap_or(tok.as_str()).to_string();
                out.insert(tok.clone());
                out.insert(s);
                tok.clear();
            }
        };
        for ch in raw.chars() {
            if ch.is_ascii_alphanumeric() || matches!(ch, '_' | '.') {
                tok.push(ch);
            } else {
                flush(&mut tok);
            }
        }
        flush(&mut tok);
    };
    let mut reach = taut_mir::compute_reachable_mir_fns(
        mir,
        &taut_mir::MirReachabilityOptions {
            roots: root_set.clone(),
            conservative_method_suffix: true,
            ..Default::default()
        },
    );
    if !all_drops.is_empty() {
        loop {
            let mut ref_types: BTreeSet<String> = BTreeSet::new();
            for f in &mir.functions {
                if !reach.reachable_fns.contains(&f.name) {
                    continue;
                }
                for (_, pt) in &f.params {
                    push_type_tokens(pt, &mut ref_types);
                }
                push_type_tokens(&f.ret_ty, &mut ref_types);
                if let Some(m) = meta {
                    if let Some(rt) = m.fn_ret_tys.get(&f.name) {
                        push_type_tokens(rt, &mut ref_types);
                    }
                    if let Some(lmap) = m.fn_local_tys.get(&f.name) {
                        for lt in lmap.values() {
                            push_type_tokens(lt, &mut ref_types);
                        }
                    }
                }
                for bb in &f.blocks {
                    for inst in &bb.insts {
                        match inst {
                            taut_mir::MirInst::AllocRecord { record, .. } => {
                                push_type_tokens(record, &mut ref_types);
                            }
                            taut_mir::MirInst::AllocEnum { variant, .. }
                            | taut_mir::MirInst::EnumTagEq { variant, .. } => {
                                if let Some(en_list) = variant_to_enums.get(variant) {
                                    for en in en_list {
                                        push_type_tokens(en, &mut ref_types);
                                    }
                                }
                                if let Some((pfx, _)) = variant.rsplit_once('.') {
                                    push_type_tokens(pfx, &mut ref_types);
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
            if let Some(m) = meta {
                let mut exp_work: Vec<String> = ref_types.iter().cloned().collect();
                let mut expanded: BTreeSet<String> = BTreeSet::new();
                while let Some(ty) = exp_work.pop() {
                    if !expanded.insert(ty.clone()) {
                        continue;
                    }
                    if let Some(fields) = m.record_fields.get(&ty) {
                        for (_, ft) in fields {
                            let before = ref_types.len();
                            push_type_tokens(ft, &mut ref_types);
                            if ref_types.len() > before {
                                for nt in ref_types.difference(&expanded) {
                                    exp_work.push(nt.clone());
                                }
                            }
                        }
                    }
                    for ((ename, _), vfields) in &m.enum_variant_fields {
                        let eshort = ename.rsplit('.').next().unwrap_or(ename.as_str());
                        if ename == &ty || eshort == ty.as_str() {
                            for ft in vfields {
                                let before = ref_types.len();
                                push_type_tokens(ft, &mut ref_types);
                                if ref_types.len() > before {
                                    for nt in ref_types.difference(&expanded) {
                                        exp_work.push(nt.clone());
                                    }
                                }
                            }
                        }
                    }
                }
            }
            let mut added = false;
            for ds in &all_drops {
                if !fn_names.contains(ds.fn_name.as_str()) {
                    continue;
                }
                let short = ds
                    .target_type
                    .rsplit('.')
                    .next()
                    .unwrap_or(ds.target_type.as_str());
                if (ref_types.contains(&ds.target_type) || ref_types.contains(short))
                    && root_set.insert(ds.fn_name.clone())
                {
                    added = true;
                }
            }
            if !added {
                break;
            }
            reach = taut_mir::compute_reachable_mir_fns(
                mir,
                &taut_mir::MirReachabilityOptions {
                    roots: root_set.clone(),
                    conservative_method_suffix: true,
                    ..Default::default()
                },
            );
        }
    }
    mir.functions
        .iter()
        .filter(|f| reach.reachable_fns.contains(&f.name))
        .collect()
}

/// Emit lexical-scope-exit drop for a managed custom-`Drop` local at `MirInst::DropLocal { name }`
/// (matching LLVM AOT and Cranelift JIT RAII drop timing), zeroing its stack slot immediately so
/// function-exit cleanup is a guaranteed null no-op. Defers to function exit if any un-retained
/// SSA value derived from `name` remains used after `(bb, ii)`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_scoped_custom_drop_local(
    f: &taut_mir::MirFunction,
    bb: &taut_mir::BasicBlock,
    ii: usize,
    name: &str,
    perceus_plan: &taut_mir::perceus::MirPerceusPlan,
    slot_regs: &BTreeMap<String, (String, KirScalar)>,
    local_ty_names: &BTreeMap<String, String>,
    val_local_origin: &BTreeMap<MirVal, String>,
    val_field_origin: &BTreeMap<MirVal, (MirVal, String)>,
    record_drop_graph: &RecordDropGraph,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    meta: Option<&crate::prep::KovaProgramMeta>,
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    needed_rec_drop_helpers: &mut BTreeSet<String>,
) {
    if !perceus_plan.is_managed(name) {
        return;
    }
    let Some((slot, KirScalar::Ptr)) = slot_regs.get(name) else {
        return;
    };
    let ltn = local_ty_names.get(name).map(String::as_str);
    if !crate::moving_enum::ty_has_custom_drop(ltn, meta) {
        return;
    }
    // Collect all SSA values directly loaded or field-projected from `name`.
    let mut derived: BTreeSet<MirVal> = BTreeSet::new();
    for (&v, ln) in val_local_origin {
        if ln == name {
            derived.insert(v);
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for (&v, (parent, _)) in val_field_origin {
            if derived.contains(parent) && derived.insert(v) {
                changed = true;
            }
        }
    }
    if !derived.is_empty() {
        // Check remaining instructions & terminator in `bb`, plus all blocks reachable from `bb`
        // without passing through a `StoreLocal { name, .. }`.
        let mut live_after = false;
        for inst in &bb.insts[ii + 1..] {
            crate::ssa_opt::visit_inst_uses(inst, |u| {
                if derived.contains(&u) {
                    live_after = true;
                }
            });
        }
        crate::ssa_opt::visit_term_uses(&bb.term, |u| {
            if derived.contains(&u) {
                live_after = true;
            }
        });
        if live_after {
            return;
        }
        let blk_map: BTreeMap<BlockId, &taut_mir::BasicBlock> =
            f.blocks.iter().map(|b| (b.id, b)).collect();
        let mut succ_stack: Vec<BlockId> = Vec::new();
        let push_term_succs = |t: &taut_mir::MirTerminator, st: &mut Vec<BlockId>| match t {
            taut_mir::MirTerminator::Jump { target, .. } => st.push(*target),
            taut_mir::MirTerminator::Branch {
                then_bb, else_bb, ..
            } => {
                st.push(*then_bb);
                st.push(*else_bb);
            }
            _ => {}
        };
        push_term_succs(&bb.term, &mut succ_stack);
        let mut seen: BTreeSet<BlockId> = BTreeSet::new();
        while let Some(nbid) = succ_stack.pop() {
            if !seen.insert(nbid) {
                continue;
            }
            let Some(nbb) = blk_map.get(&nbid) else {
                continue;
            };
            let mut overwritten = false;
            for inst in &nbb.insts {
                crate::ssa_opt::visit_inst_uses(inst, |u| {
                    if derived.contains(&u) {
                        live_after = true;
                    }
                });
                if live_after {
                    return;
                }
                if let taut_mir::MirInst::StoreLocal { name: sn, .. } = inst
                    && sn == name
                {
                    overwritten = true;
                    break;
                }
            }
            if !overwritten {
                crate::ssa_opt::visit_term_uses(&nbb.term, |u| {
                    if derived.contains(&u) {
                        live_after = true;
                    }
                });
                if live_after {
                    return;
                }
                push_term_succs(&nbb.term, &mut succ_stack);
            }
        }
    }

    let dlv = next_tmp("dlv");
    let dlz = next_tmp("dlz");
    let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", dlv, slot);
    super::emit_drop_rec_or_enum_reg(
        body_out,
        needed_rec_drop_helpers,
        record_drop_graph,
        layouts,
        unboxed_scalar_records,
        &dlv,
        ltn,
        false,
    );
    let _ = writeln!(
        body_out,
        "    {} = const.i64 0\n    store {}, {}, align 8",
        dlz, slot, dlz
    );
}
