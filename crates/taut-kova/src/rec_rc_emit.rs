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
