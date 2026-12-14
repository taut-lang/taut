//! Aggregate, Record, Tuple & Enum Instruction Lowering (`taut-mir` -> Kova KIR v0.1).
//! Extracted from `lower.rs` (`H15`) to keep the core lowering orchestrator modular.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use taut_mir::{BasicBlock, MirFunction, MirInst, MirVal};

use super::analysis::MvsCowInfo;
use super::flat_enum::{PackedPodLayout, emit_packed_pod_field_load, packed_pod_for_rec};
use super::lower::KirEmitOptions;
use super::reclaim::FreeableEnumPlan;
use super::ssa_opt::{InlinePodPlan, is_unboxed_scalar_rec};
use super::types::*;
use super::validate::{
    emit_cow_rc_inc, emit_drop_exclusive_rec_cows, emit_ensure_unique_record,
    emit_mark_list_records_shared_if_needed, emit_mark_record_shared, emit_mark_record_slot_owned,
    is_cow_rc_ty,
    emit_mark_record_slot_owned_field, emit_promote_record_slot_to_local,
    record_cow_mask_from_meta,
};

pub(crate) struct AggregateEmitCtx<'a> {
    pub f: &'a MirFunction,
    pub bb: &'a BasicBlock,
    pub ii: usize,
    pub opts: &'a KirEmitOptions,
    pub uses_taut_rt: bool,
    pub layouts: &'a mut LayoutTables,
    pub val_tys: &'a BTreeMap<MirVal, KirScalar>,
    pub val_ty_names: &'a BTreeMap<MirVal, String>,
    pub emitted_tys: &'a mut BTreeMap<MirVal, KirScalar>,
    pub val_local_origin: &'a BTreeMap<MirVal, String>,
    pub val_live_local_copy: &'a BTreeSet<MirVal>,
    pub mvs_cow: &'a MvsCowInfo,
    pub agg_slots: &'a BTreeMap<MirVal, String>,
    pub local_alloc_recs: &'a BTreeSet<MirVal>,
    pub unique_local_records: &'a BTreeSet<String>,
    pub immutable_record_locals: &'a BTreeSet<String>,
    pub non_invariant_ptr_vals: &'a BTreeSet<MirVal>,
    pub tracked_borrow_locals: &'a BTreeSet<String>,
    pub unboxed_scalar_records: &'a BTreeSet<String>,
    pub flat_pod_enabled: &'a BTreeSet<String>,
    pub inline_pod_plan: &'a InlinePodPlan,
    pub borrowed_flat_loads: &'a BTreeSet<MirVal>,
    pub borrowed_flat_field_targets: &'a BTreeSet<MirVal>,
    pub packed_pod_layouts: &'a BTreeMap<String, PackedPodLayout>,
    pub freeable_tuple_loads: &'a BTreeSet<(taut_mir::BlockId, usize)>,
    pub dead_return_enum_allocs: &'a BTreeSet<MirVal>,
    pub field_store_reclaim_sites: &'a BTreeSet<MirVal>,
    pub freeable_enum_plan: &'a FreeableEnumPlan,
    pub enum_tag_blob_cache: &'a mut BTreeMap<i64, String>,
    pub data_blobs: &'a mut Vec<(String, Vec<u8>)>,
    pub extern_decls: &'a mut BTreeMap<String, String>,
    pub body_out: &'a mut String,
    pub next_tmp: &'a mut dyn FnMut(&str) -> String,
    pub split_counter: &'a mut usize,
    pub used_bcast: &'a mut bool,
}

pub(crate) fn emit_aggregate_inst(
    ctx: &mut AggregateEmitCtx<'_>,
    inst: &MirInst,
) -> Result<(), String> {
    match inst {
        MirInst::AllocTuple { dst, elems } => {
            let from_slot = ctx.agg_slots.contains_key(dst);
            let sname = if let Some(slot) = ctx.agg_slots.get(dst) {
                slot.clone()
            } else {
                ctx.extern_decls.insert(
                    "kova_taut_alloc_words".to_string(),
                    "extern fn @kova_taut_alloc_words(i64) -> (ptr<as0>) cc(c)".to_string(),
                );
                let nw = (ctx.next_tmp)("nw");
                let base = (ctx.next_tmp)("hagg");
                let _ = writeln!(ctx.body_out, "    {} = const.i64 {}", nw, elems.len().max(1));
                let _ = writeln!(
                    ctx.body_out,
                    "    {} = call.ptr<as0> @kova_taut_alloc_words({})",
                    base, nw
                );
                base
            };
            for (ei, ev) in elems.iter().enumerate() {
                let off = (ctx.next_tmp)("toff");
                let ptr = (ctx.next_tmp)("tptr");
                let ety = ctx.val_tys.get(ev).copied().unwrap_or(KirScalar::I64);
                if ctx.uses_taut_rt && ety == KirScalar::Ptr {
                    let etn = ctx.val_ty_names.get(ev).map(String::as_str);
                    if ctx.val_live_local_copy.contains(ev)
                        || ctx.mvs_cow.val_borrowed_extract.contains(ev)
                    {
                        emit_cow_rc_inc(
                            ctx.body_out,
                            ctx.extern_decls,
                            &reg_name(*ev),
                            etn,
                            ctx.flat_pod_enabled,
                            ctx.opts.meta.as_ref(),
                        );
                    }
                    if !ctx.borrowed_flat_loads.contains(ev)
                        && !ctx.inline_pod_plan.inline_alloc_fields.contains_key(ev)
                    {
                        emit_mark_record_shared(
                            ctx.body_out,
                            ctx.extern_decls,
                            &reg_name(*ev),
                            etn,
                            ctx.layouts,
                            ctx.unboxed_scalar_records,
                            ctx.uses_taut_rt,
                        );
                    }
                }
                let _ = writeln!(ctx.body_out, "    {} = const.i64 {}", off, ei * 8);
                let _ = writeln!(
                    ctx.body_out,
                    "    {} = ptr_add.ptr<as0> {}, {}",
                    ptr, sname, off
                );
                let _ = writeln!(
                    ctx.body_out,
                    "    store {}, {}, align {}",
                    ptr,
                    reg_name(*ev),
                    ety.align()
                );
            }
            if !from_slot {
                let _ = writeln!(
                    ctx.body_out,
                    "    {} = freeze.ptr<as0> {}",
                    reg_name(*dst),
                    sname
                );
            }
            ctx.emitted_tys.insert(*dst, KirScalar::Ptr);
        }
        MirInst::TupleLoad {
            dst, target, index, ..
        } => {
            let dty = ctx.val_tys.get(dst).copied().unwrap_or(KirScalar::I64);
            let treg = coerce_reg(
                ctx.body_out,
                &mut |p| (ctx.next_tmp)(p),
                ctx.used_bcast,
                reg_name(*target),
                ctx.emitted_tys.get(target).copied().unwrap_or(KirScalar::Ptr),
                KirScalar::Ptr,
            );
            let off = (ctx.next_tmp)("toff");
            let ptr = (ctx.next_tmp)("tptr");
            let _ = writeln!(ctx.body_out, "    {} = const.i64 {}", off, index * 8);
            let _ = writeln!(
                ctx.body_out,
                "    {} = ptr_add.ptr<as0> {}, {}",
                ptr, treg, off
            );
            let _ = writeln!(
                ctx.body_out,
                "    {} = load.{} {}, align {}",
                reg_name(*dst),
                dty.kir_name(),
                ptr,
                dty.align()
            );
            if ctx.uses_taut_rt && ctx.freeable_tuple_loads.contains(&(ctx.bb.id, ctx.ii)) {
                ctx.extern_decls.insert(
                    "kova_taut_free_words".to_string(),
                    "extern fn @kova_taut_free_words(ptr<as0>) -> () cc(c)".to_string(),
                );
                let _ = writeln!(ctx.body_out, "    call.void @kova_taut_free_words({})", treg);
            }
            ctx.emitted_tys.insert(*dst, dty);
        }
        MirInst::AllocRecord {
            dst,
            record,
            fields,
            ..
        } => {
            if is_unboxed_scalar_rec(record, ctx.unboxed_scalar_records) {
                let fv = fields[0].1;
                let fty = ctx.emitted_tys.get(&fv).copied().unwrap_or(KirScalar::I64);
                let co = coerce_reg(
                    ctx.body_out,
                    &mut |p| (ctx.next_tmp)(p),
                    ctx.used_bcast,
                    reg_name(fv),
                    fty,
                    KirScalar::I64,
                );
                let _ = writeln!(ctx.body_out, "    {} = freeze.i64 {}", reg_name(*dst), co);
                ctx.emitted_tys.insert(*dst, KirScalar::I64);
            } else if ctx.inline_pod_plan.inline_alloc_fields.contains_key(dst) {
                // Zero-slot inline flat-POD record: fields stay in registers until
                // directly written by `push` or uniquely owned `StoreIndex`!
                ctx.emitted_tys.insert(*dst, KirScalar::Ptr);
            } else {
                let from_slot = ctx.agg_slots.contains_key(dst);
                let sname = if let Some(slot) = ctx.agg_slots.get(dst) {
                    if ctx.uses_taut_rt {
                        // Reset pre-header uniqueness flag on slot reuse (5 = unique | stack_slot).
                        let rm8 = (ctx.next_tmp)("rm8");
                        let rhp = (ctx.next_tmp)("rhp");
                        let rc1 = (ctx.next_tmp)("rc1");
                        let _ = writeln!(ctx.body_out, "    {} = const.i64 -8", rm8);
                        let _ = writeln!(
                            ctx.body_out,
                            "    {} = ptr_add.ptr<as0> {}, {}",
                            rhp, slot, rm8
                        );
                        let _ = writeln!(ctx.body_out, "    {} = const.i64 5", rc1);
                        let _ = writeln!(ctx.body_out, "    store {}, {}, align 8", rhp, rc1);
                    }
                    slot.clone()
                } else {
                    ctx.extern_decls.insert(
                        "kova_taut_alloc_words".to_string(),
                        "extern fn @kova_taut_alloc_words(i64) -> (ptr<as0>) cc(c)".to_string(),
                    );
                    let nwords = ctx.layouts.record_word_count(record, fields);
                    let nw = (ctx.next_tmp)("nw");
                    let base = (ctx.next_tmp)("hagg");
                    let _ = writeln!(ctx.body_out, "    {} = const.i64 {}", nw, nwords);
                    let _ = writeln!(
                        ctx.body_out,
                        "    {} = call.ptr<as0> @kova_taut_alloc_words({})",
                        base, nw
                    );
                    base
                };
                for (fname, fv) in fields {
                    let slot = ctx.layouts.field_slot_for(Some(record), fname);
                    let off = (ctx.next_tmp)("foff");
                    let ptr = (ctx.next_tmp)("fptr");
                    let fty = ctx.val_tys.get(fv).copied().unwrap_or(KirScalar::I64);
                    if ctx.uses_taut_rt && fty == KirScalar::Ptr {
                        let ftn = ctx.val_ty_names.get(fv).map(String::as_str);
                        let is_aliased = ctx.val_live_local_copy.contains(fv)
                            || ctx.mvs_cow.val_borrowed_extract.contains(fv);
                        if is_aliased {
                            emit_cow_rc_inc(
                                ctx.body_out,
                                ctx.extern_decls,
                                &reg_name(*fv),
                                ftn,
                                ctx.flat_pod_enabled,
                                ctx.opts.meta.as_ref(),
                            );
                        }
                        if !ctx.borrowed_flat_loads.contains(fv)
                            && !ctx.inline_pod_plan.inline_alloc_fields.contains_key(fv)
                        {
                            if is_aliased {
                                emit_mark_record_shared(
                                    ctx.body_out,
                                    ctx.extern_decls,
                                    &reg_name(*fv),
                                    ftn,
                                    ctx.layouts,
                                    ctx.unboxed_scalar_records,
                                    ctx.uses_taut_rt,
                                );
                            } else {
                                emit_mark_record_slot_owned(
                                    ctx.body_out,
                                    ctx.extern_decls,
                                    &mut |p| (ctx.next_tmp)(p),
                                    &reg_name(*fv),
                                    ftn,
                                    ctx.layouts,
                                    ctx.unboxed_scalar_records,
                                    ctx.flat_pod_enabled,
                                    ctx.opts.meta.as_ref(),
                                    ctx.uses_taut_rt,
                                );
                            }
                        }
                    }
                    let _ = writeln!(ctx.body_out, "    {} = const.i64 {}", off, slot * 8);
                    let _ = writeln!(
                        ctx.body_out,
                        "    {} = ptr_add.ptr<as0> {}, {}",
                        ptr, sname, off
                    );
                    let _ = writeln!(
                        ctx.body_out,
                        "    store {}, {}, align {}",
                        ptr,
                        reg_name(*fv),
                        fty.align()
                    );
                }
                if !from_slot {
                    let _ = writeln!(
                        ctx.body_out,
                        "    {} = freeze.ptr<as0> {}",
                        reg_name(*dst),
                        sname
                    );
                }
                ctx.emitted_tys.insert(*dst, KirScalar::Ptr);
            }
        }
        MirInst::FieldLoad {
            dst, target, field, ..
        } => {
            if ctx.inline_pod_plan.dead_field_loads.contains(dst) {
                ctx.emitted_tys
                    .insert(*dst, ctx.val_tys.get(dst).copied().unwrap_or(KirScalar::I64));
            } else {
                let rec_tn = ctx.val_ty_names.get(target).map(|s| s.as_str());
                if rec_tn.is_some_and(|tn| is_unboxed_scalar_rec(tn, ctx.unboxed_scalar_records)) {
                    let treg = coerce_reg(
                        ctx.body_out,
                        &mut |p| (ctx.next_tmp)(p),
                        ctx.used_bcast,
                        reg_name(*target),
                        ctx.emitted_tys.get(target).copied().unwrap_or(KirScalar::I64),
                        KirScalar::I64,
                    );
                    let _ = writeln!(ctx.body_out, "    {} = freeze.i64 {}", reg_name(*dst), treg);
                    ctx.emitted_tys.insert(*dst, KirScalar::I64);
                } else {
                    let slot = ctx.layouts.field_slot_checked(&ctx.f.name, rec_tn, field)?;
                    let dty = ctx.val_tys.get(dst).copied().unwrap_or(KirScalar::I64);
                    let treg = coerce_reg(
                        ctx.body_out,
                        &mut |p| (ctx.next_tmp)(p),
                        ctx.used_bcast,
                        reg_name(*target),
                        ctx.emitted_tys.get(target).copied().unwrap_or(KirScalar::Ptr),
                        KirScalar::Ptr,
                    );
                    if ctx.borrowed_flat_field_targets.contains(target)
                        && let Some(pk) = packed_pod_for_rec(rec_tn, ctx.packed_pod_layouts)
                        && slot < pk.fields.len()
                    {
                        emit_packed_pod_field_load(
                            ctx.body_out,
                            &mut |p| (ctx.next_tmp)(p),
                            &treg,
                            slot,
                            *dst,
                            dty,
                            pk,
                        );
                    } else if ctx.uses_taut_rt
                        && dty == KirScalar::Ptr
                        && let Some(ancs) = ctx.mvs_cow.kova_move_out_loads.get(dst)
                    {
                        let off = (ctx.next_tmp)("foff");
                        let ptr = (ctx.next_tmp)("fptr");
                        let _ = writeln!(ctx.body_out, "    {} = const.i64 {}", off, slot * 8);
                        let _ = writeln!(
                            ctx.body_out,
                            "    {} = ptr_add.ptr<as0> {}, {}",
                            ptr, treg, off
                        );
                        let _ = writeln!(
                            ctx.body_out,
                            "    {} = load.ptr<as0> {}, align 8",
                            reg_name(*dst),
                            ptr
                        );
                        let field_tn = ctx
                            .layouts
                            .field_type_name(rec_tn, field)
                            .or_else(|| ctx.val_ty_names.get(dst).cloned());
                        let is_cow = is_cow_rc_ty(
                            field_tn.as_deref(),
                            ctx.flat_pod_enabled,
                            ctx.opts.meta.as_ref(),
                        );
                        let is_rec = !is_cow
                            && ctx
                                .layouts
                                .is_known_heap_record(field_tn.as_deref(), ctx.unboxed_scalar_records);
                        let mut chain: Vec<MirVal> = ancs.clone();
                        chain.push(*target);
                        if is_rec {
                            chain.push(*dst);
                        }
                        let all_u = super::record_cow::emit_ancestors_unique_i1(
                            ctx.body_out,
                            ctx.extern_decls,
                            &mut |p| (ctx.next_tmp)(p),
                            &chain,
                            ctx.val_ty_names,
                            ctx.layouts,
                            ctx.unboxed_scalar_records,
                        );
                        let sid = *ctx.split_counter;
                        *ctx.split_counter += 1;
                        let u_lbl = format!("mo_uniq_{}_{}", ctx.bb.id.0, sid);
                        let s_lbl = format!("mo_sh_{}_{}", ctx.bb.id.0, sid);
                        let d_lbl = format!("mo_done_{}_{}", ctx.bb.id.0, sid);
                        let _ = writeln!(
                            ctx.body_out,
                            "    br {}, {}(), {}()",
                            all_u, u_lbl, s_lbl
                        );
                        let _ = writeln!(ctx.body_out, "{}():", u_lbl);
                        let moz = (ctx.next_tmp)("moz");
                        let _ = writeln!(ctx.body_out, "    {} = const.i64 0", moz);
                        let _ = writeln!(ctx.body_out, "    store {}, {}, align 8", ptr, moz);
                        if is_rec {
                            ctx.extern_decls.insert(
                                "kova_taut_promote_rec_to_local".to_string(),
                                "extern fn @kova_taut_promote_rec_to_local(ptr<as0>) -> () cc(c)"
                                    .to_string(),
                            );
                            let _ = writeln!(
                                ctx.body_out,
                                "    call.void @kova_taut_promote_rec_to_local({})",
                                reg_name(*dst)
                            );
                        }
                        let _ = writeln!(ctx.body_out, "    jmp {}()", d_lbl);
                        let _ = writeln!(ctx.body_out, "{}():", s_lbl);
                        if !ancs.is_empty() {
                            ctx.extern_decls.insert(
                                "kova_taut_mark_rec_shared_if_slot_owned".to_string(),
                                "extern fn @kova_taut_mark_rec_shared_if_slot_owned(ptr<as0>) -> () cc(c)"
                                    .to_string(),
                            );
                            let _ = writeln!(
                                ctx.body_out,
                                "    call.void @kova_taut_mark_rec_shared_if_slot_owned({})",
                                treg
                            );
                        }
                        if is_cow {
                            emit_cow_rc_inc(
                                ctx.body_out,
                                ctx.extern_decls,
                                &reg_name(*dst),
                                field_tn.as_deref(),
                                ctx.flat_pod_enabled,
                                ctx.opts.meta.as_ref(),
                            );
                        } else if is_rec {
                            emit_mark_record_shared(
                                ctx.body_out,
                                ctx.extern_decls,
                                &reg_name(*dst),
                                field_tn.as_deref(),
                                ctx.layouts,
                                ctx.unboxed_scalar_records,
                                ctx.uses_taut_rt,
                            );
                        }
                        let _ = writeln!(ctx.body_out, "    jmp {}()", d_lbl);
                        let _ = writeln!(ctx.body_out, "{}():", d_lbl);
                    } else {
                        let is_inv_field = !ctx.non_invariant_ptr_vals.contains(target)
                            && ctx
                                .val_local_origin
                                .get(target)
                                .is_some_and(|ln| ctx.immutable_record_locals.contains(ln));
                        let off = (ctx.next_tmp)("foff");
                        let ptr = (ctx.next_tmp)("fptr");
                        let _ = writeln!(ctx.body_out, "    {} = const.i64 {}", off, slot * 8);
                        let _ = writeln!(
                            ctx.body_out,
                            "    {} = ptr_add.ptr<as0> {}, {}",
                            ptr, treg, off
                        );
                        let _ = writeln!(
                            ctx.body_out,
                            "    {} = load{}.{} {}, align {}",
                            reg_name(*dst),
                            if is_inv_field { ".invariant" } else { "" },
                            dty.kir_name(),
                            ptr,
                            dty.align()
                        );
                    }
                    ctx.emitted_tys.insert(*dst, dty);
                }
            }
        }
        MirInst::FieldStore {
            dst,
            target,
            field,
            val,
        } => {
            let rec_tn = ctx.val_ty_names.get(target).map(|s| s.as_str());
            if rec_tn.is_some_and(|tn| is_unboxed_scalar_rec(tn, ctx.unboxed_scalar_records)) {
                let vty = ctx.emitted_tys.get(val).copied().unwrap_or(KirScalar::I64);
                let co = coerce_reg(
                    ctx.body_out,
                    &mut |p| (ctx.next_tmp)(p),
                    ctx.used_bcast,
                    reg_name(*val),
                    vty,
                    KirScalar::I64,
                );
                let _ = writeln!(ctx.body_out, "    {} = freeze.i64 {}", reg_name(*dst), co);
                ctx.emitted_tys.insert(*dst, KirScalar::I64);
            } else {
                let slot = ctx.layouts.field_slot_checked(&ctx.f.name, rec_tn, field)?;
                let vty = ctx.emitted_tys.get(val).copied().unwrap_or(KirScalar::I64);
                let treg = coerce_reg(
                    ctx.body_out,
                    &mut |p| (ctx.next_tmp)(p),
                    ctx.used_bcast,
                    reg_name(*target),
                    ctx.emitted_tys.get(target).copied().unwrap_or(KirScalar::Ptr),
                    KirScalar::Ptr,
                );
                let orig_treg = treg.clone();
                let is_unique_in_place = ctx.local_alloc_recs.contains(target)
                    || ctx
                        .val_local_origin
                        .get(target)
                        .is_some_and(|ln| ctx.unique_local_records.contains(ln));
                let base_reg = if is_unique_in_place {
                    treg
                } else {
                    let (nwords, field_tys) = ctx
                        .layouts
                        .record_layout_for_clone(rec_tn, Some(field))
                        .ok_or_else(|| {
                            format!(
                                "Kova backend: cannot determine exact record layout for MVS FieldStore `.{}` in `{}` (inferred receiver `{:?}`)",
                                field, ctx.f.name, rec_tn
                            )
                        })?;
                    let rel_tb = !ctx.val_live_local_copy.contains(target)
                        && ctx
                            .val_local_origin
                            .get(target)
                            .is_some_and(|ln| ctx.tracked_borrow_locals.contains(ln));
                    emit_ensure_unique_record(
                        ctx.body_out,
                        ctx.extern_decls,
                        &mut |p| (ctx.next_tmp)(p),
                        ctx.split_counter,
                        ctx.bb.id.0,
                        &treg,
                        nwords,
                        &field_tys,
                        Some(slot),
                        None,
                        rel_tb,
                        ctx.layouts,
                        ctx.unboxed_scalar_records,
                        ctx.flat_pod_enabled,
                        ctx.opts.meta.as_ref(),
                        ctx.uses_taut_rt,
                    )
                };
                let off = (ctx.next_tmp)("foff");
                let ptr = (ctx.next_tmp)("fptr");
                let _ = writeln!(ctx.body_out, "    {} = const.i64 {}", off, slot * 8);
                let _ = writeln!(
                    ctx.body_out,
                    "    {} = ptr_add.ptr<as0> {}, {}",
                    ptr, base_reg, off
                );
                if ctx.uses_taut_rt && vty == KirScalar::Ptr {
                    let vtn = ctx.val_ty_names.get(val).map(String::as_str);
                    let is_rmw = ctx
                        .val_local_origin
                        .get(val)
                        .is_some_and(|s| s.starts_with("__mir_rmw_"));
                    let is_aliased = !is_rmw
                        && (ctx.val_live_local_copy.contains(val)
                            || ctx.mvs_cow.val_borrowed_extract.contains(val));
                    if is_aliased {
                        emit_cow_rc_inc(
                            ctx.body_out,
                            ctx.extern_decls,
                            &reg_name(*val),
                            vtn,
                            ctx.flat_pod_enabled,
                            ctx.opts.meta.as_ref(),
                        );
                    }
                    if !ctx.borrowed_flat_loads.contains(val)
                        && !ctx.inline_pod_plan.inline_alloc_fields.contains_key(val)
                    {
                        if is_aliased || is_rmw {
                            emit_mark_record_shared(
                                ctx.body_out,
                                ctx.extern_decls,
                                &reg_name(*val),
                                vtn,
                                ctx.layouts,
                                ctx.unboxed_scalar_records,
                                ctx.uses_taut_rt,
                            );
                        } else {
                            emit_mark_record_slot_owned_field(
                                ctx.body_out,
                                ctx.extern_decls,
                                &mut |p| (ctx.next_tmp)(p),
                                &orig_treg,
                                &base_reg,
                                &ptr,
                                &reg_name(*val),
                                vtn,
                                ctx.layouts,
                                ctx.unboxed_scalar_records,
                                ctx.flat_pod_enabled,
                                ctx.opts.meta.as_ref(),
                                ctx.uses_taut_rt,
                            );
                        }
                    }
                }
                if ctx.uses_taut_rt && ctx.field_store_reclaim_sites.contains(dst) {
                    ctx.extern_decls.insert(
                        "kova_taut_rc_dec_if_rec_unique".to_string(),
                        "extern fn @kova_taut_rc_dec_if_rec_unique(ptr<as0>, ptr<as0>, ptr<as0>) -> () cc(c)".to_string(),
                    );
                    let oldf = (ctx.next_tmp)("oldf");
                    let _ = writeln!(ctx.body_out, "    {} = load.ptr<as0> {}, align 8", oldf, ptr);
                    let _ = writeln!(
                        ctx.body_out,
                        "    call.void @kova_taut_rc_dec_if_rec_unique({}, {}, {})",
                        orig_treg,
                        oldf,
                        reg_name(*val)
                    );
                } else if ctx.uses_taut_rt
                    && vty == KirScalar::Ptr
                    && ctx
                        .mvs_cow
                        .safe_cow_overwrite_sites
                        .contains(&(ctx.bb.id, ctx.ii))
                {
                    let field_tn = ctx
                        .layouts
                        .field_type_name(rec_tn, field)
                        .or_else(|| ctx.val_ty_names.get(val).cloned());
                    if let Some(mask) = record_cow_mask_from_meta(
                        field_tn.as_deref(),
                        ctx.flat_pod_enabled,
                        ctx.opts.meta.as_ref(),
                    ) {
                        emit_drop_exclusive_rec_cows(
                            ctx.body_out,
                            ctx.extern_decls,
                            &mut |p| (ctx.next_tmp)(p),
                            Some(&orig_treg),
                            &ptr,
                            &reg_name(*val),
                            mask,
                        );
                    }
                }
                let _ = writeln!(
                    ctx.body_out,
                    "    store {}, {}, align {}",
                    ptr,
                    reg_name(*val),
                    vty.align()
                );
                let _ = writeln!(
                    ctx.body_out,
                    "    {} = freeze.ptr<as0> {}",
                    reg_name(*dst),
                    base_reg
                );
                ctx.emitted_tys.insert(*dst, KirScalar::Ptr);
            }
        }
        MirInst::AllocEnum {
            dst,
            variant,
            fields,
            ..
        } => {
            let tag = ctx.layouts.tag_for(variant);
            if ctx.uses_taut_rt
                && (fields.is_empty() || ctx.dead_return_enum_allocs.contains(dst))
            {
                let use_tag = if ctx.dead_return_enum_allocs.contains(dst) {
                    0
                } else {
                    tag
                };
                // Zero-allocation immutable static `.rodata` singleton with an 8-byte
                // zero pre-header (`ptr[-8] == 0`) so `kova_taut_free_words` / flat-shell
                // drops safely ignore fieldless singletons on any path!
                let sym = if let Some(existing) = ctx.enum_tag_blob_cache.get(&use_tag) {
                    existing.clone()
                } else {
                    let name = format!("__kova_enum_tag_{}", use_tag);
                    let mut blob = Vec::with_capacity(16);
                    blob.extend_from_slice(&0i64.to_le_bytes());
                    blob.extend_from_slice(&use_tag.to_le_bytes());
                    ctx.data_blobs.push((name.clone(), blob));
                    ctx.enum_tag_blob_cache.insert(use_tag, name.clone());
                    name
                };
                let raw_s = (ctx.next_tmp)("etraw");
                let c8 = (ctx.next_tmp)("et8");
                let _ = writeln!(ctx.body_out, "    {} = sym_addr.ptr<as0> @{}", raw_s, sym);
                let _ = writeln!(ctx.body_out, "    {} = const.i64 8", c8);
                let _ = writeln!(
                    ctx.body_out,
                    "    {} = ptr_add.ptr<as0> {}, {}",
                    reg_name(*dst),
                    raw_s,
                    c8
                );
                ctx.emitted_tys.insert(*dst, KirScalar::Ptr);
            } else {
                let from_slot = ctx.agg_slots.contains_key(dst);
                let sname = if let Some(slot) = ctx.agg_slots.get(dst) {
                    slot.clone()
                } else {
                    ctx.extern_decls.insert(
                        "kova_taut_alloc_words".to_string(),
                        "extern fn @kova_taut_alloc_words(i64) -> (ptr<as0>) cc(c)".to_string(),
                    );
                    let nw = (ctx.next_tmp)("nw");
                    let base = (ctx.next_tmp)("hagg");
                    let _ = writeln!(ctx.body_out, "    {} = const.i64 {}", nw, fields.len() + 1);
                    let _ = writeln!(
                        ctx.body_out,
                        "    {} = call.ptr<as0> @kova_taut_alloc_words({})",
                        base, nw
                    );
                    base
                };
                let tag_reg = (ctx.next_tmp)("etag");
                let _ = writeln!(ctx.body_out, "    {} = const.i64 {}", tag_reg, tag);
                let _ = writeln!(ctx.body_out, "    store {}, {}, align 8", sname, tag_reg);
                for (ei, ev) in fields.iter().enumerate() {
                    let off = (ctx.next_tmp)("eoff");
                    let ptr = (ctx.next_tmp)("eptr");
                    let ety = ctx.val_tys.get(ev).copied().unwrap_or(KirScalar::I64);
                    if ctx.uses_taut_rt && ety == KirScalar::Ptr {
                        let etn = ctx.val_ty_names.get(ev).map(String::as_str);
                        let is_aliased = ctx.val_live_local_copy.contains(ev)
                            || ctx.mvs_cow.val_borrowed_extract.contains(ev);
                        if is_aliased {
                            emit_cow_rc_inc(
                                ctx.body_out,
                                ctx.extern_decls,
                                &reg_name(*ev),
                                etn,
                                ctx.flat_pod_enabled,
                                ctx.opts.meta.as_ref(),
                            );
                        } else {
                            emit_mark_list_records_shared_if_needed(
                                ctx.body_out,
                                ctx.extern_decls,
                                &reg_name(*ev),
                                etn,
                                ctx.flat_pod_enabled,
                                ctx.opts.meta.as_ref(),
                            );
                        }
                        if !ctx.borrowed_flat_loads.contains(ev)
                            && !ctx.inline_pod_plan.inline_alloc_fields.contains_key(ev)
                        {
                            if is_aliased {
                                emit_mark_record_shared(
                                    ctx.body_out,
                                    ctx.extern_decls,
                                    &reg_name(*ev),
                                    etn,
                                    ctx.layouts,
                                    ctx.unboxed_scalar_records,
                                    ctx.uses_taut_rt,
                                );
                            } else {
                                emit_mark_record_slot_owned(
                                    ctx.body_out,
                                    ctx.extern_decls,
                                    &mut |p| (ctx.next_tmp)(p),
                                    &reg_name(*ev),
                                    etn,
                                    ctx.layouts,
                                    ctx.unboxed_scalar_records,
                                    ctx.flat_pod_enabled,
                                    ctx.opts.meta.as_ref(),
                                    ctx.uses_taut_rt,
                                );
                            }
                        }
                    }
                    let _ = writeln!(ctx.body_out, "    {} = const.i64 {}", off, (ei + 1) * 8);
                    let _ = writeln!(
                        ctx.body_out,
                        "    {} = ptr_add.ptr<as0> {}, {}",
                        ptr, sname, off
                    );
                    let _ = writeln!(
                        ctx.body_out,
                        "    store {}, {}, align {}",
                        ptr,
                        reg_name(*ev),
                        ety.align()
                    );
                }
                if !from_slot {
                    let _ = writeln!(
                        ctx.body_out,
                        "    {} = freeze.ptr<as0> {}",
                        reg_name(*dst),
                        sname
                    );
                }
                ctx.emitted_tys.insert(*dst, KirScalar::Ptr);
            }
        }
        MirInst::EnumTagEq {
            dst,
            target,
            variant,
        } => {
            let tag = ctx.layouts.tag_for(variant);
            let treg = coerce_reg(
                ctx.body_out,
                &mut |p| (ctx.next_tmp)(p),
                ctx.used_bcast,
                reg_name(*target),
                ctx.emitted_tys.get(target).copied().unwrap_or(KirScalar::Ptr),
                KirScalar::Ptr,
            );
            let loaded = (ctx.next_tmp)("ltag");
            let want = (ctx.next_tmp)("wtag");
            let inv_flag = if ctx.agg_slots.contains_key(target)
                || ctx.non_invariant_ptr_vals.contains(target)
            {
                ""
            } else {
                ".invariant"
            };
            let _ = writeln!(
                ctx.body_out,
                "    {} = load{}.i64 {}, align 8",
                loaded, inv_flag, treg
            );
            let _ = writeln!(ctx.body_out, "    {} = const.i64 {}", want, tag);
            let _ = writeln!(
                ctx.body_out,
                "    {} = icmp.eq.i1 {}, {}",
                reg_name(*dst),
                loaded,
                want
            );
            if ctx.uses_taut_rt
                && !ctx.agg_slots.contains_key(target)
                && ctx
                    .freeable_enum_plan
                    .after_tag_eq
                    .contains(&(ctx.bb.id, ctx.ii))
            {
                ctx.extern_decls.insert(
                    "kova_taut_free_words".to_string(),
                    "extern fn @kova_taut_free_words(ptr<as0>) -> () cc(c)".to_string(),
                );
                let _ = writeln!(ctx.body_out, "    call.void @kova_taut_free_words({})", treg);
            }
            ctx.emitted_tys.insert(*dst, KirScalar::I1);
        }
        MirInst::EnumFieldLoad {
            dst, target, index, ..
        } => {
            let dty = ctx.val_tys.get(dst).copied().unwrap_or(KirScalar::I64);
            let treg = coerce_reg(
                ctx.body_out,
                &mut |p| (ctx.next_tmp)(p),
                ctx.used_bcast,
                reg_name(*target),
                ctx.emitted_tys.get(target).copied().unwrap_or(KirScalar::Ptr),
                KirScalar::Ptr,
            );
            let off = (ctx.next_tmp)("eoff");
            let ptr = (ctx.next_tmp)("eptr");
            let inv_flag = if ctx.agg_slots.contains_key(target)
                || ctx.non_invariant_ptr_vals.contains(target)
            {
                ""
            } else {
                ".invariant"
            };
            let _ = writeln!(ctx.body_out, "    {} = const.i64 {}", off, (index + 1) * 8);
            let _ = writeln!(
                ctx.body_out,
                "    {} = ptr_add.ptr<as0> {}, {}",
                ptr, treg, off
            );
            let _ = writeln!(
                ctx.body_out,
                "    {} = load{}.{} {}, align {}",
                reg_name(*dst),
                inv_flag,
                dty.kir_name(),
                ptr,
                dty.align()
            );
            if ctx.uses_taut_rt
                && dty == KirScalar::Ptr
                && ctx.mvs_cow.moving_enum_unwraps.contains(dst)
            {
                let dtn = ctx.val_ty_names.get(dst).map(String::as_str);
                emit_promote_record_slot_to_local(
                    ctx.body_out,
                    ctx.extern_decls,
                    &reg_name(*dst),
                    dtn,
                    ctx.layouts,
                    ctx.unboxed_scalar_records,
                    ctx.flat_pod_enabled,
                    ctx.opts.meta.as_ref(),
                    ctx.uses_taut_rt,
                );
            }
            if ctx.uses_taut_rt
                && !ctx.agg_slots.contains_key(target)
                && ctx
                    .freeable_enum_plan
                    .after_field_load
                    .contains(&(ctx.bb.id, ctx.ii))
            {
                ctx.extern_decls.insert(
                    "kova_taut_free_words".to_string(),
                    "extern fn @kova_taut_free_words(ptr<as0>) -> () cc(c)".to_string(),
                );
                let _ = writeln!(ctx.body_out, "    call.void @kova_taut_free_words({})", treg);
            }
            ctx.emitted_tys.insert(*dst, dty);
        }
        _ => unreachable!("emit_aggregate_inst only handles tuple/record/enum ops"),
    }
    Ok(())
}
