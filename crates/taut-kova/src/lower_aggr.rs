//! Aggregate, Record, Tuple & Enum Instruction Lowering (`taut-mir` -> Kova KIR v0.1).
//! Extracted from `lower.rs` (`H15`) to keep the core lowering orchestrator modular.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use taut_mir::{BasicBlock, MirFunction, MirInst, MirVal};

use super::analysis::MvsCowInfo;
use super::drop_ir::RecordDropGraph;
use super::flat_enum::{PackedPodLayout, emit_packed_pod_field_load, packed_pod_for_rec};
use super::lower::KirEmitOptions;
use super::rec_rc::{RecRcPlan, emit_drop_rec_or_enum_reg, is_rc_rec_or_enum_ty};
use super::reclaim::FreeableEnumPlan;
use super::record_cow::emit_rec_rc_inc;
use super::ssa_opt::{InlinePodPlan, is_unboxed_scalar_rec};
use super::types::*;
use super::validate::{emit_cow_rc_inc, emit_ensure_unique_record, is_cow_rc_ty};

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
    pub freeable_tuple_loads: &'a BTreeMap<(taut_mir::BlockId, usize), BTreeSet<usize>>,
    pub dead_return_enum_allocs: &'a BTreeSet<MirVal>,
    pub field_store_reclaim_sites: &'a BTreeSet<MirVal>,
    pub freeable_enum_plan: &'a FreeableEnumPlan,
    pub record_drop_graph: &'a RecordDropGraph,
    pub rec_rc: &'a RecRcPlan,
    pub enum_descs: &'a BTreeMap<String, super::rc_cleanup::EnumDropDescriptor>,
    pub needed_rec_drop_helpers: &'a mut BTreeSet<String>,
    pub needed_cow_clone_helpers: &'a mut BTreeMap<String, super::record_cow::CowCloneHelperSpec>,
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
                if ctx.uses_taut_rt {
                    // Reset pre-header stack flag on slot reuse (-2 = stack agg_slot).
                    let rm8 = (ctx.next_tmp)("tm8");
                    let rhp = (ctx.next_tmp)("thp");
                    let rc1 = (ctx.next_tmp)("tc1");
                    let _ = writeln!(ctx.body_out, "    {} = const.i64 -8", rm8);
                    let _ = writeln!(
                        ctx.body_out,
                        "    {} = ptr_add.ptr<as0> {}, {}",
                        rhp, slot, rm8
                    );
                    let _ = writeln!(ctx.body_out, "    {} = const.i64 -2", rc1);
                    let _ = writeln!(ctx.body_out, "    store {}, {}, align 8", rhp, rc1);
                }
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
                    }
                    if !ctx.borrowed_flat_loads.contains(ev)
                        && !ctx.inline_pod_plan.inline_alloc_fields.contains_key(ev)
                        && !ctx.rec_rc.is_owned_move(ev)
                    {
                        emit_rec_rc_inc(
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
            if ctx.uses_taut_rt
                && dty == KirScalar::Ptr
                && ctx.mvs_cow.moving_tuple_unwraps.contains(dst)
            {
                let dtn = ctx.val_ty_names.get(dst).map(String::as_str);
                let is_cow = is_cow_rc_ty(dtn, ctx.flat_pod_enabled, ctx.opts.meta.as_ref());
                let tm8 = (ctx.next_tmp)("tm8");
                let thp = (ctx.next_tmp)("thp");
                let th = (ctx.next_tmp)("th");
                let tc1 = (ctx.next_tmp)("tc1");
                let tcm2 = (ctx.next_tmp)("tcm2");
                let tu1 = (ctx.next_tmp)("tu1");
                let tu2 = (ctx.next_tmp)("tu2");
                let tu = (ctx.next_tmp)("tu");
                let _ = writeln!(ctx.body_out, "    {} = const.i64 -8", tm8);
                let _ = writeln!(
                    ctx.body_out,
                    "    {} = ptr_add.ptr<as0> {}, {}",
                    thp, treg, tm8
                );
                let _ = writeln!(ctx.body_out, "    {} = load.i64 {}, align 8", th, thp);
                let _ = writeln!(ctx.body_out, "    {} = const.i64 1", tc1);
                let _ = writeln!(ctx.body_out, "    {} = icmp.eq.i1 {}, {}", tu1, th, tc1);
                let _ = writeln!(ctx.body_out, "    {} = const.i64 -2", tcm2);
                let _ = writeln!(ctx.body_out, "    {} = icmp.eq.i1 {}, {}", tu2, th, tcm2);
                let _ = writeln!(ctx.body_out, "    {} = or.i1 {}, {}", tu, tu1, tu2);
                let sid = *ctx.split_counter;
                *ctx.split_counter += 1;
                let u_lbl = format!("tmo_uniq_{}_{}", ctx.bb.id.0, sid);
                let s_lbl = format!("tmo_sh_{}_{}", ctx.bb.id.0, sid);
                let d_lbl = format!("tmo_done_{}_{}", ctx.bb.id.0, sid);
                let _ = writeln!(ctx.body_out, "    br {}, {}(), {}()", tu, u_lbl, s_lbl);
                let _ = writeln!(ctx.body_out, "{}():", u_lbl);
                let tmoz = (ctx.next_tmp)("tmoz");
                let _ = writeln!(ctx.body_out, "    {} = const.i64 0", tmoz);
                let _ = writeln!(ctx.body_out, "    store {}, {}, align 8", ptr, tmoz);
                let _ = writeln!(ctx.body_out, "    jmp {}()", d_lbl);
                let _ = writeln!(ctx.body_out, "{}():", s_lbl);
                if is_cow {
                    emit_cow_rc_inc(
                        ctx.body_out,
                        ctx.extern_decls,
                        &reg_name(*dst),
                        dtn,
                        ctx.flat_pod_enabled,
                        ctx.opts.meta.as_ref(),
                    );
                } else if is_rc_rec_or_enum_ty(
                    dtn,
                    ctx.layouts,
                    ctx.unboxed_scalar_records,
                    ctx.flat_pod_enabled,
                    ctx.opts.meta.as_ref(),
                ) {
                    emit_rec_rc_inc(
                        ctx.body_out,
                        ctx.extern_decls,
                        &reg_name(*dst),
                        dtn,
                        ctx.layouts,
                        ctx.unboxed_scalar_records,
                        ctx.uses_taut_rt,
                    );
                }
                let _ = writeln!(ctx.body_out, "    jmp {}()", d_lbl);
                let _ = writeln!(ctx.body_out, "{}():", d_lbl);
            } else if ctx.uses_taut_rt
                && let Some(moved_slots) = ctx.freeable_tuple_loads.get(&(ctx.bb.id, ctx.ii))
                && !ctx.agg_slots.contains_key(target)
            {
                // Drop any droppable tuple slot that was NOT moved out (e.g. wildcard `_` in
                // `let (hname, _) = as_named_ref(...)` or multi-loaded slots) before freeing shell.
                if let Some(ttn) = ctx.val_ty_names.get(target).map(|s| s.trim()) {
                    let norm_ttn = super::drop_ir::normalize_drop_ty_name(ttn);
                    let tkey = format!("__tuple__{}", norm_ttn);
                    if let Some(tdesc) = ctx.record_drop_graph.descriptors.get(&tkey) {
                        for &slot in &tdesc.cow_slots {
                            if moved_slots.contains(&slot) {
                                continue;
                            }
                            let so = (ctx.next_tmp)("tdo");
                            let sp = (ctx.next_tmp)("tdp");
                            let sv = (ctx.next_tmp)("tdv");
                            ctx.extern_decls.insert(
                                "kova_taut_rc_dec".to_string(),
                                "extern fn @kova_taut_rc_dec(ptr<as0>) -> () cc(c)".to_string(),
                            );
                            let _ = writeln!(ctx.body_out, "    {} = const.i64 {}", so, slot * 8);
                            let _ = writeln!(ctx.body_out, "    {} = ptr_add.ptr<as0> {}, {}", sp, treg, so);
                            let _ = writeln!(ctx.body_out, "    {} = load.ptr<as0> {}, align 8", sv, sp);
                            let _ = writeln!(ctx.body_out, "    call.void @kova_taut_rc_dec({})", sv);
                        }
                        for (slot, ek) in &tdesc.list_rec_slots {
                            if moved_slots.contains(slot) {
                                continue;
                            }
                            let so = (ctx.next_tmp)("tlo");
                            let sp = (ctx.next_tmp)("tlp");
                            let sv = (ctx.next_tmp)("tlv");
                            ctx.needed_rec_drop_helpers
                                .insert(RecordDropGraph::list_drop_root_key(ek));
                            let lh = RecordDropGraph::list_drop_helper_name(ek);
                            let _ = writeln!(ctx.body_out, "    {} = const.i64 {}", so, slot * 8);
                            let _ = writeln!(ctx.body_out, "    {} = ptr_add.ptr<as0> {}, {}", sp, treg, so);
                            let _ = writeln!(ctx.body_out, "    {} = load.ptr<as0> {}, align 8", sv, sp);
                            let _ = writeln!(ctx.body_out, "    call.void @{}({})", lh, sv);
                        }
                        for (slot, rkey) in &tdesc.nested_rec_slots {
                            if moved_slots.contains(slot) {
                                continue;
                            }
                            if let Some(sub) = ctx.record_drop_graph.descriptors.get(rkey) {
                                let so = (ctx.next_tmp)("tro");
                                let sp = (ctx.next_tmp)("trp");
                                let sv = (ctx.next_tmp)("trv");
                                ctx.needed_rec_drop_helpers.insert(rkey.clone());
                                let _ = writeln!(ctx.body_out, "    {} = const.i64 {}", so, slot * 8);
                                let _ = writeln!(ctx.body_out, "    {} = ptr_add.ptr<as0> {}, {}", sp, treg, so);
                                let _ = writeln!(ctx.body_out, "    {} = load.ptr<as0> {}, align 8", sv, sp);
                                let _ = writeln!(ctx.body_out, "    call.void @{}({})", sub.helper_name, sv);
                            }
                        }
                        for (slot, ekey) in &tdesc.enum_slots {
                            if moved_slots.contains(slot) {
                                continue;
                            }
                            if let Some(edesc) = ctx.enum_descs.get(ekey) {
                                let so = (ctx.next_tmp)("teo");
                                let sp = (ctx.next_tmp)("tep");
                                let sv = (ctx.next_tmp)("tev");
                                ctx.needed_rec_drop_helpers.insert(ekey.clone());
                                let _ = writeln!(ctx.body_out, "    {} = const.i64 {}", so, slot * 8);
                                let _ = writeln!(ctx.body_out, "    {} = ptr_add.ptr<as0> {}, {}", sp, treg, so);
                                let _ = writeln!(ctx.body_out, "    {} = load.ptr<as0> {}, align 8", sv, sp);
                                let _ = writeln!(ctx.body_out, "    call.void @{}({})", edesc.helper_name, sv);
                            }
                        }
                    }
                }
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
                        // Reset pre-header stack flag on slot reuse (-2 = stack agg_slot).
                        let rm8 = (ctx.next_tmp)("rm8");
                        let rhp = (ctx.next_tmp)("rhp");
                        let rc1 = (ctx.next_tmp)("rc1");
                        let _ = writeln!(ctx.body_out, "    {} = const.i64 -8", rm8);
                        let _ = writeln!(
                            ctx.body_out,
                            "    {} = ptr_add.ptr<as0> {}, {}",
                            rhp, slot, rm8
                        );
                        let _ = writeln!(ctx.body_out, "    {} = const.i64 -2", rc1);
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
                            && !ctx.rec_rc.is_owned_move(fv)
                        {
                            let field_tn = ctx
                                .layouts
                                .field_type_name(Some(record), fname);
                            let eff_ftn = ftn.or(field_tn.as_deref());
                            emit_rec_rc_inc(
                                ctx.body_out,
                                ctx.extern_decls,
                                &reg_name(*fv),
                                eff_ftn,
                                ctx.layouts,
                                ctx.unboxed_scalar_records,
                                ctx.uses_taut_rt,
                            );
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
                        let _ = writeln!(ctx.body_out, "    jmp {}()", d_lbl);
                        let _ = writeln!(ctx.body_out, "{}():", s_lbl);
                        if is_cow {
                            emit_cow_rc_inc(
                                ctx.body_out,
                                ctx.extern_decls,
                                &reg_name(*dst),
                                field_tn.as_deref(),
                                ctx.flat_pod_enabled,
                                ctx.opts.meta.as_ref(),
                            );
                        } else if is_rec
                            || ctx.layouts.is_known_heap_record_or_enum(
                                field_tn.as_deref(),
                                ctx.unboxed_scalar_records,
                            )
                        {
                            emit_rec_rc_inc(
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
                        if ctx.uses_taut_rt
                            && dty == KirScalar::Ptr
                            && ctx.mvs_cow.promoted_cow_field_loads.contains(dst)
                        {
                            let field_tn = ctx
                                .layouts
                                .field_type_name(rec_tn, field)
                                .or_else(|| ctx.val_ty_names.get(dst).cloned());
                            emit_cow_rc_inc(
                                ctx.body_out,
                                ctx.extern_decls,
                                &reg_name(*dst),
                                field_tn.as_deref(),
                                ctx.flat_pod_enabled,
                                ctx.opts.meta.as_ref(),
                            );
                        }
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
                let _orig_treg = treg.clone();
                let is_suppressed_fs = ctx
                    .rec_rc
                    .suppressed_field_store_sites
                    .contains(&(ctx.bb.id, ctx.ii));
                let is_unique_in_place = !is_suppressed_fs
                    && (ctx.local_alloc_recs.contains(target)
                        || ((!ctx.uses_taut_rt
                            || ctx.rec_rc.is_owned_move(target)
                            || ctx
                                .rec_rc
                                .inplace_unmanaged_field_stores
                                .contains(&(ctx.bb.id, ctx.ii)))
                            && ctx
                                .val_local_origin
                                .get(target)
                                .is_some_and(|ln| ctx.unique_local_records.contains(ln))));
                let base_reg = if is_unique_in_place {
                    treg
                } else {
                    if ctx.uses_taut_rt
                        && (is_suppressed_fs
                            || (!ctx.rec_rc.is_owned_move(target)
                                && !ctx
                                    .rec_rc
                                    .inplace_unmanaged_field_stores
                                    .contains(&(ctx.bb.id, ctx.ii))))
                    {
                        // Borrowed / still-live / suppressed-reclaim target: acquire `+1` so
                        // `ensure_unique_record` clones instead of mutating live/unreclaimed
                        // parent in-place, then consumes that `+1` via `rec_rc_dec_shared`.
                        emit_rec_rc_inc(
                            ctx.body_out,
                            ctx.extern_decls,
                            &treg,
                            rec_tn,
                            ctx.layouts,
                            ctx.unboxed_scalar_records,
                            ctx.uses_taut_rt,
                        );
                    }
                    let (nwords, field_tys) = ctx
                        .layouts
                        .record_layout_for_clone(rec_tn, Some(field))
                        .ok_or_else(|| {
                            format!(
                                "Kova backend: cannot determine exact record layout for MVS FieldStore `.{}` in `{}` (inferred receiver `{:?}`)",
                                field, ctx.f.name, rec_tn
                            )
                        })?;
                    let _ = ctx.tracked_borrow_locals;
                    emit_ensure_unique_record(
                        ctx.body_out,
                        ctx.extern_decls,
                        ctx.needed_cow_clone_helpers,
                        &mut |p| (ctx.next_tmp)(p),
                        ctx.split_counter,
                        ctx.bb.id.0,
                        &treg,
                        rec_tn,
                        nwords,
                        &field_tys,
                        Some(slot),
                        None,
                        false,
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
                let field_tn_owned = ctx
                    .layouts
                    .field_type_name(rec_tn, field)
                    .or_else(|| ctx.val_ty_names.get(val).cloned());
                let field_tn = field_tn_owned.as_deref();
                let is_rmw = ctx
                    .val_local_origin
                    .get(val)
                    .is_some_and(|s| s.starts_with("__mir_rmw_"));
                if ctx.uses_taut_rt && vty == KirScalar::Ptr {
                    let is_aliased_cow = !is_rmw
                        && (ctx.val_live_local_copy.contains(val)
                            || ctx.mvs_cow.val_borrowed_extract.contains(val));
                    if is_aliased_cow {
                        emit_cow_rc_inc(
                            ctx.body_out,
                            ctx.extern_decls,
                            &reg_name(*val),
                            field_tn,
                            ctx.flat_pod_enabled,
                            ctx.opts.meta.as_ref(),
                        );
                    }
                    if !ctx.borrowed_flat_loads.contains(val)
                        && !ctx.inline_pod_plan.inline_alloc_fields.contains_key(val)
                        && !is_rmw
                        && !ctx.rec_rc.is_owned_move(val)
                    {
                        emit_rec_rc_inc(
                            ctx.body_out,
                            ctx.extern_decls,
                            &reg_name(*val),
                            field_tn,
                            ctx.layouts,
                            ctx.unboxed_scalar_records,
                            ctx.uses_taut_rt,
                        );
                    }
                }
                // Drop old owned field on in-place update (`calloc`-zeroed on CoW clone -> NULL no-op!).
                // For COW containers (`List`/`Bytes`/`Text`), skip `__mir_rmw_*` writebacks because
                // the RMW op (`push`/`pop`/`StoreIndex`) already consumed/reused the old buffer.
                // For heap records & boxed enums (`kind = 2`), always drop `oldf` (NULL no-op when
                // `kova_move_out_loads` zeroed the slot or CoW cloned; frees old record otherwise!).
                let old_drop_kind = if ctx.uses_taut_rt && vty == KirScalar::Ptr {
                    if !is_rmw
                        && ctx.field_store_reclaim_sites.contains(dst)
                        && is_cow_rc_ty(field_tn, ctx.flat_pod_enabled, ctx.opts.meta.as_ref())
                    {
                        if let Some(_ek) =
                            ctx.record_drop_graph.list_elem_rec_key(field_tn, ctx.flat_pod_enabled)
                        {
                            Some(1usize) // List[Rec/Enum]
                        } else if ctx
                            .record_drop_graph
                            .chan_elem_drop_key(field_tn, ctx.flat_pod_enabled)
                            .is_some()
                        {
                            Some(3usize) // Channel[Managed]
                        } else {
                            Some(0usize) // CowContainer
                        }
                    } else if is_rc_rec_or_enum_ty(
                        field_tn,
                        ctx.layouts,
                        ctx.unboxed_scalar_records,
                        ctx.flat_pod_enabled,
                        ctx.opts.meta.as_ref(),
                    ) {
                        Some(2usize) // HeapRecord / BoxedEnum
                    } else {
                        None
                    }
                } else {
                    None
                };
                let oldfi_opt = if old_drop_kind.is_some() {
                    let oldfi = (ctx.next_tmp)("oldfi");
                    let _ = writeln!(ctx.body_out, "    {} = load.i64 {}, align 8", oldfi, ptr);
                    Some(oldfi)
                } else {
                    None
                };
                let _ = writeln!(
                    ctx.body_out,
                    "    store {}, {}, align {}",
                    ptr,
                    reg_name(*val),
                    vty.align()
                );
                if let (Some(kind), Some(oldfi)) = (old_drop_kind, oldfi_opt) {
                    let sid = *ctx.split_counter;
                    *ctx.split_counter += 1;
                    let drop_lbl = format!("fdrop_{}_{}", ctx.bb.id.0, sid);
                    let done_lbl = format!("fdrop_done_{}_{}", ctx.bb.id.0, sid);
                    let fdz = (ctx.next_tmp)("fdz");
                    let fdnz = (ctx.next_tmp)("fdnz");
                    let _ = writeln!(ctx.body_out, "    {} = const.i64 0", fdz);
                    let _ = writeln!(
                        ctx.body_out,
                        "    {} = icmp.ne.i1 {}, {}",
                        fdnz, oldfi, fdz
                    );
                    let _ = writeln!(
                        ctx.body_out,
                        "    br.cold {}, {}(), {}()",
                        fdnz, drop_lbl, done_lbl
                    );
                    let _ = writeln!(ctx.body_out, "{}():", drop_lbl);
                    *ctx.used_bcast = true;
                    let oldf = (ctx.next_tmp)("oldf");
                    let _ = writeln!(ctx.body_out, "    store %bcast, {}, align 8", oldfi);
                    let _ = writeln!(
                        ctx.body_out,
                        "    {} = load.ptr<as0> %bcast, align 8",
                        oldf
                    );
                    match kind {
                        0 => {
                            ctx.extern_decls.insert(
                                "kova_taut_rc_dec".to_string(),
                                "extern fn @kova_taut_rc_dec(ptr<as0>) -> () cc(c)".to_string(),
                            );
                            let _ = writeln!(ctx.body_out, "    call.void @kova_taut_rc_dec({})", oldf);
                        }
                        1 => {
                            if let Some(ek) = ctx
                                .record_drop_graph
                                .list_elem_rec_key(field_tn, ctx.flat_pod_enabled)
                            {
                                ctx.needed_rec_drop_helpers
                                    .insert(RecordDropGraph::list_drop_root_key(&ek));
                                let lhelper = RecordDropGraph::list_drop_helper_name(&ek);
                                let _ = writeln!(
                                    ctx.body_out,
                                    "    call.void @{}({})",
                                    lhelper, oldf
                                );
                            }
                        }
                        3 => {
                            if let Some(ck) = ctx
                                .record_drop_graph
                                .chan_elem_drop_key(field_tn, ctx.flat_pod_enabled)
                            {
                                ctx.needed_rec_drop_helpers
                                    .insert(RecordDropGraph::chan_drop_root_key(&ck));
                                let chelper = RecordDropGraph::chan_drop_helper_name(&ck);
                                let _ = writeln!(
                                    ctx.body_out,
                                    "    call.void @{}({})",
                                    chelper, oldf
                                );
                            }
                        }
                        _ => {
                            emit_drop_rec_or_enum_reg(
                                ctx.body_out,
                                ctx.needed_rec_drop_helpers,
                                ctx.record_drop_graph,
                                ctx.layouts,
                                ctx.unboxed_scalar_records,
                                &oldf,
                                field_tn,
                                false,
                            );
                        }
                    }
                    let _ = writeln!(ctx.body_out, "    jmp {}()", done_lbl);
                    let _ = writeln!(ctx.body_out, "{}():", done_lbl);
                }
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
            let is_custom_drop_enum = super::moving_enum::ty_has_custom_drop(
                ctx.val_ty_names.get(dst).map(String::as_str),
                ctx.opts.meta.as_ref(),
            );
            if ctx.uses_taut_rt
                && ((fields.is_empty() && !is_custom_drop_enum)
                    || ctx.dead_return_enum_allocs.contains(dst))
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
                    if ctx.uses_taut_rt {
                        // Reset pre-header stack flag on slot reuse (-2 = stack agg_slot).
                        let rm8 = (ctx.next_tmp)("em8");
                        let rhp = (ctx.next_tmp)("ehp");
                        let rc5 = (ctx.next_tmp)("ec5");
                        let _ = writeln!(ctx.body_out, "    {} = const.i64 -8", rm8);
                        let _ = writeln!(
                            ctx.body_out,
                            "    {} = ptr_add.ptr<as0> {}, {}",
                            rhp, slot, rm8
                        );
                        let _ = writeln!(ctx.body_out, "    {} = const.i64 -2", rc5);
                        let _ = writeln!(ctx.body_out, "    store {}, {}, align 8", rhp, rc5);
                    }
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
                        }
                        if !ctx.borrowed_flat_loads.contains(ev)
                            && !ctx.inline_pod_plan.inline_alloc_fields.contains_key(ev)
                            && !ctx.rec_rc.is_owned_move(ev)
                        {
                            emit_rec_rc_inc(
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
                && ctx
                    .freeable_enum_plan
                    .after_tag_eq
                    .contains(&(ctx.bb.id, ctx.ii))
            {
                super::rec_rc::emit_drop_enum_reg(
                    ctx.body_out,
                    ctx.next_tmp,
                    ctx.used_bcast,
                    ctx.extern_decls,
                    ctx.needed_rec_drop_helpers,
                    ctx.enum_descs,
                    &treg,
                    ctx.val_ty_names.get(target).map(String::as_str),
                    ctx.agg_slots.contains_key(target),
                );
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
                || ctx.mvs_cow.moving_enum_slot_unwraps.contains(dst)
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
                && ctx.mvs_cow.moving_enum_slot_unwraps.contains(dst)
            {
                let dtn = ctx.val_ty_names.get(dst).map(String::as_str);
                let is_cow = is_cow_rc_ty(dtn, ctx.flat_pod_enabled, ctx.opts.meta.as_ref());
                let em8 = (ctx.next_tmp)("em8");
                let ehp = (ctx.next_tmp)("ehp");
                let eh = (ctx.next_tmp)("eh");
                let ec1 = (ctx.next_tmp)("ec1");
                let ecm2 = (ctx.next_tmp)("ecm2");
                let eu1 = (ctx.next_tmp)("eu1");
                let eu2 = (ctx.next_tmp)("eu2");
                let eu = (ctx.next_tmp)("eu");
                let _ = writeln!(ctx.body_out, "    {} = const.i64 -8", em8);
                let _ = writeln!(
                    ctx.body_out,
                    "    {} = ptr_add.ptr<as0> {}, {}",
                    ehp, treg, em8
                );
                let _ = writeln!(ctx.body_out, "    {} = load.i64 {}, align 8", eh, ehp);
                let _ = writeln!(ctx.body_out, "    {} = const.i64 1", ec1);
                let _ = writeln!(ctx.body_out, "    {} = icmp.eq.i1 {}, {}", eu1, eh, ec1);
                let _ = writeln!(ctx.body_out, "    {} = const.i64 -2", ecm2);
                let _ = writeln!(ctx.body_out, "    {} = icmp.eq.i1 {}, {}", eu2, eh, ecm2);
                let _ = writeln!(ctx.body_out, "    {} = or.i1 {}, {}", eu, eu1, eu2);
                let sid = *ctx.split_counter;
                *ctx.split_counter += 1;
                let u_lbl = format!("emo_uniq_{}_{}", ctx.bb.id.0, sid);
                let s_lbl = format!("emo_sh_{}_{}", ctx.bb.id.0, sid);
                let d_lbl = format!("emo_done_{}_{}", ctx.bb.id.0, sid);
                let _ = writeln!(ctx.body_out, "    br {}, {}(), {}()", eu, u_lbl, s_lbl);
                let _ = writeln!(ctx.body_out, "{}():", u_lbl);
                let emoz = (ctx.next_tmp)("emoz");
                let _ = writeln!(ctx.body_out, "    {} = const.i64 0", emoz);
                let _ = writeln!(ctx.body_out, "    store {}, {}, align 8", ptr, emoz);
                let _ = writeln!(ctx.body_out, "    jmp {}()", d_lbl);
                let _ = writeln!(ctx.body_out, "{}():", s_lbl);
                if is_cow {
                    emit_cow_rc_inc(
                        ctx.body_out,
                        ctx.extern_decls,
                        &reg_name(*dst),
                        dtn,
                        ctx.flat_pod_enabled,
                        ctx.opts.meta.as_ref(),
                    );
                } else if is_rc_rec_or_enum_ty(
                    dtn,
                    ctx.layouts,
                    ctx.unboxed_scalar_records,
                    ctx.flat_pod_enabled,
                    ctx.opts.meta.as_ref(),
                ) {
                    emit_rec_rc_inc(
                        ctx.body_out,
                        ctx.extern_decls,
                        &reg_name(*dst),
                        dtn,
                        ctx.layouts,
                        ctx.unboxed_scalar_records,
                        ctx.uses_taut_rt,
                    );
                }
                let _ = writeln!(ctx.body_out, "    jmp {}()", d_lbl);
                let _ = writeln!(ctx.body_out, "{}():", d_lbl);
            }
            if ctx.uses_taut_rt
                && ctx
                    .freeable_enum_plan
                    .after_field_load
                    .contains(&(ctx.bb.id, ctx.ii))
            {
                if ctx.mvs_cow.moving_enum_unwraps.contains(dst)
                    && !ctx.mvs_cow.moving_enum_slot_unwraps.contains(dst)
                {
                    if !ctx.agg_slots.contains_key(target) {
                        ctx.extern_decls.insert(
                            "kova_taut_free_words".to_string(),
                            "extern fn @kova_taut_free_words(ptr<as0>) -> () cc(c)".to_string(),
                        );
                        let _ = writeln!(ctx.body_out, "    call.void @kova_taut_free_words({})", treg);
                    }
                } else {
                    super::rec_rc::emit_drop_enum_reg(
                        ctx.body_out,
                        ctx.next_tmp,
                        ctx.used_bcast,
                        ctx.extern_decls,
                        ctx.needed_rec_drop_helpers,
                        ctx.enum_descs,
                        &treg,
                        ctx.val_ty_names.get(target).map(String::as_str),
                        ctx.agg_slots.contains_key(target),
                    );
                }
            }
            ctx.emitted_tys.insert(*dst, dty);
        }
        _ => unreachable!("emit_aggregate_inst only handles tuple/record/enum ops"),
    }
    Ok(())
}
