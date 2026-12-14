//! Container (`AllocList`, `LoadIndex`, `StoreIndex`) Lowering for Kova KIR Backend.
//! Extracted from `lower.rs` (`D-41`) so core SSA lowering and container/flat-POD fast paths evolve cleanly.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use taut_mir::{BasicBlock, MirFunction, MirInst, MirTerminator, MirVal};

use super::analysis::*;
use super::drop_ir::RecordDropGraph;
use super::flat_enum::{
    FlatEnumRegistry, PackedPodLayout, emit_flat_enum_alloc_list, emit_flat_enum_load_index,
    emit_flat_enum_store_index, emit_pack_pod_from_ptr_to_slot, emit_pack_pod_fvals_into,
    emit_unpack_pod_from_packed, flat_pod_stride_words, packed_pod_for_list,
};
use super::ssa_opt::*;
use super::microkernel::MicrokernelSet;
use super::types::*;
use super::validate::{MvsCowInfo, emit_mark_record_shared, is_cow_rc_ty};

pub(crate) struct ContainerEmitCtx<'a> {
    pub(crate) f: &'a MirFunction,
    pub(crate) bb: &'a BasicBlock,
    pub(crate) ii: usize,
    pub(crate) opts: &'a KirEmitOptions,
    pub(crate) uses_taut_rt: bool,
    pub(crate) layouts: &'a mut LayoutTables,
    pub(crate) val_tys: &'a BTreeMap<MirVal, KirScalar>,
    pub(crate) val_ty_names: &'a BTreeMap<MirVal, String>,
    pub(crate) local_ty_names: &'a BTreeMap<String, String>,
    pub(crate) emitted_tys: &'a mut BTreeMap<MirVal, KirScalar>,
    pub(crate) val_live_local_copy: &'a BTreeSet<MirVal>,
    pub(crate) mvs_cow: &'a MvsCowInfo,
    pub(crate) rmw_cell_locals: &'a BTreeSet<String>,
    pub(crate) len_mutated_locals: &'a BTreeSet<String>,
    pub(crate) non_invariant_ptr_vals: &'a BTreeSet<MirVal>,
    pub(crate) unique_local_lists: &'a BTreeSet<String>,
    pub(crate) unboxed_scalar_records: &'a BTreeSet<String>,
    pub(crate) flat_pod_enabled: &'a BTreeSet<String>,
    pub(crate) flat_i32_enabled: &'a BTreeSet<String>,
    pub(crate) flat_enums: &'a mut FlatEnumRegistry,
    pub(crate) packed_pod_layouts: &'a BTreeMap<String, PackedPodLayout>,
    pub(crate) record_drop_graph: &'a RecordDropGraph,
    pub(crate) needed_rec_drop_helpers: &'a mut BTreeSet<String>,
    pub(crate) inline_pod_plan: &'a InlinePodPlan,
    pub(crate) stack_arrays: &'a StackArrayPlan,
    pub(crate) borrowed_flat_loads: &'a BTreeSet<MirVal>,
    pub(crate) borrowed_flat_field_targets: &'a BTreeSet<MirVal>,
    pub(crate) flat_load_slots: &'a BTreeMap<MirVal, (String, usize)>,
    pub(crate) fresh_temp_recs: &'a BTreeSet<MirVal>,
    pub(crate) fresh_temp_enums: &'a BTreeSet<MirVal>,
    pub(crate) dead_move_zero_sites: &'a BTreeSet<MirVal>,
    pub(crate) pinned_inout_handles: &'a BTreeMap<String, String>,
    pub(crate) val_local_origin: &'a BTreeMap<MirVal, String>,
    pub(crate) slot_regs: &'a BTreeMap<String, (String, KirScalar)>,
    pub(crate) extern_decls: &'a mut BTreeMap<String, String>,
    pub(crate) microkernels: &'a mut MicrokernelSet,
    pub(crate) body_out: &'a mut String,
    pub(crate) next_tmp: &'a mut dyn FnMut(&str) -> String,
    pub(crate) split_counter: &'a mut usize,
    pub(crate) used_bcast: &'a mut bool,
}

/// Lower `MirInst::AllocList`, `MirInst::LoadIndex`, or `MirInst::StoreIndex`.
pub(crate) fn emit_container_inst(ctx: &mut ContainerEmitCtx<'_>, inst: &MirInst) -> Result<(), String> {
    let f = ctx.f;
    let bb = ctx.bb;
    let ii = ctx.ii;
    let opts = ctx.opts;
    let uses_taut_rt = ctx.uses_taut_rt;
    let layouts = &mut *ctx.layouts;
    let val_tys = ctx.val_tys;
    let val_ty_names = ctx.val_ty_names;
    let local_ty_names = ctx.local_ty_names;
    let emitted_tys = &mut *ctx.emitted_tys;
    let val_live_local_copy = ctx.val_live_local_copy;
    let mvs_cow = ctx.mvs_cow;
    let len_mutated_locals = ctx.len_mutated_locals;
    let unique_local_lists = ctx.unique_local_lists;
    let flat_pod_enabled = ctx.flat_pod_enabled;
    let flat_i32_enabled = ctx.flat_i32_enabled;
    let flat_enums = &mut *ctx.flat_enums;
    let packed_pod_layouts = ctx.packed_pod_layouts;
    let record_drop_graph = ctx.record_drop_graph;
    let needed_rec_drop_helpers = &mut *ctx.needed_rec_drop_helpers;
    let inline_pod_plan = ctx.inline_pod_plan;
    let stack_arrays = ctx.stack_arrays;
    let borrowed_flat_loads = ctx.borrowed_flat_loads;
    let flat_load_slots = ctx.flat_load_slots;
    let pinned_inout_handles = ctx.pinned_inout_handles;
    let val_local_origin = ctx.val_local_origin;
    let slot_regs = ctx.slot_regs;
    let extern_decls = &mut *ctx.extern_decls;
    let microkernels = &mut *ctx.microkernels;
    let body_out = &mut *ctx.body_out;
    let mut next_tmp = |p: &str| (ctx.next_tmp)(p);
    let split_counter = &mut *ctx.split_counter;
    let used_bcast = &mut *ctx.used_bcast;
    let _ = (val_tys, val_live_local_copy, mvs_cow, inline_pod_plan, val_local_origin);
    match inst {
        MirInst::AllocList { dst, elems } => {
            if let Some((lname, spec)) = stack_arrays.init_allocs.get(dst) {
                let sreg = &slot_regs[lname].0;
                emit_stack_array_init_alloc(
                    body_out,
                    &mut next_tmp,
                    used_bcast,
                    split_counter,
                    bb.id.0,
                    sreg,
                    *spec,
                    elems,
                    emitted_tys,
                );
                let _ = writeln!(body_out, "    {} = freeze.ptr<as0> {}", reg_name(*dst), sreg);
                emitted_tys.insert(*dst, KirScalar::Ptr);
                return Ok(());
            }
            let dst_tn = val_ty_names.get(dst).map(String::as_str);
            if let Some(nwords) = flat_pod_list_words_if_enabled(
                dst_tn,
                &flat_pod_enabled,
                opts.meta.as_ref(),
            ) {
                let packed_opt = packed_pod_for_list(dst_tn, packed_pod_layouts);
                let stride_words = flat_pod_stride_words(dst_tn, nwords, packed_pod_layouts);
                extern_decls.insert(
                    "kova_taut_flat_pod_list_new".to_string(),
                    "extern fn @kova_taut_flat_pod_list_new(i64) -> (ptr<as0>) cc(c)"
                        .to_string(),
                );
                let nw_r = next_tmp("fpnw");
                let mut cur = next_tmp("fplst");
                let _ = writeln!(body_out, "    {} = const.i64 {}", nw_r, stride_words);
                let _ = writeln!(
                    body_out,
                    "    {} = call.ptr<as0> @kova_taut_flat_pod_list_new({})",
                    cur, nw_r
                );
                if !elems.is_empty() {
                    let mk = microkernels
                        .require(&format!("__kova_mk_flat_pod_push_{}", stride_words));
                    for ev in elems {
                        let nxt = next_tmp("fplst");
                        let evp = coerce_reg(
                            body_out,
                            &mut next_tmp,
                            used_bcast,
                            reg_name(*ev),
                            emitted_tys.get(ev).copied().unwrap_or(KirScalar::Ptr),
                            KirScalar::Ptr,
                        );
                        let push_src = if let Some(pk) = packed_opt {
                            if ctx.borrowed_flat_field_targets.contains(ev) {
                                return Err(format!(
                                    "DEF-90 internal invariant: packed borrowed flat-POD pointer `%{}` reached AllocList pack path in `{}`",
                                    ev.0, f.name
                                ));
                            }
                            emit_pack_pod_from_ptr_to_slot(body_out, &mut next_tmp, &evp, pk)
                        } else {
                            evp.clone()
                        };
                        let _ = writeln!(
                            body_out,
                            "    {} = call.ptr<as0> @{}({}, {})",
                            nxt, mk, cur, push_src
                        );
                        if uses_taut_rt && ctx.fresh_temp_recs.contains(ev) {
                            extern_decls.insert("kova_taut_free_words".to_string(), "extern fn @kova_taut_free_words(ptr<as0>) -> () cc(c)".to_string());
                            let _ = writeln!(body_out, "    call.void @kova_taut_free_words({})", evp);
                        } else if uses_taut_rt && ctx.dead_move_zero_sites.contains(ev) {
                            needed_rec_drop_helpers.insert(super::drop_ir::FLAT_SHELL_DROP_KEY.to_string());
                            *used_bcast = true;
                            let z = next_tmp("fpz");
                            let np = next_tmp("fpnp");
                            let _ = writeln!(
                                body_out,
                                "    {} = const.i64 0\n    store %bcast, {}, align 8\n    {} = load.ptr<as0> %bcast, align 8\n    call.void @__kova_drop_flat_shell({}, {}, {})",
                                z, z, np, evp, np, z
                            );
                        }
                        cur = nxt;
                    }
                }
                let _ = writeln!(
                    body_out,
                    "    {} = freeze.ptr<as0> {}",
                    reg_name(*dst),
                    cur
                );
            } else if let Some(fe_kind) = flat_enums.lookup_list_elem(dst_tn).cloned() {
                emit_flat_enum_alloc_list(
                    body_out,
                    &mut next_tmp,
                    used_bcast,
                    extern_decls,
                    microkernels,
                    flat_enums,
                    &fe_kind,
                    *dst,
                    elems,
                    emitted_tys,
                    ctx.fresh_temp_enums,
                );
            } else if let Some(spec) = flat_scalar_list_if_enabled(dst_tn, &flat_i32_enabled) {
                let rt_new = spec.rt_list_new();
                extern_decls.insert(
                    rt_new.to_string(),
                    format!("extern fn @{}(i64) -> (ptr<as0>) cc(c)", rt_new),
                );
                let cap_r = next_tmp("fscap");
                let mut cur = next_tmp("fslst");
                let _ = writeln!(body_out, "    {} = const.i64 {}", cap_r, elems.len().max(8));
                let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({})", cur, rt_new, cap_r);
                if !elems.is_empty() {
                    let mk = microkernels.require(spec.mk_push(false));
                    for ev in elems {
                        let nxt = next_tmp("fslst");
                        let evi = coerce_reg(body_out, &mut next_tmp, used_bcast, reg_name(*ev), emitted_tys.get(ev).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                        let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({}, {})", nxt, mk, cur, evi);
                        cur = nxt;
                    }
                }
                let _ = writeln!(body_out, "    {} = freeze.ptr<as0> {}", reg_name(*dst), cur);
            } else {
                extern_decls.insert(
                    "kova_taut_list_new".to_string(),
                    "extern fn @kova_taut_list_new(i64) -> (ptr<as0>) cc(c)".to_string(),
                );
                let cap_r = next_tmp("lcap");
                let mut cur = next_tmp("lst");
                let _ = writeln!(body_out, "    {} = const.i64 {}", cap_r, elems.len().max(4));
                let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_list_new({})", cur, cap_r);
                for ev in elems {
                    let ety = val_tys.get(ev).copied().unwrap_or(KirScalar::I64);
                    let nxt = next_tmp("lst");
                    match ety {
                        KirScalar::Ptr => {
                            if uses_taut_rt {
                                let etn = val_ty_names.get(ev).map(String::as_str);
                                let is_aliased = val_live_local_copy.contains(ev) || mvs_cow.val_borrowed_extract.contains(ev);
                                if is_aliased {
                                    emit_cow_rc_inc(body_out, extern_decls, &reg_name(*ev), etn, &flat_pod_enabled, opts.meta.as_ref());
                                } else {
                                    emit_mark_list_records_shared_if_needed(body_out, extern_decls, &reg_name(*ev), etn, &flat_pod_enabled, opts.meta.as_ref());
                                }
                                if !borrowed_flat_loads.contains(ev)
                                    && !inline_pod_plan.inline_alloc_fields.contains_key(ev)
                                {
                                    if is_aliased {
                                        emit_mark_record_shared(body_out, extern_decls, &reg_name(*ev), etn, layouts, ctx.unboxed_scalar_records, uses_taut_rt);
                                    } else {
                                        emit_mark_record_slot_owned(body_out, extern_decls, &mut next_tmp, &reg_name(*ev), etn, layouts, ctx.unboxed_scalar_records, &flat_pod_enabled, opts.meta.as_ref(), uses_taut_rt);
                                    }
                                }
                            }
                            let mk = microkernels.require("__kova_mk_list_push_ptr");
                            let _ = writeln!(
                                body_out,
                                "    {} = call.ptr<as0> @{}({}, {})",
                                nxt,
                                mk,
                                cur,
                                reg_name(*ev)
                            );
                        }
                        KirScalar::F64 => {
                            let mk = microkernels.require("__kova_mk_list_push_f64");
                            let _ = writeln!(
                                body_out,
                                "    {} = call.ptr<as0> @{}({}, {})",
                                nxt,
                                mk,
                                cur,
                                reg_name(*ev)
                            );
                        }
                        KirScalar::I1 => {
                            let mk = microkernels.require("__kova_mk_list_push_i64");
                            let z = next_tmp("bz");
                            let _ = writeln!(body_out, "    {} = zext.i64 {}", z, reg_name(*ev));
                            let _ = writeln!(
                                body_out,
                                "    {} = call.ptr<as0> @{}({}, {})",
                                nxt, mk, cur, z
                            );
                        }
                        KirScalar::I64 => {
                            let mk = microkernels.require("__kova_mk_list_push_i64");
                            let _ = writeln!(
                                body_out,
                                "    {} = call.ptr<as0> @{}({}, {})",
                                nxt,
                                mk,
                                cur,
                                reg_name(*ev)
                            );
                        }
                    }
                    cur = nxt;
                }
                let _ = writeln!(body_out, "    {} = freeze.ptr<as0> {}", reg_name(*dst), cur);
            }
        }
        MirInst::LoadIndex {
            dst,
            target,
            index,
            proved_in_bounds,
            ..
        } => {
            if let Some(lname) = stack_arrays.val_to_local.get(target)
                && let Some(&spec) = stack_arrays.locals.get(lname)
            {
                let sreg = &slot_regs[lname].0;
                let ireg = coerce_reg(
                    body_out,
                    &mut next_tmp,
                    used_bcast,
                    reg_name(*index),
                    emitted_tys.get(index).copied().unwrap_or(KirScalar::I64),
                    KirScalar::I64,
                );
                emit_stack_array_load(
                    body_out,
                    &mut next_tmp,
                    split_counter,
                    bb.id.0,
                    *dst,
                    sreg,
                    &ireg,
                    spec,
                    *proved_in_bounds,
                );
                emitted_tys.insert(*dst, spec.kir_scalar);
                return Ok(());
            }
            let dty = val_tys.get(dst).copied().unwrap_or(KirScalar::I64);
            let treg = coerce_reg(
                body_out,
                &mut next_tmp,
                used_bcast,
                reg_name(*target),
                emitted_tys.get(target).copied().unwrap_or(KirScalar::Ptr),
                KirScalar::Ptr,
            );
            let ireg = coerce_reg(
                body_out,
                &mut next_tmp,
                used_bcast,
                reg_name(*index),
                emitted_tys.get(index).copied().unwrap_or(KirScalar::I64),
                KirScalar::I64,
            );
            let target_tn = val_ty_names.get(target).map(String::as_str);
            let len_is_inv = if let Some(ln) = val_local_origin.get(target) {
                !len_mutated_locals.contains(ln)
            } else {
                !mvs_cow.fn_has_mutation && !ctx.non_invariant_ptr_vals.contains(target)
            };
            if let Some(nwords) = flat_pod_list_words_if_enabled(
                target_tn,
                &flat_pod_enabled,
                opts.meta.as_ref(),
            ) {
                if !*proved_in_bounds {
                    let sid = *split_counter;
                    *split_counter += 1;
                    let c16 = next_tmp("c16");
                    let lp = next_tmp("lp");
                    let ln = next_tmp("ln");
                    let ok = next_tmp("ok");
                    let ok_lbl = format!("fl_ok_{}_{}", bb.id.0, sid);
                    let oob_lbl = format!("fl_oob_{}_{}", bb.id.0, sid);
                    let ld_op = if len_is_inv { "load.invariant.i64" } else { "load.i64" };
                    let _ = writeln!(body_out, "    {} = const.i64 16", c16);
                    let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", lp, treg, c16);
                    let _ = writeln!(body_out, "    {} = {} {}, align 8", ln, ld_op, lp);
                    let _ = writeln!(body_out, "    {} = icmp.uge.i1 {}, {}", ok, ireg, ln);
                    let _ = writeln!(body_out, "    br.cold {}, {}(), {}()", ok, oob_lbl, ok_lbl);
                    let _ = writeln!(body_out, "{}():", oob_lbl);
                    let _ = writeln!(body_out, "    trap 2");
                    let _ = writeln!(body_out, "{}():", ok_lbl);
                }
                let packed_opt = packed_pod_for_list(target_tn, packed_pod_layouts);
                let stride_words = flat_pod_stride_words(target_tn, nwords, packed_pod_layouts);
                let src_p = emit_flat_pod_elem_addr(
                    body_out,
                    &mut next_tmp,
                    &treg,
                    &ireg,
                    stride_words,
                );
                if borrowed_flat_loads.contains(dst) {
                    // Zero-copy borrowed flat-POD element pointer (`&xs[idx]`):
                    // all `FieldLoad`s execute in this block before any mutation to `xs`!
                    let c0 = next_tmp("fpc0");
                    let _ = writeln!(body_out, "    {} = const.i64 0", c0);
                    let _ = writeln!(
                        body_out,
                        "    {} = ptr_add.ptr<as0> {}, {}",
                        reg_name(*dst),
                        src_p,
                        c0
                    );
                } else {
                    let from_slot = flat_load_slots.contains_key(dst);
                    let dst_p = if let Some((fslot, _)) = flat_load_slots.get(dst) {
                        fslot.clone()
                    } else {
                        extern_decls.insert(
                            "kova_taut_alloc_words".to_string(),
                            "extern fn @kova_taut_alloc_words(i64) -> (ptr<as0>) cc(c)"
                                .to_string(),
                        );
                        let nw = next_tmp("fpnw");
                        let hp = next_tmp("fph");
                        let _ = writeln!(body_out, "    {} = const.i64 {}", nw, nwords);
                        let _ = writeln!(
                            body_out,
                            "    {} = call.ptr<as0> @kova_taut_alloc_words({})",
                            hp, nw
                        );
                        hp
                    };
                    if let Some(pk) = packed_opt {
                        emit_unpack_pod_from_packed(body_out, &mut next_tmp, &src_p, &dst_p, pk);
                    } else {
                        emit_copy_words(body_out, &mut next_tmp, &src_p, &dst_p, nwords);
                    }
                    if !from_slot {
                        let _ = writeln!(
                            body_out,
                            "    {} = freeze.ptr<as0> {}",
                            reg_name(*dst),
                            dst_p
                        );
                    }
                }
                emitted_tys.insert(*dst, KirScalar::Ptr);
            } else if let Some(fe_kind) = flat_enums.lookup_list_elem(target_tn).cloned() {
                emit_flat_enum_load_index(
                    body_out,
                    &mut next_tmp,
                    split_counter,
                    extern_decls,
                    flat_enums,
                    &fe_kind,
                    bb.id.0,
                    &treg,
                    &ireg,
                    *dst,
                    *proved_in_bounds,
                    len_is_inv,
                );
                emitted_tys.insert(*dst, KirScalar::Ptr);
            } else if let Some(spec) = flat_scalar_list_if_enabled(target_tn, &flat_i32_enabled) {
                emit_flat_scalar_load_index(
                    body_out,
                    &mut next_tmp,
                    split_counter,
                    bb.id.0,
                    *dst,
                    &treg,
                    &ireg,
                    spec,
                    *proved_in_bounds,
                    len_is_inv,
                );
                emitted_tys.insert(*dst, KirScalar::I64);
            } else if uses_taut_rt && is_known_list_ty_name(target_tn) {
                if dty == KirScalar::Ptr
                    && let Some(ancs) = mvs_cow.kova_move_out_loads.get(dst)
                {
                    let anc_u1 = super::record_cow::emit_ancestors_unique_i1(
                        body_out,
                        extern_decls,
                        &mut next_tmp,
                        ancs,
                        val_ty_names,
                        layouts,
                        ctx.unboxed_scalar_records,
                    );
                    let anc_u64 = next_tmp("au64");
                    let _ = writeln!(body_out, "    {} = zext.i64 {}", anc_u64, anc_u1);
                    let elem_tn = val_ty_names
                        .get(dst)
                        .cloned()
                        .or_else(|| target_tn.and_then(|t| extract_generic_arg(t, "List", 0)));
                    let elem_is_cow =
                        is_cow_rc_ty(elem_tn.as_deref(), flat_pod_enabled, opts.meta.as_ref());
                    let elem_is_rec = if elem_is_cow {
                        list_elem_is_boxed_heap_record(
                            elem_tn.as_deref(),
                            flat_pod_enabled,
                            opts.meta.as_ref(),
                        )
                    } else {
                        layouts.is_known_heap_record(elem_tn.as_deref(), ctx.unboxed_scalar_records)
                    };
                    let ec = next_tmp("ecow");
                    let er = next_tmp("erec");
                    let _ = writeln!(body_out, "    {} = const.i64 {}", ec, if elem_is_cow { 1 } else { 0 });
                    let _ = writeln!(body_out, "    {} = const.i64 {}", er, if elem_is_rec { 1 } else { 0 });
                    extern_decls.insert(
                        "kova_taut_take_list_slot".to_string(),
                        "extern fn @kova_taut_take_list_slot(ptr<as0>, i64, i64, i64, i64) -> (ptr<as0>) cc(c)"
                            .to_string(),
                    );
                    let _ = writeln!(
                        body_out,
                        "    {} = call.ptr<as0> @kova_taut_take_list_slot({}, {}, {}, {}, {})",
                        reg_name(*dst),
                        treg,
                        ireg,
                        anc_u64,
                        ec,
                        er
                    );
                    emitted_tys.insert(*dst, KirScalar::Ptr);
                    return Ok(());
                }
                if !*proved_in_bounds {
                    let sid = *split_counter;
                    *split_counter += 1;
                    let c16 = next_tmp("c16");
                    let lp = next_tmp("lp");
                    let ln = next_tmp("ln");
                    let ok = next_tmp("ok");
                    let ok_lbl = format!("lg_ok_{}_{}", bb.id.0, sid);
                    let oob_lbl = format!("lg_oob_{}_{}", bb.id.0, sid);
                    let ld_op = if len_is_inv { "load.invariant.i64" } else { "load.i64" };
                    let _ = writeln!(body_out, "    {} = const.i64 16", c16);
                    let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", lp, treg, c16);
                    let _ = writeln!(body_out, "    {} = {} {}, align 8", ln, ld_op, lp);
                    let _ = writeln!(body_out, "    {} = icmp.uge.i1 {}, {}", ok, ireg, ln);
                    let _ = writeln!(body_out, "    br.cold {}, {}(), {}()", ok, oob_lbl, ok_lbl);
                    let _ = writeln!(body_out, "{}():", oob_lbl);
                    let _ = writeln!(body_out, "    trap 2");
                    let _ = writeln!(body_out, "{}():", ok_lbl);
                }
                let c40 = next_tmp("c40");
                let data = next_tmp("ldata");
                let c3 = next_tmp("c3");
                let sh = next_tmp("lsh");
                let ep = next_tmp("lep");
                let _ = writeln!(body_out, "    {} = const.i64 40", c40);
                let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", data, treg, c40);
                let _ = writeln!(body_out, "    {} = const.i64 3", c3);
                let _ = writeln!(body_out, "    {} = shl.i64 {}, {}", sh, ireg, c3);
                let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", ep, data, sh);
                match dty {
                    KirScalar::Ptr => {
                        let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", reg_name(*dst), ep);
                    }
                    KirScalar::F64 => {
                        let _ = writeln!(body_out, "    {} = load.f64 {}, align 8", reg_name(*dst), ep);
                    }
                    KirScalar::I1 => {
                        let raw_v = next_tmp("igv");
                        let zero = next_tmp("iz");
                        let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", raw_v, ep);
                        let _ = writeln!(body_out, "    {} = const.i64 0", zero);
                        let _ = writeln!(body_out, "    {} = icmp.ne.i1 {}, {}", reg_name(*dst), raw_v, zero);
                    }
                    KirScalar::I64 => {
                        let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", reg_name(*dst), ep);
                    }
                }
                emitted_tys.insert(*dst, dty);
            } else if uses_taut_rt && is_known_byte_seq_ty_name(target_tn) {
                let mk = microkernels.require(if *proved_in_bounds {
                    "__kova_mk_bytes_get_fast"
                } else {
                    "__kova_mk_bytes_get_chk"
                });
                let _ = writeln!(
                    body_out,
                    "    {} = call.readonly.i64 @{}({}, {})",
                    reg_name(*dst),
                    mk,
                    treg,
                    ireg
                );
                emitted_tys.insert(*dst, KirScalar::I64);
            } else {
                match dty {
                    KirScalar::Ptr => {
                        extern_decls.insert(
                            "kova_taut_index_get_ptr".to_string(),
                            "extern fn @kova_taut_index_get_ptr(ptr<as0>, i64) -> (ptr<as0>) cc(c)".to_string(),
                        );
                        let _ = writeln!(
                            body_out,
                            "    {} = call.readonly.ptr<as0> @kova_taut_index_get_ptr({}, {})",
                            reg_name(*dst),
                            treg,
                            ireg
                        );
                    }
                    KirScalar::F64 => {
                        extern_decls.insert(
                            "kova_taut_index_get_f64".to_string(),
                            "extern fn @kova_taut_index_get_f64(ptr<as0>, i64) -> (f64) cc(c)".to_string(),
                        );
                        let _ = writeln!(
                            body_out,
                            "    {} = call.readonly.f64 @kova_taut_index_get_f64({}, {})",
                            reg_name(*dst),
                            treg,
                            ireg
                        );
                    }
                    KirScalar::I1 => {
                        extern_decls.insert(
                            "kova_taut_index_get_i64".to_string(),
                            "extern fn @kova_taut_index_get_i64(ptr<as0>, i64) -> (i64) cc(c)".to_string(),
                        );
                        let raw_v = next_tmp("igv");
                        let zero = next_tmp("iz");
                        let _ = writeln!(
                            body_out,
                            "    {} = call.readonly.i64 @kova_taut_index_get_i64({}, {})",
                            raw_v,
                            treg,
                            ireg
                        );
                        let _ = writeln!(body_out, "    {} = const.i64 0", zero);
                        let _ = writeln!(body_out, "    {} = icmp.ne.i1 {}, {}", reg_name(*dst), raw_v, zero);
                    }
                    KirScalar::I64 => {
                        extern_decls.insert(
                            "kova_taut_index_get_i64".to_string(),
                            "extern fn @kova_taut_index_get_i64(ptr<as0>, i64) -> (i64) cc(c)".to_string(),
                        );
                        let _ = writeln!(
                            body_out,
                            "    {} = call.readonly.i64 @kova_taut_index_get_i64({}, {})",
                            reg_name(*dst),
                            treg,
                            ireg
                        );
                    }
                }
                emitted_tys.insert(*dst, dty);
            }
        }
        MirInst::StoreIndex {
            target,
            index,
            val,
            proved_in_bounds,
            ..
        } => {
            if let Some(&spec) = stack_arrays.locals.get(target) {
                let sreg = &slot_regs[target].0;
                let ireg = coerce_reg(
                    body_out,
                    &mut next_tmp,
                    used_bcast,
                    reg_name(*index),
                    emitted_tys.get(index).copied().unwrap_or(KirScalar::I64),
                    KirScalar::I64,
                );
                let vty = emitted_tys.get(val).copied().unwrap_or(spec.kir_scalar);
                emit_stack_array_store(
                    body_out,
                    &mut next_tmp,
                    used_bcast,
                    split_counter,
                    bb.id.0,
                    sreg,
                    &ireg,
                    *val,
                    vty,
                    spec,
                    *proved_in_bounds,
                );
                return Ok(());
            }
            let Some((sreg, _)) = slot_regs.get(target) else {
                return Err(format!("Kova backend: StoreIndex on unknown local `{}` in `{}`", target, f.name));
            };
            let ireg = coerce_reg(body_out, &mut next_tmp, used_bcast, reg_name(*index), emitted_tys.get(index).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
            let vty = emitted_tys.get(val).copied().unwrap_or(KirScalar::I64);
            let cur_p = if let Some(upin) = pinned_inout_handles.get(target) {
                upin.clone()
            } else {
                let cp = next_tmp("curp");
                let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", cp, sreg);
                cp
            };
            let target_tn = local_ty_names.get(target).map(String::as_str);
            // Bug 1 MVS/RC soundness guard: when `StoreIndex` mutates a `__mir_rmw_*` COW
            // container extracted from a record field (e.g. `oi.memories[slot] = ...` in `sync_out`),
            // guard its handle with `@kova_taut_rc_inc[_and_share_list]_if_rec_shared` BEFORE the
            // in-place `rc == 1` fast path so shared parent records trigger Perceus CoW cloning
            // instead of leaving BOTH old and cloned parents holding an `rc == 1` container (UAF)!
            super::record_cow::emit_rmw_parent_cow_guard(
                body_out,
                extern_decls,
                &mut next_tmp,
                target,
                &cur_p,
                target_tn,
                mvs_cow,
                flat_pod_enabled,
                opts.meta.as_ref(),
                uses_taut_rt,
            );
            let len_is_inv = !len_mutated_locals.contains(target);
            let is_unique_owned =
                !target.starts_with("__mir_rmw_") && unique_local_lists.contains(target);
            let target_is_flat_inline = flat_pod_list_words_if_enabled(
                target_tn,
                &flat_pod_enabled,
                opts.meta.as_ref(),
            )
            .is_some()
                || flat_enums.is_flat_enum_list(target_tn);
            if uses_taut_rt && !target_is_flat_inline && vty == KirScalar::Ptr {
                let vtn = val_ty_names.get(val).map(String::as_str);
                let is_rmw = val_local_origin.get(val).is_some_and(|s| s.starts_with("__mir_rmw_"));
                let is_aliased = !is_rmw && (val_live_local_copy.contains(val) || mvs_cow.val_borrowed_extract.contains(val));
                if is_aliased {
                    emit_cow_rc_inc(body_out, extern_decls, &reg_name(*val), vtn, &flat_pod_enabled, opts.meta.as_ref());
                } else if !is_rmw {
                    emit_mark_list_records_shared_if_needed(body_out, extern_decls, &reg_name(*val), vtn, &flat_pod_enabled, opts.meta.as_ref());
                }
                if !borrowed_flat_loads.contains(val)
                    && !inline_pod_plan.inline_alloc_fields.contains_key(val)
                {
                    if is_aliased || is_rmw {
                        emit_mark_record_shared(body_out, extern_decls, &reg_name(*val), vtn, layouts, ctx.unboxed_scalar_records, uses_taut_rt);
                    } else if val_local_origin.get(val).is_some_and(|s| ctx.rmw_cell_locals.contains(s))
                        && layouts.is_known_heap_record(vtn, ctx.unboxed_scalar_records)
                    {
                        extern_decls.insert(
                            "kova_taut_mark_rec_slot_owned_rmw".to_string(),
                            "extern fn @kova_taut_mark_rec_slot_owned_rmw(ptr<as0>) -> () cc(c)".to_string(),
                        );
                        let _ = writeln!(body_out, "    call.void @kova_taut_mark_rec_slot_owned_rmw({})", reg_name(*val));
                    } else if is_known_list_ty_name(target_tn)
                        && layouts.is_known_heap_record(vtn, ctx.unboxed_scalar_records)
                    {
                        extern_decls.insert(
                            "kova_taut_mark_rec_slot_owned_list".to_string(),
                            "extern fn @kova_taut_mark_rec_slot_owned_list(ptr<as0>, i64, ptr<as0>) -> () cc(c)".to_string(),
                        );
                        let _ = writeln!(
                            body_out,
                            "    call.void @kova_taut_mark_rec_slot_owned_list({}, {}, {})",
                            cur_p, ireg, reg_name(*val)
                        );
                    } else {
                        emit_mark_record_slot_owned(body_out, extern_decls, &mut next_tmp, &reg_name(*val), vtn, layouts, ctx.unboxed_scalar_records, &flat_pod_enabled, opts.meta.as_ref(), uses_taut_rt);
                    }
                }
            }
            if let Some(nwords) = flat_pod_list_words_if_enabled(
                target_tn,
                &flat_pod_enabled,
                opts.meta.as_ref(),
            ) {
                let packed_opt = packed_pod_for_list(target_tn, packed_pod_layouts);
                let stride_words = flat_pod_stride_words(target_tn, nwords, packed_pod_layouts);
                if is_unique_owned {
                    // Statically uniquely owned (`rc == 1`): ZERO `rc` load, ZERO COW slow branch!
                    // When `val` is an inline flat-POD `AllocRecord`, write fields directly
                    // from registers and skip provable dead self-copies!
                    if !*proved_in_bounds {
                        let sid = *split_counter;
                        *split_counter += 1;
                        let ok_lbl = format!("fpset_ok_{}_{}", bb.id.0, sid);
                        let oob_lbl = format!("fpset_oob_{}_{}", bb.id.0, sid);
                        let c16 = next_tmp("c16");
                        let lp = next_tmp("lp");
                        let ln = next_tmp("ln");
                        let ok = next_tmp("ok");
                        let ld_op = if len_is_inv { "load.invariant.i64" } else { "load.i64" };
                        let _ = writeln!(body_out, "    {} = const.i64 16", c16);
                        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", lp, cur_p, c16);
                        let _ = writeln!(body_out, "    {} = {} {}, align 8", ln, ld_op, lp);
                        let _ = writeln!(body_out, "    {} = icmp.uge.i1 {}, {}", ok, ireg, ln);
                        let _ = writeln!(body_out, "    br.cold {}, {}(), {}()", ok, oob_lbl, ok_lbl);
                        let _ = writeln!(body_out, "{}():", oob_lbl);
                        let _ = writeln!(body_out, "    trap 2");
                        let _ = writeln!(body_out, "{}():", ok_lbl);
                    }
                    let dst_p = emit_flat_pod_elem_addr(
                        body_out,
                        &mut next_tmp,
                        &cur_p,
                        &ireg,
                        stride_words,
                    );
                    if let Some(fvals) = inline_pod_plan.inline_alloc_fields.get(val)
                        && fvals.len() == nwords
                    {
                        let skip_set = inline_pod_plan.store_index_skip_words.get(&(bb.id, ii));
                        if let Some(pk) = packed_opt {
                            emit_pack_pod_fvals_into(
                                body_out,
                                &mut next_tmp,
                                used_bcast,
                                &dst_p,
                                fvals,
                                emitted_tys,
                                pk,
                                skip_set,
                            );
                        } else {
                            for (w, fv) in fvals.iter().enumerate() {
                                if skip_set.is_some_and(|s| s.contains(&w)) {
                                    continue;
                                }
                                let fty = emitted_tys.get(fv).copied().unwrap_or(KirScalar::I64);
                                let fco = coerce_reg(body_out, &mut next_tmp, used_bcast, reg_name(*fv), fty, KirScalar::I64);
                                if w == 0 {
                                    let _ = writeln!(body_out, "    store {}, {}, align 8", dst_p, fco);
                                } else {
                                    let off = next_tmp("fpo");
                                    let dp = next_tmp("fpd");
                                    let _ = writeln!(body_out, "    {} = const.i64 {}", off, w * 8);
                                    let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", dp, dst_p, off);
                                    let _ = writeln!(body_out, "    store {}, {}, align 8", dp, fco);
                                }
                            }
                        }
                    } else {
                        let vreg = coerce_reg(
                            body_out,
                            &mut next_tmp,
                            used_bcast,
                            reg_name(*val),
                            vty,
                            KirScalar::Ptr,
                        );
                        if let Some(pk) = packed_opt {
                            if ctx.borrowed_flat_field_targets.contains(val) {
                                return Err(format!(
                                    "DEF-90 internal invariant: packed borrowed flat-POD pointer `%{}` reached unique StoreIndex pack path in `{}`",
                                    val.0, f.name
                                ));
                            }
                            let pk_slot = emit_pack_pod_from_ptr_to_slot(body_out, &mut next_tmp, &vreg, pk);
                            emit_copy_words(body_out, &mut next_tmp, &pk_slot, &dst_p, stride_words);
                        } else {
                            emit_copy_words(body_out, &mut next_tmp, &vreg, &dst_p, nwords);
                        }
                        if uses_taut_rt && ctx.fresh_temp_recs.contains(val) {
                            extern_decls.insert("kova_taut_free_words".to_string(), "extern fn @kova_taut_free_words(ptr<as0>) -> () cc(c)".to_string());
                            let _ = writeln!(body_out, "    call.void @kova_taut_free_words({})", vreg);
                        } else if uses_taut_rt && ctx.dead_move_zero_sites.contains(val) {
                            needed_rec_drop_helpers.insert(super::drop_ir::FLAT_SHELL_DROP_KEY.to_string());
                            *used_bcast = true;
                            let z = next_tmp("fpz");
                            let np = next_tmp("fpnp");
                            let _ = writeln!(
                                body_out,
                                "    {} = const.i64 0\n    store %bcast, {}, align 8\n    {} = load.ptr<as0> %bcast, align 8\n    call.void @__kova_drop_flat_shell({}, {}, {})",
                                z, z, np, vreg, np, z
                            );
                        }
                    }
                } else {
                    let vreg = coerce_reg(
                        body_out,
                        &mut next_tmp,
                        used_bcast,
                        reg_name(*val),
                        vty,
                        KirScalar::Ptr,
                    );
                    let src_packed = if let Some(pk) = packed_opt {
                        if ctx.borrowed_flat_field_targets.contains(val) {
                            return Err(format!(
                                "DEF-90 internal invariant: packed borrowed flat-POD pointer `%{}` reached CoW StoreIndex pack path in `{}`",
                                val.0, f.name
                            ));
                        }
                        emit_pack_pod_from_ptr_to_slot(body_out, &mut next_tmp, &vreg, pk)
                    } else {
                        vreg.clone()
                    };
                    let cold_pod_set = microkernels.require("__kova_cold_flat_pod_set");
                    let sid = *split_counter;
                    *split_counter += 1;
                    let fast_lbl = format!("fpset_fast_{}_{}", bb.id.0, sid);
                    let slow_lbl = format!("fpset_slow_{}_{}", bb.id.0, sid);
                    let done_lbl = format!("fpset_done_{}_{}", bb.id.0, sid);
                    let rc = next_tmp("rc");
                    let c1 = next_tmp("c_uniq");
                    let not_u = next_tmp("notu");
                    let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", rc, cur_p);
                    let _ = writeln!(body_out, "    {} = const.i64 4294967297", c1);
                    let _ = writeln!(body_out, "    {} = icmp.ne.i1 {}, {}", not_u, rc, c1);
                    if *proved_in_bounds {
                        let _ = writeln!(body_out, "    br.cold {}, {}(), {}()", not_u, slow_lbl, fast_lbl);
                    } else {
                        let c16 = next_tmp("c16");
                        let lp = next_tmp("lp");
                        let ln = next_tmp("ln");
                        let oob = next_tmp("oob");
                        let need_slow = next_tmp("nslow");
                        let ld_op = if len_is_inv { "load.invariant.i64" } else { "load.i64" };
                        let _ = writeln!(body_out, "    {} = const.i64 16", c16);
                        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", lp, cur_p, c16);
                        let _ = writeln!(body_out, "    {} = {} {}, align 8", ln, ld_op, lp);
                        let _ = writeln!(body_out, "    {} = icmp.uge.i1 {}, {}", oob, ireg, ln);
                        let _ = writeln!(body_out, "    {} = or.i1 {}, {}", need_slow, not_u, oob);
                        let _ = writeln!(body_out, "    br.cold {}, {}(), {}()", need_slow, slow_lbl, fast_lbl);
                    }
                    let _ = writeln!(body_out, "{}():", fast_lbl);
                    let dst_p = emit_flat_pod_elem_addr(
                        body_out,
                        &mut next_tmp,
                        &cur_p,
                        &ireg,
                        stride_words,
                    );
                    emit_copy_words(body_out, &mut next_tmp, &src_packed, &dst_p, stride_words);
                    let _ = writeln!(body_out, "    jmp {}()", done_lbl);
                    let _ = writeln!(body_out, "{}():", slow_lbl);
                    let ebs = next_tmp("ebs");
                    let upd_p = next_tmp("updp");
                    let _ = writeln!(body_out, "    {} = const.i64 {}", ebs, stride_words * 8);
                    let _ = writeln!(
                        body_out,
                        "    {} = call.ptr<as0> @{}({}, {}, {}, {})",
                        upd_p, cold_pod_set, cur_p, ireg, ebs, src_packed
                    );
                    let _ = writeln!(body_out, "    store {}, {}, align 8", sreg, upd_p);
                    let _ = writeln!(body_out, "    jmp {}()", done_lbl);
                    let _ = writeln!(body_out, "{}():", done_lbl);
                    if uses_taut_rt && ctx.fresh_temp_recs.contains(val) {
                        extern_decls.insert("kova_taut_free_words".to_string(), "extern fn @kova_taut_free_words(ptr<as0>) -> () cc(c)".to_string());
                        let _ = writeln!(body_out, "    call.void @kova_taut_free_words({})", vreg);
                    } else if uses_taut_rt && ctx.dead_move_zero_sites.contains(val) {
                        needed_rec_drop_helpers.insert(super::drop_ir::FLAT_SHELL_DROP_KEY.to_string());
                        *used_bcast = true;
                        let z = next_tmp("fpz");
                        let np = next_tmp("fpnp");
                        let _ = writeln!(
                            body_out,
                            "    {} = const.i64 0\n    store %bcast, {}, align 8\n    {} = load.ptr<as0> %bcast, align 8\n    call.void @__kova_drop_flat_shell({}, {}, {})",
                            z, z, np, vreg, np, z
                        );
                    }
                }
            } else if let Some(fe_kind) = flat_enums.lookup_list_elem(target_tn).cloned() {
                let vreg = coerce_reg(body_out, &mut next_tmp, used_bcast, reg_name(*val), vty, KirScalar::Ptr);
                emit_flat_enum_store_index(
                    body_out,
                    &mut next_tmp,
                    split_counter,
                    extern_decls,
                    microkernels,
                    flat_enums,
                    &fe_kind,
                    bb.id.0,
                    &cur_p,
                    sreg,
                    &ireg,
                    &vreg,
                    *proved_in_bounds,
                    len_is_inv,
                    is_unique_owned,
                    ctx.fresh_temp_enums.contains(val),
                );
            } else if let Some(spec) = flat_scalar_list_if_enabled(target_tn, &flat_i32_enabled) {
                let val_i64 = coerce_reg(body_out, &mut next_tmp, used_bcast, reg_name(*val), vty, KirScalar::I64);
                emit_flat_scalar_store_index(
                    body_out,
                    &mut next_tmp,
                    microkernels,
                    split_counter,
                    bb.id.0,
                    sreg,
                    &cur_p,
                    &ireg,
                    &val_i64,
                    spec,
                    *proved_in_bounds,
                    len_is_inv,
                    is_unique_owned,
                );
            } else if uses_taut_rt && is_known_list_ty_name(target_tn) {
                let mut drop_rec_helper: Option<String> = None;
                let drop_rec_cow = if vty == KirScalar::Ptr
                    && mvs_cow.safe_cow_overwrite_sites.contains(&(bb.id, ctx.ii))
                {
                    let parent_guard = if target.starts_with("__mir_rmw_") {
                        mvs_cow
                            .rmw_list_ancestors
                            .get(target)
                            .filter(|ancs| ancs.len() == 1)
                            .map(|ancs| Some(reg_name(ancs[0])))
                    } else {
                        Some(None)
                    };
                    if matches!(parent_guard, Some(None))
                        && let Some(ek) = record_drop_graph.list_elem_rec_key(target_tn, flat_pod_enabled)
                    {
                        if let Some(dk) = record_drop_graph.elem_drop_descriptor_key(&ek)
                            && let Some(desc) = record_drop_graph.descriptors.get(dk)
                        {
                            needed_rec_drop_helpers.insert(dk.to_string());
                            drop_rec_helper = Some(desc.helper_name.clone());
                        }
                    }
                    if drop_rec_helper.is_some() {
                        None
                    } else {
                        parent_guard.and_then(|pg| {
                            list_elem_cow_rec_mask_from_meta(
                                target_tn,
                                &flat_pod_enabled,
                                opts.meta.as_ref(),
                            )
                            .map(|m| (pg, m))
                        })
                    }
                } else {
                    None
                };
                emit_std_list_store_index(
                    body_out,
                    extern_decls,
                    &mut next_tmp,
                    microkernels,
                    split_counter,
                    bb.id.0,
                    sreg,
                    &cur_p,
                    &ireg,
                    *val,
                    vty,
                    *proved_in_bounds,
                    len_is_inv,
                    is_unique_owned,
                    drop_rec_cow,
                    drop_rec_helper,
                );
            } else {
                let upd_p = next_tmp("updp");
                match vty {
                    KirScalar::Ptr => {
                        extern_decls.insert("kova_taut_index_set_ptr".to_string(), "extern fn @kova_taut_index_set_ptr(ptr<as0>, i64, ptr<as0>) -> (ptr<as0>) cc(c)".to_string());
                        let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_index_set_ptr({}, {}, {})", upd_p, cur_p, ireg, reg_name(*val));
                    }
                    KirScalar::F64 => {
                        extern_decls.insert("kova_taut_index_set_f64".to_string(), "extern fn @kova_taut_index_set_f64(ptr<as0>, i64, f64) -> (ptr<as0>) cc(c)".to_string());
                        let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_index_set_f64({}, {}, {})", upd_p, cur_p, ireg, reg_name(*val));
                    }
                    KirScalar::I1 => {
                        extern_decls.insert("kova_taut_index_set_i64".to_string(), "extern fn @kova_taut_index_set_i64(ptr<as0>, i64, i64) -> (ptr<as0>) cc(c)".to_string());
                        let z = next_tmp("bz");
                        let _ = writeln!(body_out, "    {} = zext.i64 {}", z, reg_name(*val));
                        let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_index_set_i64({}, {}, {})", upd_p, cur_p, ireg, z);
                    }
                    KirScalar::I64 => {
                        extern_decls.insert("kova_taut_index_set_i64".to_string(), "extern fn @kova_taut_index_set_i64(ptr<as0>, i64, i64) -> (ptr<as0>) cc(c)".to_string());
                        let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_index_set_i64({}, {}, {})", upd_p, cur_p, ireg, reg_name(*val));
                    }
                }
                let _ = writeln!(body_out, "    store {}, {}, align 8", sreg, upd_p);
            }
        }
        _ => {}
    }
    Ok(())
}

/// Element layout kind for a `unique_local_list` whose `(ptr, len, cap)` are scalar-promoted
/// into loop-header SSA block parameters across a hot `while` push loop.
#[derive(Debug, Clone, Copy)]
pub(crate) enum PromotedPushKind {
    FlatPod(usize),
    FlatScalar(FlatScalarSpec),
    StdList(KirScalar),
}

#[derive(Debug, Clone)]
pub(crate) struct PromotedPushList {
    pub(crate) local_name: String,
    pub(crate) kind: PromotedPushKind,
    pub(crate) p_param: String,
    pub(crate) len_param: String,
    pub(crate) cap_param: String,
}

#[derive(Debug, Clone)]
pub(crate) struct PromotedPushLoop {
    pub(crate) exit_bb: taut_mir::BlockId,
    pub(crate) exit_flush_lbl: String,
    pub(crate) lists: Vec<PromotedPushList>,
}

#[derive(Debug, Default)]
pub(crate) struct UniquePushLoopPlan {
    pub(crate) by_hdr: BTreeMap<taut_mir::BlockId, PromotedPushLoop>,
    pub(crate) body_tail_to_hdr: BTreeMap<taut_mir::BlockId, taut_mir::BlockId>,
    /// Maps `(push_block, push_inst_idx)` -> `(hdr_bb, list_idx_in_loop)`.
    pub(crate) push_sites: BTreeMap<(taut_mir::BlockId, usize), (taut_mir::BlockId, usize)>,
    /// Paired `StoreLocal { name: xs, val: push_dst }` instructions absorbed by promoted `Call("push")`.
    pub(crate) skip_store_locals: BTreeSet<(taut_mir::BlockId, usize)>,
    /// Maps `(block_id, load_val)` -> `p_param` so the loop body avoids reloading `%slot_xs`.
    pub(crate) load_aliases: BTreeMap<MirVal, String>,
}

/// Detect clean single-header, single-latch `while` loops that push into one or more
/// `unique_local_lists`, promoting `(ptr, len, cap)` into loop-header KIR block parameters
/// with `br.cold` + `preserve(most)` grow paths and exit-edge `len` flush.
#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_unique_push_loops(
    f: &MirFunction,
    chain_plan: &BlockChainPlan,
    switch_plans: &BTreeMap<taut_mir::BlockId, SwitchPlan>,
    blk_by_id: &BTreeMap<taut_mir::BlockId, &BasicBlock>,
    val_tys: &BTreeMap<MirVal, KirScalar>,
    local_ty_names: &BTreeMap<String, String>,
    unique_local_lists: &BTreeSet<String>,
    pinned_inout_handles: &BTreeSet<String>,
    slot_regs: &BTreeMap<String, (String, KirScalar)>,
    flat_pod_enabled: &BTreeSet<String>,
    flat_i32_enabled: &BTreeSet<String>,
    flat_enums: &FlatEnumRegistry,
    packed_pod_layouts: &BTreeMap<String, PackedPodLayout>,
    meta: Option<&super::prep::KovaProgramMeta>,
    uses_taut_rt: bool,
) -> UniquePushLoopPlan {
    let mut plan = UniquePushLoopPlan::default();
    if !uses_taut_rt || unique_local_lists.is_empty() || chain_plan.chains.len() < 3 {
        return plan;
    }
    let Some(first_bb) = f.blocks.first() else {
        return plan;
    };

    // Collect locals definitely initialized in `first_bb` (guarantees non-null slot on 0-trip loop).
    let mut entry_inited: BTreeSet<String> = f.params.iter().map(|(n, _)| n.clone()).collect();
    for inst in &first_bb.insts {
        if let MirInst::StoreLocal { name, .. } = inst {
            entry_inited.insert(name.clone());
        }
    }

    // Build incoming edge counts & kinds per chain head block.
    // Record `(src_chain_idx, is_uncond_jump)`.
    let mut incoming: BTreeMap<taut_mir::BlockId, Vec<(usize, bool)>> = BTreeMap::new();
    for (ci, ch) in chain_plan.chains.iter().enumerate() {
        if let Some(ov) = ch.override_jump {
            incoming.entry(ov).or_default().push((ci, true));
        } else if let Some(sp) = switch_plans.get(&ch.tail_block) {
            incoming.entry(sp.default_bb).or_default().push((ci, false));
            for (_, tb) in &sp.cases {
                incoming.entry(*tb).or_default().push((ci, false));
            }
        } else {
            match &blk_by_id[&ch.tail_block].term {
                MirTerminator::Jump { target, .. } => {
                    incoming.entry(*target).or_default().push((ci, true));
                }
                MirTerminator::Branch { then_bb, else_bb, .. } => {
                    incoming.entry(*then_bb).or_default().push((ci, false));
                    incoming.entry(*else_bb).or_default().push((ci, false));
                }
                _ => {}
            }
        }
    }

    // Helper: check if local `xs` is referenced anywhere inside a block.
    let block_mentions_local = |bid: taut_mir::BlockId, xs: &str| -> bool {
        let bb = blk_by_id[&bid];
        for inst in &bb.insts {
            match inst {
                MirInst::LoadLocal { name, .. }
                | MirInst::StoreLocal { name, .. }
                | MirInst::StoreIndex { target: name, .. } => {
                    if name == xs {
                        return true;
                    }
                }
                MirInst::MethodCall { dst, inout_slot, inout_field, .. } => {
                    if inout_slot.as_deref() == Some(xs)
                        || inout_field.as_ref().is_some_and(|(s, _)| s == xs)
                        || f.call_inout_writebacks
                            .get(dst)
                            .is_some_and(|ps| ps.iter().any(|(_, ln)| ln == xs))
                    {
                        return true;
                    }
                }
                MirInst::Call { dst, .. } => {
                    if f.call_inout_writebacks
                        .get(dst)
                        .is_some_and(|ps| ps.iter().any(|(_, ln)| ln == xs))
                    {
                        return true;
                    }
                }
                _ => {}
            }
        }
        false
    };

    // Total uses of each MirVal inside a chain (to confirm `LoadLocal(xs)` feeds ONLY the push).
    for (hci, hdr_ch) in chain_plan.chains.iter().enumerate() {
        let hdr_bb = hdr_ch.head_bb;
        if hdr_bb == first_bb.id
            || !blk_by_id[&hdr_bb].params.is_empty()
            || hdr_ch.override_jump.is_some()
            || switch_plans.contains_key(&hdr_ch.tail_block)
        {
            continue;
        }
        let MirTerminator::Branch {
            then_bb,
            then_args,
            else_bb,
            else_args,
            ..
        } = &blk_by_id[&hdr_ch.tail_block].term
        else {
            continue;
        };
        let Some(preds) = incoming.get(&hdr_bb) else {
            continue;
        };
        // Every incoming edge to `hdr_bb` must be an unconditional jump (preheader(s) + 1 latch).
        if preds.len() < 2 || !preds.iter().all(|(_, is_jmp)| *is_jmp) {
            continue;
        }
        if preds.iter().any(|(pci, _)| *pci == hci) {
            continue;
        }

        // Identify `(body_bb, exit_bb)` where `body_chain` jumps directly back to `hdr_bb`.
        let mut candidate_body: Option<(usize, taut_mir::BlockId, taut_mir::BlockId)> = None;
        for &(arm_bb, arm_args, other_bb) in &[
            (*then_bb, then_args, *else_bb),
            (*else_bb, else_args, *then_bb),
        ] {
            if !arm_args.is_empty() || arm_bb == hdr_bb || other_bb == hdr_bb || arm_bb == other_bb {
                continue;
            }
            if let Some(&bci) = chain_plan.head_to_chain.get(&arm_bb) {
                let bch = &chain_plan.chains[bci];
                if bci != hci
                    && blk_by_id[&arm_bb].params.is_empty()
                    && bch.override_jump.is_none()
                    && !switch_plans.contains_key(&bch.tail_block)
                    && matches!(
                        &blk_by_id[&bch.tail_block].term,
                        MirTerminator::Jump { target, args } if *target == hdr_bb && args.is_empty()
                    )
                    // Ensure `body_bb` is ONLY entered from `hdr_bb`.
                    && incoming.get(&arm_bb).is_some_and(|bp| bp.len() == 1 && bp[0].0 == hci)
                {
                    // Ensure `body` is the ONLY backedge among `preds` (predecessors other than `bci` are outside the loop).
                    if preds.iter().filter(|(pci, _)| *pci == bci).count() == 1 {
                        candidate_body = Some((bci, arm_bb, other_bb));
                        break;
                    }
                }
            }
        }
        let Some((bci, _body_bb, exit_bb)) = candidate_body else {
            continue;
        };
        if plan.body_tail_to_hdr.contains_key(&chain_plan.chains[bci].tail_block) {
            continue;
        }
        let body_ch = &chain_plan.chains[bci];

        // Also check preheaders for definite init of candidates if not already in `entry_inited`.
        let mut pre_inited = entry_inited.clone();
        if preds.len() == 2 {
            if let Some(&(pre_ci, _)) = preds.iter().find(|(pci, _)| *pci != bci) {
                for step in &chain_plan.chains[pre_ci].steps {
                    if let ChainStep::Block(bid) = step {
                        for inst in &blk_by_id[bid].insts {
                            if let MirInst::StoreLocal { name, .. } = inst {
                                pre_inited.insert(name.clone());
                            }
                        }
                    }
                }
            }
        }

        // Count value uses inside `body_ch` and `hdr_ch`.
        let mut val_uses: BTreeMap<MirVal, usize> = BTreeMap::new();
        for ch in [hdr_ch, body_ch] {
            for step in &ch.steps {
                match step {
                    ChainStep::Block(bid) => {
                        let bb = blk_by_id[bid];
                        for inst in &bb.insts {
                            visit_inst_uses(inst, |v| {
                                *val_uses.entry(v).or_insert(0) += 1;
                            });
                        }
                        visit_term_uses(&bb.term, |v| {
                            *val_uses.entry(v).or_insert(0) += 1;
                        });
                    }
                    ChainStep::SelectDiamond {
                        cond,
                        then_bb: dt,
                        else_bb: de,
                        ..
                    } => {
                        *val_uses.entry(*cond).or_insert(0) += 1;
                        for db in std::iter::once(*dt).chain(de.iter().copied()) {
                            for inst in &blk_by_id[&db].insts {
                                visit_inst_uses(inst, |v| {
                                    *val_uses.entry(v).or_insert(0) += 1;
                                });
                            }
                        }
                    }
                }
            }
        }

        let mut promoted: Vec<PromotedPushList> = Vec::new();
        for xs in unique_local_lists {
            if pinned_inout_handles.contains(xs)
                || !slot_regs.contains_key(xs)
                || !pre_inited.contains(xs)
            {
                continue;
            }
            // Reject if `hdr_ch` mentions `xs` anywhere.
            let hdr_touches = hdr_ch.steps.iter().any(|st| match st {
                ChainStep::Block(bid) => block_mentions_local(*bid, xs),
                ChainStep::SelectDiamond { then_bb: dt, else_bb: de, .. } => {
                    block_mentions_local(*dt, xs)
                        || de.is_some_and(|e| block_mentions_local(e, xs))
                }
            });
            if hdr_touches {
                continue;
            }

            // Scan `body_ch`: `xs` must NOT appear in any SelectDiamond, and must appear ONLY
            // as 1 `LoadLocal { dst: r, name: xs }` feeding EITHER:
            //   (a) 1 `MethodCall { receiver: r, method: "push", inout_slot: Some(xs), args: [v] }`, OR
            //   (b) 1 `Call { dst: d, callee: "push", args: [r, v] }` + 1 `StoreLocal { name: xs, val: d }`!
            let mut ok = true;
            let mut found_load: Option<MirVal> = None;
            let mut found_push: Option<(taut_mir::BlockId, usize, MirVal, MirVal)> = None;
            let mut pending_call_push: Option<(taut_mir::BlockId, usize, MirVal, MirVal, MirVal)> = None;
            let mut paired_store_site: Option<(taut_mir::BlockId, usize)> = None;
            for step in &body_ch.steps {
                match step {
                    ChainStep::SelectDiamond { then_bb: dt, else_bb: de, .. } => {
                        if block_mentions_local(*dt, xs)
                            || de.is_some_and(|e| block_mentions_local(e, xs))
                        {
                            ok = false;
                            break;
                        }
                    }
                    ChainStep::Block(bid) => {
                        let bb = blk_by_id[bid];
                        for (ii, inst) in bb.insts.iter().enumerate() {
                            match inst {
                                MirInst::LoadLocal { dst, name, .. } if name == xs => {
                                    if found_load.is_some() {
                                        ok = false;
                                        break;
                                    }
                                    found_load = Some(*dst);
                                }
                                MirInst::StoreLocal { name, val } if name == xs => {
                                    if let Some((pblk, pii, pdst, rcv, arg_v)) = pending_call_push
                                        && pdst == *val
                                        && found_push.is_none()
                                        && val_uses.get(&pdst).copied().unwrap_or(0) == 1
                                    {
                                        found_push = Some((pblk, pii, rcv, arg_v));
                                        paired_store_site = Some((*bid, ii));
                                        pending_call_push = None;
                                    } else {
                                        ok = false;
                                        break;
                                    }
                                }
                                MirInst::StoreIndex { target: name, .. } if name == xs => {
                                    ok = false;
                                    break;
                                }
                                MirInst::MethodCall {
                                    dst,
                                    receiver,
                                    method,
                                    args,
                                    inout_slot,
                                    inout_field,
                                    ..
                                } => {
                                    if inout_field.as_ref().is_some_and(|(s, _)| s == xs)
                                        || f.call_inout_writebacks
                                            .get(dst)
                                            .is_some_and(|ps| ps.iter().any(|(_, ln)| ln == xs))
                                    {
                                        ok = false;
                                        break;
                                    }
                                    if inout_slot.as_deref() == Some(xs.as_str()) {
                                        if method == "push"
                                            && args.len() == 1
                                            && found_push.is_none()
                                            && pending_call_push.is_none()
                                            && Some(*receiver) == found_load
                                        {
                                            found_push = Some((*bid, ii, *receiver, args[0]));
                                        } else {
                                            ok = false;
                                            break;
                                        }
                                    }
                                }
                                MirInst::Call { dst, callee, args, .. } => {
                                    if f.call_inout_writebacks
                                        .get(dst)
                                        .is_some_and(|ps| ps.iter().any(|(_, ln)| ln == xs))
                                    {
                                        ok = false;
                                        break;
                                    }
                                    if callee == "push"
                                        && args.len() == 2
                                        && Some(args[0]) == found_load
                                        && found_push.is_none()
                                        && pending_call_push.is_none()
                                    {
                                        pending_call_push = Some((*bid, ii, *dst, args[0], args[1]));
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
                if !ok {
                    break;
                }
            }
            if !ok || pending_call_push.is_some() {
                continue;
            }
            let (Some(lv), Some((pblk, pii, rcv, arg_val))) = (found_load, found_push) else {
                continue;
            };
            if val_uses.get(&rcv).copied().unwrap_or(0) != 1 {
                continue;
            }
            let xs_tn = local_ty_names.get(xs).map(String::as_str);
            if flat_enums.is_flat_enum_list(xs_tn)
                || packed_pod_for_list(xs_tn, packed_pod_layouts).is_some()
            {
                continue;
            }
            let kind = if let Some(nw) =
                flat_pod_list_words_if_enabled(xs_tn, flat_pod_enabled, meta)
            {
                PromotedPushKind::FlatPod(nw)
            } else if let Some(spec) = flat_scalar_list_if_enabled(xs_tn, flat_i32_enabled) {
                PromotedPushKind::FlatScalar(spec)
            } else if is_known_list_ty_name(xs_tn) {
                let vty = val_tys.get(&arg_val).copied().unwrap_or(KirScalar::I64);
                PromotedPushKind::StdList(vty)
            } else {
                continue;
            };

            let li = promoted.len();
            let p_param = format!("%pl_p_{}_{}", hdr_bb.0, li);
            let len_param = format!("%pl_len_{}_{}", hdr_bb.0, li);
            let cap_param = format!("%pl_cap_{}_{}", hdr_bb.0, li);
            plan.push_sites.insert((pblk, pii), (hdr_bb, li));
            if let Some(ss) = paired_store_site {
                plan.skip_store_locals.insert(ss);
            }
            plan.load_aliases.insert(lv, p_param.clone());
            promoted.push(PromotedPushList {
                local_name: xs.clone(),
                kind,
                p_param,
                len_param,
                cap_param,
            });
        }

        if !promoted.is_empty() {
            let body_tail = body_ch.tail_block;
            plan.body_tail_to_hdr.insert(body_tail, hdr_bb);
            plan.by_hdr.insert(
                hdr_bb,
                PromotedPushLoop {
                    exit_bb,
                    exit_flush_lbl: format!("pl_exit_{}", hdr_bb.0),
                    lists: promoted,
                },
            );
        }
    }
    plan
}

/// Emit preheader loads of `(p0, len0, cap0)` for every promoted list entering `ploop`,
/// returning the flat list of KIR argument registers to append to `jmp hdr_bb(...)`.
pub(crate) fn emit_promoted_loop_entry_loads(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    ploop: &PromotedPushLoop,
    slot_regs: &BTreeMap<String, (String, KirScalar)>,
) -> Vec<String> {
    let mut args = Vec::with_capacity(ploop.lists.len() * 3);
    for pl in &ploop.lists {
        let (sreg, _) = &slot_regs[&pl.local_name];
        let p0 = next_tmp("plp0");
        let c16 = next_tmp("plc16");
        let lp = next_tmp("pllp");
        let len0 = next_tmp("pllen0");
        let c24 = next_tmp("plc24");
        let cp = next_tmp("plcp");
        let capw = next_tmp("plcapw");
        let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", p0, sreg);
        let _ = writeln!(body_out, "    {} = const.i64 16", c16);
        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", lp, p0, c16);
        let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", len0, lp);
        let _ = writeln!(body_out, "    {} = const.i64 24", c24);
        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", cp, p0, c24);
        let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", capw, cp);
        let cap0 = match pl.kind {
            PromotedPushKind::FlatScalar(spec) => {
                let cs = next_tmp("plcs");
                let ce = next_tmp("plcap0");
                let _ = writeln!(body_out, "    {} = const.i64 {}", cs, spec.cap_shift);
                let _ = writeln!(body_out, "    {} = shl.i64 {}, {}", ce, capw, cs);
                ce
            }
            PromotedPushKind::StdList(_) | PromotedPushKind::FlatPod(_) => capw,
        };
        args.push(p0);
        args.push(len0);
        args.push(cap0);
    }
    args
}

/// Emit the loop-exit flush block (`store [p + 16], len`) before jumping to `exit_bb`.
pub(crate) fn emit_promoted_loop_exit_flush(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    ploop: &PromotedPushLoop,
    exit_args: &[String],
) {
    let _ = writeln!(body_out, "{}():", ploop.exit_flush_lbl);
    for pl in &ploop.lists {
        let c16 = next_tmp("plc16");
        let lp = next_tmp("pllp");
        let _ = writeln!(body_out, "    {} = const.i64 16", c16);
        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", lp, pl.p_param, c16);
        let _ = writeln!(body_out, "    store {}, {}, align 8", lp, pl.len_param);
    }
    let _ = writeln!(
        body_out,
        "    jmp {}({})",
        blk_label(ploop.exit_bb),
        exit_args.join(", ")
    );
}

/// Emit a scalar-promoted `xs.push(val)` inside a unique push loop, returning `(p_next, len_next, cap_next)`.
/// Hot path executes zero heap `len`/`cap` loads, zero stack loads/stores, and 1 element store;
/// rare capacity growth flushes `len`, calls a `preserve(most)` cold trampoline, updates `%slot_xs`,
/// and reloads `(len_new, cap_new)`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_promoted_push_in_loop(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    microkernels: &mut MicrokernelSet,
    split_counter: &mut usize,
    bb_id: u32,
    pl: &PromotedPushList,
    sreg: &str,
    arg_val: MirVal,
    free_temp_arg: bool,
    emitted_tys: &BTreeMap<MirVal, KirScalar>,
    inline_pod_fields: &BTreeMap<MirVal, Vec<MirVal>>,
    extern_decls: &mut BTreeMap<String, String>,
) -> (String, String, String) {
    let sid = *split_counter;
    *split_counter += 1;
    let fast_lbl = format!("plp_fast_{}_{}", bb_id, sid);
    let grow_lbl = format!("plp_grow_{}_{}", bb_id, sid);
    let cont_lbl = format!("plp_cont_{}_{}", bb_id, sid);
    let p_cur = &pl.p_param;
    let len_cur = &pl.len_param;
    let cap_cur = &pl.cap_param;

    let p_next = next_tmp("plp_n");
    let len_next_phi = next_tmp("pllen_n");
    let cap_next_phi = next_tmp("plcap_n");

    match pl.kind {
        PromotedPushKind::FlatPod(nwords) => {
            let elem_bytes = nwords * 8;
            let c1 = next_tmp("c1");
            let nln = next_tmp("nln");
            let need = next_tmp("need");
            let full = next_tmp("full");
            let _ = writeln!(body_out, "    {} = const.i64 1", c1);
            let _ = writeln!(body_out, "    {} = add.nsw.i64 {}, {}", nln, len_cur, c1);
            if nwords.is_power_of_two() {
                let shw = next_tmp("shw");
                let _ = writeln!(body_out, "    {} = const.i64 {}", shw, nwords.trailing_zeros());
                let _ = writeln!(body_out, "    {} = shl.i64 {}, {}", need, nln, shw);
            } else {
                let nw = next_tmp("nw");
                let _ = writeln!(body_out, "    {} = const.i64 {}", nw, nwords);
                let _ = writeln!(body_out, "    {} = mul.nsw.i64 {}, {}", need, nln, nw);
            }
            let _ = writeln!(body_out, "    {} = icmp.sgt.i1 {}, {}", full, need, cap_cur);
            let _ = writeln!(body_out, "    br.cold {}, {}(), {}()", full, grow_lbl, fast_lbl);

            let _ = writeln!(body_out, "{}():", fast_lbl);
            let dst = emit_flat_pod_elem_addr(body_out, next_tmp, p_cur, len_cur, nwords);
            if let Some(fvals) = inline_pod_fields.get(&arg_val) && fvals.len() == nwords {
                for (w, fv) in fvals.iter().enumerate() {
                    let ft = emitted_tys.get(fv).copied().unwrap_or(KirScalar::I64);
                    let fco = coerce_reg(body_out, next_tmp, used_bcast, reg_name(*fv), ft, KirScalar::I64);
                    if w == 0 {
                        let _ = writeln!(body_out, "    store {}, {}, align 8", dst, fco);
                    } else {
                        let wo = next_tmp("fpo");
                        let dp = next_tmp("fpd");
                        let _ = writeln!(body_out, "    {} = const.i64 {}", wo, w * 8);
                        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", dp, dst, wo);
                        let _ = writeln!(body_out, "    store {}, {}, align 8", dp, fco);
                    }
                }
            } else {
                let src_p = coerce_reg(
                    body_out,
                    next_tmp,
                    used_bcast,
                    reg_name(arg_val),
                    emitted_tys.get(&arg_val).copied().unwrap_or(KirScalar::Ptr),
                    KirScalar::Ptr,
                );
                emit_copy_words(body_out, next_tmp, &src_p, &dst, nwords);
                if free_temp_arg {
                    extern_decls.insert("kova_taut_free_words".to_string(), "extern fn @kova_taut_free_words(ptr<as0>) -> () cc(c)".to_string());
                    let _ = writeln!(body_out, "    call.void @kova_taut_free_words({})", src_p);
                }
            }
            let _ = writeln!(body_out, "    jmp {}({}, {}, {})", cont_lbl, p_cur, nln, cap_cur);

            let _ = writeln!(body_out, "{}():", grow_lbl);
            let c16 = next_tmp("c16");
            let lp = next_tmp("lp");
            let _ = writeln!(body_out, "    {} = const.i64 16", c16);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", lp, p_cur, c16);
            let _ = writeln!(body_out, "    store {}, {}, align 8", lp, len_cur);
            let p_new = next_tmp("pgrow");
            if let Some(fvals) = inline_pod_fields.get(&arg_val) && fvals.len() == nwords {
                let slow_name = microkernels.require(&format!("__kova_mk_flat_pod_push_slow_{}", nwords));
                let mut cargs = Vec::with_capacity(1 + nwords);
                cargs.push(p_cur.clone());
                for fv in fvals {
                    let ft = emitted_tys.get(fv).copied().unwrap_or(KirScalar::I64);
                    cargs.push(coerce_reg(body_out, next_tmp, used_bcast, reg_name(*fv), ft, KirScalar::I64));
                }
                let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({})", p_new, slow_name, cargs.join(", "));
            } else {
                let cold_sym = microkernels.require("__kova_cold_flat_pod_push");
                let ebs = next_tmp("ebs");
                let src_p = coerce_reg(
                    body_out,
                    next_tmp,
                    used_bcast,
                    reg_name(arg_val),
                    emitted_tys.get(&arg_val).copied().unwrap_or(KirScalar::Ptr),
                    KirScalar::Ptr,
                );
                let _ = writeln!(body_out, "    {} = const.i64 {}", ebs, elem_bytes);
                let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({}, {}, {})", p_new, cold_sym, p_cur, ebs, src_p);
                if free_temp_arg {
                    extern_decls.insert("kova_taut_free_words".to_string(), "extern fn @kova_taut_free_words(ptr<as0>) -> () cc(c)".to_string());
                    let _ = writeln!(body_out, "    call.void @kova_taut_free_words({})", src_p);
                }
            }
            let _ = writeln!(body_out, "    store {}, {}, align 8", sreg, p_new);
            let c16b = next_tmp("c16b");
            let lp2 = next_tmp("lp2");
            let len_new = next_tmp("ln2");
            let c24b = next_tmp("c24b");
            let cp2 = next_tmp("cp2");
            let cap_new = next_tmp("cap2");
            let _ = writeln!(body_out, "    {} = const.i64 16", c16b);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", lp2, p_new, c16b);
            let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", len_new, lp2);
            let _ = writeln!(body_out, "    {} = const.i64 24", c24b);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", cp2, p_new, c24b);
            let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", cap_new, cp2);
            let _ = writeln!(body_out, "    jmp {}({}, {}, {})", cont_lbl, p_new, len_new, cap_new);
        }
        PromotedPushKind::FlatScalar(spec) => {
            let vty = emitted_tys.get(&arg_val).copied().unwrap_or(KirScalar::I64);
            let iv = coerce_reg(body_out, next_tmp, used_bcast, reg_name(arg_val), vty, KirScalar::I64);
            let full = next_tmp("full");
            let _ = writeln!(body_out, "    {} = icmp.sge.i1 {}, {}", full, len_cur, cap_cur);
            let _ = writeln!(body_out, "    br.cold {}, {}(), {}()", full, grow_lbl, fast_lbl);

            let _ = writeln!(body_out, "{}():", fast_lbl);
            let c40 = next_tmp("c40");
            let data = next_tmp("fsd");
            let ep = next_tmp("fsp");
            let vt = next_tmp("fsv");
            let c1 = next_tmp("c1");
            let nln = next_tmp("nln");
            let _ = writeln!(body_out, "    {} = const.i64 40", c40);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", data, p_cur, c40);
            if spec.shift == 0 {
                let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", ep, data, len_cur);
            } else {
                let cs = next_tmp("fcs");
                let sh = next_tmp("fsh");
                let _ = writeln!(body_out, "    {} = const.i64 {}", cs, spec.shift);
                let _ = writeln!(body_out, "    {} = shl.i64 {}, {}", sh, len_cur, cs);
                let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", ep, data, sh);
            }
            let _ = writeln!(body_out, "    {} = trunc.{} {}", vt, spec.kir_ty, iv);
            let _ = writeln!(body_out, "    store {}, {}, align {}", ep, vt, spec.align);
            let _ = writeln!(body_out, "    {} = const.i64 1", c1);
            let _ = writeln!(body_out, "    {} = add.nsw.i64 {}, {}", nln, len_cur, c1);
            let _ = writeln!(body_out, "    jmp {}({}, {}, {})", cont_lbl, p_cur, nln, cap_cur);

            let _ = writeln!(body_out, "{}():", grow_lbl);
            let c16 = next_tmp("c16");
            let lp = next_tmp("lp");
            let _ = writeln!(body_out, "    {} = const.i64 16", c16);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", lp, p_cur, c16);
            let _ = writeln!(body_out, "    store {}, {}, align 8", lp, len_cur);
            let cold_sym = microkernels.require(spec.cold_push());
            let p_new = next_tmp("pgrow");
            let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({}, {})", p_new, cold_sym, p_cur, iv);
            let _ = writeln!(body_out, "    store {}, {}, align 8", sreg, p_new);
            let c16b = next_tmp("c16b");
            let lp2 = next_tmp("lp2");
            let len_new = next_tmp("ln2");
            let c24b = next_tmp("c24b");
            let cp2 = next_tmp("cp2");
            let capw = next_tmp("capw2");
            let cs2 = next_tmp("cs2");
            let cap_new = next_tmp("cap2");
            let _ = writeln!(body_out, "    {} = const.i64 16", c16b);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", lp2, p_new, c16b);
            let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", len_new, lp2);
            let _ = writeln!(body_out, "    {} = const.i64 24", c24b);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", cp2, p_new, c24b);
            let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", capw, cp2);
            let _ = writeln!(body_out, "    {} = const.i64 {}", cs2, spec.cap_shift);
            let _ = writeln!(body_out, "    {} = shl.i64 {}, {}", cap_new, capw, cs2);
            let _ = writeln!(body_out, "    jmp {}({}, {}, {})", cont_lbl, p_new, len_new, cap_new);
        }
        PromotedPushKind::StdList(elem_ty) => {
            let (cold_name, vreg) = match elem_ty {
                KirScalar::Ptr => (
                    "__kova_cold_push_ptr",
                    coerce_reg(body_out, next_tmp, used_bcast, reg_name(arg_val), emitted_tys.get(&arg_val).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr),
                ),
                KirScalar::F64 => (
                    "__kova_cold_push_f64",
                    coerce_reg(body_out, next_tmp, used_bcast, reg_name(arg_val), emitted_tys.get(&arg_val).copied().unwrap_or(KirScalar::F64), KirScalar::F64),
                ),
                KirScalar::I1 | KirScalar::I64 => (
                    "__kova_cold_push_i64",
                    coerce_reg(body_out, next_tmp, used_bcast, reg_name(arg_val), emitted_tys.get(&arg_val).copied().unwrap_or(KirScalar::I64), KirScalar::I64),
                ),
            };
            let full = next_tmp("full");
            let _ = writeln!(body_out, "    {} = icmp.sge.i1 {}, {}", full, len_cur, cap_cur);
            let _ = writeln!(body_out, "    br.cold {}, {}(), {}()", full, grow_lbl, fast_lbl);

            let _ = writeln!(body_out, "{}():", fast_lbl);
            let c40 = next_tmp("c40");
            let data = next_tmp("ldata");
            let c3 = next_tmp("c3");
            let sh = next_tmp("lsh");
            let ep = next_tmp("lep");
            let c1 = next_tmp("c1");
            let nln = next_tmp("nln");
            let _ = writeln!(body_out, "    {} = const.i64 40", c40);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", data, p_cur, c40);
            let _ = writeln!(body_out, "    {} = const.i64 3", c3);
            let _ = writeln!(body_out, "    {} = shl.i64 {}, {}", sh, len_cur, c3);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", ep, data, sh);
            let _ = writeln!(body_out, "    store {}, {}, align 8", ep, vreg);
            let _ = writeln!(body_out, "    {} = const.i64 1", c1);
            let _ = writeln!(body_out, "    {} = add.nsw.i64 {}, {}", nln, len_cur, c1);
            let _ = writeln!(body_out, "    jmp {}({}, {}, {})", cont_lbl, p_cur, nln, cap_cur);

            let _ = writeln!(body_out, "{}():", grow_lbl);
            let c16 = next_tmp("c16");
            let lp = next_tmp("lp");
            let _ = writeln!(body_out, "    {} = const.i64 16", c16);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", lp, p_cur, c16);
            let _ = writeln!(body_out, "    store {}, {}, align 8", lp, len_cur);
            let cold_sym = microkernels.require(cold_name);
            let p_new = next_tmp("pgrow");
            let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({}, {})", p_new, cold_sym, p_cur, vreg);
            let _ = writeln!(body_out, "    store {}, {}, align 8", sreg, p_new);
            let c16b = next_tmp("c16b");
            let lp2 = next_tmp("lp2");
            let len_new = next_tmp("ln2");
            let c24b = next_tmp("c24b");
            let cp2 = next_tmp("cp2");
            let cap_new = next_tmp("cap2");
            let _ = writeln!(body_out, "    {} = const.i64 16", c16b);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", lp2, p_new, c16b);
            let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", len_new, lp2);
            let _ = writeln!(body_out, "    {} = const.i64 24", c24b);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", cp2, p_new, c24b);
            let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", cap_new, cp2);
            let _ = writeln!(body_out, "    jmp {}({}, {}, {})", cont_lbl, p_new, len_new, cap_new);
        }
    }

    let _ = writeln!(
        body_out,
        "{}(ptr<as0> {}, i64 {}, i64 {}):",
        cont_lbl, p_next, len_next_phi, cap_next_phi
    );
    (p_next, len_next_phi, cap_next_phi)
}

pub(crate) use super::stack_arrays::{
    StackArrayPlan, compute_stack_arrays, emit_drop_exclusive_rec_cows,
    emit_mark_list_records_shared_if_needed, emit_mark_record_slot_owned,
    emit_mark_record_slot_owned_field, emit_promote_record_slot_to_local, emit_stack_array_copy,
    emit_stack_array_init_alloc, emit_stack_array_init_fill, emit_stack_array_load,
    emit_stack_array_store, list_elem_cow_rec_mask_from_meta, list_elem_is_boxed_heap_record,
    record_cow_mask_from_meta,
};
