//! Container (`AllocList`, `LoadIndex`, `StoreIndex`) Lowering for Kova KIR Backend.
//! Extracted from `lower.rs` (`D-41`) so core SSA lowering and container/flat-POD fast paths evolve cleanly.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use taut_mir::{BasicBlock, MirFunction, MirInst, MirTerminator, MirVal};

use super::analysis::*;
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
    pub(crate) len_mutated_locals: &'a BTreeSet<String>,
    pub(crate) unique_local_lists: &'a BTreeSet<String>,
    pub(crate) unboxed_scalar_records: &'a BTreeSet<String>,
    pub(crate) flat_pod_enabled: &'a BTreeSet<String>,
    pub(crate) flat_i32_enabled: &'a BTreeSet<String>,
    pub(crate) inline_pod_plan: &'a InlinePodPlan,
    pub(crate) stack_arrays: &'a StackArrayPlan,
    pub(crate) borrowed_flat_loads: &'a BTreeSet<MirVal>,
    pub(crate) flat_load_slots: &'a BTreeMap<MirVal, (String, usize)>,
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
                extern_decls.insert(
                    "kova_taut_flat_pod_list_new".to_string(),
                    "extern fn @kova_taut_flat_pod_list_new(i64) -> (ptr<as0>) cc(c)"
                        .to_string(),
                );
                let nw_r = next_tmp("fpnw");
                let mut cur = next_tmp("fplst");
                let _ = writeln!(body_out, "    {} = const.i64 {}", nw_r, nwords);
                let _ = writeln!(
                    body_out,
                    "    {} = call.ptr<as0> @kova_taut_flat_pod_list_new({})",
                    cur, nw_r
                );
                if !elems.is_empty() {
                    let mk = microkernels
                        .require(&format!("__kova_mk_flat_pod_push_{}", nwords));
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
                        let _ = writeln!(
                            body_out,
                            "    {} = call.ptr<as0> @{}({}, {})",
                            nxt, mk, cur, evp
                        );
                        cur = nxt;
                    }
                }
                let _ = writeln!(
                    body_out,
                    "    {} = freeze.ptr<as0> {}",
                    reg_name(*dst),
                    cur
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
                                        emit_mark_record_shared(body_out, &mut next_tmp, &reg_name(*ev), etn, layouts, ctx.unboxed_scalar_records, uses_taut_rt);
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
            let len_is_inv = !mvs_cow.fn_has_mutation
                || val_local_origin
                    .get(target)
                    .is_some_and(|ln| !len_mutated_locals.contains(ln));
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
                let src_p = emit_flat_pod_elem_addr(
                    body_out,
                    &mut next_tmp,
                    &treg,
                    &ireg,
                    nwords,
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
                    emit_copy_words(body_out, &mut next_tmp, &src_p, &dst_p, nwords);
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
            let len_is_inv = !len_mutated_locals.contains(target);
            let is_unique_owned = unique_local_lists.contains(target);
            if uses_taut_rt && vty == KirScalar::Ptr {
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
                        emit_mark_record_shared(body_out, &mut next_tmp, &reg_name(*val), vtn, layouts, ctx.unboxed_scalar_records, uses_taut_rt);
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
                        nwords,
                    );
                    if let Some(fvals) = inline_pod_plan.inline_alloc_fields.get(val)
                        && fvals.len() == nwords
                    {
                        let skip_set = inline_pod_plan.store_index_skip_words.get(&(bb.id, ii));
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
                    } else {
                        let vreg = coerce_reg(
                            body_out,
                            &mut next_tmp,
                            used_bcast,
                            reg_name(*val),
                            vty,
                            KirScalar::Ptr,
                        );
                        emit_copy_words(body_out, &mut next_tmp, &vreg, &dst_p, nwords);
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
                        nwords,
                    );
                    emit_copy_words(body_out, &mut next_tmp, &vreg, &dst_p, nwords);
                    let _ = writeln!(body_out, "    jmp {}()", done_lbl);
                    let _ = writeln!(body_out, "{}():", slow_lbl);
                    let ebs = next_tmp("ebs");
                    let upd_p = next_tmp("updp");
                    let _ = writeln!(body_out, "    {} = const.i64 {}", ebs, nwords * 8);
                    let _ = writeln!(
                        body_out,
                        "    {} = call.ptr<as0> @{}({}, {}, {}, {})",
                        upd_p, cold_pod_set, cur_p, ireg, ebs, vreg
                    );
                    let _ = writeln!(body_out, "    store {}, {}, align 8", sreg, upd_p);
                    let _ = writeln!(body_out, "    jmp {}()", done_lbl);
                    let _ = writeln!(body_out, "{}():", done_lbl);
                }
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
                let drop_rec_cow = if vty == KirScalar::Ptr
                    && mvs_cow.safe_cow_overwrite_sites.contains(&(bb.id, ctx.ii))
                {
                    let parent_guard = if target.starts_with("__mir_rmw_") {
                        mvs_cow.rmw_list_parent_val.get(target).map(|pv| Some(reg_name(*pv)))
                    } else {
                        Some(None)
                    };
                    parent_guard.and_then(|pg| {
                        list_elem_cow_rec_mask_from_meta(
                            target_tn,
                            &flat_pod_enabled,
                            opts.meta.as_ref(),
                        )
                        .map(|m| (pg, m))
                    })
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
                MirInst::MethodCall { inout_slot, inout_field, .. } => {
                    if inout_slot.as_deref() == Some(xs)
                        || inout_field.as_ref().is_some_and(|(s, _)| s == xs)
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
                                    receiver,
                                    method,
                                    args,
                                    inout_slot,
                                    inout_field,
                                    ..
                                } => {
                                    if inout_field.as_ref().is_some_and(|(s, _)| s == xs) {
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
    emitted_tys: &BTreeMap<MirVal, KirScalar>,
    inline_pod_fields: &BTreeMap<MirVal, Vec<MirVal>>,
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

/// Element layout for a non-escaping value-semantics fixed-size stack array `[T; N]`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct StackArraySpec {
    pub(crate) len: usize,
    pub(crate) elem_bytes: usize,
    pub(crate) shift: usize,
    pub(crate) kir_scalar: KirScalar,
    pub(crate) signed: bool,
}

impl StackArraySpec {
    pub(crate) fn from_elem_ty(elem_ty: &str, len: usize) -> Option<Self> {
        if len == 0 || len > 256 {
            return None;
        }
        let short = elem_ty.rsplit('.').next().unwrap_or(elem_ty);
        let spec = match short {
            "Int8" => Self { len, elem_bytes: 1, shift: 0, kir_scalar: KirScalar::I64, signed: true },
            "UInt8" | "Byte" => Self { len, elem_bytes: 1, shift: 0, kir_scalar: KirScalar::I64, signed: false },
            "Bool" => Self { len, elem_bytes: 1, shift: 0, kir_scalar: KirScalar::I1, signed: false },
            "Int16" => Self { len, elem_bytes: 2, shift: 1, kir_scalar: KirScalar::I64, signed: true },
            "UInt16" => Self { len, elem_bytes: 2, shift: 1, kir_scalar: KirScalar::I64, signed: false },
            "Int32" => Self { len, elem_bytes: 4, shift: 2, kir_scalar: KirScalar::I64, signed: true },
            "UInt32" => Self { len, elem_bytes: 4, shift: 2, kir_scalar: KirScalar::I64, signed: false },
            "Int" | "Int64" | "ISize" | "UInt64" | "USize" => {
                Self { len, elem_bytes: 8, shift: 3, kir_scalar: KirScalar::I64, signed: true }
            }
            "Float" | "Float64" => {
                Self { len, elem_bytes: 8, shift: 3, kir_scalar: KirScalar::F64, signed: false }
            }
            _ => return None,
        };
        if spec.aligned_bytes() > 2048 {
            return None;
        }
        Some(spec)
    }

    pub(crate) fn aligned_bytes(self) -> usize {
        ((self.len * self.elem_bytes) + 7) & !7
    }

    pub(crate) fn narrow_kir_ty(self) -> Option<&'static str> {
        match self.elem_bytes {
            1 => Some("i8"),
            2 => Some("i16"),
            4 => Some("i32"),
            _ => None,
        }
    }
}

/// Per-function plan promoting eligible non-escaping `[T; N]` locals to zero-heap `stack_slot.noescape`.
#[derive(Debug, Default)]
pub(crate) struct StackArrayPlan {
    pub(crate) locals: BTreeMap<String, StackArraySpec>,
    pub(crate) val_to_local: BTreeMap<MirVal, String>,
    pub(crate) init_allocs: BTreeMap<MirVal, (String, StackArraySpec)>,
    pub(crate) init_fills: BTreeMap<MirVal, (String, StackArraySpec)>,
}

/// Sound fixed-point analysis finding local `[T; N]` variables that never escape and can live
/// directly in `stack_slot.noescape` with zero Perceus heap allocation and exact value semantics.
pub(crate) fn compute_stack_arrays(
    f: &MirFunction,
    chain_plan: &BlockChainPlan,
    escaping_locals: &BTreeSet<String>,
    meta: Option<&super::prep::KovaProgramMeta>,
) -> StackArrayPlan {
    let Some(fn_arrs) = meta.and_then(|m| m.local_fixed_arrays.get(&f.name)) else {
        return StackArrayPlan::default();
    };
    let param_names: BTreeSet<&str> = f.params.iter().map(|(n, _)| n.as_str()).collect();
    let mut diamond_locals: BTreeSet<&str> = BTreeSet::new();
    for ch in &chain_plan.chains {
        for step in &ch.steps {
            if let ChainStep::SelectDiamond { live_written, .. } = step {
                for ln in live_written {
                    diamond_locals.insert(ln.as_str());
                }
            }
        }
    }
    let mut eligible: BTreeMap<String, StackArraySpec> = BTreeMap::new();
    for (lname, (elem_ty, len)) in fn_arrs {
        if param_names.contains(lname.as_str())
            || escaping_locals.contains(lname)
            || diamond_locals.contains(lname.as_str())
        {
            continue;
        }
        if let Some(spec) = StackArraySpec::from_elem_ty(elem_ty, *len) {
            eligible.insert(lname.clone(), spec);
        }
    }
    if eligible.is_empty() {
        return StackArrayPlan::default();
    }

    let mut const_ints: BTreeMap<MirVal, i64> = BTreeMap::new();
    let mut val_uses: BTreeMap<MirVal, usize> = BTreeMap::new();
    let mut alloc_lens: BTreeMap<MirVal, usize> = BTreeMap::new();
    let mut fill_lens: BTreeMap<MirVal, usize> = BTreeMap::new();
    let mut load_local_of: BTreeMap<MirVal, String> = BTreeMap::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            visit_inst_uses(inst, &mut |v| {
                *val_uses.entry(v).or_insert(0) += 1;
            });
            match inst {
                MirInst::ConstInt { dst, val } => {
                    const_ints.insert(*dst, *val);
                }
                MirInst::AllocList { dst, elems } => {
                    alloc_lens.insert(*dst, elems.len());
                }
                MirInst::Call { dst, callee, args, .. }
                    if matches!(callee.as_str(), "list_filled" | "List.filled")
                        && args.len() == 2 =>
                {
                    if let Some(&n) = const_ints.get(&args[0])
                        && n > 0
                    {
                        fill_lens.insert(*dst, n as usize);
                    }
                }
                MirInst::LoadLocal { dst, name, .. } => {
                    load_local_of.insert(*dst, name.clone());
                }
                _ => {}
            }
        }
        visit_term_uses(&bb.term, &mut |v| {
            *val_uses.entry(v).or_insert(0) += 1;
        });
    }

    // Fixed-point disqualification: any escaping use or non-matching store removes the local.
    let mut changed = true;
    while changed && !eligible.is_empty() {
        changed = false;
        let mut disqualify: BTreeSet<String> = BTreeSet::new();
        let mut tracked_vals: BTreeMap<MirVal, String> = BTreeMap::new();
        for (v, ln) in &load_local_of {
            if eligible.contains_key(ln) {
                tracked_vals.insert(*v, ln.clone());
            }
        }
        for bb in &f.blocks {
            for inst in &bb.insts {
                if let MirInst::StoreLocal { name, val } = inst
                    && let Some(&spec) = eligible.get(name)
                {
                    let is_alloc_ok = alloc_lens.get(val) == Some(&spec.len)
                        && val_uses.get(val).copied().unwrap_or(0) == 1;
                    let is_fill_ok = fill_lens.get(val) == Some(&spec.len)
                        && val_uses.get(val).copied().unwrap_or(0) == 1;
                    let is_copy_ok = load_local_of.get(val).is_some_and(|src| {
                        eligible.get(src).is_some_and(|ss| {
                            ss.len == spec.len
                                && ss.elem_bytes == spec.elem_bytes
                                && ss.kir_scalar == spec.kir_scalar
                                && ss.signed == spec.signed
                        })
                    });
                    if !is_alloc_ok && !is_fill_ok && !is_copy_ok {
                        disqualify.insert(name.clone());
                    }
                }
            }
            for inst in &bb.insts {
                match inst {
                    MirInst::LoadIndex { target, index, .. } => {
                        if let Some(ln) = tracked_vals.get(index) {
                            disqualify.insert(ln.clone());
                        }
                        let _ = target;
                    }
                    MirInst::StoreIndex { index, val, .. } => {
                        if let Some(ln) = tracked_vals.get(index) {
                            disqualify.insert(ln.clone());
                        }
                        if let Some(ln) = tracked_vals.get(val) {
                            disqualify.insert(ln.clone());
                        }
                    }
                    MirInst::StoreLocal { name, val } => {
                        if let Some(src_ln) = tracked_vals.get(val) {
                            if !eligible.contains_key(name) {
                                disqualify.insert(src_ln.clone());
                            }
                        }
                    }
                    MirInst::Call { callee, args, .. } if callee == "len" && args.len() == 1 => {}
                    MirInst::RcMove { .. } => {}
                    _ => {
                        visit_inst_uses(inst, &mut |v| {
                            if let Some(ln) = tracked_vals.get(&v) {
                                disqualify.insert(ln.clone());
                            }
                        });
                    }
                }
            }
            visit_term_uses(&bb.term, &mut |v| {
                if let Some(ln) = tracked_vals.get(&v) {
                    disqualify.insert(ln.clone());
                }
            });
        }
        for dq in disqualify {
            if eligible.remove(&dq).is_some() {
                changed = true;
            }
        }
    }

    if eligible.is_empty() {
        return StackArrayPlan::default();
    }

    let mut plan = StackArrayPlan {
        locals: eligible,
        ..Default::default()
    };
    for (v, ln) in &load_local_of {
        if plan.locals.contains_key(ln) {
            plan.val_to_local.insert(*v, ln.clone());
        }
    }
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::StoreLocal { name, val } = inst
                && let Some(&spec) = plan.locals.get(name)
            {
                if alloc_lens.get(val) == Some(&spec.len) {
                    plan.init_allocs.insert(*val, (name.clone(), spec));
                } else if fill_lens.get(val) == Some(&spec.len) {
                    plan.init_fills.insert(*val, (name.clone(), spec));
                }
            }
        }
    }
    plan
}

fn emit_stack_array_elem_ptr(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    base_reg: &str,
    idx_reg: &str,
    spec: StackArraySpec,
) -> String {
    let ep = next_tmp("saep");
    if spec.shift == 0 {
        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", ep, base_reg, idx_reg);
    } else {
        let cs = next_tmp("sacs");
        let sh = next_tmp("sash");
        let _ = writeln!(body_out, "    {} = const.i64 {}", cs, spec.shift);
        let _ = writeln!(body_out, "    {} = shl.i64 {}, {}", sh, idx_reg, cs);
        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", ep, base_reg, sh);
    }
    ep
}

fn emit_stack_array_store_prepared(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    ep: &str,
    val_reg: &str,
    spec: StackArraySpec,
) {
    if let Some(nty) = spec.narrow_kir_ty() {
        let tr = next_tmp("satr");
        let _ = writeln!(body_out, "    {} = trunc.{} {}", tr, nty, val_reg);
        let _ = writeln!(body_out, "    store {}, {}, align {}", ep, tr, spec.elem_bytes);
    } else {
        let _ = writeln!(body_out, "    store {}, {}, align 8", ep, val_reg);
    }
}

fn prepare_stack_array_store_val(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    val: MirVal,
    have_ty: KirScalar,
    spec: StackArraySpec,
) -> String {
    let target_ty = if spec.kir_scalar == KirScalar::F64 {
        KirScalar::F64
    } else {
        KirScalar::I64
    };
    coerce_reg(body_out, next_tmp, used_bcast, reg_name(val), have_ty, target_ty)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_stack_array_init_fill(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    split_counter: &mut usize,
    bb_id: u32,
    base_reg: &str,
    spec: StackArraySpec,
    fill_val: MirVal,
    fill_ty: KirScalar,
) {
    let vreg = prepare_stack_array_store_val(body_out, next_tmp, used_bcast, fill_val, fill_ty, spec);
    if spec.len <= 8 {
        for i in 0..spec.len {
            let off = next_tmp("sao");
            let ep = next_tmp("saep");
            let _ = writeln!(body_out, "    {} = const.i64 {}", off, i * spec.elem_bytes);
            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", ep, base_reg, off);
            emit_stack_array_store_prepared(body_out, next_tmp, &ep, &vreg, spec);
        }
        return;
    }
    let sid = *split_counter;
    *split_counter += 1;
    let hdr_lbl = format!("safill_hdr_{}_{}", bb_id, sid);
    let bdy_lbl = format!("safill_bdy_{}_{}", bb_id, sid);
    let done_lbl = format!("safill_done_{}_{}", bb_id, sid);
    let z = next_tmp("saz");
    let iv = next_tmp("sai");
    let cn = next_tmp("san");
    let cond = next_tmp("sac");
    let c1 = next_tmp("sa1");
    let ni = next_tmp("sani");
    let _ = writeln!(body_out, "    {} = const.i64 0", z);
    let _ = writeln!(body_out, "    jmp {}({})", hdr_lbl, z);
    let _ = writeln!(body_out, "{}(i64 {}):", hdr_lbl, iv);
    let _ = writeln!(body_out, "    {} = const.i64 {}", cn, spec.len);
    let _ = writeln!(body_out, "    {} = icmp.slt.i1 {}, {}", cond, iv, cn);
    let _ = writeln!(body_out, "    br {}, {}(), {}()", cond, bdy_lbl, done_lbl);
    let _ = writeln!(body_out, "{}():", bdy_lbl);
    let ep = emit_stack_array_elem_ptr(body_out, next_tmp, base_reg, &iv, spec);
    emit_stack_array_store_prepared(body_out, next_tmp, &ep, &vreg, spec);
    let _ = writeln!(body_out, "    {} = const.i64 1", c1);
    let _ = writeln!(body_out, "    {} = add.nsw.i64 {}, {}", ni, iv, c1);
    let _ = writeln!(body_out, "    jmp {}({})", hdr_lbl, ni);
    let _ = writeln!(body_out, "{}():", done_lbl);
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_stack_array_init_alloc(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    split_counter: &mut usize,
    bb_id: u32,
    base_reg: &str,
    spec: StackArraySpec,
    elems: &[MirVal],
    emitted_tys: &BTreeMap<MirVal, KirScalar>,
) {
    if elems.len() > 8 && elems.iter().all(|e| *e == elems[0]) {
        let fty = emitted_tys.get(&elems[0]).copied().unwrap_or(spec.kir_scalar);
        emit_stack_array_init_fill(
            body_out,
            next_tmp,
            used_bcast,
            split_counter,
            bb_id,
            base_reg,
            spec,
            elems[0],
            fty,
        );
        return;
    }
    for (i, ev) in elems.iter().enumerate() {
        let ety = emitted_tys.get(ev).copied().unwrap_or(spec.kir_scalar);
        let vreg = prepare_stack_array_store_val(body_out, next_tmp, used_bcast, *ev, ety, spec);
        let off = next_tmp("sao");
        let ep = next_tmp("saep");
        let _ = writeln!(body_out, "    {} = const.i64 {}", off, i * spec.elem_bytes);
        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", ep, base_reg, off);
        emit_stack_array_store_prepared(body_out, next_tmp, &ep, &vreg, spec);
    }
}

pub(crate) fn emit_stack_array_copy(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    split_counter: &mut usize,
    bb_id: u32,
    dst_base: &str,
    src_base: &str,
    spec: StackArraySpec,
) {
    let nwords = spec.aligned_bytes() / 8;
    if nwords <= 8 {
        emit_copy_words(body_out, next_tmp, src_base, dst_base, nwords);
        return;
    }
    let sid = *split_counter;
    *split_counter += 1;
    let hdr_lbl = format!("sacpy_hdr_{}_{}", bb_id, sid);
    let bdy_lbl = format!("sacpy_bdy_{}_{}", bb_id, sid);
    let done_lbl = format!("sacpy_done_{}_{}", bb_id, sid);
    let z = next_tmp("scz");
    let iv = next_tmp("sci");
    let cn = next_tmp("scn");
    let cond = next_tmp("scc");
    let c3 = next_tmp("sc3");
    let off = next_tmp("sco");
    let sp = next_tmp("scsp");
    let dp = next_tmp("scdp");
    let w = next_tmp("scw");
    let c1 = next_tmp("sc1");
    let ni = next_tmp("scni");
    let _ = writeln!(body_out, "    {} = const.i64 0", z);
    let _ = writeln!(body_out, "    jmp {}({})", hdr_lbl, z);
    let _ = writeln!(body_out, "{}(i64 {}):", hdr_lbl, iv);
    let _ = writeln!(body_out, "    {} = const.i64 {}", cn, nwords);
    let _ = writeln!(body_out, "    {} = icmp.slt.i1 {}, {}", cond, iv, cn);
    let _ = writeln!(body_out, "    br {}, {}(), {}()", cond, bdy_lbl, done_lbl);
    let _ = writeln!(body_out, "{}():", bdy_lbl);
    let _ = writeln!(body_out, "    {} = const.i64 3", c3);
    let _ = writeln!(body_out, "    {} = shl.i64 {}, {}", off, iv, c3);
    let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", sp, src_base, off);
    let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", dp, dst_base, off);
    let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", w, sp);
    let _ = writeln!(body_out, "    store {}, {}, align 8", dp, w);
    let _ = writeln!(body_out, "    {} = const.i64 1", c1);
    let _ = writeln!(body_out, "    {} = add.nsw.i64 {}, {}", ni, iv, c1);
    let _ = writeln!(body_out, "    jmp {}({})", hdr_lbl, ni);
    let _ = writeln!(body_out, "{}():", done_lbl);
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_stack_array_load(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    split_counter: &mut usize,
    bb_id: u32,
    dst: MirVal,
    base_reg: &str,
    idx_reg: &str,
    spec: StackArraySpec,
    proved_in_bounds: bool,
) {
    if !proved_in_bounds {
        let sid = *split_counter;
        *split_counter += 1;
        let ok_lbl = format!("sag_ok_{}_{}", bb_id, sid);
        let oob_lbl = format!("sag_oob_{}_{}", bb_id, sid);
        let cn = next_tmp("san");
        let oob = next_tmp("saoob");
        let _ = writeln!(body_out, "    {} = const.i64 {}", cn, spec.len);
        let _ = writeln!(body_out, "    {} = icmp.uge.i1 {}, {}", oob, idx_reg, cn);
        let _ = writeln!(body_out, "    br.cold {}, {}(), {}()", oob, oob_lbl, ok_lbl);
        let _ = writeln!(body_out, "{}():", oob_lbl);
        let _ = writeln!(body_out, "    trap 2");
        let _ = writeln!(body_out, "{}():", ok_lbl);
    }
    let ep = emit_stack_array_elem_ptr(body_out, next_tmp, base_reg, idx_reg, spec);
    if let Some(nty) = spec.narrow_kir_ty() {
        let raw = next_tmp("saraw");
        let _ = writeln!(body_out, "    {} = load.{} {}, align {}", raw, nty, ep, spec.elem_bytes);
        if spec.kir_scalar == KirScalar::I1 {
            let ext = next_tmp("sabz");
            let c0 = next_tmp("sab0");
            let _ = writeln!(body_out, "    {} = zext.i64 {}", ext, raw);
            let _ = writeln!(body_out, "    {} = const.i64 0", c0);
            let _ = writeln!(body_out, "    {} = icmp.ne.i1 {}, {}", reg_name(dst), ext, c0);
        } else {
            let ext_op = if spec.signed { "sext" } else { "zext" };
            let _ = writeln!(body_out, "    {} = {}.i64 {}", reg_name(dst), ext_op, raw);
        }
    } else {
        let _ = writeln!(
            body_out,
            "    {} = load.{} {}, align 8",
            reg_name(dst),
            spec.kir_scalar.kir_name(),
            ep
        );
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_stack_array_store(
    body_out: &mut String,
    next_tmp: &mut dyn FnMut(&str) -> String,
    used_bcast: &mut bool,
    split_counter: &mut usize,
    bb_id: u32,
    base_reg: &str,
    idx_reg: &str,
    val: MirVal,
    val_ty: KirScalar,
    spec: StackArraySpec,
    proved_in_bounds: bool,
) {
    if !proved_in_bounds {
        let sid = *split_counter;
        *split_counter += 1;
        let ok_lbl = format!("sas_ok_{}_{}", bb_id, sid);
        let oob_lbl = format!("sas_oob_{}_{}", bb_id, sid);
        let cn = next_tmp("san");
        let oob = next_tmp("saoob");
        let _ = writeln!(body_out, "    {} = const.i64 {}", cn, spec.len);
        let _ = writeln!(body_out, "    {} = icmp.uge.i1 {}, {}", oob, idx_reg, cn);
        let _ = writeln!(body_out, "    br.cold {}, {}(), {}()", oob, oob_lbl, ok_lbl);
        let _ = writeln!(body_out, "{}():", oob_lbl);
        let _ = writeln!(body_out, "    trap 2");
        let _ = writeln!(body_out, "{}():", ok_lbl);
    }
    let vreg = prepare_stack_array_store_val(body_out, next_tmp, used_bcast, val, val_ty, spec);
    let ep = emit_stack_array_elem_ptr(body_out, next_tmp, base_reg, idx_reg, spec);
    emit_stack_array_store_prepared(body_out, next_tmp, &ep, &vreg, spec);
}

/// Returns a bitmask of slot indices (`slot < 64`) holding Perceus COW `List`/`Bytes` fields
/// for a known heap record `rec_tn` (returns `None` if not a record or has zero COW fields).
pub(crate) fn record_cow_mask_from_meta(
    rec_tn: Option<&str>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&super::prep::KovaProgramMeta>,
) -> Option<u64> {
    let tn = rec_tn?.trim();
    let m = meta?;
    let fields = m.record_fields.get(tn).or_else(|| {
        let base = strip_type_generics(tn);
        m.record_fields.get(&base)
    })?;
    let mut mask = 0u64;
    for (slot, (_, fty)) in fields.iter().enumerate() {
        if slot < 64 && is_cow_rc_ty(Some(fty.as_str()), flat_pod_enabled, meta) {
            mask |= 1u64 << slot;
        }
    }
    (mask != 0).then_some(mask)
}

/// If `list_tn` is `List[Rec]` where `Rec` is a heap record with COW `List`/`Bytes` fields,
/// returns `Some(cow_slot_mask)` for `Rec`.
pub(crate) fn list_elem_cow_rec_mask_from_meta(
    list_tn: Option<&str>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&super::prep::KovaProgramMeta>,
) -> Option<u64> {
    let tn = list_tn?;
    let elem = extract_generic_arg(tn, "List", 0)?;
    record_cow_mask_from_meta(Some(elem.as_str()), flat_pod_enabled, meta)
}

/// Emit `call.void @kova_taut_mark_list_records_shared(vreg)` when `tn_opt` is a `List[Rec]`
/// whose element record has COW `List`/`Bytes` fields, preventing stale `ptr[-8] == 3` markers.
pub(crate) fn emit_mark_list_records_shared_if_needed(
    body_out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    vreg: &str,
    tn_opt: Option<&str>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&super::prep::KovaProgramMeta>,
) {
    if list_elem_cow_rec_mask_from_meta(tn_opt, flat_pod_enabled, meta).is_some() {
        extern_decls.insert(
            "kova_taut_mark_list_records_shared".to_string(),
            "extern fn @kova_taut_mark_list_records_shared(ptr<as0>) -> () cc(c)".to_string(),
        );
        let _ = writeln!(body_out, "    call.void @kova_taut_mark_list_records_shared({})", vreg);
    }
}

/// Mark a heap record pointer's 1-word pre-header (`ptr[-8]`) as exclusively owned by a single
/// container/record/enum slot (`1 -> 3`, `{2, 3} -> 2` absorbing) when it holds COW fields.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_mark_record_slot_owned(
    body_out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    next_tmp: &mut impl FnMut(&str) -> String,
    vreg: &str,
    tn_opt: Option<&str>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&super::prep::KovaProgramMeta>,
    uses_taut_rt: bool,
) {
    if !uses_taut_rt || !layouts.is_known_heap_record(tn_opt, unboxed_scalar_records) {
        return;
    }
    if record_cow_mask_from_meta(tn_opt, flat_pod_enabled, meta).is_none() {
        emit_mark_record_shared(body_out, next_tmp, vreg, tn_opt, layouts, unboxed_scalar_records, uses_taut_rt);
        return;
    }
    extern_decls.insert(
        "kova_taut_mark_rec_slot_owned".to_string(),
        "extern fn @kova_taut_mark_rec_slot_owned(ptr<as0>) -> () cc(c)".to_string(),
    );
    let _ = writeln!(body_out, "    call.void @kova_taut_mark_rec_slot_owned({})", vreg);
}

/// Promote an exclusive slot-owned heap record (`ptr[-8] == 3`) back to local-unique (`1`)
/// when moving it out of a dying single-use enum (`Ok(v)` / `Some(v)`), leaving shared (`2`) unchanged.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_promote_record_slot_to_local(
    body_out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    vreg: &str,
    tn_opt: Option<&str>,
    layouts: &LayoutTables,
    unboxed_scalar_records: &BTreeSet<String>,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&super::prep::KovaProgramMeta>,
    uses_taut_rt: bool,
) {
    if !uses_taut_rt
        || !layouts.is_known_heap_record(tn_opt, unboxed_scalar_records)
        || record_cow_mask_from_meta(tn_opt, flat_pod_enabled, meta).is_none()
    {
        return;
    }
    extern_decls.insert(
        "kova_taut_promote_rec_to_local".to_string(),
        "extern fn @kova_taut_promote_rec_to_local(ptr<as0>) -> () cc(c)".to_string(),
    );
    let _ = writeln!(body_out, "    call.void @kova_taut_promote_rec_to_local({})", vreg);
}

/// Before overwriting a slot holding a heap record with COW fields, release the overwritten
/// record's COW fields iff `old != NULL && old != new && old[-8] == 3` (and when `parent_rec`
/// is provided, also guarded by `parent_rec[-8] == 1`).
pub(crate) fn emit_drop_exclusive_rec_cows(
    body_out: &mut String,
    extern_decls: &mut BTreeMap<String, String>,
    next_tmp: &mut dyn FnMut(&str) -> String,
    parent_rec: Option<&str>,
    slot_ptr: &str,
    new_val: &str,
    cow_mask: u64,
) {
    let oldr = next_tmp("oldr");
    let cm = next_tmp("cmask");
    if let Some(parent) = parent_rec {
        extern_decls.insert(
            "kova_taut_drop_parent_rec_cows".to_string(),
            "extern fn @kova_taut_drop_parent_rec_cows(ptr<as0>, ptr<as0>, ptr<as0>, i64) -> () cc(c)"
                .to_string(),
        );
        let _ = writeln!(
            body_out,
            "    {} = load.ptr<as0> {}, align 8\n    {} = const.i64 {}\n    call.void @kova_taut_drop_parent_rec_cows({}, {}, {}, {})",
            oldr, slot_ptr, cm, cow_mask as i64, parent, oldr, new_val, cm
        );
    } else {
        extern_decls.insert(
            "kova_taut_drop_exclusive_rec_cows".to_string(),
            "extern fn @kova_taut_drop_exclusive_rec_cows(ptr<as0>, ptr<as0>, i64) -> () cc(c)"
                .to_string(),
        );
        let _ = writeln!(
            body_out,
            "    {} = load.ptr<as0> {}, align 8\n    {} = const.i64 {}\n    call.void @kova_taut_drop_exclusive_rec_cows({}, {}, {})",
            oldr, slot_ptr, cm, cow_mask as i64, oldr, new_val, cm
        );
    }
}

/// Plan for safely reclaiming overwritten COW `List`/`Bytes` slots (`StoreLocal` `rc_dec` of the
/// previous owned buffer, paired with null-zeroing the slot on ownership-transferring dead moves).
#[derive(Debug, Default)]
pub(crate) struct OverwriteReclaimPlan {
    pub(crate) locals: BTreeSet<String>,
    pub(crate) readonly_only_loads: BTreeSet<MirVal>,
}

/// Identify local / `inout` COW `List`/`Bytes` slots that are reassigned and satisfy the strict
/// slot-ownership invariant (slot always holds either `NULL` or a +1 owned Perceus handle).
#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_reclaim_overwrite_locals(
    f: &MirFunction,
    sigs: &BTreeMap<String, FnSig>,
    chain_plan: &BlockChainPlan,
    local_tys: &BTreeMap<String, KirScalar>,
    local_ty_names: &BTreeMap<String, String>,
    ssa_locals: &BTreeMap<String, super::ssa_opt::SsaLocalMode>,
    stack_arrays: &StackArrayPlan,
    escaping_locals: &BTreeSet<String>,
    inout_param_map: &BTreeMap<String, usize>,
    unique_local_lists: &BTreeSet<String>,
    entry_unique_inout_lists: &BTreeSet<String>,
    val_live_local_copy: &BTreeSet<MirVal>,
    mvs_cow: &super::validate::MvsCowInfo,
    flat_pod_enabled: &BTreeSet<String>,
    meta: Option<&super::prep::KovaProgramMeta>,
    uses_taut_rt: bool,
) -> OverwriteReclaimPlan {
    let mut plan = OverwriteReclaimPlan::default();
    if !uses_taut_rt {
        return plan;
    }
    let is_rc_buf = |tn: Option<&str>| -> bool {
        is_known_list_ty_name(tn)
            || flat_pod_list_words_if_enabled(tn, flat_pod_enabled, meta).is_some()
            || tn.is_some_and(|t| strip_type_generics(t) == "Bytes")
    };
    let param_names: BTreeSet<&str> = f.params.iter().map(|(n, _)| n.as_str()).collect();
    let entry_bid = f.blocks.first().map(|b| b.id);
    let mut diamond_written: BTreeSet<String> = BTreeSet::new();
    for ch in &chain_plan.chains {
        for step in &ch.steps {
            if let super::ssa_opt::ChainStep::SelectDiamond { live_written, .. } = step {
                diamond_written.extend(live_written.iter().cloned());
            }
        }
    }
    let mut store_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut has_non_entry_store: BTreeSet<String> = BTreeSet::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::StoreLocal { name, .. } = inst {
                *store_counts.entry(name.clone()).or_insert(0) += 1;
                if Some(bb.id) != entry_bid {
                    has_non_entry_store.insert(name.clone());
                }
            }
        }
    }
    for (name, &lty) in local_tys {
        if lty != KirScalar::Ptr
            || name.starts_with("__mir_rmw_")
            || ssa_locals.contains_key(name)
            || stack_arrays.locals.contains_key(name)
            || escaping_locals.contains(name)
            || unique_local_lists.contains(name)
            || entry_unique_inout_lists.contains(name)
            || diamond_written.contains(name)
        {
            continue;
        }
        if !is_rc_buf(local_ty_names.get(name).map(String::as_str)) {
            continue;
        }
        let is_inout = inout_param_map.contains_key(name);
        if !is_inout && param_names.contains(name.as_str()) {
            continue;
        }
        let sc = store_counts.get(name).copied().unwrap_or(0);
        if is_inout {
            if sc == 0 {
                continue;
            }
        } else if sc < 2 && !has_non_entry_store.contains(name) {
            continue;
        }
        if !mvs_cow.fn_has_mutation && !mvs_cow.may_mutate_or_escape_locals.contains(name) {
            continue;
        }
        plan.locals.insert(name.clone());
    }
    if plan.locals.is_empty() {
        return plan;
    }

    // Track dead-move `LoadLocal`s on `plan.locals` that are ONLY read (never move ownership).
    let mut cand_loads: BTreeSet<MirVal> = BTreeSet::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::LoadLocal { dst, name, .. } = inst
                && plan.locals.contains(name)
                && !val_live_local_copy.contains(dst)
            {
                cand_loads.insert(*dst);
            }
        }
    }
    let mut non_ro: BTreeSet<MirVal> = BTreeSet::new();
    let mut used_any: BTreeSet<MirVal> = BTreeSet::new();
    let mut note = |v: MirVal, ro: bool| {
        if cand_loads.contains(&v) {
            used_any.insert(v);
            if !ro {
                non_ro.insert(v);
            }
        }
    };
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::LoadIndex { target, index, .. } => {
                    note(*target, true);
                    note(*index, true);
                }
                MirInst::BinOp { lhs, rhs, .. } => {
                    note(*lhs, true);
                    note(*rhs, true);
                }
                MirInst::UnaryOp { operand, .. } | MirInst::CastInt { operand, .. } => {
                    note(*operand, true);
                }
                MirInst::Call { callee, args, .. } => {
                    let ro = is_readonly_builtin_name(callee)
                        || sigs.get(callee).is_some_and(super::validate::is_non_escaping_readonly_sig);
                    for a in args {
                        note(*a, ro);
                    }
                }
                MirInst::MethodCall { receiver, method, args, inout_slot, inout_field, .. } => {
                    let ro = inout_slot.is_none()
                        && inout_field.is_none()
                        && is_readonly_method_name(method);
                    note(*receiver, ro);
                    for a in args {
                        note(*a, ro);
                    }
                }
                _ => {
                    visit_inst_uses(inst, &mut |v| note(v, false));
                }
            }
        }
        visit_term_uses(&bb.term, &mut |v| note(v, false));
    }
    for v in cand_loads {
        if used_any.contains(&v) && !non_ro.contains(&v) {
            plan.readonly_only_loads.insert(v);
        }
    }
    plan
}
