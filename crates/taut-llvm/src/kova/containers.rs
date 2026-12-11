//! Container (`AllocList`, `LoadIndex`, `StoreIndex`) Lowering for Kova KIR Backend.
//! Extracted from `lower.rs` (`D-41`) so core SSA lowering and container/flat-POD fast paths evolve cleanly.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use taut_mir::{BasicBlock, MirFunction, MirInst, MirVal};

use super::analysis::*;
use super::ssa_opt::*;
use super::microkernel::MicrokernelSet;
use super::types::*;
use super::validate::MvsCowInfo;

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
    pub(crate) flat_pod_enabled: &'a BTreeSet<String>,
    pub(crate) flat_i32_enabled: &'a BTreeSet<String>,
    pub(crate) inline_pod_plan: &'a InlinePodPlan,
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
    let _ = (layouts, val_tys, val_live_local_copy, mvs_cow, inline_pod_plan, val_local_origin);
    match inst {
        MirInst::AllocList { dst, elems } => {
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
            } else if flat_i32_list_signed_if_enabled(dst_tn, &flat_i32_enabled).is_some() {
                extern_decls.insert(
                    "kova_taut_flat_i32_list_new".to_string(),
                    "extern fn @kova_taut_flat_i32_list_new(i64) -> (ptr<as0>) cc(c)".to_string(),
                );
                let cap_r = next_tmp("i32cap");
                let mut cur = next_tmp("i32lst");
                let _ = writeln!(body_out, "    {} = const.i64 {}", cap_r, elems.len().max(8));
                let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_flat_i32_list_new({})", cur, cap_r);
                if !elems.is_empty() {
                    let mk = microkernels.require("__kova_mk_flat_i32_push");
                    for ev in elems {
                        let nxt = next_tmp("i32lst");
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
                            if uses_taut_rt
                                && (val_live_local_copy.contains(ev) || mvs_cow.val_borrowed_extract.contains(ev))
                            {
                                emit_cow_rc_inc(body_out, extern_decls, &reg_name(*ev), val_ty_names.get(ev).map(String::as_str), &flat_pod_enabled, opts.meta.as_ref());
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
                    let _ = writeln!(body_out, "    {} = icmp.ult.i1 {}, {}", ok, ireg, ln);
                    let _ = writeln!(body_out, "    br {}, {}(), {}()", ok, ok_lbl, oob_lbl);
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
            } else if let Some(is_signed) = flat_i32_list_signed_if_enabled(target_tn, &flat_i32_enabled) {
                emit_flat_i32_load_index(
                    body_out,
                    &mut next_tmp,
                    split_counter,
                    bb.id.0,
                    *dst,
                    &treg,
                    &ireg,
                    is_signed,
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
                    let _ = writeln!(body_out, "    {} = icmp.ult.i1 {}, {}", ok, ireg, ln);
                    let _ = writeln!(body_out, "    br {}, {}(), {}()", ok, ok_lbl, oob_lbl);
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
            if uses_taut_rt
                && vty == KirScalar::Ptr
                && !val_local_origin.get(val).is_some_and(|s| s.starts_with("__mir_rmw_"))
                && (val_live_local_copy.contains(val) || mvs_cow.val_borrowed_extract.contains(val))
            {
                emit_cow_rc_inc(body_out, extern_decls, &reg_name(*val), val_ty_names.get(val).map(String::as_str), &flat_pod_enabled, opts.meta.as_ref());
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
                        let _ = writeln!(body_out, "    {} = icmp.ult.i1 {}, {}", ok, ireg, ln);
                        let _ = writeln!(body_out, "    br {}, {}(), {}()", ok, ok_lbl, oob_lbl);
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
                    extern_decls.insert(
                        "kova_taut_flat_pod_set".to_string(),
                        "extern fn @kova_taut_flat_pod_set(ptr<as0>, i64, i64, ptr<as0>) -> (ptr<as0>) cc(c)"
                            .to_string(),
                    );
                    let sid = *split_counter;
                    *split_counter += 1;
                    let fast_lbl = format!("fpset_fast_{}_{}", bb.id.0, sid);
                    let slow_lbl = format!("fpset_slow_{}_{}", bb.id.0, sid);
                    let done_lbl = format!("fpset_done_{}_{}", bb.id.0, sid);
                    let rc = next_tmp("rc");
                    let c1 = next_tmp("c_uniq");
                    let u1 = next_tmp("u1");
                    let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", rc, cur_p);
                    let _ = writeln!(body_out, "    {} = const.i64 4294967297", c1);
                    let _ = writeln!(body_out, "    {} = icmp.eq.i1 {}, {}", u1, rc, c1);
                    if *proved_in_bounds {
                        let _ = writeln!(body_out, "    br {}, {}(), {}()", u1, fast_lbl, slow_lbl);
                    } else {
                        let c16 = next_tmp("c16");
                        let lp = next_tmp("lp");
                        let ln = next_tmp("ln");
                        let ok = next_tmp("ok");
                        let go = next_tmp("go");
                        let ld_op = if len_is_inv { "load.invariant.i64" } else { "load.i64" };
                        let _ = writeln!(body_out, "    {} = const.i64 16", c16);
                        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", lp, cur_p, c16);
                        let _ = writeln!(body_out, "    {} = {} {}, align 8", ln, ld_op, lp);
                        let _ = writeln!(body_out, "    {} = icmp.ult.i1 {}, {}", ok, ireg, ln);
                        let _ = writeln!(body_out, "    {} = and.i1 {}, {}", go, u1, ok);
                        let _ = writeln!(body_out, "    br {}, {}(), {}()", go, fast_lbl, slow_lbl);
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
                        "    {} = call.ptr<as0> @kova_taut_flat_pod_set({}, {}, {}, {})",
                        upd_p, cur_p, ireg, ebs, vreg
                    );
                    let _ = writeln!(body_out, "    store {}, {}, align 8", sreg, upd_p);
                    let _ = writeln!(body_out, "    jmp {}()", done_lbl);
                    let _ = writeln!(body_out, "{}():", done_lbl);
                }
            } else if flat_i32_list_signed_if_enabled(target_tn, &flat_i32_enabled).is_some() {
                let val_i64 = coerce_reg(body_out, &mut next_tmp, used_bcast, reg_name(*val), vty, KirScalar::I64);
                emit_flat_i32_store_index(
                    body_out,
                    &mut next_tmp,
                    extern_decls,
                    split_counter,
                    bb.id.0,
                    sreg,
                    &cur_p,
                    &ireg,
                    &val_i64,
                    *proved_in_bounds,
                    len_is_inv,
                    is_unique_owned,
                );
            } else if uses_taut_rt && is_known_list_ty_name(target_tn) {
                emit_std_list_store_index(
                    body_out,
                    &mut next_tmp,
                    extern_decls,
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
