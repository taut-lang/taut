//! Method-Call Lowering (`MirInst::MethodCall`) for the Kova KIR Backend.
//! Split from `calls.rs` (`H15`) so direct calls/builtins and method dispatch stay modular.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use taut_mir::MirInst;

use super::calls::CallEmitCtx;
use super::containers::emit_promoted_push_in_loop;
use super::flat_enum::{
    emit_flat_enum_push, emit_pack_pod_from_ptr_to_slot, emit_pack_pod_fvals_into,
    flat_pod_stride_words, packed_pod_for_list,
};
use super::record_cow::emit_rec_rc_inc;
use super::types::*;
use super::validate::{
    emit_cow_rc_inc, emit_ensure_unique_record, emit_mark_list_records_shared_if_rc_shared,
};

pub(crate) fn emit_method_call(ctx: &mut CallEmitCtx<'_>, inst: &MirInst) -> Result<(), String> {
    let f = ctx.f;
    let bb = ctx.bb;
    let ii = ctx.ii;
    let sigs = ctx.sigs;
    let layouts = &mut *ctx.layouts;
    let opts = ctx.opts;
    let uses_taut_rt = ctx.uses_taut_rt;
    let val_tys = ctx.val_tys;
    let val_ty_names = ctx.val_ty_names;
    let local_ty_names = ctx.local_ty_names;
    let emitted_tys = &mut *ctx.emitted_tys;
    let val_field_origin = ctx.val_field_origin;
    let val_local_origin = ctx.val_local_origin;
    let val_live_local_copy = ctx.val_live_local_copy;
    let mvs_cow = ctx.mvs_cow;
    let mutated_locals = ctx.mutated_locals;
    let unique_local_lists = ctx.unique_local_lists;
    let unique_local_records = ctx.unique_local_records;
    let tracked_borrow_locals = ctx.tracked_borrow_locals;
    let record_drop_graph = ctx.record_drop_graph;
    let needed_rec_drop_helpers = &mut *ctx.needed_rec_drop_helpers;
    let needed_cow_clone_helpers = &mut *ctx.needed_cow_clone_helpers;
    let unboxed_scalar_records = ctx.unboxed_scalar_records;
    let borrowed_flat_loads = ctx.borrowed_flat_loads;
    let flat_pod_enabled = ctx.flat_pod_enabled;
    let flat_i32_enabled = ctx.flat_i32_enabled;
    let inline_pod_fields = ctx.inline_pod_fields;
    let fresh_enum_return_fns = ctx.fresh_enum_return_fns;
    let push_loops = ctx.push_loops;
    let promoted_push_cur = &mut *ctx.promoted_push_cur;
    let slot_regs = ctx.slot_regs;
    let mut extern_decls = &mut *ctx.extern_decls;
    let microkernels = &mut *ctx.microkernels;
    let mut body_out = &mut *ctx.body_out;
    let next_tmp_fn = &mut *ctx.next_tmp;
    let mut next_tmp = |prefix: &str| -> String { next_tmp_fn(prefix) };
    let mut split_counter = *ctx.split_counter;
    let mut used_bcast = *ctx.used_bcast;

    match inst {
                    MirInst::MethodCall {
                        dst,
                        receiver,
                        method,
                        args,
                        inout_slot,
                        inout_field,
                        ..
                    } => {
                        let rreg = reg_name(*receiver);
                        let mut updated_recv: Option<String> = None;
                        // MVS Record CoW: if a mutating method (`inout_field` or field-origin
                        // receiver on a mutating builtin) targets a field of a non-unique record,
                        // clone the parent record FIRST (also `rc_inc`ing its COW List/Bytes
                        // fields so `push`/`pop`/`bytes_set` triggers Perceus CoW cleanly!).
                        let mut cloned_field_parent: Option<String> = None;
                        if let Some(slot_name) = inout_slot
                            && slot_name.starts_with("__mir_rmw_")
                            && (matches!(
                                method.as_str(),
                                "push"
                                    | "pop"
                                    | "clear"
                                    | "bytes_set"
                                    | "append"
                                    | "append_range"
                                    | "extend"
                                    | "push_text"
                                    | "copy_range"
                                    | "push_u16_le"
                                    | "push_u32_le"
                                    | "push_u64_le"
                                    | "push_u16_be"
                                    | "push_u32_be"
                                    | "push_u64_be"
                                    | "write_u16_le"
                                    | "write_u32_le"
                                    | "write_u64_le"
                                    | "write_u16_be"
                                    | "write_u32_be"
                                    | "write_u64_be"
                            ) || resolve_method_sig(
                                sigs,
                                val_ty_names.get(receiver).map(String::as_str),
                                method,
                            )
                            .is_some_and(|ms| ms.inout_indices.contains(&0)))
                        {
                            let r_tn = local_ty_names
                                .get(slot_name)
                                .or_else(|| val_ty_names.get(receiver))
                                .map(String::as_str);
                            super::record_cow::emit_rmw_parent_cow_guard(
                                &mut body_out,
                                &mut extern_decls,
                                &mut next_tmp,
                                slot_name,
                                &rreg,
                                r_tn,
                                mvs_cow,
                                flat_pod_enabled,
                                opts.meta.as_ref(),
                                uses_taut_rt,
                            );
                        }
                        if let Some((slot_name, fname)) = inout_field
                            && !unique_local_records.contains(slot_name)
                            && let Some((sreg, _)) = slot_regs.get(slot_name)
                        {
                            let slot_tn = local_ty_names.get(slot_name).map(String::as_str);
                            if let Some((nw, ftys)) =
                                layouts.record_layout_for_clone(slot_tn, Some(fname))
                            {
                                let cur = next_tmp("mfrec");
                                let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", cur, sreg);
                                let _ = emit_ensure_unique_record(
                                    &mut body_out,
                                    &mut extern_decls,
                                    needed_cow_clone_helpers,
                                    &mut next_tmp,
                                    &mut split_counter,
                                    bb.id.0,
                                    &cur,
                                    slot_tn,
                                    nw,
                                    &ftys,
                                    None,
                                    Some(sreg.as_str()),
                                    tracked_borrow_locals.contains(slot_name),
                                    layouts,
                                    unboxed_scalar_records,
                                    flat_pod_enabled,
                                    opts.meta.as_ref(),
                                    uses_taut_rt,
                                );
                            }
                        } else if inout_slot.is_none()
                            && inout_field.is_none()
                            && let Some((ftarget, fname)) = val_field_origin.get(receiver)
                            && !val_local_origin
                                .get(ftarget)
                                .is_some_and(|ln| unique_local_records.contains(ln))
                            && (matches!(
                                method.as_str(),
                                "push"
                                    | "pop"
                                    | "clear"
                                    | "bytes_set"
                                    | "append"
                                    | "append_range"
                                    | "extend"
                                    | "push_text"
                                    | "copy_range"
                                    | "push_u16_le"
                                    | "push_u32_le"
                                    | "push_u64_le"
                                    | "push_u16_be"
                                    | "push_u32_be"
                                    | "push_u64_be"
                                    | "write_u16_le"
                                    | "write_u32_le"
                                    | "write_u64_le"
                                    | "write_u16_be"
                                    | "write_u32_be"
                                    | "write_u64_be"
                            ) || resolve_method_sig(
                                sigs,
                                val_ty_names.get(receiver).map(String::as_str),
                                method,
                            )
                            .is_some_and(|ms| ms.inout_indices.contains(&0)))
                        {
                            let rec_tn = val_ty_names.get(ftarget).map(String::as_str);
                            if let Some((nw, ftys)) =
                                layouts.record_layout_for_clone(rec_tn, Some(fname))
                            {
                                let base_p = coerce_reg(
                                    &mut body_out,
                                    &mut next_tmp,
                                    &mut used_bcast,
                                    reg_name(*ftarget),
                                    emitted_tys.get(ftarget).copied().unwrap_or(KirScalar::Ptr),
                                    KirScalar::Ptr,
                                );
                                let psreg = val_local_origin
                                    .get(ftarget)
                                    .and_then(|pln| slot_regs.get(pln))
                                    .map(|(r, _)| r.as_str());
                                let rel_tb = val_local_origin
                                    .get(ftarget)
                                    .is_some_and(|pln| tracked_borrow_locals.contains(pln));
                                let uniq = emit_ensure_unique_record(
                                    &mut body_out,
                                    &mut extern_decls,
                                    needed_cow_clone_helpers,
                                    &mut next_tmp,
                                    &mut split_counter,
                                    bb.id.0,
                                    &base_p,
                                    rec_tn,
                                    nw,
                                    &ftys,
                                    None,
                                    psreg,
                                    rel_tb,
                                    layouts,
                                    unboxed_scalar_records,
                                    flat_pod_enabled,
                                    opts.meta.as_ref(),
                                    uses_taut_rt,
                                );
                                cloned_field_parent = Some(uniq);
                            }
                        }

                        if method == "push" && args.len() == 1 {
                            let recv_tn = val_ty_names.get(receiver).map(String::as_str);
                            let flat_w = recv_tn
                                .and_then(|tn| extract_generic_arg(tn, "List", 0))
                                .filter(|e| flat_pod_enabled.contains(e) || flat_pod_enabled.contains(&strip_type_generics(e)))
                                .and_then(|_| flat_pod_list_words(recv_tn, opts.meta.as_ref()));
                            let is_flat_enum = ctx.flat_enums.is_flat_enum_list(recv_tn);
                            if uses_taut_rt
                                && flat_w.is_none()
                                && !is_flat_enum
                                && emitted_tys.get(&args[0]).copied() == Some(KirScalar::Ptr)
                            {
                                let vtn = val_ty_names.get(&args[0]).map(String::as_str);
                                let is_aliased = val_live_local_copy.contains(&args[0])
                                    || mvs_cow.val_borrowed_extract.contains(&args[0]);
                                if is_aliased {
                                    emit_cow_rc_inc(
                                        &mut body_out,
                                        &mut extern_decls,
                                        &reg_name(args[0]),
                                        vtn,
                                        flat_pod_enabled,
                                        opts.meta.as_ref(),
                                    );
                                }
                                if !borrowed_flat_loads.contains(&args[0])
                                    && !inline_pod_fields.contains_key(&args[0])
                                    && !ctx.rec_rc.is_owned_move(&args[0])
                                {
                                    emit_rec_rc_inc(
                                        &mut body_out,
                                        &mut extern_decls,
                                        &reg_name(args[0]),
                                        vtn,
                                        layouts,
                                        unboxed_scalar_records,
                                        uses_taut_rt,
                                    );
                                }
                            }
                            if let Some(&(hdr_bb, li)) = push_loops.push_sites.get(&(bb.id, ii))
                                && let Some(ploop) = push_loops.by_hdr.get(&hdr_bb)
                                && let Some(slot_name) = inout_slot
                                && let Some((sreg, _)) = slot_regs.get(slot_name)
                            {
                                let pl = &ploop.lists[li];
                                let next_triple = emit_promoted_push_in_loop(
                                    &mut body_out,
                                    &mut next_tmp,
                                    &mut used_bcast,
                                    microkernels,
                                    &mut split_counter,
                                    bb.id.0,
                                    pl,
                                    sreg,
                                    args[0],
                                    uses_taut_rt && ctx.fresh_temp_recs.contains(&args[0]),
                                    emitted_tys,
                                    inline_pod_fields,
                                    &mut extern_decls,
                                );
                                promoted_push_cur.insert((hdr_bb, li), next_triple);
                                let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                            } else {
                            let is_uniq_push = inout_slot
                                .as_ref()
                                .is_some_and(|s| unique_local_lists.contains(s))
                                || val_local_origin
                                    .get(receiver)
                                    .is_some_and(|ln| unique_local_lists.contains(ln));
                            let vty = val_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64);
                            let upd = next_tmp("pushr");
                            if let Some(nw) = flat_w {
                                let packed_opt = packed_pod_for_list(recv_tn, ctx.packed_pod_layouts);
                                let stride_words = flat_pod_stride_words(recv_tn, nw, ctx.packed_pod_layouts);
                                if let Some(pk) = packed_opt {
                                    let push_src = if let Some(fvals) = inline_pod_fields.get(&args[0]) && fvals.len() == nw {
                                        let slot = next_tmp("pkbuf");
                                        let _ = writeln!(body_out, "    {} = stack_slot.noescape.ptr<as0> {}, align 8", slot, pk.stride_bytes);
                                        let z = next_tmp("pkz");
                                        let _ = writeln!(body_out, "    {} = const.i64 0", z);
                                        for w in 0..pk.stride_words {
                                            if w == 0 {
                                                let _ = writeln!(body_out, "    store {}, {}, align 8", slot, z);
                                            } else {
                                                let zo = next_tmp("pkzo");
                                                let zp = next_tmp("pkzp");
                                                let _ = writeln!(body_out, "    {} = const.i64 {}", zo, w * 8);
                                                let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", zp, slot, zo);
                                                let _ = writeln!(body_out, "    store {}, {}, align 8", zp, z);
                                            }
                                        }
                                        emit_pack_pod_fvals_into(&mut body_out, &mut next_tmp, &mut used_bcast, &slot, fvals, emitted_tys, pk, None);
                                        (slot, false)
                                    } else {
                                        if ctx.borrowed_flat_field_targets.contains(&args[0]) {
                                            return Err(format!(
                                                "DEF-90 internal invariant: packed borrowed flat-POD pointer `%{}` reached method push pack path in `{}`",
                                                args[0].0, f.name
                                            ));
                                        }
                                        let slot = emit_pack_pod_from_ptr_to_slot(&mut body_out, &mut next_tmp, &reg_name(args[0]), pk);
                                        (slot, true)
                                    };
                                    let mkn = if is_uniq_push {
                                        format!("__kova_mk_flat_pod_push_uniq_{}", stride_words)
                                    } else {
                                        format!("__kova_mk_flat_pod_push_{}", stride_words)
                                    };
                                    let mk = microkernels.require(&mkn);
                                    let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({}, {})", upd, mk, rreg, push_src.0);
                                    if push_src.1 && uses_taut_rt && ctx.fresh_temp_recs.contains(&args[0]) {
                                        extern_decls.insert("kova_taut_free_words".to_string(), "extern fn @kova_taut_free_words(ptr<as0>) -> () cc(c)".to_string());
                                        let _ = writeln!(body_out, "    call.void @kova_taut_free_words({})", reg_name(args[0]));
                                    }
                                } else if let Some(fvals) = inline_pod_fields.get(&args[0]) && fvals.len() == nw {
                                    let mut call_args = Vec::with_capacity(1 + nw);
                                    call_args.push(rreg.clone());
                                    for fv in fvals {
                                        let ft = emitted_tys.get(fv).copied().unwrap_or(KirScalar::I64);
                                        call_args.push(coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(*fv), ft, KirScalar::I64));
                                    }
                                    let mkn = if is_uniq_push {
                                        format!("__kova_mk_flat_pod_push_vals_uniq_{}", nw)
                                    } else {
                                        format!("__kova_mk_flat_pod_push_vals_{}", nw)
                                    };
                                    let mk = microkernels.require(&mkn);
                                    let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({})", upd, mk, call_args.join(", "));
                                } else {
                                    let mkn = if is_uniq_push {
                                        format!("__kova_mk_flat_pod_push_uniq_{}", nw)
                                    } else {
                                        format!("__kova_mk_flat_pod_push_{}", nw)
                                    };
                                    let mk = microkernels.require(&mkn);
                                    let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({}, {})", upd, mk, rreg, reg_name(args[0]));
                                    if uses_taut_rt && ctx.fresh_temp_recs.contains(&args[0]) {
                                        extern_decls.insert("kova_taut_free_words".to_string(), "extern fn @kova_taut_free_words(ptr<as0>) -> () cc(c)".to_string());
                                        let _ = writeln!(body_out, "    call.void @kova_taut_free_words({})", reg_name(args[0]));
                                    }
                                }
                            } else if let Some(fe_kind) = ctx.flat_enums.lookup_list_elem(recv_tn).cloned() {
                                let v0 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), vty, KirScalar::Ptr);
                                emit_flat_enum_push(
                                    &mut body_out,
                                    &mut next_tmp,
                                    &mut extern_decls,
                                    microkernels,
                                    ctx.flat_enums,
                                    &fe_kind,
                                    &rreg,
                                    &v0,
                                    &upd,
                                    is_uniq_push,
                                    uses_taut_rt && ctx.fresh_temp_enums.contains(&args[0]),
                                );
                            } else if let Some(spec) = flat_scalar_list_if_enabled(recv_tn, flat_i32_enabled) {
                                let iv = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), vty, KirScalar::I64);
                                let mk = microkernels.require(spec.mk_push(is_uniq_push));
                                let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({}, {})", upd, mk, rreg, iv);
                            } else if is_known_list_ty_name(recv_tn) {
                                match vty {
                                    KirScalar::Ptr => {
                                        if uses_taut_rt && !is_uniq_push {
                                            emit_mark_list_records_shared_if_rc_shared(&mut body_out, &mut extern_decls, &rreg, recv_tn, flat_pod_enabled, ctx.record_drop_graph);
                                        }
                                        let mk = microkernels.require(if is_uniq_push { "__kova_mk_list_push_ptr_uniq" } else { "__kova_mk_list_push_ptr" });
                                        let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({}, {})", upd, mk, rreg, reg_name(args[0]));
                                    }
                                    KirScalar::F64 => {
                                        let mk = microkernels.require(if is_uniq_push { "__kova_mk_list_push_f64_uniq" } else { "__kova_mk_list_push_f64" });
                                        let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({}, {})", upd, mk, rreg, reg_name(args[0]));
                                    }
                                    KirScalar::I1 => {
                                        let z = next_tmp("bz");
                                        let _ = writeln!(body_out, "    {} = zext.i64 {}", z, reg_name(args[0]));
                                        let mk = microkernels.require(if is_uniq_push { "__kova_mk_list_push_i64_uniq" } else { "__kova_mk_list_push_i64" });
                                        let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({}, {})", upd, mk, rreg, z);
                                    }
                                    KirScalar::I64 => {
                                        let mk = microkernels.require(if is_uniq_push { "__kova_mk_list_push_i64_uniq" } else { "__kova_mk_list_push_i64" });
                                        let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({}, {})", upd, mk, rreg, reg_name(args[0]));
                                    }
                                }
                            } else {
                                match vty {
                                    KirScalar::Ptr => {
                                        extern_decls.insert(
                                            "kova_taut_push_ptr".to_string(),
                                            "extern fn @kova_taut_push_ptr(ptr<as0>, ptr<as0>) -> (ptr<as0>) cc(c)".to_string(),
                                        );
                                        let _ = writeln!(
                                            body_out,
                                            "    {} = call.ptr<as0> @kova_taut_push_ptr({}, {})",
                                            upd, rreg, reg_name(args[0])
                                        );
                                    }
                                    KirScalar::F64 => {
                                        extern_decls.insert(
                                            "kova_taut_push_f64".to_string(),
                                            "extern fn @kova_taut_push_f64(ptr<as0>, f64) -> (ptr<as0>) cc(c)".to_string(),
                                        );
                                        let _ = writeln!(
                                            body_out,
                                            "    {} = call.ptr<as0> @kova_taut_push_f64({}, {})",
                                            upd, rreg, reg_name(args[0])
                                        );
                                    }
                                    KirScalar::I1 => {
                                        extern_decls.insert(
                                            "kova_taut_push_i64".to_string(),
                                            "extern fn @kova_taut_push_i64(ptr<as0>, i64) -> (ptr<as0>) cc(c)".to_string(),
                                        );
                                        let z = next_tmp("bz");
                                        let _ = writeln!(body_out, "    {} = zext.i64 {}", z, reg_name(args[0]));
                                        let _ = writeln!(
                                            body_out,
                                            "    {} = call.ptr<as0> @kova_taut_push_i64({}, {})",
                                            upd, rreg, z
                                        );
                                    }
                                    KirScalar::I64 => {
                                        extern_decls.insert(
                                            "kova_taut_push_i64".to_string(),
                                            "extern fn @kova_taut_push_i64(ptr<as0>, i64) -> (ptr<as0>) cc(c)".to_string(),
                                        );
                                        let _ = writeln!(
                                            body_out,
                                            "    {} = call.ptr<as0> @kova_taut_push_i64({}, {})",
                                            upd, rreg, reg_name(args[0])
                                        );
                                    }
                                }
                            }
                            updated_recv = Some(upd);
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                            }
                        } else if method == "len" && args.is_empty() {
                            let is_inv = val_local_origin
                                .get(receiver)
                                .is_some_and(|ln| !mutated_locals.contains(ln));
                            let mk = microkernels.require(if is_inv { "__kova_mk_len_inv" } else { "__kova_mk_len" });
                            let _ = writeln!(body_out, "    {} = call.readonly.i64 @{}({})", reg_name(*dst), mk, rreg);
                        } else if method == "is_empty" && args.is_empty() {
                            let is_inv = val_local_origin
                                .get(receiver)
                                .is_some_and(|ln| !mutated_locals.contains(ln));
                            let mk = microkernels.require(if is_inv { "__kova_mk_len_inv" } else { "__kova_mk_len" });
                            let lv = next_tmp("lenv");
                            let z = next_tmp("lz");
                            let _ = writeln!(body_out, "    {} = call.readonly.i64 @{}({})", lv, mk, rreg);
                            let _ = writeln!(body_out, "    {} = const.i64 0", z);
                            let _ = writeln!(body_out, "    {} = icmp.eq.i1 {}, {}", reg_name(*dst), lv, z);
                        } else if method == "append" && args.len() == 1 {
                            extern_decls.insert(
                                "kova_taut_bytes_append".to_string(),
                                "extern fn @kova_taut_bytes_append(ptr<as0>, ptr<as0>) -> (ptr<as0>) cc(c)".to_string(),
                            );
                            let upd = next_tmp("app");
                            let _ = writeln!(
                                body_out,
                                "    {} = call.ptr<as0> @kova_taut_bytes_append({}, {})",
                                upd, rreg, reg_name(args[0])
                            );
                            updated_recv = Some(upd);
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                        } else if method == "append_range" && args.len() == 3 {
                            extern_decls.insert(
                                "kova_taut_bytes_append_range".to_string(),
                                "extern fn @kova_taut_bytes_append_range(ptr<as0>, ptr<as0>, i64, i64) -> (ptr<as0>) cc(c)".to_string(),
                            );
                            let src_p = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                            let st_i = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[1]), emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                            let cnt_i = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[2]), emitted_tys.get(&args[2]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                            let upd = next_tmp("appr");
                            let _ = writeln!(
                                body_out,
                                "    {} = call.ptr<as0> @kova_taut_bytes_append_range({}, {}, {}, {})",
                                upd, rreg, src_p, st_i, cnt_i
                            );
                            updated_recv = Some(upd);
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                        } else if method == "to_bytes" && args.is_empty() {
                            extern_decls.insert(
                                "kova_taut_text_to_bytes".to_string(),
                                "extern fn @kova_taut_text_to_bytes(ptr<as0>) -> (ptr<as0>) cc(c)".to_string(),
                            );
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_text_to_bytes({})", reg_name(*dst), rreg);
                        } else if method == "to_text" && args.is_empty() {
                            extern_decls.insert(
                                "kova_taut_bytes_to_text".to_string(),
                                "extern fn @kova_taut_bytes_to_text(ptr<as0>) -> (ptr<as0>) cc(c)".to_string(),
                            );
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_bytes_to_text({})", reg_name(*dst), rreg);
                        } else if method == "push_u16_le" && args.len() == 1 {
                            extern_decls.insert(
                                "kova_taut_bytes_push_u16_le".to_string(),
                                "extern fn @kova_taut_bytes_push_u16_le(ptr<as0>, i64) -> (ptr<as0>) cc(c)".to_string(),
                            );
                            let upd = next_tmp("pu16");
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_bytes_push_u16_le({}, {})", upd, rreg, reg_name(args[0]));
                            updated_recv = Some(upd);
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                        } else if method == "push_u32_le" && args.len() == 1 {
                            extern_decls.insert(
                                "kova_taut_bytes_push_u32_le".to_string(),
                                "extern fn @kova_taut_bytes_push_u32_le(ptr<as0>, i64) -> (ptr<as0>) cc(c)".to_string(),
                            );
                            let upd = next_tmp("pu32");
                            let _ = writeln!(
                                body_out,
                                "    {} = call.ptr<as0> @kova_taut_bytes_push_u32_le({}, {})",
                                upd, rreg, reg_name(args[0])
                            );
                            updated_recv = Some(upd);
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                        } else if method == "push_u64_le" && args.len() == 1 {
                            extern_decls.insert(
                                "kova_taut_bytes_push_u64_le".to_string(),
                                "extern fn @kova_taut_bytes_push_u64_le(ptr<as0>, i64) -> (ptr<as0>) cc(c)".to_string(),
                            );
                            let upd = next_tmp("pu64");
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_bytes_push_u64_le({}, {})", upd, rreg, reg_name(args[0]));
                            updated_recv = Some(upd);
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                        } else if method == "write_u16_le" && args.len() == 2 {
                            let mk = microkernels.require("__kova_mk_bytes_write_u16_le");
                            let upd = next_tmp("wu16");
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({}, {}, {})", upd, mk, rreg, reg_name(args[0]), reg_name(args[1]));
                            updated_recv = Some(upd);
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                        } else if method == "write_u32_le" && args.len() == 2 {
                            let mk = microkernels.require("__kova_mk_bytes_write_u32_le");
                            let upd = next_tmp("wu32");
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({}, {}, {})", upd, mk, rreg, reg_name(args[0]), reg_name(args[1]));
                            updated_recv = Some(upd);
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                        } else if method == "write_u64_le" && args.len() == 2 {
                            let mk = microkernels.require("__kova_mk_bytes_write_u64_le");
                            let upd = next_tmp("wu64");
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({}, {}, {})", upd, mk, rreg, reg_name(args[0]), reg_name(args[1]));
                            updated_recv = Some(upd);
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                        } else if method == "read_u16_le" && args.len() == 1 {
                            let mk = microkernels.require("__kova_mk_bytes_read_u16_le");
                            let _ = writeln!(body_out, "    {} = call.readonly.i64 @{}({}, {})", reg_name(*dst), mk, rreg, reg_name(args[0]));
                        } else if method == "read_u32_le" && args.len() == 1 {
                            let mk = microkernels.require("__kova_mk_bytes_read_u32_le");
                            let _ = writeln!(body_out, "    {} = call.readonly.i64 @{}({}, {})", reg_name(*dst), mk, rreg, reg_name(args[0]));
                        } else if method == "read_u64_le" && args.len() == 1 {
                            let mk = microkernels.require("__kova_mk_bytes_read_u64_le");
                            let _ = writeln!(body_out, "    {} = call.readonly.i64 @{}({}, {})", reg_name(*dst), mk, rreg, reg_name(args[0]));
                        } else if method == "pop" && args.is_empty() {
                            let upd = next_tmp("popr");
                            if !mvs_cow.used_vals.contains(dst) {
                                // `discard xs.pop()` fast path: drop popped boxed-rec/COW tail
                                // element when unique so discarded pops never leak heap items!
                                let pop_recv_tn = val_ty_names
                                    .get(receiver)
                                    .or_else(|| inout_slot.as_ref().and_then(|s| local_ty_names.get(s)))
                                    .map(String::as_str);
                                if uses_taut_rt
                                    && let Some(elem_key) =
                                        record_drop_graph.list_elem_rec_key(pop_recv_tn, flat_pod_enabled)
                                {
                                    needed_rec_drop_helpers.insert(
                                        super::drop_ir::RecordDropGraph::pop_drop_list_root_key(&elem_key),
                                    );
                                    let phelper =
                                        super::drop_ir::RecordDropGraph::pop_drop_list_helper_name(&elem_key);
                                    let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({})", upd, phelper, rreg);
                                } else if uses_taut_rt
                                    && pop_recv_tn
                                        .and_then(|t| extract_generic_arg(t, "List", 0))
                                        .is_some_and(|e| {
                                            super::validate::is_cow_rc_ty(
                                                Some(e.trim()),
                                                flat_pod_enabled,
                                                opts.meta.as_ref(),
                                            )
                                        })
                                {
                                    extern_decls.insert(
                                        "kova_taut_list_pop_shrink_cow".to_string(),
                                        "extern fn @kova_taut_list_pop_shrink_cow(ptr<as0>) -> (ptr<as0>) cc(c)"
                                            .to_string(),
                                    );
                                    let _ = writeln!(
                                        body_out,
                                        "    {} = call.ptr<as0> @kova_taut_list_pop_shrink_cow({})",
                                        upd, rreg
                                    );
                                } else {
                                    let mk = microkernels.require("__kova_mk_list_pop_shrink");
                                    if uses_taut_rt {
                                    emit_mark_list_records_shared_if_rc_shared(&mut body_out, &mut extern_decls, &rreg, pop_recv_tn, flat_pod_enabled, ctx.record_drop_graph);
                                }
                                let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({})", upd, mk, rreg);
                                }
                                let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                            } else {
                                let pop_recv_tn = val_ty_names
                                    .get(receiver)
                                    .or_else(|| inout_slot.as_ref().and_then(|s| local_ty_names.get(s)))
                                    .map(String::as_str);
                                extern_decls.insert(
                                    "kova_taut_list_last_i64".to_string(),
                                    "extern fn @kova_taut_list_last_i64(ptr<as0>) -> (i64) cc(c)".to_string(),
                                );
                                let mk = microkernels.require("__kova_mk_list_pop_shrink");
                                let _ = writeln!(body_out, "    {} = call.i64 @kova_taut_list_last_i64({})", reg_name(*dst), rreg);
                                if uses_taut_rt
                                    && super::rc_cleanup::list_elem_is_taut_obj_cow_rc(
                                        pop_recv_tn,
                                        flat_pod_enabled,
                                        ctx.record_drop_graph,
                                        layouts,
                                        unboxed_scalar_records,
                                        opts.meta.as_ref(),
                                    )
                                {
                                    let ep = coerce_reg(
                                        &mut body_out,
                                        &mut next_tmp,
                                        &mut used_bcast,
                                        reg_name(*dst),
                                        KirScalar::I64,
                                        KirScalar::Ptr,
                                    );
                                    extern_decls.insert(
                                        "kova_taut_rc_inc".to_string(),
                                        "extern fn @kova_taut_rc_inc(ptr<as0>) -> () cc(c)".to_string(),
                                    );
                                    let _ = writeln!(body_out, "    call.void @kova_taut_rc_inc({})", ep);
                                }
                                if uses_taut_rt {
                                    emit_mark_list_records_shared_if_rc_shared(&mut body_out, &mut extern_decls, &rreg, pop_recv_tn, flat_pod_enabled, ctx.record_drop_graph);
                                }
                                let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({})", upd, mk, rreg);
                            }
                            updated_recv = Some(upd);
                        } else if method == "clear" && args.is_empty() {
                            let is_bytes = val_ty_names
                                .get(receiver)
                                .is_some_and(|tn| strip_type_generics(tn) == "Bytes");
                            let upd = next_tmp("clrr");
                            if is_bytes {
                                let mk = microkernels.require("__kova_mk_bytes_clear");
                                let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({})", upd, mk, rreg);
                            } else {
                                let clr_tn = val_ty_names
                                    .get(receiver)
                                    .or_else(|| inout_slot.as_ref().and_then(|s| local_ty_names.get(s)))
                                    .map(String::as_str);
                                if uses_taut_rt
                                    && let Some(elem_key) =
                                        record_drop_graph.list_elem_rec_key(clr_tn, flat_pod_enabled)
                                {
                                    // Drop all elements if `rreg` is uniquely owned (or dec list RC
                                    // without touching elements if shared), then allocate a fresh
                                    // empty list so neither unique nor shared `clear()` leaks!
                                    needed_rec_drop_helpers.insert(
                                        super::drop_ir::RecordDropGraph::list_drop_root_key(&elem_key),
                                    );
                                    let lhelper =
                                        super::drop_ir::RecordDropGraph::list_drop_helper_name(&elem_key);
                                    let _ = writeln!(body_out, "    call.void @{}({})", lhelper, rreg);
                                    extern_decls.insert(
                                        "kova_taut_list_new".to_string(),
                                        "extern fn @kova_taut_list_new(i64) -> (ptr<as0>) cc(c)"
                                            .to_string(),
                                    );
                                    let cap4 = next_tmp("clrcap");
                                    let _ = writeln!(body_out, "    {} = const.i64 4", cap4);
                                    let _ = writeln!(
                                        body_out,
                                        "    {} = call.ptr<as0> @kova_taut_list_new({})",
                                        upd, cap4
                                    );
                                } else {
                                    extern_decls.insert(
                                        "kova_taut_list_clear".to_string(),
                                        "extern fn @kova_taut_list_clear(ptr<as0>) -> (ptr<as0>) cc(c)".to_string(),
                                    );
                                    let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_list_clear({})", upd, rreg);
                                }
                            }
                            updated_recv = Some(upd);
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                        } else if matches!(method.as_str(), "wrapping_add" | "wrapping_sub" | "wrapping_mul") && args.len() == 1 {
                            let op = match method.as_str() {
                                "wrapping_add" => "add",
                                "wrapping_sub" => "sub",
                                _ => "mul",
                            };
                            let narrow = f
                                .val_types
                                .get(dst)
                                .and_then(|t| t.int_spec())
                                .or_else(|| f.val_types.get(receiver).and_then(|t| t.int_spec()))
                                .or_else(|| f.val_int_widths.get(dst).copied());
                            if let Some((bits @ (8 | 16 | 32), signed)) = narrow {
                                let raw = next_tmp("wrn");
                                let tr = next_tmp("tr");
                                let ext = if signed { "sext" } else { "zext" };
                                let _ = writeln!(body_out, "    {} = {}.wrap.i64 {}, {}", raw, op, rreg, reg_name(args[0]));
                                let _ = writeln!(body_out, "    {} = trunc.i{} {}", tr, bits, raw);
                                let _ = writeln!(body_out, "    {} = {}.i64 {}", reg_name(*dst), ext, tr);
                            } else {
                                let _ = writeln!(body_out, "    {} = {}.wrap.i64 {}, {}", reg_name(*dst), op, rreg, reg_name(args[0]));
                            }
                        } else if matches!(
                            method.as_str(),
                            "saturating_add" | "saturating_sub" | "saturating_mul"
                        ) && args.len() == 1
                        {
                            super::lower_ops::emit_saturating_int_op(
                                f,
                                body_out,
                                &mut next_tmp,
                                &mut used_bcast,
                                extern_decls,
                                emitted_tys,
                                *dst,
                                method.as_str(),
                                *receiver,
                                args[0],
                            );
                        } else if matches!(method.as_str(), "rotl" | "rotr") && args.len() == 1 {
                            super::lower_ops::emit_bitop_rot(
                                f,
                                body_out,
                                &mut next_tmp,
                                &mut used_bcast,
                                emitted_tys,
                                *dst,
                                method == "rotl",
                                *receiver,
                                args[0],
                            );
                        } else if matches!(method.as_str(), "clz" | "ctz" | "popcnt") && args.is_empty() {
                            let x = coerce_reg(
                                body_out,
                                &mut next_tmp,
                                &mut used_bcast,
                                rreg.clone(),
                                emitted_tys.get(receiver).copied().unwrap_or(KirScalar::I64),
                                KirScalar::I64,
                            );
                            let _ = writeln!(
                                body_out,
                                "    {} = intrin.{}.i64 {}",
                                reg_name(*dst),
                                method,
                                x
                            );
                            emitted_tys.insert(*dst, KirScalar::I64);
                        } else if method == "bswap" && args.is_empty() {
                            let bits = f
                                .val_types
                                .get(receiver)
                                .and_then(|t| t.int_spec())
                                .or_else(|| f.val_int_widths.get(receiver).copied())
                                .map(|(b, _)| b)
                                .unwrap_or(64);
                            let bswap_bits = match bits {
                                16 => 16,
                                32 => 32,
                                _ => 64,
                            };
                            super::lower_ops::emit_bitop_bswap(
                                body_out,
                                &mut next_tmp,
                                &mut used_bcast,
                                emitted_tys,
                                *dst,
                                *receiver,
                                bswap_bits,
                                opts.target_is_wasm32,
                            );
                        } else if method == "to_bits" && args.is_empty() {
                            if val_ty_names.get(receiver).is_some_and(|t| t == "Float32") {
                                let f32t = next_tmp("f32m");
                                let i32t = next_tmp("i32m");
                                let _ = writeln!(body_out, "    {} = ftrunc.f32 {}", f32t, rreg);
                                let _ = writeln!(body_out, "    {} = bitcast.i32 {}", i32t, f32t);
                                let _ = writeln!(body_out, "    {} = zext.i64 {}", reg_name(*dst), i32t);
                            } else {
                                let _ = writeln!(body_out, "    {} = bitcast.i64 {}", reg_name(*dst), rreg);
                            }
                        } else if method == "byte_at" && args.len() == 1 {
                            let mk = microkernels.require("__kova_mk_bytes_get_chk");
                            let _ = writeln!(
                                body_out,
                                "    {} = call.readonly.i64 @{}({}, {})",
                                reg_name(*dst),
                                mk,
                                rreg,
                                reg_name(args[0])
                            );
                        } else {
                            // Exact type-aware `impl` method lookup (`__m__<Type>__<method>`)!
                            let recv_tn = val_ty_names.get(receiver).map(|s| s.as_str());
                            let Some(msig) = resolve_method_sig(&sigs, recv_tn, method) else {
                                return Err(format!(
                                    "Kova backend: unsupported method `.{}` (recv={:?}) in `{}`",
                                    method, recv_tn, f.name
                                ));
                            };
                            if uses_taut_rt
                                && method == "pop"
                                && args.is_empty()
                                && msig.kir_name.starts_with("taut_fn___m__List__pop__")
                                && !mvs_cow.used_vals.contains(dst)
                            {
                                // `discard xs.pop()` / `discard self.keys.pop()` fast path:
                                // bypass `Option` wrapper while dropping popped boxed-record or
                                // COW elements when `xs` is uniquely owned (`rc == 1`).
                                let upd = next_tmp("popr");
                                let pop_recv_tn = recv_tn.or_else(|| {
                                    inout_slot
                                        .as_ref()
                                        .and_then(|s| local_ty_names.get(s))
                                        .map(String::as_str)
                                });
                                if let Some(elem_key) =
                                    record_drop_graph.list_elem_rec_key(pop_recv_tn, flat_pod_enabled)
                                {
                                    needed_rec_drop_helpers.insert(
                                        super::drop_ir::RecordDropGraph::pop_drop_list_root_key(&elem_key),
                                    );
                                    let phelper =
                                        super::drop_ir::RecordDropGraph::pop_drop_list_helper_name(&elem_key);
                                    let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({})", upd, phelper, rreg);
                                } else if pop_recv_tn
                                    .and_then(|t| extract_generic_arg(t, "List", 0))
                                    .is_some_and(|e| {
                                        super::validate::is_cow_rc_ty(
                                            Some(e.trim()),
                                            flat_pod_enabled,
                                            opts.meta.as_ref(),
                                        )
                                    })
                                {
                                    extern_decls.insert(
                                        "kova_taut_list_pop_shrink_cow".to_string(),
                                        "extern fn @kova_taut_list_pop_shrink_cow(ptr<as0>) -> (ptr<as0>) cc(c)"
                                            .to_string(),
                                    );
                                    let _ = writeln!(
                                        body_out,
                                        "    {} = call.ptr<as0> @kova_taut_list_pop_shrink_cow({})",
                                        upd, rreg
                                    );
                                } else {
                                    let mk = microkernels.require("__kova_mk_list_pop_shrink");
                                    if uses_taut_rt {
                                    emit_mark_list_records_shared_if_rc_shared(&mut body_out, &mut extern_decls, &rreg, pop_recv_tn, flat_pod_enabled, ctx.record_drop_graph);
                                }
                                let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({})", upd, mk, rreg);
                                }
                                updated_recv = Some(upd);
                                let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                                emitted_tys.insert(*dst, KirScalar::I64);
                            } else {
                            let mut call_args = Vec::with_capacity(1 + args.len());
                            let wb_map: BTreeMap<usize, String> = f
                                .call_inout_writebacks
                                .get(dst)
                                .map(|pairs| pairs.iter().cloned().collect())
                                .unwrap_or_default();
                            let mut updated_field_parents: BTreeMap<String, String> = BTreeMap::new();
                            let mut post_call_alias_cow_drops: Vec<taut_mir::MirVal> = Vec::new();
                            if msig.inout_indices.contains(&0) {
                                let recv_slot_opt = inout_slot.as_deref().or_else(|| {
                                    if inout_field.is_none() && !val_field_origin.contains_key(receiver) {
                                        val_local_origin
                                            .get(receiver)
                                            .map(String::as_str)
                                            .filter(|ln| slot_regs.contains_key(*ln))
                                    } else {
                                        None
                                    }
                                });
                                if let Some(slot_name) = recv_slot_opt {
                                    let (sreg, _) = slot_regs.get(slot_name).ok_or_else(|| {
                                        format!("Kova backend: unknown inout_slot `{}`", slot_name)
                                    })?;
                                    let slot_tn = local_ty_names
                                        .get(slot_name)
                                        .or_else(|| val_ty_names.get(receiver))
                                        .map(String::as_str);
                                    if !unique_local_records.contains(slot_name)
                                        && layouts.is_known_heap_record(slot_tn, unboxed_scalar_records)
                                        && let Some((nw, ftys)) =
                                            layouts.record_layout_for_clone(slot_tn, None)
                                    {
                                        let cur = next_tmp("msrec");
                                        let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", cur, sreg);
                                        let _ = emit_ensure_unique_record(
                                            &mut body_out,
                                            &mut extern_decls,
                                            needed_cow_clone_helpers,
                                            &mut next_tmp,
                                            &mut split_counter,
                                            bb.id.0,
                                            &cur,
                                            slot_tn,
                                            nw,
                                            &ftys,
                                            None,
                                            Some(sreg.as_str()),
                                            tracked_borrow_locals.contains(slot_name),
                                            layouts,
                                            unboxed_scalar_records,
                                            flat_pod_enabled,
                                            opts.meta.as_ref(),
                                            uses_taut_rt,
                                        );
                                    }
                                    call_args.push(sreg.clone());
                                } else if let Some((slot_name, fname)) = inout_field {
                                    let (sreg, _) = slot_regs.get(slot_name).ok_or_else(|| {
                                        format!("Kova backend: unknown inout_field slot `{}`", slot_name)
                                    })?;
                                    let rec_p = next_tmp("recp");
                                    let foff = next_tmp("foff");
                                    let fptr = next_tmp("fptr");
                                    let slot_tn = local_ty_names.get(slot_name).map(|s| s.as_str());
                                    let fslot = layouts.field_slot_checked(&f.name, slot_tn, fname)?;
                                    let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", rec_p, sreg);
                                    updated_field_parents.insert(slot_name.clone(), rec_p.clone());
                                    let _ = writeln!(body_out, "    {} = const.i64 {}", foff, fslot * 8);
                                    let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", fptr, rec_p, foff);
                                    let sub_tn = layouts
                                        .field_type_name(slot_tn, fname)
                                        .or_else(|| val_ty_names.get(receiver).cloned());
                                    if layouts.is_known_heap_record(sub_tn.as_deref(), unboxed_scalar_records)
                                        && let Some((snw, sftys)) =
                                            layouts.record_layout_for_clone(sub_tn.as_deref(), None)
                                    {
                                        let cur_sub = next_tmp("msub");
                                        let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", cur_sub, fptr);
                                        let _ = emit_ensure_unique_record(
                                            &mut body_out,
                                            &mut extern_decls,
                                            needed_cow_clone_helpers,
                                            &mut next_tmp,
                                            &mut split_counter,
                                            bb.id.0,
                                            &cur_sub,
                                            sub_tn.as_deref(),
                                            snw,
                                            &sftys,
                                            None,
                                            Some(fptr.as_str()),
                                            false,
                                            layouts,
                                            unboxed_scalar_records,
                                            flat_pod_enabled,
                                            opts.meta.as_ref(),
                                            uses_taut_rt,
                                        );
                                    }
                                    call_args.push(fptr);
                                } else if let Some((ftarget, fname)) = val_field_origin.get(receiver) {
                                    let rec_tn = val_ty_names.get(ftarget).map(|s| s.as_str());
                                    let fslot = layouts.field_slot_checked(&f.name, rec_tn, fname)?;
                                    let base_p = if let Some(ref cp) = cloned_field_parent {
                                        cp.clone()
                                    } else {
                                        coerce_reg(
                                            &mut body_out,
                                            &mut next_tmp,
                                            &mut used_bcast,
                                            reg_name(*ftarget),
                                            emitted_tys.get(ftarget).copied().unwrap_or(KirScalar::Ptr),
                                            KirScalar::Ptr,
                                        )
                                    };
                                    if let Some(pln) = val_local_origin.get(ftarget) {
                                        updated_field_parents.insert(pln.clone(), base_p.clone());
                                    }
                                    let off = next_tmp("ioff");
                                    let fptr = next_tmp("ifptr");
                                    let _ = writeln!(body_out, "    {} = const.i64 {}", off, fslot * 8);
                                    let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", fptr, base_p, off);
                                    let sub_tn = layouts
                                        .field_type_name(rec_tn, fname)
                                        .or_else(|| val_ty_names.get(receiver).cloned());
                                    if layouts.is_known_heap_record(sub_tn.as_deref(), unboxed_scalar_records)
                                        && let Some((snw, sftys)) =
                                            layouts.record_layout_for_clone(sub_tn.as_deref(), None)
                                    {
                                        let cur_sub = next_tmp("msub");
                                        let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", cur_sub, fptr);
                                        let _ = emit_ensure_unique_record(
                                            &mut body_out,
                                            &mut extern_decls,
                                            needed_cow_clone_helpers,
                                            &mut next_tmp,
                                            &mut split_counter,
                                            bb.id.0,
                                            &cur_sub,
                                            sub_tn.as_deref(),
                                            snw,
                                            &sftys,
                                            None,
                                            Some(fptr.as_str()),
                                            false,
                                            layouts,
                                            unboxed_scalar_records,
                                            flat_pod_enabled,
                                            opts.meta.as_ref(),
                                            uses_taut_rt,
                                        );
                                    }
                                    call_args.push(fptr);
                                } else if let Some(sp) = ctx.inout_spill_slots.get(&(*dst, 0)) {
                                    let rty = emitted_tys.get(receiver).copied().unwrap_or(KirScalar::I64);
                                    let _ = writeln!(body_out, "    store {}, {}, align {}", sp, rreg, rty.align());
                                    call_args.push(sp.clone());
                                } else {
                                    call_args.push(rreg.clone());
                                }
                            } else {
                                let rco = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, rreg.clone(), emitted_tys.get(receiver).copied().unwrap_or(KirScalar::Ptr), msig.params.first().copied().unwrap_or(KirScalar::Ptr));
                                let io_f0 = inout_field.as_ref().map(|(s, f)| (s.as_str(), f.as_str()));
                                let recv_aliases_inout = super::field_borrow_promote::method_arg_aliases_call_inout(
                                    msig, *receiver, *receiver, args, inout_slot.as_deref(), io_f0,
                                    &wb_map, val_local_origin, val_field_origin, true,
                                );
                                let recv_non_esc_ro = !recv_aliases_inout
                                    && ((msig.uses_borrowed_cow_params && !msig.param_unsafe_raw_ptr(0))
                                        || super::reclaim::method_arg_is_non_escaping_ro(
                                            msig, 0, *receiver, *receiver, args, inout_slot.as_deref(), io_f0,
                                            &wb_map, val_local_origin, val_field_origin,
                                        ));
                                if uses_taut_rt
                                    && !recv_non_esc_ro
                                    && msig.params.first().copied() == Some(KirScalar::Ptr)
                                    && (val_live_local_copy.contains(receiver)
                                        || mvs_cow.val_borrowed_extract.contains(receiver))
                                {
                                    emit_cow_rc_inc(&mut body_out, &mut extern_decls, &rco, recv_tn, flat_pod_enabled, opts.meta.as_ref());
                                    if !msig.callee_owns_cow_param(0)
                                        && super::validate::is_cow_rc_ty(recv_tn, flat_pod_enabled, opts.meta.as_ref())
                                        && (!(msig.param_returns_raw_ptr(0) || msig.param_escapes_raw_ptr(0))
                                            || !recv_aliases_inout)
                                    {
                                        post_call_alias_cow_drops.push(*receiver);
                                    }
                                }
                                call_args.push(rco);
                            }
                            let io_f = inout_field.as_ref().map(|(s, f)| (s.as_str(), f.as_str()));
                            for (ai, a) in args.iter().enumerate() {
                                let pidx = 1 + ai;
                                if msig.inout_indices.contains(&pidx) {
                                    let resolved_slot = wb_map.get(&pidx).map(String::as_str).or_else(|| {
                                        if !val_field_origin.contains_key(a) {
                                            val_local_origin
                                                .get(a)
                                                .map(String::as_str)
                                                .filter(|ln| slot_regs.contains_key(*ln))
                                        } else {
                                            None
                                        }
                                    });
                                    if let Some(slot_name) = resolved_slot {
                                        let (sreg, _) = slot_regs.get(slot_name).ok_or_else(|| {
                                            format!(
                                                "Kova backend: unknown method inout slot `{}` in `{}`",
                                                slot_name, f.name
                                            )
                                        })?;
                                        let slot_tn = local_ty_names
                                            .get(slot_name)
                                            .or_else(|| val_ty_names.get(a))
                                            .map(String::as_str);
                                        if !unique_local_records.contains(slot_name)
                                            && layouts.is_known_heap_record(slot_tn, unboxed_scalar_records)
                                            && let Some((nw, ftys)) =
                                                layouts.record_layout_for_clone(slot_tn, None)
                                        {
                                            let cur = next_tmp("miorec");
                                            let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", cur, sreg);
                                            let _ = emit_ensure_unique_record(
                                                &mut body_out,
                                                &mut extern_decls,
                                                needed_cow_clone_helpers,
                                                &mut next_tmp,
                                                &mut split_counter,
                                                bb.id.0,
                                                &cur,
                                                slot_tn,
                                                nw,
                                                &ftys,
                                                None,
                                                Some(sreg.as_str()),
                                                tracked_borrow_locals.contains(slot_name),
                                                layouts,
                                                unboxed_scalar_records,
                                                flat_pod_enabled,
                                                opts.meta.as_ref(),
                                                uses_taut_rt,
                                            );
                                        }
                                        call_args.push(sreg.clone());
                                    } else if let Some((ftarget, fname)) = val_field_origin.get(a) {
                                        let rec_tn = val_ty_names.get(ftarget).map(|s| s.as_str());
                                        let fslot = layouts.field_slot_checked(&f.name, rec_tn, fname)?;
                                        let parent_ln = val_local_origin.get(ftarget);
                                        let mut base_p = if let Some(pln) = parent_ln
                                            && let Some(prev) = updated_field_parents.get(pln)
                                        {
                                            prev.clone()
                                        } else {
                                            coerce_reg(
                                                &mut body_out,
                                                &mut next_tmp,
                                                &mut used_bcast,
                                                reg_name(*ftarget),
                                                emitted_tys.get(ftarget).copied().unwrap_or(KirScalar::Ptr),
                                                KirScalar::Ptr,
                                            )
                                        };
                                        let parent_uniq = parent_ln.is_some_and(|ln| {
                                            unique_local_records.contains(ln)
                                                || updated_field_parents.contains_key(ln)
                                        });
                                        if !parent_uniq
                                            && let Some((nw, ftys)) =
                                                layouts.record_layout_for_clone(rec_tn, Some(fname))
                                        {
                                            let psreg = parent_ln
                                                .and_then(|pln| slot_regs.get(pln))
                                                .map(|(r, _)| r.as_str());
                                            let rel_tb = parent_ln
                                                .is_some_and(|pln| tracked_borrow_locals.contains(pln));
                                            base_p = emit_ensure_unique_record(
                                                &mut body_out,
                                                &mut extern_decls,
                                                needed_cow_clone_helpers,
                                                &mut next_tmp,
                                                &mut split_counter,
                                                bb.id.0,
                                                &base_p,
                                                rec_tn,
                                                nw,
                                                &ftys,
                                                None,
                                                psreg,
                                                rel_tb,
                                                layouts,
                                                unboxed_scalar_records,
                                                flat_pod_enabled,
                                                opts.meta.as_ref(),
                                                uses_taut_rt,
                                            );
                                            if let Some(pln) = parent_ln {
                                                updated_field_parents.insert(pln.clone(), base_p.clone());
                                            }
                                        }
                                        let off = next_tmp("ioff");
                                        let fptr = next_tmp("ifptr");
                                        let _ = writeln!(body_out, "    {} = const.i64 {}", off, fslot * 8);
                                        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", fptr, base_p, off);
                                        let sub_tn = layouts
                                            .field_type_name(rec_tn, fname)
                                            .or_else(|| val_ty_names.get(a).cloned());
                                        if layouts.is_known_heap_record(sub_tn.as_deref(), unboxed_scalar_records)
                                            && let Some((snw, sftys)) =
                                                layouts.record_layout_for_clone(sub_tn.as_deref(), None)
                                        {
                                            let cur_sub = next_tmp("miosub");
                                            let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", cur_sub, fptr);
                                            let _ = emit_ensure_unique_record(
                                                &mut body_out,
                                                &mut extern_decls,
                                                needed_cow_clone_helpers,
                                                &mut next_tmp,
                                                &mut split_counter,
                                                bb.id.0,
                                                &cur_sub,
                                                sub_tn.as_deref(),
                                                snw,
                                                &sftys,
                                                None,
                                                Some(fptr.as_str()),
                                                false,
                                                layouts,
                                                unboxed_scalar_records,
                                                flat_pod_enabled,
                                                opts.meta.as_ref(),
                                                uses_taut_rt,
                                            );
                                        }
                                        call_args.push(fptr);
                                    } else if let Some(sp) = ctx.inout_spill_slots.get(&(*dst, pidx)) {
                                        let aty = emitted_tys.get(a).copied().unwrap_or(KirScalar::I64);
                                        let _ = writeln!(body_out, "    store {}, {}, align {}", sp, reg_name(*a), aty.align());
                                        call_args.push(sp.clone());
                                    } else {
                                        call_args.push(reg_name(*a));
                                    }
                                    continue;
                                }
                                let have = emitted_tys.get(a).copied().unwrap_or(KirScalar::I64);
                                let want = msig.params.get(pidx).copied().unwrap_or(have);
                                let aco = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(*a), have, want);
                                let arg_aliases_inout = super::field_borrow_promote::method_arg_aliases_call_inout(
                                    msig, *a, *receiver, args, inout_slot.as_deref(), io_f,
                                    &wb_map, val_local_origin, val_field_origin, true,
                                );
                                let arg_non_esc_ro = !arg_aliases_inout
                                    && ((msig.uses_borrowed_cow_params && !msig.param_unsafe_raw_ptr(pidx))
                                        || super::reclaim::method_arg_is_non_escaping_ro(
                                            msig, pidx, *a, *receiver, args, inout_slot.as_deref(), io_f,
                                            &wb_map, val_local_origin, val_field_origin,
                                        ));
                                if uses_taut_rt
                                    && !arg_non_esc_ro
                                    && want == KirScalar::Ptr
                                    && (val_live_local_copy.contains(a)
                                        || mvs_cow.val_borrowed_extract.contains(a))
                                {
                                    let atn = val_ty_names.get(a).map(String::as_str);
                                    emit_cow_rc_inc(
                                        &mut body_out,
                                        &mut extern_decls,
                                        &aco,
                                        atn,
                                        flat_pod_enabled,
                                        opts.meta.as_ref(),
                                    );
                                    if !msig.callee_owns_cow_param(pidx)
                                        && super::validate::is_cow_rc_ty(atn, flat_pod_enabled, opts.meta.as_ref())
                                        && (!(msig.param_returns_raw_ptr(pidx) || msig.param_escapes_raw_ptr(pidx))
                                            || !arg_aliases_inout)
                                    {
                                        post_call_alias_cow_drops.push(*a);
                                    }
                                }
                                call_args.push(aco);
                            }
                            if msig.pod_sret.is_some() {
                                let sret_slot = ctx.pod_sret_call_slots.get(dst).ok_or_else(|| {
                                    format!(
                                        "Kova backend: missing pod_sret stack slot for method `{}` (%m{}) in `{}`",
                                        method, dst.0, ctx.f.name
                                    )
                                })?;
                                call_args.push(sret_slot.clone());
                                let _ = writeln!(
                                    body_out,
                                    "    call.void @{}({})",
                                    msig.kir_name,
                                    call_args.join(", ")
                                );
                                let _ = writeln!(
                                    body_out,
                                    "    {} = freeze.ptr<as0> {}",
                                    reg_name(*dst),
                                    sret_slot
                                );
                                emitted_tys.insert(*dst, KirScalar::Ptr);
                            } else {
                                match msig.ret {
                                    KirRet::Void => {
                                        let _ = writeln!(body_out, "    call.void @{}({})", msig.kir_name, call_args.join(", "));
                                        let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                                        emitted_tys.insert(*dst, KirScalar::I64);
                                    }
                                    KirRet::Scalar(s) => {
                                        let ro = if msig.is_pure_readonly && s != KirScalar::Ptr {
                                            ".readonly"
                                        } else {
                                            ""
                                        };
                                        let _ = writeln!(
                                            body_out,
                                            "    {} = call{}.{} @{}({})",
                                            reg_name(*dst),
                                            ro,
                                            s.kir_name(),
                                            msig.kir_name,
                                            call_args.join(", ")
                                        );
                                        emitted_tys.insert(*dst, s);
                                        let _ = fresh_enum_return_fns;
                                    }
                                }
                            }
                            for cv in post_call_alias_cow_drops {
                                super::rc_cleanup::emit_drop_fresh_cow_val(
                                    body_out, &mut next_tmp, &mut used_bcast, extern_decls,
                                    ctx.needed_rec_drop_helpers, ctx.record_drop_graph,
                                    flat_pod_enabled, emitted_tys, cv,
                                    val_ty_names.get(&cv).map(String::as_str), false,
                                );
                            }
                            if uses_taut_rt {
                                // DEF-149: `AllocList` temps are now tracked uniformly by
                                // `FreshCowTempPlan`, so do not emit a duplicate drop here.
                                let _ = (
                                    ctx.fresh_temp_lists,
                                    receiver,
                                    args,
                                    inout_slot,
                                    inout_field,
                                );
                            }
                            }
                        }

                        if let Some(new_r) = updated_recv {
                            if let Some(slot_name) = inout_slot {
                                if let Some((sreg, _)) = slot_regs.get(slot_name) {
                                    let _ = writeln!(body_out, "    store {}, {}, align 8", sreg, new_r);
                                }
                            } else if let Some((slot_name, fname)) = inout_field {
                                if let Some((sreg, _)) = slot_regs.get(slot_name) {
                                    let rec_p = next_tmp("recp");
                                    let foff = next_tmp("foff");
                                    let fptr = next_tmp("fptr");
                                    let slot_tn = local_ty_names.get(slot_name).map(|s| s.as_str());
                                    let fslot = layouts.field_slot_checked(&f.name, slot_tn, fname)?;
                                    let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", rec_p, sreg);
                                    let _ = writeln!(body_out, "    {} = const.i64 {}", foff, fslot * 8);
                                    let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", fptr, rec_p, foff);
                                    let _ = writeln!(body_out, "    store {}, {}, align 8", fptr, new_r);
                                }
                            } else if let Some((ftarget, fname)) = val_field_origin.get(receiver) {
                                let rec_tn = val_ty_names.get(ftarget).map(|s| s.as_str());
                                let fslot = layouts.field_slot_checked(&f.name, rec_tn, fname)?;
                                let base_p = if let Some(ref cp) = cloned_field_parent {
                                    cp.clone()
                                } else {
                                    coerce_reg(
                                        &mut body_out,
                                        &mut next_tmp,
                                        &mut used_bcast,
                                        reg_name(*ftarget),
                                        emitted_tys.get(ftarget).copied().unwrap_or(KirScalar::Ptr),
                                        KirScalar::Ptr,
                                    )
                                };
                                let off = next_tmp("ioff");
                                let fptr = next_tmp("ifptr");
                                let _ = writeln!(body_out, "    {} = const.i64 {}", off, fslot * 8);
                                let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", fptr, base_p, off);
                                let _ = writeln!(body_out, "    store {}, {}, align 8", fptr, new_r);
                            }
                        }
                    }
                    _ => unreachable!(),
    }

    *ctx.split_counter = split_counter;
    *ctx.used_bcast = used_bcast;
    Ok(())
}

/// Allocates `.noescape` temporary 8-byte spill slots for any `Call` or `MethodCall` `inout`
/// parameter whose argument is an rvalue (neither in `call_inout_writebacks`, `slot_regs`, nor
/// `val_field_origin`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_inout_spill_slots(
    f: &taut_mir::MirFunction,
    emitted_blocks: &[&taut_mir::BasicBlock],
    sigs: &BTreeMap<String, FnSig>,
    val_ty_names: &BTreeMap<taut_mir::MirVal, String>,
    val_local_origin: &BTreeMap<taut_mir::MirVal, String>,
    val_field_origin: &BTreeMap<taut_mir::MirVal, (taut_mir::MirVal, String)>,
    slot_regs: &BTreeMap<String, (String, KirScalar)>,
    body_out: &mut String,
) -> BTreeMap<(taut_mir::MirVal, usize), String> {
    let mut slots: BTreeMap<(taut_mir::MirVal, usize), String> = BTreeMap::new();
    for &bb in emitted_blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::Call { dst, callee, args, .. } => {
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
                                && !val_local_origin
                                    .get(a)
                                    .is_some_and(|ln| slot_regs.contains_key(ln))
                            {
                                let sname = format!("%iosp_{}_{}", dst.0, ai);
                                let _ = writeln!(
                                    body_out,
                                    "    {} = stack_slot.noescape.ptr<as0> 8, align 8",
                                    sname
                                );
                                slots.insert((*dst, ai), sname);
                            }
                        }
                    }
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
                    let recv_tn = val_ty_names.get(receiver).map(String::as_str);
                    if let Some(msig) = resolve_method_sig(sigs, recv_tn, method)
                        && !msig.inout_indices.is_empty()
                    {
                        if msig.inout_indices.contains(&0)
                            && inout_slot.is_none()
                            && inout_field.is_none()
                            && !val_field_origin.contains_key(receiver)
                            && !val_local_origin
                                .get(receiver)
                                .is_some_and(|ln| slot_regs.contains_key(ln))
                        {
                            let sname = format!("%iosp_{}_0", dst.0);
                            let _ = writeln!(
                                body_out,
                                "    {} = stack_slot.noescape.ptr<as0> 8, align 8",
                                sname
                            );
                            slots.insert((*dst, 0), sname);
                        }
                        let wb_map: BTreeMap<usize, String> = f
                            .call_inout_writebacks
                            .get(dst)
                            .map(|pairs| pairs.iter().cloned().collect())
                            .unwrap_or_default();
                        for (ai, a) in args.iter().enumerate() {
                            let pidx = 1 + ai;
                            if msig.inout_indices.contains(&pidx)
                                && !wb_map.contains_key(&pidx)
                                && !val_field_origin.contains_key(a)
                                && !val_local_origin
                                    .get(a)
                                    .is_some_and(|ln| slot_regs.contains_key(ln))
                            {
                                let sname = format!("%iosp_{}_{}", dst.0, pidx);
                                let _ = writeln!(
                                    body_out,
                                    "    {} = stack_slot.noescape.ptr<as0> 8, align 8",
                                    sname
                                );
                                slots.insert((*dst, pidx), sname);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
    slots
}
