//! Call, Builtin, Closure (`TautObj`-compatible) & Method Lowering for Kova KIR Backend.
//! Extracted from `lower.rs` so core SSA lowering and runtime/method dispatch evolve cleanly.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use taut_mir::{BasicBlock, MirFunction, MirInst, MirVal};

use super::containers::{
    StackArrayPlan, UniquePushLoopPlan, emit_promoted_push_in_loop, emit_stack_array_init_fill,
};
use super::validate::{
    MvsCowInfo, emit_cow_rc_inc, emit_ensure_unique_record,
    emit_mark_list_records_shared_if_needed, emit_mark_record_shared, emit_mark_record_slot_owned,
    is_non_escaping_readonly_sig,
};
use super::microkernel::MicrokernelSet;
use super::types::*;

pub(crate) struct CallEmitCtx<'a> {
    pub(crate) f: &'a MirFunction,
    pub(crate) bb: &'a BasicBlock,
    pub(crate) ii: usize,
    pub(crate) sigs: &'a BTreeMap<String, FnSig>,
    pub(crate) layouts: &'a mut LayoutTables,
    pub(crate) opts: &'a KirEmitOptions,
    pub(crate) uses_taut_rt: bool,
    pub(crate) fn_is_pure_readonly: bool,
    pub(crate) val_tys: &'a BTreeMap<MirVal, KirScalar>,
    pub(crate) val_ty_names: &'a BTreeMap<MirVal, String>,
    pub(crate) local_ty_names: &'a BTreeMap<String, String>,
    pub(crate) emitted_tys: &'a mut BTreeMap<MirVal, KirScalar>,
    pub(crate) const_text_vals: &'a BTreeMap<MirVal, String>,
    pub(crate) val_field_origin: &'a BTreeMap<MirVal, (MirVal, String)>,
    pub(crate) val_local_origin: &'a BTreeMap<MirVal, String>,
    pub(crate) val_live_local_copy: &'a BTreeSet<MirVal>,
    pub(crate) mvs_cow: &'a MvsCowInfo,
    pub(crate) mutated_locals: &'a BTreeSet<String>,
    pub(crate) unique_local_lists: &'a BTreeSet<String>,
    pub(crate) unique_local_records: &'a BTreeSet<String>,
    pub(crate) unboxed_scalar_records: &'a BTreeSet<String>,
    pub(crate) borrowed_flat_loads: &'a BTreeSet<MirVal>,
    pub(crate) flat_pod_enabled: &'a BTreeSet<String>,
    pub(crate) flat_i32_enabled: &'a BTreeSet<String>,
    pub(crate) inline_pod_fields: &'a BTreeMap<MirVal, Vec<MirVal>>,
    pub(crate) fresh_enum_return_fns: &'a BTreeSet<String>,
    pub(crate) push_loops: &'a UniquePushLoopPlan,
    pub(crate) stack_arrays: &'a StackArrayPlan,
    pub(crate) promoted_push_cur: &'a mut BTreeMap<(taut_mir::BlockId, usize), (String, String, String)>,
    pub(crate) inline_int_ord_cmp: bool,
    pub(crate) int_cmp_origins: &'a mut BTreeMap<MirVal, (MirVal, MirVal)>,
    pub(crate) slot_regs: &'a BTreeMap<String, (String, KirScalar)>,
    pub(crate) inout_spill_slots: &'a BTreeMap<(MirVal, usize), String>,
    pub(crate) ptr_of_spill_slots: &'a BTreeMap<MirVal, String>,
    pub(crate) extern_decls: &'a mut BTreeMap<String, String>,
    pub(crate) microkernels: &'a mut MicrokernelSet,
    pub(crate) body_out: &'a mut String,
    pub(crate) next_tmp: &'a mut dyn FnMut(&str) -> String,
    pub(crate) split_counter: &'a mut usize,
    pub(crate) used_bcast: &'a mut bool,
}

/// Lower `MirInst::Call` or `MirInst::MethodCall`.
pub(crate) fn emit_call_or_method(ctx: &mut CallEmitCtx<'_>, inst: &MirInst) -> Result<(), String> {
    let f = ctx.f;
    let bb = ctx.bb;
    let ii = ctx.ii;
    let sigs = ctx.sigs;
    let layouts = &mut *ctx.layouts;
    let opts = ctx.opts;
    let uses_taut_rt = ctx.uses_taut_rt;
    let fn_is_pure_readonly = ctx.fn_is_pure_readonly;
    let val_tys = ctx.val_tys;
    let val_ty_names = ctx.val_ty_names;
    let local_ty_names = ctx.local_ty_names;
    let mut emitted_tys = &mut *ctx.emitted_tys;
    let const_text_vals = ctx.const_text_vals;
    let val_field_origin = ctx.val_field_origin;
    let val_local_origin = ctx.val_local_origin;
    let val_live_local_copy = ctx.val_live_local_copy;
    let mvs_cow = ctx.mvs_cow;
    let mutated_locals = ctx.mutated_locals;
    let unique_local_lists = ctx.unique_local_lists;
    let unique_local_records = ctx.unique_local_records;
    let unboxed_scalar_records = ctx.unboxed_scalar_records;
    let borrowed_flat_loads = ctx.borrowed_flat_loads;
    let flat_pod_enabled = ctx.flat_pod_enabled;
    let flat_i32_enabled = ctx.flat_i32_enabled;
    let inline_pod_fields = ctx.inline_pod_fields;
    let fresh_enum_return_fns = ctx.fresh_enum_return_fns;
    let push_loops = ctx.push_loops;
    let promoted_push_cur = &mut *ctx.promoted_push_cur;
    let inline_int_ord_cmp = ctx.inline_int_ord_cmp;
    let int_cmp_origins = &mut *ctx.int_cmp_origins;
    let slot_regs = ctx.slot_regs;
    let inout_spill_slots = ctx.inout_spill_slots;
    let ptr_of_spill_slots = ctx.ptr_of_spill_slots;
    let mut extern_decls = &mut *ctx.extern_decls;
    let microkernels = &mut *ctx.microkernels;
    let mut body_out = &mut *ctx.body_out;
    let next_tmp_fn = &mut *ctx.next_tmp;
    let mut next_tmp = |prefix: &str| -> String { next_tmp_fn(prefix) };
    let mut split_counter = *ctx.split_counter;
    let mut used_bcast = *ctx.used_bcast;

    loop {
        match inst {
                    MirInst::Call { dst, callee, args, .. } => {
                        if callee == "__mir_assert" && args.len() == 1 {
                            let sid = split_counter;
                            split_counter += 1;
                            let trap_lbl = format!("assert_trap_{}_{}", bb.id.0, sid);
                            let cont_lbl = format!("assert_ok_{}_{}", bb.id.0, sid);
                            let creg = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I1), KirScalar::I1);
                            let _ = writeln!(body_out, "    br {}, {}(), {}()", creg, cont_lbl, trap_lbl);
                            let _ = writeln!(body_out, "{}():", trap_lbl);
                            let _ = writeln!(body_out, "    trap 1");
                            let _ = writeln!(body_out, "{}():", cont_lbl);
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                            emitted_tys.insert(*dst, KirScalar::I64);
                        } else if matches!(callee.as_str(), "__print_text" | "__print_text_part") && args.len() == 1 {
                            if uses_taut_rt {
                                let ext_name = if callee == "__print_text_part" { "kova_taut_print_text" } else { "kova_taut_println_text" };
                                emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, ext_name, &[KirScalar::Ptr], KirRet::Void, args);
                            } else {
                                let ext_name = if callee == "__print_text_part" { "kova_rt_print_str" } else { "kova_rt_println_str" };
                                extern_decls.insert(ext_name.to_string(), format!("extern fn @{}(ptr<as0>, i64) -> () cc(c)", ext_name));
                                let p0 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                                let slen = next_tmp("slen");
                                let off8 = next_tmp("off8");
                                let sptr = next_tmp("sptr");
                                let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", slen, p0);
                                let _ = writeln!(body_out, "    {} = const.i64 8", off8);
                                let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", sptr, p0, off8);
                                let _ = writeln!(body_out, "    call.void @{}({}, {})", ext_name, sptr, slen);
                                let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                                emitted_tys.insert(*dst, KirScalar::I64);
                            }
                        } else if callee == "__print_float" && args.len() == 1 {
                            let ext_name = if uses_taut_rt { "kova_taut_println_f64" } else { "kova_rt_println_f64" };
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, ext_name, &[KirScalar::F64], KirRet::Void, args);
                        } else if matches!(callee.as_str(), "__print_int" | "print" | "println" | "__print_int_part") && args.len() == 1 {
                            let arg_ty = emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64);
                            if arg_ty == KirScalar::Ptr {
                                if uses_taut_rt {
                                    emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_println_text", &[KirScalar::Ptr], KirRet::Void, args);
                                } else {
                                    extern_decls.insert("kova_rt_println_str".to_string(), "extern fn @kova_rt_println_str(ptr<as0>, i64) -> () cc(c)".to_string());
                                    let slen = next_tmp("slen");
                                    let off8 = next_tmp("off8");
                                    let sptr = next_tmp("sptr");
                                    let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", slen, reg_name(args[0]));
                                    let _ = writeln!(body_out, "    {} = const.i64 8", off8);
                                    let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", sptr, reg_name(args[0]), off8);
                                    let _ = writeln!(body_out, "    call.void @kova_rt_println_str({}, {})", sptr, slen);
                                    let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                                    emitted_tys.insert(*dst, KirScalar::I64);
                                }
                            } else if arg_ty == KirScalar::F64 {
                                let ext_name = if uses_taut_rt { "kova_taut_println_f64" } else { "kova_rt_println_f64" };
                                emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, ext_name, &[KirScalar::F64], KirRet::Void, args);
                            } else {
                                let (ext_name, pty) = if uses_taut_rt {
                                    match (callee.as_str(), arg_ty) {
                                        ("__print_int_part", _) => ("kova_taut_print_i64", KirScalar::I64),
                                        (_, KirScalar::I1) => ("kova_taut_println_bool", KirScalar::I1),
                                        _ => ("kova_taut_println_i64", KirScalar::I64),
                                    }
                                } else {
                                    match (callee.as_str(), arg_ty) {
                                        ("__print_int_part", _) => ("kova_rt_print_i64", KirScalar::I64),
                                        (_, KirScalar::I1) => ("kova_rt_println_bool", KirScalar::I1),
                                        _ => ("kova_rt_println_i64", KirScalar::I64),
                                    }
                                };
                                emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, ext_name, &[pty], KirRet::Void, args);
                            }
                        } else if matches!(callee.as_str(), "__print_bool" | "__print_bool_part") && args.len() == 1 {
                            let ext_name = if uses_taut_rt {
                                if callee == "__print_bool_part" { "kova_taut_print_bool" } else { "kova_taut_println_bool" }
                            } else if callee == "__print_bool_part" {
                                "kova_rt_print_bool"
                            } else {
                                "kova_rt_println_bool"
                            };
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, ext_name, &[KirScalar::I1], KirRet::Void, args);
                        } else if matches!(callee.as_str(), "wrapping_add" | "wrapping_sub" | "wrapping_mul") && args.len() == 2 {
                            let op = match callee.as_str() {
                                "wrapping_add" => "add",
                                "wrapping_sub" => "sub",
                                _ => "mul",
                            };
                            let a0 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                            let a1 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[1]), emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                            let _ = writeln!(body_out, "    {} = {}.wrap.i64 {}, {}", reg_name(*dst), op, a0, a1);
                            emitted_tys.insert(*dst, KirScalar::I64);
                        } else if matches!(callee.as_str(), "__mir_to_float" | "int_to_float") && args.len() == 1 {
                            let arg_ty = emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64);
                            if arg_ty == KirScalar::F64 {
                                let _ = writeln!(body_out, "    {} = freeze.f64 {}", reg_name(*dst), reg_name(args[0]));
                            } else {
                                let ic = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), arg_ty, KirScalar::I64);
                                let _ = writeln!(body_out, "    {} = sitofp.f64 {}", reg_name(*dst), ic);
                            }
                            emitted_tys.insert(*dst, KirScalar::F64);
                        } else if matches!(callee.as_str(), "__mir_to_int" | "float_to_int") && args.len() == 1 {
                            let arg_ty = emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64);
                            match arg_ty {
                                KirScalar::I1 => {
                                    let _ = writeln!(body_out, "    {} = zext.i64 {}", reg_name(*dst), reg_name(args[0]));
                                }
                                KirScalar::F64 => {
                                    let _ = writeln!(body_out, "    {} = fptosi.i64 {}", reg_name(*dst), reg_name(args[0]));
                                }
                                _ => {
                                    let ic = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), arg_ty, KirScalar::I64);
                                    let _ = writeln!(body_out, "    {} = freeze.i64 {}", reg_name(*dst), ic);
                                }
                            }
                            emitted_tys.insert(*dst, KirScalar::I64);
                        } else if callee == "len" && args.len() == 1 {
                            if let Some(spec) = ctx
                                .stack_arrays
                                .val_to_local
                                .get(&args[0])
                                .and_then(|ln| ctx.stack_arrays.locals.get(ln))
                            {
                                let _ = writeln!(body_out, "    {} = const.i64 {}", reg_name(*dst), spec.len);
                                emitted_tys.insert(*dst, KirScalar::I64);
                            } else if uses_taut_rt {
                                let p0 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                                let is_inv = val_local_origin
                                    .get(&args[0])
                                    .is_some_and(|ln| !mutated_locals.contains(ln));
                                let mk = microkernels.require(if is_inv { "__kova_mk_len_inv" } else { "__kova_mk_len" });
                                let _ = writeln!(body_out, "    {} = call.readonly.i64 @{}({})", reg_name(*dst), mk, p0);
                                emitted_tys.insert(*dst, KirScalar::I64);
                            } else {
                                let p0 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                                let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", reg_name(*dst), p0);
                                emitted_tys.insert(*dst, KirScalar::I64);
                            }
                        } else if callee == "push" && args.len() == 2 {
                            if let Some(&(hdr_bb, li)) = push_loops.push_sites.get(&(bb.id, ii))
                                && let Some(ploop) = push_loops.by_hdr.get(&hdr_bb)
                                && let Some((sreg, _)) = slot_regs.get(&ploop.lists[li].local_name)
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
                                    args[1],
                                    emitted_tys,
                                    inline_pod_fields,
                                );
                                let p_next = next_triple.0.clone();
                                promoted_push_cur.insert((hdr_bb, li), next_triple);
                                let _ = writeln!(body_out, "    {} = freeze.ptr<as0> {}", reg_name(*dst), p_next);
                                emitted_tys.insert(*dst, KirScalar::Ptr);
                                break;
                            }
                            let list_tn = val_ty_names.get(&args[0]).map(String::as_str);
                            let p0 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                            // MVS CoW soundness: if pushing onto a live/borrowed list NOT written back
                            // in-place to the same record field, bump refcount so push COW-clones!
                            if uses_taut_rt
                                && !mvs_cow.field_rmw_call_dsts.contains(dst)
                                && (val_live_local_copy.contains(&args[0])
                                    || mvs_cow.val_borrowed_extract.contains(&args[0]))
                            {
                                if let Some(&parent_rec) = mvs_cow.field_rmw_guarded_parent.get(dst) {
                                    extern_decls.insert(
                                        "kova_taut_rc_inc_if_rec_shared".to_string(),
                                        "extern fn @kova_taut_rc_inc_if_rec_shared(ptr<as0>, ptr<as0>) -> () cc(c)".to_string(),
                                    );
                                    let _ = writeln!(body_out, "    call.void @kova_taut_rc_inc_if_rec_shared({}, {})", reg_name(parent_rec), p0);
                                } else {
                                    emit_cow_rc_inc(&mut body_out, &mut extern_decls, &p0, list_tn, flat_pod_enabled, opts.meta.as_ref());
                                }
                            }
                            if uses_taut_rt
                                && emitted_tys.get(&args[1]).copied() == Some(KirScalar::Ptr)
                            {
                                let vtn = val_ty_names.get(&args[1]).map(String::as_str);
                                let is_aliased = val_live_local_copy.contains(&args[1])
                                    || mvs_cow.val_borrowed_extract.contains(&args[1]);
                                if is_aliased {
                                    emit_cow_rc_inc(
                                        &mut body_out,
                                        &mut extern_decls,
                                        &reg_name(args[1]),
                                        vtn,
                                        flat_pod_enabled,
                                        opts.meta.as_ref(),
                                    );
                                } else {
                                    emit_mark_list_records_shared_if_needed(
                                        &mut body_out,
                                        &mut extern_decls,
                                        &reg_name(args[1]),
                                        vtn,
                                        flat_pod_enabled,
                                        opts.meta.as_ref(),
                                    );
                                }
                                if !borrowed_flat_loads.contains(&args[1])
                                    && !inline_pod_fields.contains_key(&args[1])
                                {
                                    if is_aliased {
                                        emit_mark_record_shared(
                                            &mut body_out,
                                            &mut next_tmp,
                                            &reg_name(args[1]),
                                            vtn,
                                            layouts,
                                            unboxed_scalar_records,
                                            uses_taut_rt,
                                        );
                                    } else {
                                        emit_mark_record_slot_owned(
                                            &mut body_out,
                                            &mut extern_decls,
                                            &mut next_tmp,
                                            &reg_name(args[1]),
                                            vtn,
                                            layouts,
                                            unboxed_scalar_records,
                                            flat_pod_enabled,
                                            opts.meta.as_ref(),
                                            uses_taut_rt,
                                        );
                                    }
                                }
                            }
                            let is_uniq_push = val_local_origin
                                .get(&args[0])
                                .is_some_and(|ln| unique_local_lists.contains(ln));
                            let flat_w = list_tn
                                .and_then(|tn| extract_generic_arg(tn, "List", 0))
                                .filter(|e| flat_pod_enabled.contains(e) || flat_pod_enabled.contains(&strip_type_generics(e)))
                                .and_then(|_| flat_pod_list_words(list_tn, opts.meta.as_ref()));
                            if let Some(nw) = flat_w {
                                if let Some(fvals) = inline_pod_fields.get(&args[1]) && fvals.len() == nw {
                                    let mut call_args = Vec::with_capacity(1 + nw);
                                    call_args.push(p0);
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
                                    let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({})", reg_name(*dst), mk, call_args.join(", "));
                                } else {
                                    let v0 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[1]), emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                                    let mkn = if is_uniq_push {
                                        format!("__kova_mk_flat_pod_push_uniq_{}", nw)
                                    } else {
                                        format!("__kova_mk_flat_pod_push_{}", nw)
                                    };
                                    let mk = microkernels.require(&mkn);
                                    let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({}, {})", reg_name(*dst), mk, p0, v0);
                                }
                                emitted_tys.insert(*dst, KirScalar::Ptr);
                            } else if let Some(spec) = flat_scalar_list_if_enabled(list_tn, flat_i32_enabled) {
                                let vty = emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::I64);
                                let iv = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[1]), vty, KirScalar::I64);
                                let mk = microkernels.require(spec.mk_push(is_uniq_push));
                                let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({}, {})", reg_name(*dst), mk, p0, iv);
                                emitted_tys.insert(*dst, KirScalar::Ptr);
                            } else if is_known_list_ty_name(list_tn) {
                                let vty = emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::I64);
                                match vty {
                                    KirScalar::Ptr => {
                                        let mk = microkernels.require(if is_uniq_push { "__kova_mk_list_push_ptr_uniq" } else { "__kova_mk_list_push_ptr" });
                                        let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({}, {})", reg_name(*dst), mk, p0, reg_name(args[1]));
                                    }
                                    KirScalar::F64 => {
                                        let mk = microkernels.require(if is_uniq_push { "__kova_mk_list_push_f64_uniq" } else { "__kova_mk_list_push_f64" });
                                        let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({}, {})", reg_name(*dst), mk, p0, reg_name(args[1]));
                                    }
                                    _ => {
                                        let iv = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[1]), vty, KirScalar::I64);
                                        let mk = microkernels.require(if is_uniq_push { "__kova_mk_list_push_i64_uniq" } else { "__kova_mk_list_push_i64" });
                                        let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({}, {})", reg_name(*dst), mk, p0, iv);
                                    }
                                }
                                emitted_tys.insert(*dst, KirScalar::Ptr);
                            } else {
                                let vty = emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::I64);
                                match vty {
                                    KirScalar::Ptr => emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_push_ptr", &[KirScalar::Ptr, KirScalar::Ptr], KirRet::Scalar(KirScalar::Ptr), args),
                                    KirScalar::F64 => emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_push_f64", &[KirScalar::Ptr, KirScalar::F64], KirRet::Scalar(KirScalar::Ptr), args),
                                    _ => emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_push_i64", &[KirScalar::Ptr, KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args),
                                }
                            }
                        } else if matches!(callee.as_str(), "List.filled" | "list_filled") && args.len() == 2 {
                            if let Some((lname, spec)) = ctx.stack_arrays.init_fills.get(dst) {
                                let sreg = &slot_regs[lname].0;
                                let fty = emitted_tys.get(&args[1]).copied().unwrap_or(spec.kir_scalar);
                                emit_stack_array_init_fill(
                                    &mut body_out,
                                    &mut next_tmp,
                                    &mut used_bcast,
                                    &mut split_counter,
                                    bb.id.0,
                                    sreg,
                                    *spec,
                                    args[1],
                                    fty,
                                );
                                let _ = writeln!(body_out, "    {} = freeze.ptr<as0> {}", reg_name(*dst), sreg);
                                emitted_tys.insert(*dst, KirScalar::Ptr);
                            } else {
                            let dst_tn = val_ty_names.get(dst).map(String::as_str);
                            if let Some(spec) = flat_scalar_list_if_enabled(dst_tn, flat_i32_enabled) {
                                emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, spec.rt_filled(), &[KirScalar::I64, KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
                            } else {
                                let vty = emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::I64);
                                match vty {
                                    KirScalar::Ptr => {
                                        if uses_taut_rt {
                                            let vtn = val_ty_names.get(&args[1]).map(String::as_str);
                                            emit_mark_record_shared(&mut body_out, &mut next_tmp, &reg_name(args[1]), vtn, layouts, unboxed_scalar_records, uses_taut_rt);
                                            emit_mark_list_records_shared_if_needed(&mut body_out, &mut extern_decls, &reg_name(args[1]), vtn, flat_pod_enabled, opts.meta.as_ref());
                                        }
                                        emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_list_filled_ptr", &[KirScalar::I64, KirScalar::Ptr], KirRet::Scalar(KirScalar::Ptr), args);
                                    }
                                    _ => emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_list_filled_i64", &[KirScalar::I64, KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args),
                                }
                            }
                            }
                        } else if callee == "list_pop_shrink" && args.len() == 1 {
                            let p0 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                            if uses_taut_rt
                                && !mvs_cow.field_rmw_call_dsts.contains(dst)
                                && (val_live_local_copy.contains(&args[0])
                                    || mvs_cow.val_borrowed_extract.contains(&args[0]))
                            {
                                if let Some(&parent_rec) = mvs_cow.field_rmw_guarded_parent.get(dst) {
                                    extern_decls.insert(
                                        "kova_taut_rc_inc_if_rec_shared".to_string(),
                                        "extern fn @kova_taut_rc_inc_if_rec_shared(ptr<as0>, ptr<as0>) -> () cc(c)".to_string(),
                                    );
                                    let _ = writeln!(body_out, "    call.void @kova_taut_rc_inc_if_rec_shared({}, {})", reg_name(parent_rec), p0);
                                } else {
                                    emit_cow_rc_inc(
                                        &mut body_out,
                                        &mut extern_decls,
                                        &p0,
                                        val_ty_names.get(&args[0]).map(String::as_str),
                                        flat_pod_enabled,
                                        opts.meta.as_ref(),
                                    );
                                }
                            }
                            let mk = microkernels.require("__kova_mk_list_pop_shrink");
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({})", reg_name(*dst), mk, p0);
                            emitted_tys.insert(*dst, KirScalar::Ptr);
                        } else if callee == "panic" && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_panic", &[KirScalar::Ptr], KirRet::Void, args);
                        } else if callee == "Bytes.new" && args.len() <= 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_bytes_new", &[], KirRet::Scalar(KirScalar::Ptr), &[]);
                        } else if callee == "Bytes.filled" && args.len() == 2 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_bytes_filled", &[KirScalar::I64, KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if matches!(callee.as_str(), "Text.from_int" | "int_to_text") && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_int_to_text", &[KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if matches!(callee.as_str(), "bytes_read_u16_le" | "__m__Bytes__read_u16_le" | "bytes_read_u32_le" | "__m__Bytes__read_u32_le" | "bytes_read_u64_le" | "__m__Bytes__read_u64_le") && args.len() == 2 {
                            let mk_name = if callee.ends_with("u16_le") {
                                "__kova_mk_bytes_read_u16_le"
                            } else if callee.ends_with("u32_le") {
                                "__kova_mk_bytes_read_u32_le"
                            } else {
                                "__kova_mk_bytes_read_u64_le"
                            };
                            let mk = microkernels.require(mk_name);
                            let p0 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                            let p1 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[1]), emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                            let _ = writeln!(body_out, "    {} = call.readonly.i64 @{}({}, {})", reg_name(*dst), mk, p0, p1);
                            emitted_tys.insert(*dst, KirScalar::I64);
                        } else if matches!(callee.as_str(), "bytes_write_u16_le" | "bytes_write_u32_le" | "bytes_write_u64_le") && args.len() == 3 {
                            let mk_name = if callee.ends_with("u16_le") {
                                "__kova_mk_bytes_write_u16_le"
                            } else if callee.ends_with("u32_le") {
                                "__kova_mk_bytes_write_u32_le"
                            } else {
                                "__kova_mk_bytes_write_u64_le"
                            };
                            let mk = microkernels.require(mk_name);
                            let p0 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                            let p1 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[1]), emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                            let p2 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[2]), emitted_tys.get(&args[2]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({}, {}, {})", reg_name(*dst), mk, p0, p1, p2);
                            emitted_tys.insert(*dst, KirScalar::Ptr);
                        } else if callee == "f32_to_bits" && args.len() == 1 {
                            let ac = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::F64), KirScalar::F64);
                            let f32t = next_tmp("f32b");
                            let i32t = next_tmp("i32b");
                            let _ = writeln!(body_out, "    {} = ftrunc.f32 {}", f32t, ac);
                            let _ = writeln!(body_out, "    {} = bitcast.i32 {}", i32t, f32t);
                            let _ = writeln!(body_out, "    {} = zext.i64 {}", reg_name(*dst), i32t);
                            emitted_tys.insert(*dst, KirScalar::I64);
                        } else if matches!(callee.as_str(), "f64_to_bits" | "float_bits") && args.len() == 1 {
                            let ac = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::F64), KirScalar::F64);
                            let _ = writeln!(body_out, "    {} = bitcast.i64 {}", reg_name(*dst), ac);
                            emitted_tys.insert(*dst, KirScalar::I64);
                        } else if matches!(callee.as_str(), "Float.from_bits" | "f64_from_bits") && args.len() == 1 {
                            let ac = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                            let _ = writeln!(body_out, "    {} = bitcast.f64 {}", reg_name(*dst), ac);
                            emitted_tys.insert(*dst, KirScalar::F64);
                        } else if matches!(callee.as_str(), "Float32.from_bits" | "f32_from_bits") && args.len() == 1 {
                            let ac = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                            let i32t = next_tmp("u32b");
                            let f32t = next_tmp("f32v");
                            let _ = writeln!(body_out, "    {} = trunc.i32 {}", i32t, ac);
                            let _ = writeln!(body_out, "    {} = bitcast.f32 {}", f32t, i32t);
                            let _ = writeln!(body_out, "    {} = fext.f64 {}", reg_name(*dst), f32t);
                            emitted_tys.insert(*dst, KirScalar::F64);
                        } else if callee == "float_to_f32" && args.len() == 1 {
                            let ac = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::F64), KirScalar::F64);
                            let f32t = next_tmp("f32t");
                            let _ = writeln!(body_out, "    {} = ftrunc.f32 {}", f32t, ac);
                            let _ = writeln!(body_out, "    {} = fext.f64 {}", reg_name(*dst), f32t);
                            emitted_tys.insert(*dst, KirScalar::F64);
                        } else if callee == "f32_to_f64" && args.len() == 1 {
                            let ac = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::F64), KirScalar::F64);
                            let _ = writeln!(body_out, "    {} = freeze.f64 {}", reg_name(*dst), ac);
                            emitted_tys.insert(*dst, KirScalar::F64);
                        } else if matches!(callee.as_str(), "int_to_f32" | "__mir_to_f32") && args.len() == 1 {
                            let arg_ty = emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64);
                            let f32t = next_tmp("f32c");
                            if arg_ty == KirScalar::F64 {
                                let _ = writeln!(body_out, "    {} = ftrunc.f32 {}", f32t, reg_name(args[0]));
                            } else {
                                let ic = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), arg_ty, KirScalar::I64);
                                let _ = writeln!(body_out, "    {} = sitofp.f32 {}", f32t, ic);
                            }
                            let _ = writeln!(body_out, "    {} = fext.f64 {}", reg_name(*dst), f32t);
                            emitted_tys.insert(*dst, KirScalar::F64);
                        } else if callee == "u64_to_f32" && args.len() == 1 {
                            let ac = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                            let f32t = next_tmp("uf32");
                            let _ = writeln!(body_out, "    {} = uitofp.f32 {}", f32t, ac);
                            let _ = writeln!(body_out, "    {} = fext.f64 {}", reg_name(*dst), f32t);
                            emitted_tys.insert(*dst, KirScalar::F64);
                        } else if callee == "u64_to_f64" && args.len() == 1 {
                            let ac = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                            let _ = writeln!(body_out, "    {} = uitofp.f64 {}", reg_name(*dst), ac);
                            emitted_tys.insert(*dst, KirScalar::F64);
                        } else if callee == "float_to_uint" && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_f64_to_u64", &[KirScalar::F64], KirRet::Scalar(KirScalar::I64), args);
                        } else if matches!(callee.as_str(), "__mir_to_f16" | "__mir_to_bf16") && args.len() == 1 {
                            let arg_ty = emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::F64);
                            let fp = if arg_ty == KirScalar::F64 {
                                reg_name(args[0])
                            } else {
                                let ic = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), arg_ty, KirScalar::I64);
                                let t = next_tmp("hfc");
                                let _ = writeln!(body_out, "    {} = sitofp.f64 {}", t, ic);
                                t
                            };
                            let sym = if callee == "__mir_to_f16" { "kova_taut_f64_to_f16" } else { "kova_taut_f64_to_bf16" };
                            extern_decls.insert(
                                sym.to_string(),
                                format!("extern fn @{}(f64) -> (i64) cc(c)", sym),
                            );
                            let _ = writeln!(body_out, "    {} = call.i64 @{}({})", reg_name(*dst), sym, fp);
                            emitted_tys.insert(*dst, KirScalar::I64);
                        } else if matches!(callee.as_str(), "__mir_f16_to_f64" | "__mir_bf16_to_f64") && args.len() == 1 {
                            let sym = if callee == "__mir_f16_to_f64" { "kova_taut_f16_to_f64" } else { "kova_taut_bf16_to_f64" };
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, sym, &[KirScalar::I64], KirRet::Scalar(KirScalar::F64), args);
                        } else if callee == "float_is_nan" && args.len() == 1 {
                            let fc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::F64), KirScalar::F64);
                            let eq_r = next_tmp("feq");
                            let one = next_tmp("one");
                            let _ = writeln!(body_out, "    {} = fcmp.oeq.i1 {}, {}", eq_r, fc, fc);
                            let _ = writeln!(body_out, "    {} = const.i1 1", one);
                            let _ = writeln!(body_out, "    {} = xor.i1 {}, {}", reg_name(*dst), eq_r, one);
                            emitted_tys.insert(*dst, KirScalar::I1);
                        } else if callee == "is_finite" && args.len() == 1 {
                            let fc = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::F64), KirScalar::F64);
                            let diff = next_tmp("fdiff");
                            let zero = next_tmp("fzero");
                            let _ = writeln!(body_out, "    {} = fsub.f64 {}, {}", diff, fc, fc);
                            let _ = writeln!(body_out, "    {} = const.f64 0", zero);
                            let _ = writeln!(body_out, "    {} = fcmp.oeq.i1 {}, {}", reg_name(*dst), diff, zero);
                            emitted_tys.insert(*dst, KirScalar::I1);
                        } else if callee == "float_fmt_fixed" && args.len() == 2 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_float_fmt_fixed", &[KirScalar::F64, KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if matches!(callee.as_str(), "Text.from_float" | "float_to_text") && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_float_to_text", &[KirScalar::F64], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if callee == "f32_to_text" && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_f32_to_text", &[KirScalar::F64], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if callee == "parse_float" && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_parse_float", &[KirScalar::Ptr], KirRet::Scalar(KirScalar::F64), args);
                        } else if callee == "parse_f32" && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_parse_f32", &[KirScalar::Ptr], KirRet::Scalar(KirScalar::F64), args);
                        } else if matches!(callee.as_str(), "Text.from_byte" | "byte_to_text") && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_byte_to_text", &[KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if callee == "Text.from_cstr" && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_text_from_cstr", &[KirScalar::Ptr], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if callee == "__mir_slice" && args.len() == 3 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_slice", &[KirScalar::Ptr, KirScalar::I64, KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if matches!(
                            callee.as_str(),
                            "__kova_bytes_data_ptr"
                                | "bytes_ptr"
                                | "__kova_text_cstr_ptr"
                                | "text_cstr_ptr"
                                | "__kova_list_data_ptr"
                                | "list_data_ptr"
                        ) && args.len() == 1
                        {
                            let cfn = match callee.as_str() {
                                "__kova_bytes_data_ptr" | "bytes_ptr" => "kova_taut_bytes_data_ptr",
                                "__kova_text_cstr_ptr" | "text_cstr_ptr" => "kova_taut_text_cstr_ptr",
                                _ => "kova_taut_list_data_ptr",
                            };
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, cfn, &[KirScalar::Ptr], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if callee == "list_elem_stride" && args.len() == 1 {
                            let _ = writeln!(body_out, "    {} = const.i64 8", reg_name(*dst));
                            emitted_tys.insert(*dst, KirScalar::I64);
                        } else if callee == "bytes_filled" && args.len() == 2 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_bytes_filled", &[KirScalar::I64, KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if callee == "bytes_set" && args.len() == 3 {
                            let bp = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                            if uses_taut_rt
                                && !mvs_cow.field_rmw_call_dsts.contains(dst)
                                && (val_live_local_copy.contains(&args[0])
                                    || mvs_cow.val_borrowed_extract.contains(&args[0]))
                            {
                                if let Some(&parent_rec) = mvs_cow.field_rmw_guarded_parent.get(dst) {
                                    extern_decls.insert(
                                        "kova_taut_rc_inc_if_rec_shared".to_string(),
                                        "extern fn @kova_taut_rc_inc_if_rec_shared(ptr<as0>, ptr<as0>) -> () cc(c)".to_string(),
                                    );
                                    let _ = writeln!(body_out, "    call.void @kova_taut_rc_inc_if_rec_shared({}, {})", reg_name(parent_rec), bp);
                                } else {
                                    emit_cow_rc_inc(&mut body_out, &mut extern_decls, &bp, Some("Bytes"), flat_pod_enabled, opts.meta.as_ref());
                                }
                            }
                            let bi = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[1]), emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                            let bv = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[2]), emitted_tys.get(&args[2]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                            let mk = microkernels.require("__kova_mk_bytes_set");
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({}, {}, {})", reg_name(*dst), mk, bp, bi, bv);
                            emitted_tys.insert(*dst, KirScalar::Ptr);
                        } else if matches!(callee.as_str(), "chan_bounded" | "taut_chan_bounded") && args.len() == 2 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_chan_bounded", &[KirScalar::I64, KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if matches!(callee.as_str(), "chan_new" | "taut_chan_new") && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_chan_new", &[KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if matches!(callee.as_str(), "chan_recv" | "taut_chan_recv") && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_chan_recv", &[KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if matches!(callee.as_str(), "chan_try_recv" | "taut_chan_try_recv") && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_chan_try_recv", &[KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if callee == "__make_closure" && args.len() >= 2 {
                            let csym = const_text_vals
                                .get(&args[0])
                                .ok_or_else(|| format!("Kova backend: `__make_closure` missing const fn name in `{}`", f.name))?;
                            let kir_sym = sigs
                                .get(csym)
                                .map(|s| s.kir_name.clone())
                                .unwrap_or_else(|| kir_fn_symbol_name(csym, opts.rename_main_for_c_entry, opts.meta.as_ref()));
                            let caps = &args[2..];
                            extern_decls.insert(
                                "kova_taut_closure_alloc".to_string(),
                                "extern fn @kova_taut_closure_alloc(i64) -> (ptr<as0>) cc(c)".to_string(),
                            );
                            extern_decls.insert(
                                "kova_taut_closure_set".to_string(),
                                "extern fn @kova_taut_closure_set(ptr<as0>, i64, i64) -> () cc(c)".to_string(),
                            );
                            let nw = next_tmp("cnw");
                            let clo = next_tmp("clo");
                            let fp = next_tmp("cfp");
                            let fpi = next_tmp("cfpi");
                            let z0 = next_tmp("cz0");
                            let _ = writeln!(body_out, "    {} = const.i64 {}", nw, 1 + caps.len());
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_closure_alloc({})", clo, nw);
                            let _ = writeln!(body_out, "    {} = sym_addr.ptr<as0> @{}", fp, kir_sym);
                            let fp_i64 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, fp, KirScalar::Ptr, KirScalar::I64);
                            let _ = writeln!(body_out, "    {} = const.i64 0", z0);
                            let _ = writeln!(body_out, "    call.void @kova_taut_closure_set({}, {}, {})", clo, z0, fp_i64);
                            let _ = fpi;
                            for (ki, cap) in caps.iter().enumerate() {
                                let ci_r = next_tmp("cidx");
                                let cty = emitted_tys.get(cap).copied().unwrap_or(KirScalar::I64);
                                if cty == KirScalar::Ptr
                                    && (val_live_local_copy.contains(cap)
                                        || mvs_cow.val_borrowed_extract.contains(cap))
                                {
                                    let ctn = val_ty_names.get(cap).map(String::as_str);
                                    emit_cow_rc_inc(
                                        &mut body_out,
                                        &mut extern_decls,
                                        &reg_name(*cap),
                                        ctn,
                                        flat_pod_enabled,
                                        opts.meta.as_ref(),
                                    );
                                    emit_mark_record_shared(
                                        &mut body_out,
                                        &mut next_tmp,
                                        &reg_name(*cap),
                                        ctn,
                                        layouts,
                                        unboxed_scalar_records,
                                        uses_taut_rt,
                                    );
                                }
                                let cv_i64 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(*cap), cty, KirScalar::I64);
                                let _ = writeln!(body_out, "    {} = const.i64 {}", ci_r, ki + 1);
                                let _ = writeln!(body_out, "    call.void @kova_taut_closure_set({}, {}, {})", clo, ci_r, cv_i64);
                            }
                            let _ = writeln!(body_out, "    {} = freeze.ptr<as0> {}", reg_name(*dst), clo);
                            emitted_tys.insert(*dst, KirScalar::Ptr);
                        } else if callee == "__closure_get" && args.len() == 2 {
                            extern_decls.insert(
                                "kova_taut_closure_get".to_string(),
                                "extern fn @kova_taut_closure_get(ptr<as0>, i64) -> (i64) cc(c)".to_string(),
                            );
                            let dty = val_tys.get(dst).copied().unwrap_or(KirScalar::I64);
                            let envp = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                            let idxr = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[1]), emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                            let raw_v = next_tmp("cget");
                            let _ = writeln!(body_out, "    {} = call.i64 @kova_taut_closure_get({}, {})", raw_v, envp, idxr);
                            let coerced = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, raw_v, KirScalar::I64, dty);
                            let _ = writeln!(body_out, "    {} = freeze.{} {}", reg_name(*dst), dty.kir_name(), coerced);
                            emitted_tys.insert(*dst, dty);
                        } else if callee == "__call_closure" && !args.is_empty() {
                            extern_decls.insert(
                                "kova_taut_closure_get".to_string(),
                                "extern fn @kova_taut_closure_get(ptr<as0>, i64) -> (i64) cc(c)".to_string(),
                            );
                            let clo = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                            let z0 = next_tmp("cz0");
                            let fpi = next_tmp("cfpi");
                            let _ = writeln!(body_out, "    {} = const.i64 0", z0);
                            let _ = writeln!(body_out, "    {} = call.i64 @kova_taut_closure_get({}, {})", fpi, clo, z0);
                            let fp = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, fpi, KirScalar::I64, KirScalar::Ptr);
                            let mut call_args_s = Vec::with_capacity(args.len());
                            call_args_s.push(clo);
                            for a in &args[1..] {
                                call_args_s.push(reg_name(*a));
                            }
                            let dty = val_tys.get(dst).copied().unwrap_or(KirScalar::I64);
                            let _ = writeln!(
                                body_out,
                                "    {} = call_indirect.{} {}({})",
                                reg_name(*dst),
                                dty.kir_name(),
                                fp,
                                call_args_s.join(", ")
                            );
                            emitted_tys.insert(*dst, dty);
                        } else if callee == "__cell_new" && (1..=2).contains(&args.len()) {
                            extern_decls.insert(
                                "kova_taut_alloc_words".to_string(),
                                "extern fn @kova_taut_alloc_words(i64) -> (ptr<as0>) cc(c)".to_string(),
                            );
                            let nw = next_tmp("cnw");
                            let cell = next_tmp("cell");
                            let vty = emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64);
                            if vty == KirScalar::Ptr
                                && (val_live_local_copy.contains(&args[0])
                                    || mvs_cow.val_borrowed_extract.contains(&args[0]))
                            {
                                let vtn = val_ty_names.get(&args[0]).map(String::as_str);
                                emit_cow_rc_inc(
                                    &mut body_out,
                                    &mut extern_decls,
                                    &reg_name(args[0]),
                                    vtn,
                                    flat_pod_enabled,
                                    opts.meta.as_ref(),
                                );
                                emit_mark_record_shared(
                                    &mut body_out,
                                    &mut next_tmp,
                                    &reg_name(args[0]),
                                    vtn,
                                    layouts,
                                    unboxed_scalar_records,
                                    uses_taut_rt,
                                );
                            }
                            let stored = if vty == KirScalar::I1 {
                                coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), KirScalar::I1, KirScalar::I64)
                            } else {
                                reg_name(args[0])
                            };
                            let _ = writeln!(body_out, "    {} = const.i64 1", nw);
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_alloc_words({})", cell, nw);
                            let _ = writeln!(body_out, "    store {}, {}, align 8", cell, stored);
                            let _ = writeln!(body_out, "    {} = freeze.ptr<as0> {}", reg_name(*dst), cell);
                            emitted_tys.insert(*dst, KirScalar::Ptr);
                        } else if callee == "__cell_get" && args.len() == 1 {
                            let dty = val_tys.get(dst).copied().unwrap_or(KirScalar::I64);
                            let cp = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                            if dty == KirScalar::I1 {
                                let raw = next_tmp("cgraw");
                                let z0 = next_tmp("cgz");
                                let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", raw, cp);
                                let _ = writeln!(body_out, "    {} = const.i64 0", z0);
                                let _ = writeln!(body_out, "    {} = icmp.ne.i1 {}, {}", reg_name(*dst), raw, z0);
                            } else {
                                let _ = writeln!(body_out, "    {} = load.{} {}, align 8", reg_name(*dst), dty.kir_name(), cp);
                            }
                            emitted_tys.insert(*dst, dty);
                        } else if callee == "__cell_set" && args.len() == 2 {
                            let cp = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                            let vty = emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::I64);
                            if vty == KirScalar::Ptr
                                && (val_live_local_copy.contains(&args[1])
                                    || mvs_cow.val_borrowed_extract.contains(&args[1]))
                            {
                                let vtn = val_ty_names.get(&args[1]).map(String::as_str);
                                emit_cow_rc_inc(
                                    &mut body_out,
                                    &mut extern_decls,
                                    &reg_name(args[1]),
                                    vtn,
                                    flat_pod_enabled,
                                    opts.meta.as_ref(),
                                );
                                emit_mark_record_shared(
                                    &mut body_out,
                                    &mut next_tmp,
                                    &reg_name(args[1]),
                                    vtn,
                                    layouts,
                                    unboxed_scalar_records,
                                    uses_taut_rt,
                                );
                            }
                            let stored = if vty == KirScalar::I1 {
                                coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[1]), KirScalar::I1, KirScalar::I64)
                            } else {
                                reg_name(args[1])
                            };
                            let _ = writeln!(body_out, "    store {}, {}, align 8", cp, stored);
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                            emitted_tys.insert(*dst, KirScalar::I64);
                        } else if callee == "__kova_fn_ptr" && args.len() == 1 {
                            let target_name = const_text_vals
                                .get(&args[0])
                                .ok_or_else(|| format!("Kova backend: `__kova_fn_ptr` requires const fn name in `{}`", f.name))?;
                            let kir_sym = sigs
                                .get(target_name)
                                .map(|s| s.kir_name.clone())
                                .unwrap_or_else(|| kir_fn_symbol_name(target_name, opts.rename_main_for_c_entry, opts.meta.as_ref()));
                            let _ = writeln!(body_out, "    {} = sym_addr.ptr<as0> @{}", reg_name(*dst), kir_sym);
                            emitted_tys.insert(*dst, KirScalar::Ptr);
                        } else if matches!(
                            callee.as_str(),
                            "Console.print" | "Console.println" | "Console.eprint" | "Console.eprintln"
                        ) && args.len() == 1
                        {
                            let cfn = match callee.as_str() {
                                "Console.print" => "kova_taut_print_text",
                                "Console.println" => "kova_taut_println_text",
                                "Console.eprint" => "kova_taut_eprint_text",
                                _ => "kova_taut_eprintln_text",
                            };
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, cfn, &[KirScalar::Ptr], KirRet::Void, args);
                        } else if matches!(callee.as_str(), "byte_at" | "bytes_get") && args.len() == 2 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_index_get_i64", &[KirScalar::Ptr, KirScalar::I64], KirRet::Scalar(KirScalar::I64), args);
                        } else if callee == "text_to_bytes" && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_text_to_bytes", &[KirScalar::Ptr], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if callee == "bytes_to_text" && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_bytes_to_text", &[KirScalar::Ptr], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if callee == "bytes_new" && args.len() <= 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_bytes_new", &[], KirRet::Scalar(KirScalar::Ptr), &[]);
                        } else if callee == "bytes_push" && args.len() == 2 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_push_i64", &[KirScalar::Ptr, KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if callee == "bytes_append" && args.len() == 2 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_bytes_append", &[KirScalar::Ptr, KirScalar::Ptr], KirRet::Scalar(KirScalar::Ptr), args);
                        } else if callee == "__i__Int__Ord__cmp" && args.len() == 2 && inline_int_ord_cmp {
                            // Branchless 5-instruction `Int::Ord::cmp(a, b) = (a > b) - (a < b)`:
                            // eliminates 2 unpredictable 50/50 branches per comparison in quicksort/search
                            // and enables direct `cmp(a, b) < 0` -> `icmp.slt.i1 a, b` fusion in `lower.rs`!
                            let a0 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                            let a1 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[1]), emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                            let gt = next_tmp("cgt");
                            let lt = next_tmp("clt");
                            let gti = next_tmp("cgti");
                            let lti = next_tmp("clti");
                            let _ = writeln!(body_out, "    {} = icmp.sgt.i1 {}, {}", gt, a0, a1);
                            let _ = writeln!(body_out, "    {} = icmp.slt.i1 {}, {}", lt, a0, a1);
                            let _ = writeln!(body_out, "    {} = zext.i64 {}", gti, gt);
                            let _ = writeln!(body_out, "    {} = zext.i64 {}", lti, lt);
                            let _ = writeln!(body_out, "    {} = sub.nsw.i64 {}, {}", reg_name(*dst), gti, lti);
                            emitted_tys.insert(*dst, KirScalar::I64);
                            int_cmp_origins.insert(*dst, (args[0], args[1]));
                        } else if let Some(csig) = sigs.get(callee) {
                            let wb_map: BTreeMap<usize, String> = f
                                .call_inout_writebacks
                                .get(dst)
                                .map(|pairs| pairs.iter().cloned().collect())
                                .unwrap_or_default();
                            let mut handled_discard_pop = false;
                            if uses_taut_rt
                                && (callee.starts_with("__m__List__pop__")
                                    || callee.starts_with("__tn_bi_List_pop__"))
                                && args.len() == 1
                                && csig.inout_indices.contains(&0)
                                && !mvs_cow.used_vals.contains(dst)
                            {
                                let target_ptr: Option<String> = if let Some(slot_name) = wb_map.get(&0) {
                                    slot_regs.get(slot_name).map(|(sreg, _)| sreg.clone())
                                } else if let Some((ftarget, fname)) = val_field_origin.get(&args[0]) {
                                    let rec_tn = val_ty_names.get(ftarget).map(|s| s.as_str());
                                    let fslot = layouts.field_slot_checked(&f.name, rec_tn, fname)?;
                                    let mut base_p = coerce_reg(
                                        &mut body_out,
                                        &mut next_tmp,
                                        &mut used_bcast,
                                        reg_name(*ftarget),
                                        emitted_tys.get(ftarget).copied().unwrap_or(KirScalar::Ptr),
                                        KirScalar::Ptr,
                                    );
                                    let parent_uniq = val_local_origin
                                        .get(ftarget)
                                        .is_some_and(|ln| unique_local_records.contains(ln));
                                    if !parent_uniq
                                        && let Some((nw, ftys)) =
                                            layouts.record_layout_for_clone(rec_tn, Some(fname))
                                    {
                                        let psreg = val_local_origin
                                            .get(ftarget)
                                            .and_then(|pln| slot_regs.get(pln))
                                            .map(|(r, _)| r.as_str());
                                        base_p = emit_ensure_unique_record(
                                            &mut body_out,
                                            &mut extern_decls,
                                            &mut next_tmp,
                                            &mut split_counter,
                                            bb.id.0,
                                            &base_p,
                                            nw,
                                            &ftys,
                                            None,
                                            psreg,
                                            layouts,
                                            unboxed_scalar_records,
                                            flat_pod_enabled,
                                            opts.meta.as_ref(),
                                            uses_taut_rt,
                                        );
                                    }
                                    let off = next_tmp("ioff");
                                    let fptr = next_tmp("ifptr");
                                    let _ = writeln!(body_out, "    {} = const.i64 {}", off, fslot * 8);
                                    let _ = writeln!(
                                        body_out,
                                        "    {} = ptr_add.ptr<as0> {}, {}",
                                        fptr, base_p, off
                                    );
                                    Some(fptr)
                                } else {
                                    None
                                };
                                if let Some(tptr) = target_ptr {
                                    let cur = next_tmp("popcur");
                                    let upd = next_tmp("popr");
                                    let mk = microkernels.require("__kova_mk_list_pop_shrink");
                                    let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", cur, tptr);
                                    let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({})", upd, mk, cur);
                                    let _ = writeln!(body_out, "    store {}, {}, align 8", tptr, upd);
                                    let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                                    emitted_tys.insert(*dst, KirScalar::I64);
                                    handled_discard_pop = true;
                                }
                            }
                            if !handled_discard_pop {
                            let mut arg_s = Vec::with_capacity(args.len());
                            for (ai, a) in args.iter().enumerate() {
                                if csig.inout_indices.contains(&ai) {
                                    if let Some(slot_name) = wb_map.get(&ai) {
                                        let (sreg, _) = slot_regs.get(slot_name).ok_or_else(|| {
                                            format!("Kova backend: unknown inout slot `{}` in `{}`", slot_name, f.name)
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
                                            let cur = next_tmp("iorec");
                                            let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", cur, sreg);
                                            let _ = emit_ensure_unique_record(
                                                &mut body_out,
                                                &mut extern_decls,
                                                &mut next_tmp,
                                                &mut split_counter,
                                                bb.id.0,
                                                &cur,
                                                nw,
                                                &ftys,
                                                None,
                                                Some(sreg.as_str()),
                                                layouts,
                                                unboxed_scalar_records,
                                                flat_pod_enabled,
                                                opts.meta.as_ref(),
                                                uses_taut_rt,
                                            );
                                        }
                                        arg_s.push(sreg.clone());
                                    } else if let Some((ftarget, fname)) = val_field_origin.get(a) {
                                        let rec_tn = val_ty_names.get(ftarget).map(|s| s.as_str());
                                        let fslot = layouts.field_slot_checked(&f.name, rec_tn, fname)?;
                                        let mut base_p = coerce_reg(
                                            &mut body_out,
                                            &mut next_tmp,
                                            &mut used_bcast,
                                            reg_name(*ftarget),
                                            emitted_tys.get(ftarget).copied().unwrap_or(KirScalar::Ptr),
                                            KirScalar::Ptr,
                                        );
                                        let parent_uniq = val_local_origin
                                            .get(ftarget)
                                            .is_some_and(|ln| unique_local_records.contains(ln));
                                        if !parent_uniq
                                            && let Some((nw, ftys)) =
                                                layouts.record_layout_for_clone(rec_tn, Some(fname))
                                        {
                                            let psreg = val_local_origin
                                                .get(ftarget)
                                                .and_then(|pln| slot_regs.get(pln))
                                                .map(|(r, _)| r.as_str());
                                            base_p = emit_ensure_unique_record(
                                                &mut body_out,
                                                &mut extern_decls,
                                                &mut next_tmp,
                                                &mut split_counter,
                                                bb.id.0,
                                                &base_p,
                                                nw,
                                                &ftys,
                                                None,
                                                psreg,
                                                layouts,
                                                unboxed_scalar_records,
                                                flat_pod_enabled,
                                                opts.meta.as_ref(),
                                                uses_taut_rt,
                                            );
                                        }
                                        let off = next_tmp("ioff");
                                        let fptr = next_tmp("ifptr");
                                        let _ = writeln!(body_out, "    {} = const.i64 {}", off, fslot * 8);
                                        let _ = writeln!(
                                            body_out,
                                            "    {} = ptr_add.ptr<as0> {}, {}",
                                            fptr,
                                            base_p,
                                            off
                                        );
                                        let sub_tn = layouts
                                            .field_type_name(rec_tn, fname)
                                            .or_else(|| val_ty_names.get(a).cloned());
                                        if layouts.is_known_heap_record(sub_tn.as_deref(), unboxed_scalar_records)
                                            && let Some((snw, sftys)) =
                                                layouts.record_layout_for_clone(sub_tn.as_deref(), None)
                                        {
                                            let cur_sub = next_tmp("iosub");
                                            let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", cur_sub, fptr);
                                            let _ = emit_ensure_unique_record(
                                                &mut body_out,
                                                &mut extern_decls,
                                                &mut next_tmp,
                                                &mut split_counter,
                                                bb.id.0,
                                                &cur_sub,
                                                snw,
                                                &sftys,
                                                None,
                                                Some(fptr.as_str()),
                                                layouts,
                                                unboxed_scalar_records,
                                                flat_pod_enabled,
                                                opts.meta.as_ref(),
                                                uses_taut_rt,
                                            );
                                        }
                                        arg_s.push(fptr);
                                    } else if let Some(sp) = inout_spill_slots.get(&(*dst, ai)) {
                                        let aty = val_tys.get(a).copied().unwrap_or(KirScalar::I64);
                                        let _ = writeln!(
                                            body_out,
                                            "    store {}, {}, align {}",
                                            sp,
                                            reg_name(*a),
                                            aty.align()
                                        );
                                        arg_s.push(sp.clone());
                                    } else {
                                        arg_s.push(reg_name(*a));
                                    }
                                } else {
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
                                    let arg_non_esc_ro = super::reclaim::call_arg_is_non_escaping_ro(
                                        csig, ai, *a, args, val_local_origin, val_field_origin,
                                    );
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
                                            &coerced,
                                            atn,
                                            flat_pod_enabled,
                                            opts.meta.as_ref(),
                                        );
                                        if !borrowed_flat_loads.contains(a)
                                            && !inline_pod_fields.contains_key(a)
                                        {
                                            emit_mark_record_shared(
                                                &mut body_out,
                                                &mut next_tmp,
                                                &coerced,
                                                atn,
                                                layouts,
                                                unboxed_scalar_records,
                                                uses_taut_rt,
                                            );
                                        }
                                    }
                                    arg_s.push(coerced);
                                }
                            }
                            match csig.ret {
                                KirRet::Void => {
                                    let _ = writeln!(
                                        body_out,
                                        "    call.void @{}({})",
                                        csig.kir_name,
                                        arg_s.join(", ")
                                    );
                                    let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                                    emitted_tys.insert(*dst, KirScalar::I64);
                                }
                                KirRet::Scalar(s) => {
                                    let ro = if csig.is_pure_readonly { ".readonly" } else { "" };
                                    let _ = writeln!(
                                        body_out,
                                        "    {} = call{}.{} @{}({})",
                                        reg_name(*dst),
                                        ro,
                                        s.kir_name(),
                                        csig.kir_name,
                                        arg_s.join(", ")
                                    );
                                    emitted_tys.insert(*dst, s);
                                    if uses_taut_rt
                                        && s == KirScalar::Ptr
                                        && !mvs_cow.used_vals.contains(dst)
                                        && fresh_enum_return_fns.contains(callee)
                                        && strip_type_generics(&csig.ret_ty_name) == "Result"
                                    {
                                        extern_decls.insert(
                                            "kova_taut_free_words".to_string(),
                                            "extern fn @kova_taut_free_words(ptr<as0>) -> () cc(c)".to_string(),
                                        );
                                        let _ = writeln!(body_out, "    call.void @kova_taut_free_words({})", reg_name(*dst));
                                    }
                                }
                            }
                            }
                        } else if let Some((eparams, eret)) =
                            opts.meta.as_ref().and_then(|m| m.extern_fns.get(callee))
                        {
                            let p_tys: Vec<KirScalar> = args
                                .iter()
                                .enumerate()
                                .map(|(ai, a)| {
                                    eparams
                                        .get(ai)
                                        .map(|s| ty_name_to_kir_scalar(s))
                                        .unwrap_or_else(|| emitted_tys.get(a).copied().unwrap_or(KirScalar::I64))
                                })
                                .collect();
                            let kir_ret = ty_name_to_kir_ret(eret.as_deref());
                            let link_sym = opts
                                .meta
                                .as_ref()
                                .and_then(|m| m.extern_fn_link_symbols.get(callee))
                                .map(|s| s.as_str())
                                .unwrap_or(callee);
                            let esym = sanitize_kir_ident(link_sym);
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, &esym, &p_tys, kir_ret, args);
                        } else if let Some((sreg, _)) = slot_regs.get(callee) {
                            let fptr = next_tmp("fnptr");
                            let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", fptr, sreg);
                            let dty = val_tys.get(dst).copied().unwrap_or(KirScalar::I64);
                            let call_args_s: Vec<String> = args.iter().map(|a| reg_name(*a)).collect();
                            let _ = writeln!(
                                body_out,
                                "    {} = call_indirect.{} {}({})",
                                reg_name(*dst),
                                dty.kir_name(),
                                fptr,
                                call_args_s.join(", ")
                            );
                            emitted_tys.insert(*dst, dty);
                        } else if matches!(callee.as_str(), "ctz" | "clz" | "popcnt") && args.len() == 1 {
                            let x = coerce_reg(
                                &mut body_out,
                                &mut next_tmp,
                                &mut used_bcast,
                                reg_name(args[0]),
                                emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64),
                                KirScalar::I64,
                            );
                            let _ = writeln!(
                                body_out,
                                "    {} = intrin.{}.i64 {}",
                                reg_name(*dst),
                                callee,
                                x
                            );
                            emitted_tys.insert(*dst, KirScalar::I64);
                        } else if uses_taut_rt
                            && callee == "simd_bytes_cmpeq_mask16"
                            && args.len() == 3
                        {
                            let buf_p = coerce_reg(
                                &mut body_out,
                                &mut next_tmp,
                                &mut used_bcast,
                                reg_name(args[0]),
                                emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr),
                                KirScalar::Ptr,
                            );
                            let off_v = coerce_reg(
                                &mut body_out,
                                &mut next_tmp,
                                &mut used_bcast,
                                reg_name(args[1]),
                                emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::I64),
                                KirScalar::I64,
                            );
                            let needle_v = coerce_reg(
                                &mut body_out,
                                &mut next_tmp,
                                &mut used_bcast,
                                reg_name(args[2]),
                                emitted_tys.get(&args[2]).copied().unwrap_or(KirScalar::I64),
                                KirScalar::I64,
                            );
                            let mk = microkernels.require(if fn_is_pure_readonly {
                                "__kova_mk_simd_cmpeq_mask16_inv"
                            } else {
                                "__kova_mk_simd_cmpeq_mask16"
                            });
                            let _ = writeln!(
                                body_out,
                                "    {} = call.readonly.i64 @{}({}, {}, {})",
                                reg_name(*dst),
                                mk,
                                buf_p,
                                off_v,
                                needle_v
                            );
                            emitted_tys.insert(*dst, KirScalar::I64);
                        } else if let Some(spec) = taut_lower::common::CORE_SYSCALLS
                            .iter()
                            .find(|s| s.taut_name == callee.as_str() && !s.c_symbol.is_empty() && s.arity == args.len())
                        {
                            // All `taut_*` C runtime syscalls uniformly accept `int64_t` parameters!
                            // Declaring uniform `(i64, ...)` avoids cross-callsite signature conflicts.
                            let param_tys_s = vec!["i64"; args.len()];
                            let mut call_args_s = Vec::with_capacity(args.len());
                            for a in args {
                                let aty = emitted_tys.get(a).copied().unwrap_or(KirScalar::I64);
                                call_args_s.push(coerce_reg(
                                    &mut body_out,
                                    &mut next_tmp,
                                    &mut used_bcast,
                                    reg_name(*a),
                                    aty,
                                    KirScalar::I64,
                                ));
                            }
                            let c_ret_kir = if spec.returns_rc || spec.returns_text {
                                KirScalar::Ptr
                            } else {
                                KirScalar::I64
                            };
                            let ro_flag = if is_readonly_rt_sym(spec.c_symbol) { ".readonly" } else { "" };
                            extern_decls.entry(spec.c_symbol.to_string()).or_insert_with(|| {
                                format!(
                                    "extern fn @{}({}) -> ({}) cc(c)",
                                    spec.c_symbol,
                                    param_tys_s.join(", "),
                                    c_ret_kir.kir_name()
                                )
                            });
                            if spec.ret_ty == "Bool" {
                                let raw_r = next_tmp("csb");
                                let zero = next_tmp("csz");
                                let _ = writeln!(
                                    body_out,
                                    "    {} = call{}.i64 @{}({})",
                                    raw_r,
                                    ro_flag,
                                    spec.c_symbol,
                                    call_args_s.join(", ")
                                );
                                let _ = writeln!(body_out, "    {} = const.i64 0", zero);
                                let _ = writeln!(
                                    body_out,
                                    "    {} = icmp.ne.i1 {}, {}",
                                    reg_name(*dst),
                                    raw_r,
                                    zero
                                );
                                emitted_tys.insert(*dst, KirScalar::I1);
                            } else if spec.returns_float {
                                let raw_r = next_tmp("csf");
                                let _ = writeln!(
                                    body_out,
                                    "    {} = call{}.i64 @{}({})",
                                    raw_r,
                                    ro_flag,
                                    spec.c_symbol,
                                    call_args_s.join(", ")
                                );
                                let _ = writeln!(
                                    body_out,
                                    "    {} = bitcast.f64 {}",
                                    reg_name(*dst),
                                    raw_r
                                );
                                emitted_tys.insert(*dst, KirScalar::F64);
                            } else {
                                let _ = writeln!(
                                    body_out,
                                    "    {} = call{}.{} @{}({})",
                                    reg_name(*dst),
                                    ro_flag,
                                    c_ret_kir.kir_name(),
                                    spec.c_symbol,
                                    call_args_s.join(", ")
                                );
                                emitted_tys.insert(*dst, c_ret_kir);
                            }
                        } else if callee == "__kova_box_dyn" && args.len() == 3 {
                            emit_ext_call(
                                &mut body_out,
                                &mut next_tmp,
                                &mut used_bcast,
                                &mut extern_decls,
                                &mut emitted_tys,
                                *dst,
                                "kova_taut_box_dyn",
                                &[KirScalar::I64, KirScalar::I64, KirScalar::I64],
                                KirRet::Scalar(KirScalar::Ptr),
                                args,
                            );
                        } else if callee == "__kova_dyn_data" && args.len() == 1 {
                            let dp = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                            let off = next_tmp("doff");
                            let p = next_tmp("dptr");
                            let _ = writeln!(body_out, "    {} = const.i64 40", off);
                            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", p, dp, off);
                            let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", reg_name(*dst), p);
                            emitted_tys.insert(*dst, KirScalar::I64);
                        } else if callee == "__kova_dyn_vtid" && args.len() == 1 {
                            let dp = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                            let off = next_tmp("voff");
                            let p = next_tmp("vptr");
                            let _ = writeln!(body_out, "    {} = const.i64 48", off);
                            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", p, dp, off);
                            let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", reg_name(*dst), p);
                            emitted_tys.insert(*dst, KirScalar::I64);
                        } else if callee == "__kova_dyn_set_data" && args.len() == 2 {
                            let dp = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                            let nv = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[1]), emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                            let off = next_tmp("soff");
                            let p = next_tmp("sptr");
                            let _ = writeln!(body_out, "    {} = const.i64 40", off);
                            let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", p, dp, off);
                            let _ = writeln!(body_out, "    store {}, {}, align 8", p, nv);
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                            emitted_tys.insert(*dst, KirScalar::I64);
                        } else if callee == "null_ptr" && args.is_empty() {
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                            emitted_tys.insert(*dst, KirScalar::I64);
                        } else if callee == "ptr_is_null" && args.len() == 1 {
                            let p = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                            let z = next_tmp("pz");
                            let _ = writeln!(body_out, "    {} = const.i64 0", z);
                            let _ = writeln!(body_out, "    {} = icmp.eq.i1 {}, {}", reg_name(*dst), p, z);
                            emitted_tys.insert(*dst, KirScalar::I1);
                        } else if callee == "c_call_ptr" && !args.is_empty() {
                            let fptr = coerce_reg(
                                &mut body_out,
                                &mut next_tmp,
                                &mut used_bcast,
                                reg_name(args[0]),
                                emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64),
                                KirScalar::Ptr,
                            );
                            let mut call_args_s = Vec::with_capacity(args.len() - 1);
                            for a in &args[1..] {
                                let aty = emitted_tys.get(a).copied().unwrap_or(KirScalar::I64);
                                call_args_s.push(coerce_reg(
                                    &mut body_out,
                                    &mut next_tmp,
                                    &mut used_bcast,
                                    reg_name(*a),
                                    aty,
                                    KirScalar::I64,
                                ));
                            }
                            let _ = writeln!(
                                body_out,
                                "    {} = call_indirect.i64 {}({})",
                                reg_name(*dst),
                                fptr,
                                call_args_s.join(", ")
                            );
                            emitted_tys.insert(*dst, KirScalar::I64);
                        } else if callee == "c_call_ptr_pair" && !args.is_empty() && args.len() <= 9 {
                            let n_cargs = args.len() - 1;
                            let ext_name = format!("kova_taut_c_call_ptr_pair_{}", n_cargs);
                            let param_tys = vec![KirScalar::I64; args.len()];
                            emit_ext_call(
                                &mut body_out,
                                &mut next_tmp,
                                &mut used_bcast,
                                &mut extern_decls,
                                &mut emitted_tys,
                                *dst,
                                &ext_name,
                                &param_tys,
                                KirRet::Scalar(KirScalar::Ptr),
                                args,
                            );
                        } else if (callee.starts_with("__kova_ptr_read_")
                            || callee.starts_with("__kova_volatile_read_")
                            || matches!(callee.as_str(), "ptr_read" | "volatile_read"))
                            && args.len() == 1
                        {
                            let is_vol = callee.starts_with("__kova_volatile_read_")
                                || callee == "volatile_read";
                            let suf = callee
                                .strip_prefix("__kova_ptr_read_")
                                .or_else(|| callee.strip_prefix("__kova_volatile_read_"))
                                .or_else(|| {
                                    val_ty_names
                                        .get(&args[0])
                                        .and_then(|tn| ptr_pointee_read_suffix(tn))
                                })
                                .unwrap_or("i64");
                            let pfx = if is_vol {
                                "kova_taut_volatile_read_"
                            } else {
                                "kova_taut_ptr_read_"
                            };
                            if suf == "bool" {
                                let ext_name = format!("{}u8", pfx);
                                extern_decls.insert(
                                    ext_name.clone(),
                                    format!("extern fn @{}(i64) -> (i64) cc(c)", ext_name),
                                );
                                let p = coerce_reg(
                                    &mut body_out,
                                    &mut next_tmp,
                                    &mut used_bcast,
                                    reg_name(args[0]),
                                    emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64),
                                    KirScalar::I64,
                                );
                                let raw = next_tmp("pb");
                                let z = next_tmp("pbz");
                                let _ = writeln!(body_out, "    {} = call.i64 @{}({})", raw, ext_name, p);
                                let _ = writeln!(body_out, "    {} = const.i64 0", z);
                                let _ = writeln!(body_out, "    {} = icmp.ne.i1 {}, {}", reg_name(*dst), raw, z);
                                emitted_tys.insert(*dst, KirScalar::I1);
                            } else if matches!(suf, "f32" | "f64") {
                                let ext_name = format!("{}{}", pfx, suf);
                                emit_ext_call(
                                    &mut body_out,
                                    &mut next_tmp,
                                    &mut used_bcast,
                                    &mut extern_decls,
                                    &mut emitted_tys,
                                    *dst,
                                    &ext_name,
                                    &[KirScalar::I64],
                                    KirRet::Scalar(KirScalar::F64),
                                    args,
                                );
                            } else {
                                let ext_name = format!("{}{}", pfx, suf);
                                emit_ext_call(
                                    &mut body_out,
                                    &mut next_tmp,
                                    &mut used_bcast,
                                    &mut extern_decls,
                                    &mut emitted_tys,
                                    *dst,
                                    &ext_name,
                                    &[KirScalar::I64],
                                    KirRet::Scalar(KirScalar::I64),
                                    args,
                                );
                            }
                        } else if (callee.starts_with("__kova_ptr_write_")
                            || callee.starts_with("__kova_volatile_write_")
                            || matches!(callee.as_str(), "ptr_write" | "volatile_write"))
                            && args.len() == 2
                        {
                            let is_vol = callee.starts_with("__kova_volatile_write_")
                                || callee == "volatile_write";
                            let wsuf = callee
                                .strip_prefix("__kova_ptr_write_")
                                .or_else(|| callee.strip_prefix("__kova_volatile_write_"))
                                .or_else(|| {
                                    val_ty_names
                                        .get(&args[0])
                                        .and_then(|tn| ptr_pointee_read_suffix(tn))
                                        .or_else(|| {
                                            val_ty_names
                                                .get(&args[1])
                                                .and_then(|tn| scalar_ty_name_to_read_suffix(tn))
                                        })
                                        .map(read_suffix_to_write_suffix)
                                })
                                .unwrap_or("i64");
                            let pfx = if is_vol {
                                "kova_taut_volatile_write_"
                            } else {
                                "kova_taut_ptr_write_"
                            };
                            let ext_name = format!("{}{}", pfx, wsuf);
                            let val_kir_ty = if matches!(wsuf, "f32" | "f64") {
                                KirScalar::F64
                            } else {
                                KirScalar::I64
                            };
                            emit_ext_call(
                                &mut body_out,
                                &mut next_tmp,
                                &mut used_bcast,
                                &mut extern_decls,
                                &mut emitted_tys,
                                *dst,
                                &ext_name,
                                &[KirScalar::I64, val_kir_ty],
                                KirRet::Void,
                                args,
                            );
                        } else if callee == "__ptr_add" && args.len() == 3 {
                            let p = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                            let n = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[1]), emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                            let sz = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[2]), emitted_tys.get(&args[2]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                            let off = next_tmp("poff");
                            let _ = writeln!(body_out, "    {} = mul.i64 {}, {}", off, n, sz);
                            let _ = writeln!(body_out, "    {} = add.i64 {}, {}", reg_name(*dst), p, off);
                            emitted_tys.insert(*dst, KirScalar::I64);
                        } else if matches!(callee.as_str(), "ptr_of" | "mut_ptr_of") && args.len() == 1 {
                            if let Some(lname) = val_local_origin.get(&args[0])
                                && let Some((sreg, _)) = slot_regs.get(lname)
                            {
                                let addr_i64 = coerce_reg(
                                    &mut body_out,
                                    &mut next_tmp,
                                    &mut used_bcast,
                                    sreg.clone(),
                                    KirScalar::Ptr,
                                    KirScalar::I64,
                                );
                                let _ = writeln!(body_out, "    {} = freeze.i64 {}", reg_name(*dst), addr_i64);
                            } else if let Some((ftarget, fname_fld)) = val_field_origin.get(&args[0]) {
                                let tname = val_ty_names.get(ftarget).map(String::as_str);
                                let fslot = layouts.field_slot_checked(fname_fld, tname, &f.name)?;
                                let base_p = coerce_reg(
                                    &mut body_out,
                                    &mut next_tmp,
                                    &mut used_bcast,
                                    reg_name(*ftarget),
                                    emitted_tys.get(ftarget).copied().unwrap_or(KirScalar::Ptr),
                                    KirScalar::Ptr,
                                );
                                let off = next_tmp("poff");
                                let fptr = next_tmp("pfptr");
                                let _ = writeln!(body_out, "    {} = const.i64 {}", off, fslot * 8);
                                let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", fptr, base_p, off);
                                let addr_i64 = coerce_reg(
                                    &mut body_out,
                                    &mut next_tmp,
                                    &mut used_bcast,
                                    fptr,
                                    KirScalar::Ptr,
                                    KirScalar::I64,
                                );
                                let _ = writeln!(body_out, "    {} = freeze.i64 {}", reg_name(*dst), addr_i64);
                            } else if let Some(sp) = ptr_of_spill_slots.get(dst) {
                                let aty = emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64);
                                let _ = writeln!(
                                    body_out,
                                    "    store {}, {}, align {}",
                                    sp,
                                    reg_name(args[0]),
                                    aty.align()
                                );
                                let addr_i64 = coerce_reg(
                                    &mut body_out,
                                    &mut next_tmp,
                                    &mut used_bcast,
                                    sp.clone(),
                                    KirScalar::Ptr,
                                    KirScalar::I64,
                                );
                                let _ = writeln!(body_out, "    {} = freeze.i64 {}", reg_name(*dst), addr_i64);
                            } else {
                                let p = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                                let _ = writeln!(body_out, "    {} = freeze.i64 {}", reg_name(*dst), p);
                            }
                            emitted_tys.insert(*dst, KirScalar::I64);
                        } else if callee == "saturating_add" && args.len() == 2 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_saturating_add_i64", &[KirScalar::I64, KirScalar::I64], KirRet::Scalar(KirScalar::I64), args);
                        } else if callee == "saturating_sub" && args.len() == 2 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_saturating_sub_i64", &[KirScalar::I64, KirScalar::I64], KirRet::Scalar(KirScalar::I64), args);
                        } else if callee == "yield_val" && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "taut_async_yield_create", &[KirScalar::I64], KirRet::Scalar(KirScalar::I64), args);
                        } else if callee == "block_on" && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "taut_async_block_on", &[KirScalar::I64], KirRet::Scalar(KirScalar::I64), args);
                        } else if callee == "async_task" && args.len() == 1 {
                            let a = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                            let _ = writeln!(body_out, "    {} = freeze.i64 {}", reg_name(*dst), a);
                            emitted_tys.insert(*dst, KirScalar::I64);
                        } else if callee == "future_poll" && args.len() == 1 {
                            extern_decls.insert("taut_async_poll_frame".to_string(), "extern fn @taut_async_poll_frame(i64) -> (i64) cc(c)".to_string());
                            let a = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                            let rdy = next_tmp("fpoll");
                            let z = next_tmp("fpz");
                            let _ = writeln!(body_out, "    {} = call.i64 @taut_async_poll_frame({})", rdy, a);
                            let _ = writeln!(body_out, "    {} = const.i64 0", z);
                            let _ = writeln!(body_out, "    {} = icmp.ne.i1 {}, {}", reg_name(*dst), rdy, z);
                            emitted_tys.insert(*dst, KirScalar::I1);
                        } else if callee == "future_result" && args.len() == 1 {
                            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "taut_async_take_result", &[KirScalar::I64], KirRet::Scalar(KirScalar::I64), args);
                        } else {
                            return Err(format!(
                                "Kova backend: unsupported callee `{}` in `{}`",
                                callee, f.name
                            ));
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
                        let rreg = reg_name(*receiver);
                        let mut updated_recv: Option<String> = None;
                        // MVS Record CoW: if a mutating method (`inout_field` or field-origin
                        // receiver on a mutating builtin) targets a field of a non-unique record,
                        // clone the parent record FIRST (also `rc_inc`ing its COW List/Bytes
                        // fields so `push`/`pop`/`bytes_set` triggers Perceus CoW cleanly!).
                        let mut cloned_field_parent: Option<String> = None;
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
                                    &mut next_tmp,
                                    &mut split_counter,
                                    bb.id.0,
                                    &cur,
                                    nw,
                                    &ftys,
                                    None,
                                    Some(sreg.as_str()),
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
                                "push" | "pop" | "clear" | "bytes_set" | "append"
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
                                let uniq = emit_ensure_unique_record(
                                    &mut body_out,
                                    &mut extern_decls,
                                    &mut next_tmp,
                                    &mut split_counter,
                                    bb.id.0,
                                    &base_p,
                                    nw,
                                    &ftys,
                                    None,
                                    psreg,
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
                            if uses_taut_rt
                                && emitted_tys.get(&args[0]).copied() == Some(KirScalar::Ptr)
                            {
                                let vtn = val_ty_names.get(&args[0]).map(String::as_str);
                                if val_live_local_copy.contains(&args[0])
                                    || mvs_cow.val_borrowed_extract.contains(&args[0])
                                {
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
                                {
                                    emit_mark_record_shared(
                                        &mut body_out,
                                        &mut next_tmp,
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
                                    emitted_tys,
                                    inline_pod_fields,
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
                            let flat_w = recv_tn
                                .and_then(|tn| extract_generic_arg(tn, "List", 0))
                                .filter(|e| flat_pod_enabled.contains(e) || flat_pod_enabled.contains(&strip_type_generics(e)))
                                .and_then(|_| flat_pod_list_words(recv_tn, opts.meta.as_ref()));
                            let vty = val_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64);
                            let upd = next_tmp("pushr");
                            if let Some(nw) = flat_w {
                                if let Some(fvals) = inline_pod_fields.get(&args[0]) && fvals.len() == nw {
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
                                }
                            } else if let Some(spec) = flat_scalar_list_if_enabled(recv_tn, flat_i32_enabled) {
                                let iv = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), vty, KirScalar::I64);
                                let mk = microkernels.require(spec.mk_push(is_uniq_push));
                                let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({}, {})", upd, mk, rreg, iv);
                            } else if is_known_list_ty_name(recv_tn) {
                                match vty {
                                    KirScalar::Ptr => {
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
                                // `discard xs.pop()` fast path: shrink length directly without loading element!
                                let mk = microkernels.require("__kova_mk_list_pop_shrink");
                                let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({})", upd, mk, rreg);
                                let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                            } else {
                                extern_decls.insert(
                                    "kova_taut_list_last_i64".to_string(),
                                    "extern fn @kova_taut_list_last_i64(ptr<as0>) -> (i64) cc(c)".to_string(),
                                );
                                let mk = microkernels.require("__kova_mk_list_pop_shrink");
                                let _ = writeln!(body_out, "    {} = call.i64 @kova_taut_list_last_i64({})", reg_name(*dst), rreg);
                                let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({})", upd, mk, rreg);
                            }
                            updated_recv = Some(upd);
                        } else if method == "clear" && args.is_empty() {
                            extern_decls.insert(
                                "kova_taut_list_clear".to_string(),
                                "extern fn @kova_taut_list_clear(ptr<as0>) -> (ptr<as0>) cc(c)".to_string(),
                            );
                            let upd = next_tmp("clrr");
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_list_clear({})", upd, rreg);
                            updated_recv = Some(upd);
                            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                        } else if matches!(method.as_str(), "wrapping_add" | "wrapping_sub" | "wrapping_mul") && args.len() == 1 {
                            let op = match method.as_str() {
                                "wrapping_add" => "add",
                                "wrapping_sub" => "sub",
                                _ => "mul",
                            };
                            let _ = writeln!(body_out, "    {} = {}.wrap.i64 {}, {}", reg_name(*dst), op, rreg, reg_name(args[0]));
                        } else if matches!(method.as_str(), "saturating_add" | "saturating_sub") && args.len() == 1 {
                            let sym = if method == "saturating_add" { "kova_taut_saturating_add_i64" } else { "kova_taut_saturating_sub_i64" };
                            extern_decls.insert(sym.to_string(), format!("extern fn @{}(i64, i64) -> (i64) cc(c)", sym));
                            let _ = writeln!(body_out, "    {} = call.i64 @{}({}, {})", reg_name(*dst), sym, rreg, reg_name(args[0]));
                            emitted_tys.insert(*dst, KirScalar::I64);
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
                                // bypass `Option` wrapper and call inline `@__kova_mk_list_pop_shrink` directly!
                                let upd = next_tmp("popr");
                                let mk = microkernels.require("__kova_mk_list_pop_shrink");
                                let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({})", upd, mk, rreg);
                                updated_recv = Some(upd);
                                let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                                emitted_tys.insert(*dst, KirScalar::I64);
                            } else {
                            let mut call_args = Vec::with_capacity(1 + args.len());
                            if msig.inout_indices.contains(&0) {
                                if let Some(slot_name) = inout_slot {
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
                                            &mut next_tmp,
                                            &mut split_counter,
                                            bb.id.0,
                                            &cur,
                                            nw,
                                            &ftys,
                                            None,
                                            Some(sreg.as_str()),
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
                                            &mut next_tmp,
                                            &mut split_counter,
                                            bb.id.0,
                                            &cur_sub,
                                            snw,
                                            &sftys,
                                            None,
                                            Some(fptr.as_str()),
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
                                            &mut next_tmp,
                                            &mut split_counter,
                                            bb.id.0,
                                            &cur_sub,
                                            snw,
                                            &sftys,
                                            None,
                                            Some(fptr.as_str()),
                                            layouts,
                                            unboxed_scalar_records,
                                            flat_pod_enabled,
                                            opts.meta.as_ref(),
                                            uses_taut_rt,
                                        );
                                    }
                                    call_args.push(fptr);
                                } else {
                                    call_args.push(rreg.clone());
                                }
                            } else {
                                let rco = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, rreg.clone(), emitted_tys.get(receiver).copied().unwrap_or(KirScalar::Ptr), msig.params.first().copied().unwrap_or(KirScalar::Ptr));
                                if uses_taut_rt
                                    && !is_non_escaping_readonly_sig(msig)
                                    && !msig.param_is_non_escaping_ro(0)
                                    && msig.params.first().copied() == Some(KirScalar::Ptr)
                                    && (val_live_local_copy.contains(receiver)
                                        || mvs_cow.val_borrowed_extract.contains(receiver))
                                {
                                    emit_cow_rc_inc(&mut body_out, &mut extern_decls, &rco, recv_tn, flat_pod_enabled, opts.meta.as_ref());
                                    if !borrowed_flat_loads.contains(receiver)
                                        && !inline_pod_fields.contains_key(receiver)
                                    {
                                        emit_mark_record_shared(&mut body_out, &mut next_tmp, &rco, recv_tn, layouts, unboxed_scalar_records, uses_taut_rt);
                                    }
                                }
                                call_args.push(rco);
                            }
                            let io_f = inout_field.as_ref().map(|(s, f)| (s.as_str(), f.as_str()));
                            for (ai, a) in args.iter().enumerate() {
                                let have = emitted_tys.get(a).copied().unwrap_or(KirScalar::I64);
                                let want = msig.params.get(1 + ai).copied().unwrap_or(have);
                                let aco = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(*a), have, want);
                                let arg_non_esc_ro = super::reclaim::method_arg_is_non_escaping_ro(
                                    msig, 1 + ai, *a, *receiver, inout_slot.as_deref(), io_f, val_local_origin, val_field_origin,
                                );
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
                                    if !borrowed_flat_loads.contains(a)
                                        && !inline_pod_fields.contains_key(a)
                                    {
                                        emit_mark_record_shared(
                                            &mut body_out,
                                            &mut next_tmp,
                                            &aco,
                                            atn,
                                            layouts,
                                            unboxed_scalar_records,
                                            uses_taut_rt,
                                        );
                                    }
                                }
                                call_args.push(aco);
                            }
                            match msig.ret {
                                KirRet::Void => {
                                    let _ = writeln!(body_out, "    call.void @{}({})", msig.kir_name, call_args.join(", "));
                                    let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                                    emitted_tys.insert(*dst, KirScalar::I64);
                                }
                                KirRet::Scalar(s) => {
                                    let ro = if msig.is_pure_readonly { ".readonly" } else { "" };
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
                                    let raw_m = msig.kir_name.strip_prefix("taut_fn_").unwrap_or(&msig.kir_name);
                                    if uses_taut_rt
                                        && s == KirScalar::Ptr
                                        && !mvs_cow.used_vals.contains(dst)
                                        && fresh_enum_return_fns.contains(raw_m)
                                        && strip_type_generics(&msig.ret_ty_name) == "Result"
                                    {
                                        extern_decls.insert(
                                            "kova_taut_free_words".to_string(),
                                            "extern fn @kova_taut_free_words(ptr<as0>) -> () cc(c)".to_string(),
                                        );
                                        let _ = writeln!(body_out, "    call.void @kova_taut_free_words({})", reg_name(*dst));
                                    }
                                }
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
        break;
    }

    *ctx.split_counter = split_counter;
    *ctx.used_bcast = used_bcast;
    Ok(())
}
