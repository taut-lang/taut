//! Call, Builtin, Closure (`TautObj`-compatible) & Method Lowering for Kova KIR Backend.
//! Extracted from `lower.rs` so core SSA lowering and runtime/method dispatch evolve cleanly.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use taut_mir::{BasicBlock, MirFunction, MirInst, MirVal};

use super::containers::{
    StackArrayPlan, UniquePushLoopPlan, emit_promoted_push_in_loop, emit_stack_array_init_fill,
};
use super::flat_enum::{
    FlatEnumRegistry, PackedPodLayout, emit_flat_enum_push, emit_pack_pod_from_ptr_to_slot,
    emit_pack_pod_fvals_into, flat_pod_stride_words, packed_pod_for_list,
};
use super::rec_rc::RecRcPlan;
use super::record_cow::emit_rec_rc_inc;
use super::validate::{
    MvsCowInfo, emit_cow_rc_inc, emit_ensure_unique_record,
    emit_mark_list_records_shared_if_rc_shared,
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
    pub(crate) tracked_borrow_locals: &'a BTreeSet<String>,
    pub(crate) record_drop_graph: &'a super::drop_ir::RecordDropGraph,
    pub(crate) rec_rc: &'a RecRcPlan,
    pub(crate) needed_rec_drop_helpers: &'a mut BTreeSet<String>,
    pub(crate) needed_rec_freeze_helpers: &'a mut BTreeSet<String>,
    pub(crate) needed_cow_clone_helpers: &'a mut BTreeMap<String, super::record_cow::CowCloneHelperSpec>,
    pub(crate) custom_taut_drops: &'a mut super::closure_rc::CustomTautObjDropRegistry,
    pub(crate) unboxed_scalar_records: &'a BTreeSet<String>,
    pub(crate) borrowed_flat_loads: &'a BTreeSet<MirVal>,
    pub(crate) borrowed_flat_field_targets: &'a BTreeSet<MirVal>,
    pub(crate) flat_pod_enabled: &'a BTreeSet<String>,
    pub(crate) flat_i32_enabled: &'a BTreeSet<String>,
    pub(crate) flat_enums: &'a mut FlatEnumRegistry,
    pub(crate) packed_pod_layouts: &'a BTreeMap<String, PackedPodLayout>,
    pub(crate) inline_pod_fields: &'a BTreeMap<MirVal, Vec<MirVal>>,
    pub(crate) fresh_enum_return_fns: &'a BTreeSet<String>,
    pub(crate) fresh_temp_recs: &'a BTreeSet<MirVal>,
    pub(crate) fresh_temp_lists: &'a BTreeSet<MirVal>,
    pub(crate) fresh_temp_enums: &'a BTreeSet<MirVal>,
    pub(crate) push_loops: &'a UniquePushLoopPlan,
    pub(crate) stack_arrays: &'a StackArrayPlan,
    pub(crate) rodata_arrays: &'a BTreeMap<String, taut_syntax::ast_helpers::RodataArraySpec>,
    pub(crate) rodata_arr_syms: &'a mut BTreeMap<String, String>,
    pub(crate) static_globals: &'a BTreeMap<String, taut_mir::MirStaticGlobal>,
    pub(crate) used_statics: &'a mut BTreeSet<String>,
    pub(crate) val_const_ints: &'a BTreeMap<MirVal, i64>,
    pub(crate) data_blobs: &'a mut Vec<(String, Vec<u8>)>,
    pub(crate) promoted_push_cur: &'a mut BTreeMap<(taut_mir::BlockId, usize), (String, String, String)>,
    pub(crate) inline_int_ord_cmp: bool,
    pub(crate) inline_scalar_eq_fns: &'a BTreeSet<String>,
    pub(crate) inline_unit_enum_eq_fns: &'a BTreeSet<String>,
    pub(crate) int_cmp_origins: &'a mut BTreeMap<MirVal, (MirVal, MirVal)>,
    pub(crate) slot_regs: &'a BTreeMap<String, (String, KirScalar)>,
    pub(crate) inout_spill_slots: &'a BTreeMap<(MirVal, usize), String>,
    pub(crate) ptr_of_spill_slots: &'a BTreeMap<MirVal, String>,
    pub(crate) pod_sret_call_slots: &'a BTreeMap<MirVal, String>,
    pub(crate) extern_decls: &'a mut BTreeMap<String, String>,
    pub(crate) microkernels: &'a mut MicrokernelSet,
    pub(crate) body_out: &'a mut String,
    pub(crate) next_tmp: &'a mut dyn FnMut(&str) -> String,
    pub(crate) split_counter: &'a mut usize,
    pub(crate) used_bcast: &'a mut bool,
}

/// Lower `MirInst::Call` or `MirInst::MethodCall`.
pub(crate) fn emit_call_or_method(ctx: &mut CallEmitCtx<'_>, inst: &MirInst) -> Result<(), String> {
    if matches!(inst, MirInst::MethodCall { .. }) {
        return super::calls_method::emit_method_call(ctx, inst);
    }
    if let MirInst::Call { dst, callee, args, .. } = inst
        && let Some((tname, proved)) = taut_mir::parse_rodata_load_callee(callee)
        && args.len() == 1
    {
        return super::stack_arrays::emit_rodata_array_load(ctx, *dst, tname, proved, args[0]);
    }
    if super::lower_ops::try_emit_static_or_raw_atomic_call(ctx, inst)? {
        return Ok(());
    }

    let MirInst::Call { dst, callee, args, .. } = inst else {
        unreachable!();
    };
    if try_emit_core_call(ctx, *dst, callee, args)? {
        return Ok(());
    }
    if super::calls_builtins::try_emit_builtin_call(ctx, *dst, callee, args)? {
        return Ok(());
    }
    if try_emit_user_or_extern_call(ctx, *dst, callee, args)? {
        return Ok(());
    }
    if super::calls_std::try_emit_std_runtime_call(ctx, *dst, callee, args)? {
        return Ok(());
    }
    Err(format!(
        "Kova backend: unsupported callee `{}` in `{}`",
        callee, ctx.f.name
    ))
}

fn try_emit_core_call(
    ctx: &mut CallEmitCtx<'_>,
    dst: MirVal,
    callee: &str,
    args: &[MirVal],
) -> Result<bool, String> {
    let f = ctx.f;
    let bb = ctx.bb;
    let ii = ctx.ii;
    let layouts = &mut *ctx.layouts;
    let opts = ctx.opts;
    let uses_taut_rt = ctx.uses_taut_rt;
    let val_tys = ctx.val_tys;
    let val_ty_names = ctx.val_ty_names;
    let mut emitted_tys = &mut *ctx.emitted_tys;
    let val_local_origin = ctx.val_local_origin;
    let val_live_local_copy = ctx.val_live_local_copy;
    let mvs_cow = ctx.mvs_cow;
    let mutated_locals = ctx.mutated_locals;
    let unique_local_lists = ctx.unique_local_lists;
    let unboxed_scalar_records = ctx.unboxed_scalar_records;
    let borrowed_flat_loads = ctx.borrowed_flat_loads;
    let flat_pod_enabled = ctx.flat_pod_enabled;
    let flat_i32_enabled = ctx.flat_i32_enabled;
    let inline_pod_fields = ctx.inline_pod_fields;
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
    let dst = &dst;
    let _ = (f, val_tys);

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
    } else if matches!(callee, "__print_text" | "__print_text_part") && args.len() == 1 {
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
    } else if matches!(callee, "__print_int" | "print" | "println" | "__print_int_part") && args.len() == 1 {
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
                match (callee, arg_ty) {
                    ("__print_int_part", _) => ("kova_taut_print_i64", KirScalar::I64),
                    (_, KirScalar::I1) => ("kova_taut_println_bool", KirScalar::I1),
                    _ => ("kova_taut_println_i64", KirScalar::I64),
                }
            } else {
                match (callee, arg_ty) {
                    ("__print_int_part", _) => ("kova_rt_print_i64", KirScalar::I64),
                    (_, KirScalar::I1) => ("kova_rt_println_bool", KirScalar::I1),
                    _ => ("kova_rt_println_i64", KirScalar::I64),
                }
            };
            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, ext_name, &[pty], KirRet::Void, args);
        }
    } else if matches!(callee, "__print_bool" | "__print_bool_part") && args.len() == 1 {
        let ext_name = if uses_taut_rt {
            if callee == "__print_bool_part" { "kova_taut_print_bool" } else { "kova_taut_println_bool" }
        } else if callee == "__print_bool_part" {
            "kova_rt_print_bool"
        } else {
            "kova_rt_println_bool"
        };
        emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, ext_name, &[KirScalar::I1], KirRet::Void, args);
    } else if matches!(callee, "wrapping_add" | "wrapping_sub" | "wrapping_mul") && args.len() == 2 {
        let op = match callee {
            "wrapping_add" => "add",
            "wrapping_sub" => "sub",
            _ => "mul",
        };
        let a0 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
        let a1 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[1]), emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
        let narrow = f.val_types.get(dst).and_then(|t| t.int_spec()).or_else(|| f.val_int_widths.get(dst).copied());
        if let Some((bits @ (8 | 16 | 32), signed)) = narrow {
            let raw = next_tmp("wrn");
            let tr = next_tmp("tr");
            let ext = if signed { "sext" } else { "zext" };
            let _ = writeln!(body_out, "    {} = {}.wrap.i64 {}, {}", raw, op, a0, a1);
            let _ = writeln!(body_out, "    {} = trunc.i{} {}", tr, bits, raw);
            let _ = writeln!(body_out, "    {} = {}.i64 {}", reg_name(*dst), ext, tr);
        } else {
            let _ = writeln!(body_out, "    {} = {}.wrap.i64 {}, {}", reg_name(*dst), op, a0, a1);
        }
        emitted_tys.insert(*dst, KirScalar::I64);
    } else if matches!(callee, "__mir_to_float" | "int_to_float") && args.len() == 1 {
        let arg_ty = emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64);
        if arg_ty == KirScalar::F64 {
            let _ = writeln!(body_out, "    {} = freeze.f64 {}", reg_name(*dst), reg_name(args[0]));
        } else {
            let ic = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), arg_ty, KirScalar::I64);
            let _ = writeln!(body_out, "    {} = sitofp.f64 {}", reg_name(*dst), ic);
        }
        emitted_tys.insert(*dst, KirScalar::F64);
    } else if matches!(callee, "__mir_to_int" | "float_to_int") && args.len() == 1 {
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
    } else if (callee == "len"
        || callee == "__m__Bytes__len"
        || callee.starts_with("__m__List__len__mono__")
        || callee.starts_with("__tn_bi_List_len__"))
        && args.len() == 1
    {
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
    } else if (callee == "is_empty"
        || callee == "__m__Bytes__is_empty"
        || callee.starts_with("__m__List__is_empty__mono__")
        || callee.starts_with("__tn_bi_List_is_empty__"))
        && args.len() == 1
        && (uses_taut_rt
            || ctx
                .stack_arrays
                .val_to_local
                .get(&args[0])
                .is_some_and(|ln| ctx.stack_arrays.locals.contains_key(ln)))
    {
        if let Some(spec) = ctx
            .stack_arrays
            .val_to_local
            .get(&args[0])
            .and_then(|ln| ctx.stack_arrays.locals.get(ln))
        {
            let _ = writeln!(body_out, "    {} = const.i1 {}", reg_name(*dst), if spec.len == 0 { 1 } else { 0 });
            emitted_tys.insert(*dst, KirScalar::I1);
        } else {
            let p0 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
            let is_inv = val_local_origin
                .get(&args[0])
                .is_some_and(|ln| !mutated_locals.contains(ln));
            let mk = microkernels.require(if is_inv { "__kova_mk_len_inv" } else { "__kova_mk_len" });
            let lv = next_tmp("lenv");
            let z = next_tmp("lz");
            let _ = writeln!(body_out, "    {} = call.readonly.i64 @{}({})", lv, mk, p0);
            let _ = writeln!(body_out, "    {} = const.i64 0", z);
            let _ = writeln!(body_out, "    {} = icmp.eq.i1 {}, {}", reg_name(*dst), lv, z);
            emitted_tys.insert(*dst, KirScalar::I1);
        }
    } else if callee == "push" && args.len() == 2 {
        let list_tn = val_ty_names.get(&args[0]).map(String::as_str);
        let flat_w = list_tn
            .and_then(|tn| extract_generic_arg(tn, "List", 0))
            .filter(|e| flat_pod_enabled.contains(e) || flat_pod_enabled.contains(&strip_type_generics(e)))
            .and_then(|_| flat_pod_list_words(list_tn, opts.meta.as_ref()));
        let is_flat_enum = ctx.flat_enums.is_flat_enum_list(list_tn);
        if uses_taut_rt
            && flat_w.is_none()
            && !is_flat_enum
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
            }
            if !borrowed_flat_loads.contains(&args[1])
                && !inline_pod_fields.contains_key(&args[1])
                && !ctx.rec_rc.is_owned_move(&args[1])
            {
                emit_rec_rc_inc(
                    &mut body_out,
                    &mut extern_decls,
                    &reg_name(args[1]),
                    vtn,
                    layouts,
                    unboxed_scalar_records,
                    uses_taut_rt,
                );
            }
        }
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
                uses_taut_rt && ctx.fresh_temp_recs.contains(&args[1]),
                emitted_tys,
                inline_pod_fields,
                &mut extern_decls,
            );
            let p_next = next_triple.0.clone();
            promoted_push_cur.insert((hdr_bb, li), next_triple);
            let _ = writeln!(body_out, "    {} = freeze.ptr<as0> {}", reg_name(*dst), p_next);
            emitted_tys.insert(*dst, KirScalar::Ptr);
            *ctx.split_counter = split_counter;
            *ctx.used_bcast = used_bcast;
            return Ok(true);
        }
        let p0 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
        let is_uniq_push = val_local_origin
            .get(&args[0])
            .is_some_and(|ln| unique_local_lists.contains(ln));
        // MVS CoW soundness: if pushing onto a live/borrowed list NOT written back
        // in-place to the same record field (and NOT proved uniquely owned), bump
        // refcount so push COW-clones! Never pair `rc_inc` with `*_uniq`!
        if uses_taut_rt
            && !is_uniq_push
            && !mvs_cow.field_rmw_call_dsts.contains(dst)
            && (val_live_local_copy.contains(&args[0])
                || mvs_cow.val_borrowed_extract.contains(&args[0]))
        {
            if let Some(&parent_rec) = mvs_cow.field_rmw_guarded_parent.get(dst) {
                // `push` lazily increments `List[Rec]`/`List[Enum]` element
                // refcounts iff `list.rc != 1` (below), so only bump the outer
                // list refcount here (avoids double-incrementing elements!).
                let rcfn = "kova_taut_rc_inc_if_rec_shared";
                extern_decls.insert(rcfn.to_string(), format!("extern fn @{}(ptr<as0>, ptr<as0>) -> () cc(c)", rcfn));
                let _ = writeln!(body_out, "    call.void @{}({}, {})", rcfn, reg_name(parent_rec), p0);
            } else {
                emit_cow_rc_inc(&mut body_out, &mut extern_decls, &p0, list_tn, flat_pod_enabled, opts.meta.as_ref());
            }
        }
        if let Some(nw) = flat_w {
            let packed_opt = packed_pod_for_list(list_tn, ctx.packed_pod_layouts);
            let stride_words = flat_pod_stride_words(list_tn, nw, ctx.packed_pod_layouts);
            if let Some(pk) = packed_opt {
                let push_src = if let Some(fvals) = inline_pod_fields.get(&args[1]) && fvals.len() == nw {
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
                    (slot, None)
                } else {
                    if ctx.borrowed_flat_field_targets.contains(&args[1]) {
                        return Err(format!(
                            "DEF-90 internal invariant: packed borrowed flat-POD pointer `%{}` reached push pack path in `{}`",
                            args[1].0, f.name
                        ));
                    }
                    let v0 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[1]), emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                    let slot = emit_pack_pod_from_ptr_to_slot(&mut body_out, &mut next_tmp, &v0, pk);
                    (slot, Some(v0))
                };
                let mkn = if is_uniq_push {
                    format!("__kova_mk_flat_pod_push_uniq_{}", stride_words)
                } else {
                    format!("__kova_mk_flat_pod_push_{}", stride_words)
                };
                let mk = microkernels.require(&mkn);
                let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({}, {})", reg_name(*dst), mk, p0, push_src.0);
                if let Some(v0) = push_src.1 && uses_taut_rt && ctx.fresh_temp_recs.contains(&args[1]) {
                    extern_decls.insert("kova_taut_free_words".to_string(), "extern fn @kova_taut_free_words(ptr<as0>) -> () cc(c)".to_string());
                    let _ = writeln!(body_out, "    call.void @kova_taut_free_words({})", v0);
                }
            } else if let Some(fvals) = inline_pod_fields.get(&args[1]) && fvals.len() == nw {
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
                if uses_taut_rt && ctx.fresh_temp_recs.contains(&args[1]) {
                    extern_decls.insert("kova_taut_free_words".to_string(), "extern fn @kova_taut_free_words(ptr<as0>) -> () cc(c)".to_string());
                    let _ = writeln!(body_out, "    call.void @kova_taut_free_words({})", v0);
                }
            }
            emitted_tys.insert(*dst, KirScalar::Ptr);
        } else if let Some(fe_kind) = ctx.flat_enums.lookup_list_elem(list_tn).cloned() {
            let v0 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[1]), emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
            emit_flat_enum_push(
                &mut body_out,
                &mut next_tmp,
                &mut extern_decls,
                microkernels,
                ctx.flat_enums,
                &fe_kind,
                &p0,
                &v0,
                &reg_name(*dst),
                is_uniq_push,
                uses_taut_rt && ctx.fresh_temp_enums.contains(&args[1]),
            );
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
                    if uses_taut_rt && !is_uniq_push {
                        emit_mark_list_records_shared_if_rc_shared(&mut body_out, &mut extern_decls, &p0, list_tn, flat_pod_enabled, ctx.record_drop_graph);
                    }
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
    } else if matches!(callee, "List.filled" | "list_filled") && args.len() == 2 {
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
                    let use_rc_fill = uses_taut_rt
                        && super::rc_cleanup::list_elem_is_taut_obj_cow_rc(
                            dst_tn, flat_pod_enabled, ctx.record_drop_graph,
                            layouts, unboxed_scalar_records, opts.meta.as_ref(),
                        );
                    if uses_taut_rt && !use_rc_fill {
                        super::rec_rc::emit_list_filled_elem_retain(
                            &mut body_out,
                            &mut next_tmp,
                            &mut used_bcast,
                            &mut split_counter,
                            &mut extern_decls,
                            emitted_tys,
                            layouts,
                            unboxed_scalar_records,
                            flat_pod_enabled,
                            opts.meta.as_ref(),
                            bb.id,
                            args[0],
                            args[1],
                            val_ty_names.get(&args[1]).map(String::as_str),
                        );
                    }
                    let fill_sym = if use_rc_fill {
                        "kova_taut_list_filled_ptr_rc"
                    } else {
                        "kova_taut_list_filled_ptr"
                    };
                    emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, fill_sym, &[KirScalar::I64, KirScalar::Ptr], KirRet::Scalar(KirScalar::Ptr), args);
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
                // `push` lazily increments `List[Rec]`/`List[Enum]` element
                // refcounts iff `list.rc != 1` (below), so only bump the outer
                // list refcount here (avoids double-incrementing elements!).
                let rcfn = "kova_taut_rc_inc_if_rec_shared";
                extern_decls.insert(rcfn.to_string(), format!("extern fn @{}(ptr<as0>, ptr<as0>) -> () cc(c)", rcfn));
                let _ = writeln!(body_out, "    call.void @{}({}, {})", rcfn, reg_name(parent_rec), p0);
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
        if uses_taut_rt {
            emit_mark_list_records_shared_if_rc_shared(&mut body_out, &mut extern_decls, &p0, val_ty_names.get(&args[0]).map(String::as_str), flat_pod_enabled, ctx.record_drop_graph);
        }
        let mk = microkernels.require("__kova_mk_list_pop_shrink");
        let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({})", reg_name(*dst), mk, p0);
        emitted_tys.insert(*dst, KirScalar::Ptr);
    } else {
        *ctx.split_counter = split_counter;
        *ctx.used_bcast = used_bcast;
        return Ok(false);
    }

    *ctx.split_counter = split_counter;
    *ctx.used_bcast = used_bcast;
    Ok(true)
}

fn try_emit_user_or_extern_call(
    ctx: &mut CallEmitCtx<'_>,
    dst: MirVal,
    callee: &str,
    args: &[MirVal],
) -> Result<bool, String> {
    let f = ctx.f;
    let bb = ctx.bb;
    let sigs = ctx.sigs;
    let layouts = &mut *ctx.layouts;
    let opts = ctx.opts;
    let uses_taut_rt = ctx.uses_taut_rt;
    let fn_is_pure_readonly = ctx.fn_is_pure_readonly;
    let val_tys = ctx.val_tys;
    let val_ty_names = ctx.val_ty_names;
    let local_ty_names = ctx.local_ty_names;
    let mut emitted_tys = &mut *ctx.emitted_tys;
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
    let flat_pod_enabled = ctx.flat_pod_enabled;
    let fresh_enum_return_fns = ctx.fresh_enum_return_fns;
    let slot_regs = ctx.slot_regs;
    let inout_spill_slots = ctx.inout_spill_slots;
    let mut extern_decls = &mut *ctx.extern_decls;
    let microkernels = &mut *ctx.microkernels;
    let mut body_out = &mut *ctx.body_out;
    let next_tmp_fn = &mut *ctx.next_tmp;
    let mut next_tmp = |prefix: &str| -> String { next_tmp_fn(prefix) };
    let mut split_counter = *ctx.split_counter;
    let mut used_bcast = *ctx.used_bcast;
    let dst = &dst;
    let _ = (fn_is_pure_readonly, mutated_locals, unique_local_lists);

    if let Some(csig) = sigs.get(callee) {
        let wb_map: BTreeMap<usize, String> = f
            .call_inout_writebacks
            .get(dst)
            .map(|pairs| pairs.iter().cloned().collect())
            .unwrap_or_default();
        let mut handled_discard_pop = false;
        let bytes_mut_mk = if uses_taut_rt && csig.inout_indices.contains(&0) {
            match (callee, args.len()) {
                ("__m__Bytes__write_u16_le", 3) => Some("__kova_mk_bytes_write_u16_le"),
                ("__m__Bytes__write_u32_le", 3) => Some("__kova_mk_bytes_write_u32_le"),
                ("__m__Bytes__write_u64_le", 3) => Some("__kova_mk_bytes_write_u64_le"),
                ("__m__Bytes__set", 3) => Some("__kova_mk_bytes_set"),
                ("__m__Bytes__append_range", 4) => Some("kova_taut_bytes_append_range"),
                ("__m__Bytes__append", 2) => Some("kova_taut_bytes_append"),
                ("__m__Bytes__clear", 1) => Some("__kova_mk_bytes_clear"),
                _ => None,
            }
        } else {
            None
        };
        let is_discard_pop = uses_taut_rt
            && (callee.starts_with("__m__List__pop__")
                || callee.starts_with("__tn_bi_List_pop__"))
            && args.len() == 1
            && csig.inout_indices.contains(&0)
            && !mvs_cow.used_vals.contains(dst);
        if is_discard_pop || bytes_mut_mk.is_some() {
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
                    let rel_tb = val_local_origin
                        .get(ftarget)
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
                let cur = next_tmp("mcur");
                let upd = next_tmp("mupd");
                let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", cur, tptr);
                if let Some(mk_name) = bytes_mut_mk {
                    if mk_name == "kova_taut_bytes_append_range" {
                        extern_decls.insert("kova_taut_bytes_append_range".to_string(), "extern fn @kova_taut_bytes_append_range(ptr<as0>, ptr<as0>, i64, i64) -> (ptr<as0>) cc(c)".to_string());
                        let a1 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[1]), emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                        let a2 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[2]), emitted_tys.get(&args[2]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                        let a3 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[3]), emitted_tys.get(&args[3]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                        let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_bytes_append_range({}, {}, {}, {})", upd, cur, a1, a2, a3);
                    } else if mk_name == "kova_taut_bytes_append" {
                        extern_decls.insert("kova_taut_bytes_append".to_string(), "extern fn @kova_taut_bytes_append(ptr<as0>, ptr<as0>) -> (ptr<as0>) cc(c)".to_string());
                        let a1 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[1]), emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
                        let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_bytes_append({}, {})", upd, cur, a1);
                    } else if mk_name == "__kova_mk_bytes_clear" {
                        let mk = microkernels.require("__kova_mk_bytes_clear");
                        let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({})", upd, mk, cur);
                    } else {
                        let a1 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[1]), emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                        let a2 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[2]), emitted_tys.get(&args[2]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
                        let mk = microkernels.require(mk_name);
                        let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({}, {}, {})", upd, mk, cur, a1, a2);
                    }
                } else {
                    let pop_list_tn = val_ty_names.get(&args[0]).map(String::as_str).or_else(|| csig.param_ty_names.first().map(String::as_str));
                    if let Some(ek) = record_drop_graph.list_elem_rec_key(pop_list_tn, flat_pod_enabled) {
                        if ek.starts_with(super::drop_ir::LIST_DROP_KEY_PREFIX) || ek.starts_with(super::drop_ir::CHAN_DROP_KEY_PREFIX) {
                            needed_rec_drop_helpers.insert(
                                super::drop_ir::RecordDropGraph::pop_drop_list_root_key(&ek),
                            );
                            let phelper = super::drop_ir::RecordDropGraph::pop_drop_list_helper_name(&ek);
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({})", upd, phelper, cur);
                        } else if let Some((helper, work_key)) = record_drop_graph.elem_drop_helper_and_work_key(&ek) {
                            extern_decls.insert("kova_taut_list_pop_rec_discard".to_string(), "extern fn @kova_taut_list_pop_rec_discard(ptr<as0>) -> (ptr<as0>) cc(c)".to_string());
                            needed_rec_drop_helpers.insert(work_key);
                            let pe = next_tmp("dpop");
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @kova_taut_list_pop_rec_discard({})", pe, tptr);
                            let _ = writeln!(body_out, "    call.void @{}({})", helper, pe);
                            let _ = writeln!(body_out, "    {} = load.ptr<as0> {}, align 8", upd, tptr);
                        } else {
                            let mk = microkernels.require("__kova_mk_list_pop_shrink");
                            let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({})", upd, mk, cur);
                        }
                    } else {
                        if uses_taut_rt {
                            emit_mark_list_records_shared_if_rc_shared(&mut body_out, &mut extern_decls, &cur, val_ty_names.get(&args[0]).map(String::as_str), flat_pod_enabled, ctx.record_drop_graph);
                        }
                        let mk = microkernels.require("__kova_mk_list_pop_shrink");
                        let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({})", upd, mk, cur);
                    }
                }
                let _ = writeln!(body_out, "    store {}, {}, align 8", tptr, upd);
                let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
                emitted_tys.insert(*dst, KirScalar::I64);
                handled_discard_pop = true;
            }
        }
        if !handled_discard_pop {
        let mut arg_s = Vec::with_capacity(args.len());
        let mut post_call_alias_cow_drops: Vec<MirVal> = Vec::new();
        let mut updated_field_parents: BTreeMap<String, String> = BTreeMap::new();
        for (ai, a) in args.iter().enumerate() {
            if csig.inout_indices.contains(&ai) {
                let resolved_slot = wb_map.get(&ai).map(String::as_str).or_else(|| {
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
                    arg_s.push(sreg.clone());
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
                    arg_s.push(fptr);
                } else if let Some(sp) = inout_spill_slots.get(&(*dst, ai)) {
                    let aty = emitted_tys.get(a).copied().unwrap_or(KirScalar::I64);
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
                let arg_aliases_inout = super::field_borrow_promote::call_arg_aliases_call_inout(
                    csig, *a, args, Some(&wb_map), val_local_origin, val_field_origin, true,
                );
                let arg_non_esc_ro = !arg_aliases_inout
                    && ((csig.uses_borrowed_cow_params && !csig.param_unsafe_raw_ptr(ai))
                        || super::reclaim::call_arg_is_non_escaping_ro(
                            csig, ai, *a, args, Some(&wb_map), val_local_origin, val_field_origin,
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
                        &coerced,
                        atn,
                        flat_pod_enabled,
                        opts.meta.as_ref(),
                    );
                    // Callee does not own `ai` (`!callee_owns_cow_param`) and will
                    // never drop it; release our anti-aliasing `+1` after call,
                    // EXCEPT when `param_returns_raw_ptr || param_escapes_raw_ptr`
                    // AND `a` may alias an `inout` param (`DEF-175` P0-2 / R3 P0-3).
                    if !csig.callee_owns_cow_param(ai)
                        && super::validate::is_cow_rc_ty(atn, flat_pod_enabled, opts.meta.as_ref())
                        && (!(csig.param_returns_raw_ptr(ai) || csig.param_escapes_raw_ptr(ai))
                            || !arg_aliases_inout)
                    {
                        post_call_alias_cow_drops.push(*a);
                    }
                }
                arg_s.push(coerced);
            }
        }
        if csig.pod_sret.is_some() {
            let sret_slot = ctx.pod_sret_call_slots.get(dst).ok_or_else(|| {
                format!(
                    "Kova backend: missing pod_sret stack slot for call `{}` (%m{}) in `{}`",
                    callee, dst.0, ctx.f.name
                )
            })?;
            arg_s.push(sret_slot.clone());
            let _ = writeln!(
                body_out,
                "    call.void @{}({})",
                csig.kir_name,
                arg_s.join(", ")
            );
            let _ = writeln!(
                body_out,
                "    {} = freeze.ptr<as0> {}",
                reg_name(*dst),
                sret_slot
            );
            emitted_tys.insert(*dst, KirScalar::Ptr);
        } else {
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
                    let ro = if csig.is_pure_readonly && s != KirScalar::Ptr {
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
                        csig.kir_name,
                        arg_s.join(", ")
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
            // All unstored fresh `AllocList`/`Text`/`Bytes` temporaries are
            // uniformly reclaimed by `FreshCowTempPlan` (`rc_cleanup.rs`).
            let _ = (ctx.fresh_temp_lists, args);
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
        let narrow_ret = narrow_c_abi_ret_spec(eret.as_deref());
        let link_sym = opts
            .meta
            .as_ref()
            .and_then(|m| m.extern_fn_link_symbols.get(callee))
            .map(|s| s.as_str())
            .unwrap_or(callee);
        let esym = sanitize_kir_ident(link_sym);
        emit_extern_c_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, &esym, &p_tys, kir_ret, narrow_ret, args);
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
    } else {
        *ctx.split_counter = split_counter;
        *ctx.used_bcast = used_bcast;
        return Ok(false);
    }

    *ctx.split_counter = split_counter;
    *ctx.used_bcast = used_bcast;
    Ok(true)
}
