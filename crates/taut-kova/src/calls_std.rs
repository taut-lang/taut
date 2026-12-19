//! Standard-Library Runtime & Intrinsic Call Lowering (Bitops, Math, SIMD, OS, Net, Sync,
//! Atomic, Channel, HTTP, `ptr_of`, Saturating & Async) for the Kova KIR Backend.
//! Split from `calls.rs` (`H15`).

use std::fmt::Write as _;
use taut_mir::MirVal;

use super::calls::CallEmitCtx;
use super::rec_rc::is_rc_rec_or_enum_ty;
use super::record_cow::{emit_mark_list_extend_shared_if_needed, emit_rec_rc_inc};
use super::types::*;
use super::validate::{emit_cow_rc_inc, emit_mark_list_records_shared_if_needed};

/// Attempts to lower fallback stdlib/runtime intrinsic calls after user and `extern "C"` lookup.
/// Returns `Ok(true)` if handled, `Ok(false)` if unsupported.
pub(crate) fn try_emit_std_runtime_call(
    ctx: &mut CallEmitCtx<'_>,
    dst: MirVal,
    callee: &str,
    args: &[MirVal],
) -> Result<bool, String> {
    let f = ctx.f;
    let bb = ctx.bb;
    let layouts = &mut *ctx.layouts;
    let opts = ctx.opts;
    let uses_taut_rt = ctx.uses_taut_rt;
    let fn_is_pure_readonly = ctx.fn_is_pure_readonly;
    let val_tys = ctx.val_tys;
    let val_ty_names = ctx.val_ty_names;
    let mut emitted_tys = &mut *ctx.emitted_tys;
    let val_field_origin = ctx.val_field_origin;
    let val_local_origin = ctx.val_local_origin;
    let val_live_local_copy = ctx.val_live_local_copy;
    let mvs_cow = ctx.mvs_cow;
    let record_drop_graph = ctx.record_drop_graph;
    let unboxed_scalar_records = ctx.unboxed_scalar_records;
    let flat_pod_enabled = ctx.flat_pod_enabled;
    let slot_regs = ctx.slot_regs;
    let ptr_of_spill_slots = ctx.ptr_of_spill_slots;
    let mut extern_decls = &mut *ctx.extern_decls;
    let microkernels = &mut *ctx.microkernels;
    let mut body_out = &mut *ctx.body_out;
    let next_tmp_fn = &mut *ctx.next_tmp;
    let mut next_tmp = |prefix: &str| -> String { next_tmp_fn(prefix) };
    let mut split_counter = *ctx.split_counter;
    let mut used_bcast = *ctx.used_bcast;
    let dst = &dst;
    let _ = (f, bb, &mut split_counter, &layouts, val_tys);

    if matches!(callee, "ctz" | "clz" | "popcnt") && args.len() == 1 {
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
    } else if matches!(callee, "rotl64" | "rotr64") && args.len() == 2 {
        // DEF-173: Emit hardware `intrin.{rotl,rotr}.i64` directly (never fall
        // through to CORE_SYSCALLS `@taut_rotl64` which would self-recurse when
        // compiling `packages/taut-rt/core/bitops_core.taut`!).
        let x = coerce_reg(
            &mut body_out,
            &mut next_tmp,
            &mut used_bcast,
            reg_name(args[0]),
            emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64),
            KirScalar::I64,
        );
        let n = coerce_reg(
            &mut body_out,
            &mut next_tmp,
            &mut used_bcast,
            reg_name(args[1]),
            emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::I64),
            KirScalar::I64,
        );
        let intr = if callee == "rotl64" { "rotl" } else { "rotr" };
        let _ = writeln!(
            body_out,
            "    {} = intrin.{}.i64 {}, {}",
            reg_name(*dst),
            intr,
            x,
            n
        );
        emitted_tys.insert(*dst, KirScalar::I64);
    } else if matches!(callee, "bswap16" | "bswap32" | "bswap64") && args.len() == 1 {
        // DEF-173 sibling: emit `bswap{16,32,64}` directly (never self-call `@taut_bswap*`).
        let bits = match callee {
            "bswap16" => 16,
            "bswap32" => 32,
            _ => 64,
        };
        super::lower_ops::emit_bitop_bswap(
            &mut body_out,
            &mut next_tmp,
            &mut used_bcast,
            &mut emitted_tys,
            *dst,
            args[0],
            bits,
            opts.target_is_wasm32,
        );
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
    } else if callee == "rc_freeze_immortal" && args.len() == 1 {
        let aty = emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr);
        let atn = val_ty_names.get(&args[0]).map(String::as_str);
        if !uses_taut_rt || aty != KirScalar::Ptr {
            let _ = writeln!(body_out, "    {} = freeze.{} {}", reg_name(*dst), aty.kir_name(), reg_name(args[0]));
            emitted_tys.insert(*dst, aty);
        } else if is_rc_rec_or_enum_ty(atn, layouts, unboxed_scalar_records, flat_pod_enabled, opts.meta.as_ref()) {
            let fk: String = if let Some(desc) = record_drop_graph.descriptor_for(atn) {
                desc.canonical_name.clone()
            } else if let Some(ekey) = record_drop_graph.enum_drop_key_for(atn) {
                ekey
            } else {
                super::drop_ir::FLAT_SHELL_DROP_KEY.to_string()
            };
            let fhelper = super::drop_ir::RecordDropGraph::freeze_helper_name_for_key(&fk);
            ctx.needed_rec_freeze_helpers.insert(fk);
            let _ = writeln!(body_out, "    call.void @{}({})", fhelper, reg_name(args[0]));
            let _ = writeln!(body_out, "    {} = freeze.ptr<as0> {}", reg_name(*dst), reg_name(args[0]));
            emitted_tys.insert(*dst, KirScalar::Ptr);
        } else if let Some(ek) = record_drop_graph.list_elem_rec_key(atn, flat_pod_enabled) {
            let lfk = super::drop_ir::RecordDropGraph::list_drop_root_key(&ek);
            ctx.needed_rec_freeze_helpers.insert(lfk.clone());
            let fhelper = super::drop_ir::RecordDropGraph::freeze_helper_name_for_key(&lfk);
            let _ = writeln!(body_out, "    call.void @{}({})", fhelper, reg_name(args[0]));
            let _ = writeln!(body_out, "    {} = freeze.ptr<as0> {}", reg_name(*dst), reg_name(args[0]));
            emitted_tys.insert(*dst, KirScalar::Ptr);
        } else {
            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_rc_freeze_immortal", &[KirScalar::Ptr], KirRet::Scalar(KirScalar::Ptr), args);
        }
    } else if callee == "rc_is_immortal" && args.len() == 1 {
        let aty = emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr);
        let atn = val_ty_names.get(&args[0]).map(String::as_str);
        if !uses_taut_rt || aty != KirScalar::Ptr {
            let _ = writeln!(body_out, "    {} = const.i1 0", reg_name(*dst));
            emitted_tys.insert(*dst, KirScalar::I1);
        } else {
            let cfn = if is_rc_rec_or_enum_ty(atn, layouts, unboxed_scalar_records, flat_pod_enabled, opts.meta.as_ref()) {
                "kova_taut_rec_is_immortal"
            } else {
                "kova_taut_rc_is_immortal"
            };
            extern_decls.insert(
                cfn.to_string(),
                format!("extern fn @{}(ptr<as0>) -> (i64) cc(c)", cfn),
            );
            let raw_r = next_tmp("imr");
            let zero = next_tmp("imz");
            let _ = writeln!(body_out, "    {} = call.readonly.i64 @{}({})", raw_r, cfn, reg_name(args[0]));
            let _ = writeln!(body_out, "    {} = const.i64 0", zero);
            let _ = writeln!(body_out, "    {} = icmp.ne.i1 {}, {}", reg_name(*dst), raw_r, zero);
            emitted_tys.insert(*dst, KirScalar::I1);
        }
    } else if let Some(spec) = taut_lower::common::CORE_SYSCALLS
        .iter()
        .find(|s| s.taut_name == callee && !s.c_symbol.is_empty() && s.arity == args.len())
    {
        // Bug 1 sibling audit: mutating container CORE_SYSCALLS (`list_clear`,
        // `list_extend`, `bytes_push_*`, `bytes_write_*`, `bytes_copy_range`)
        // must guard aliased/borrowed `args[0]` BEFORE passing it to C!
        if uses_taut_rt
            && spec.returns_rc
            && !is_readonly_rt_sym(spec.c_symbol)
            && !args.is_empty()
            && taut_mir::rc_analysis::is_consuming_cow_builtin(callee)
            && !mvs_cow.field_rmw_call_dsts.contains(dst)
            && (val_live_local_copy.contains(&args[0])
                || mvs_cow.val_borrowed_extract.contains(&args[0]))
            && emitted_tys.get(&args[0]).copied() == Some(KirScalar::Ptr)
        {
            let a0tn = val_ty_names.get(&args[0]).map(String::as_str).or_else(|| {
                callee.starts_with("bytes_").then_some("Bytes")
            });
            if let Some(&parent_rec) = mvs_cow.field_rmw_guarded_parent.get(dst) {
                let rcfn = "kova_taut_rc_inc_if_rec_shared";
                extern_decls.insert(rcfn.to_string(), format!("extern fn @{}(ptr<as0>, ptr<as0>) -> () cc(c)", rcfn));
                let _ = writeln!(body_out, "    call.void @{}({}, {})", rcfn, reg_name(parent_rec), reg_name(args[0]));
            } else {
                emit_cow_rc_inc(&mut body_out, &mut extern_decls, &reg_name(args[0]), a0tn, flat_pod_enabled, opts.meta.as_ref());
            }
        }
        if uses_taut_rt
            && callee == "list_clear"
            && args.len() == 1
            && let Some(elem_key) = ctx.record_drop_graph.list_elem_rec_key(
                val_ty_names.get(&args[0]).map(String::as_str),
                flat_pod_enabled,
            )
        {
            super::rec_rc::emit_custom_list_clear(
                &mut body_out, &mut next_tmp, &mut used_bcast,
                &mut extern_decls, ctx.needed_rec_drop_helpers,
                &mut emitted_tys, *dst, args[0], &elem_key,
            );
        } else {
        if uses_taut_rt && callee == "list_extend" && !args.is_empty() {
            let a0tn = val_ty_names.get(&args[0]).map(String::as_str);
            let dty = emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr);
            let sarg = args.get(1).map(|a1| (reg_name(*a1), emitted_tys.get(a1).copied().unwrap_or(KirScalar::Ptr)));
            emit_mark_list_extend_shared_if_needed(
                &mut body_out, &mut next_tmp, &mut used_bcast, &mut split_counter, &mut extern_decls,
                bb.id, &reg_name(args[0]), dty, a0tn, sarg.as_ref().map(|(r, t)| (r.as_str(), *t)),
                args.get(1).and_then(|a1| val_ty_names.get(a1).map(String::as_str)),
                flat_pod_enabled, ctx.record_drop_graph,
            );
        }
        if uses_taut_rt
            && matches!(callee, "chan_send" | "chan_try_send" | "taut_chan_send" | "taut_chan_try_send")
            && args.len() == 2
            && emitted_tys.get(&args[1]).copied() == Some(KirScalar::Ptr)
        {
            let a1tn = val_ty_names.get(&args[1]).map(String::as_str);
            if is_rc_rec_or_enum_ty(a1tn, layouts, unboxed_scalar_records, flat_pod_enabled, opts.meta.as_ref()) {
                if !ctx.rec_rc.is_owned_move(&args[1]) {
                    emit_rec_rc_inc(&mut body_out, &mut extern_decls, &reg_name(args[1]), a1tn, layouts, unboxed_scalar_records, uses_taut_rt);
                }
            } else if val_live_local_copy.contains(&args[1]) || mvs_cow.val_borrowed_extract.contains(&args[1]) {
                emit_cow_rc_inc(&mut body_out, &mut extern_decls, &reg_name(args[1]), a1tn, flat_pod_enabled, opts.meta.as_ref());
            }
        }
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
            if uses_taut_rt
                && matches!(callee, "chan_send" | "chan_try_send" | "taut_chan_send" | "taut_chan_try_send")
                && args.len() == 2
                && emitted_tys.get(&args[1]).copied() == Some(KirScalar::Ptr)
            {
                super::rec_rc::emit_chan_send_fail_release(
                    &mut body_out, &mut next_tmp, &mut used_bcast,
                    &mut split_counter, &mut extern_decls,
                    ctx.needed_rec_drop_helpers, ctx.record_drop_graph,
                    layouts, unboxed_scalar_records, flat_pod_enabled,
                    emitted_tys, opts.meta.as_ref(), bb.id,
                    &reg_name(*dst), args[1],
                    val_ty_names.get(&args[1]).map(String::as_str),
                );
            }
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
            if uses_taut_rt && callee == "list_slice" && !args.is_empty() {
                let stn = val_ty_names
                    .get(dst)
                    .or_else(|| val_ty_names.get(&args[0]))
                    .map(String::as_str);
                emit_mark_list_records_shared_if_needed(
                    &mut body_out, &mut extern_decls, &reg_name(*dst), stn,
                    flat_pod_enabled, ctx.record_drop_graph,
                );
            }
        }
        }
    } else if callee == "__kova_box_dyn" && args.len() == 3 {
        if uses_taut_rt
            && emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64)
                == KirScalar::Ptr
            && !ctx.rec_rc.is_owned_move(&args[0])
        {
            let dtn = val_ty_names.get(&args[0]).map(String::as_str);
            emit_rec_rc_inc(
                &mut body_out,
                &mut extern_decls,
                &reg_name(args[0]),
                dtn,
                layouts,
                unboxed_scalar_records,
                uses_taut_rt,
            );
        }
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
        || matches!(callee, "ptr_read" | "volatile_read"))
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
        || matches!(callee, "ptr_write" | "volatile_write"))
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
    } else if matches!(callee, "ptr_of" | "mut_ptr_of") && args.len() == 1 {
        let is_rec_ptr = val_ty_names
            .get(&args[0])
            .is_some_and(|tn| layouts.record_fields.contains_key(tn))
            && emitted_tys.get(&args[0]).copied() == Some(KirScalar::Ptr);
        if is_rec_ptr {
            // A non-unboxed record value (`KirScalar::Ptr`) already holds the
            // base pointer to field 0 (`Record*`), whereas `slot_regs[lname]`
            // is the 8-byte local variable holding that pointer (`Record**`).
            let addr_i64 = coerce_reg(
                &mut body_out,
                &mut next_tmp,
                &mut used_bcast,
                reg_name(args[0]),
                KirScalar::Ptr,
                KirScalar::I64,
            );
            let _ = writeln!(body_out, "    {} = freeze.i64 {}", reg_name(*dst), addr_i64);
        } else if let Some(lname) = val_local_origin.get(&args[0])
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
    } else if matches!(
        callee,
        "saturating_add" | "saturating_sub" | "saturating_mul"
    ) && args.len() == 2
    {
        super::lower_ops::emit_saturating_int_op(
            f,
            &mut body_out,
            &mut next_tmp,
            &mut used_bcast,
            &mut extern_decls,
            &mut emitted_tys,
            *dst,
            callee,
            args[0],
            args[1],
        );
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
        *ctx.split_counter = split_counter;
        *ctx.used_bcast = used_bcast;
        return Ok(false);
    }

    *ctx.split_counter = split_counter;
    *ctx.used_bcast = used_bcast;
    Ok(true)
}
