//! Core Builtin Call Lowering (Bytes, Float, Text, Inline ASM, Closures, Cells, Pointers)
//! for the Kova KIR Backend. Split from `calls.rs` (`H15`).

use std::fmt::Write as _;
use taut_mir::MirVal;

use super::calls::CallEmitCtx;
use super::types::*;
use super::validate::{emit_cow_rc_inc, emit_mark_list_records_shared_if_needed};

/// Attempts to lower built-in calls that take precedence before user-function lookup.
/// Returns `Ok(true)` if handled, `Ok(false)` to continue to user/extern/std dispatch.
pub(crate) fn try_emit_builtin_call(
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
    let val_tys = ctx.val_tys;
    let val_ty_names = ctx.val_ty_names;
    let mut emitted_tys = &mut *ctx.emitted_tys;
    let const_text_vals = ctx.const_text_vals;
    let val_live_local_copy = ctx.val_live_local_copy;
    let mvs_cow = ctx.mvs_cow;
    let unboxed_scalar_records = ctx.unboxed_scalar_records;
    let flat_pod_enabled = ctx.flat_pod_enabled;
    let inline_int_ord_cmp = ctx.inline_int_ord_cmp;
    let inline_scalar_eq_fns = ctx.inline_scalar_eq_fns;
    let inline_unit_enum_eq_fns = ctx.inline_unit_enum_eq_fns;
    let int_cmp_origins = &mut *ctx.int_cmp_origins;
    let mut extern_decls = &mut *ctx.extern_decls;
    let microkernels = &mut *ctx.microkernels;
    let mut body_out = &mut *ctx.body_out;
    let next_tmp_fn = &mut *ctx.next_tmp;
    let mut next_tmp = |prefix: &str| -> String { next_tmp_fn(prefix) };
    let mut split_counter = *ctx.split_counter;
    let mut used_bcast = *ctx.used_bcast;
    let dst = &dst;
    let _ = (f, bb, &mut split_counter);

    if callee == "panic" && args.len() == 1 {
        emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_panic", &[KirScalar::Ptr], KirRet::Void, args);
    } else if callee == "Bytes.new" && args.len() <= 1 {
        if args.len() == 1 {
            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_bytes_new_cap", &[KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
        } else {
            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_bytes_new", &[], KirRet::Scalar(KirScalar::Ptr), &[]);
        }
    } else if callee == "Bytes.filled" && args.len() == 2 {
        emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_bytes_filled", &[KirScalar::I64, KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
    } else if matches!(callee, "Text.from_int" | "int_to_text") && args.len() == 1 {
        emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_int_to_text", &[KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
    } else if matches!(callee, "bytes_read_u16_le" | "__m__Bytes__read_u16_le" | "bytes_read_u32_le" | "__m__Bytes__read_u32_le" | "bytes_read_u64_le" | "__m__Bytes__read_u64_le") && args.len() == 2 {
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
    } else if matches!(callee, "bytes_write_u16_le" | "bytes_write_u32_le" | "bytes_write_u64_le") && args.len() == 3 {
        let mk_name = if callee.ends_with("u16_le") {
            "__kova_mk_bytes_write_u16_le"
        } else if callee.ends_with("u32_le") {
            "__kova_mk_bytes_write_u32_le"
        } else {
            "__kova_mk_bytes_write_u64_le"
        };
        let mk = microkernels.require(mk_name);
        let p0 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
        if uses_taut_rt
            && !mvs_cow.field_rmw_call_dsts.contains(dst)
            && (val_live_local_copy.contains(&args[0])
                || mvs_cow.val_borrowed_extract.contains(&args[0]))
        {
            if let Some(&parent_rec) = mvs_cow.field_rmw_guarded_parent.get(dst) {
                extern_decls.insert("kova_taut_rc_inc_if_rec_shared".to_string(), "extern fn @kova_taut_rc_inc_if_rec_shared(ptr<as0>, ptr<as0>) -> () cc(c)".to_string());
                let _ = writeln!(body_out, "    call.void @kova_taut_rc_inc_if_rec_shared({}, {})", reg_name(parent_rec), p0);
            } else {
                emit_cow_rc_inc(&mut body_out, &mut extern_decls, &p0, Some("Bytes"), flat_pod_enabled, opts.meta.as_ref());
            }
        }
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
    } else if matches!(callee, "f64_to_bits" | "float_bits") && args.len() == 1 {
        let ac = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::F64), KirScalar::F64);
        let _ = writeln!(body_out, "    {} = bitcast.i64 {}", reg_name(*dst), ac);
        emitted_tys.insert(*dst, KirScalar::I64);
    } else if matches!(callee, "Float.from_bits" | "f64_from_bits") && args.len() == 1 {
        let ac = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
        let _ = writeln!(body_out, "    {} = bitcast.f64 {}", reg_name(*dst), ac);
        emitted_tys.insert(*dst, KirScalar::F64);
    } else if matches!(callee, "Float32.from_bits" | "f32_from_bits") && args.len() == 1 {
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
    } else if matches!(callee, "int_to_f32" | "__mir_to_f32") && args.len() == 1 {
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
        let ac = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::F64), KirScalar::F64);
        let _ = writeln!(body_out, "    {} = fptoui.i64 {}", reg_name(*dst), ac);
        emitted_tys.insert(*dst, KirScalar::I64);
    } else if matches!(callee, "__mir_to_f16" | "__mir_to_bf16") && args.len() == 1 {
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
    } else if matches!(callee, "__mir_f16_to_f64" | "__mir_bf16_to_f64") && args.len() == 1 {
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
    } else if matches!(callee, "Text.from_float" | "float_to_text") && args.len() == 1 {
        emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_float_to_text", &[KirScalar::F64], KirRet::Scalar(KirScalar::Ptr), args);
    } else if callee == "f32_to_text" && args.len() == 1 {
        emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_f32_to_text", &[KirScalar::F64], KirRet::Scalar(KirScalar::Ptr), args);
    } else if callee == "parse_float" && args.len() == 1 {
        emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_parse_float", &[KirScalar::Ptr], KirRet::Scalar(KirScalar::F64), args);
    } else if callee == "parse_f32" && args.len() == 1 {
        emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_parse_f32", &[KirScalar::Ptr], KirRet::Scalar(KirScalar::F64), args);
    } else if matches!(callee, "Text.from_byte" | "byte_to_text") && args.len() == 1 {
        emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_byte_to_text", &[KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
    } else if callee == "Text.from_cstr" && args.len() == 1 {
        emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_text_from_cstr", &[KirScalar::Ptr], KirRet::Scalar(KirScalar::Ptr), args);
    } else if callee == "__mir_slice" && args.len() == 3 {
        emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_slice", &[KirScalar::Ptr, KirScalar::I64, KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
        if uses_taut_rt {
            let stn = val_ty_names
                .get(dst)
                .or_else(|| val_ty_names.get(&args[0]))
                .map(String::as_str);
            emit_mark_list_records_shared_if_needed(&mut body_out, &mut extern_decls, &reg_name(*dst), stn, flat_pod_enabled, ctx.record_drop_graph);
        }
    } else if matches!(
        callee,
        "__kova_bytes_data_ptr"
            | "bytes_ptr"
            | "__kova_text_cstr_ptr"
            | "text_cstr_ptr"
            | "__kova_list_data_ptr"
            | "list_data_ptr"
    ) && args.len() == 1
    {
        let cfn = match callee {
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
    } else if callee == "raw_asm" && args.len() == 1 {
        let asm_str = const_text_vals.get(&args[0]).ok_or_else(|| {
            format!(
                "Kova backend: `raw_asm(...)` requires a compile-time string literal in `{}`",
                f.name
            )
        })?;
        let trimmed = asm_str.trim();
        if trimmed.is_empty() {
            let _ = writeln!(body_out, "    intrin.asm_barrier");
        } else if trimmed.eq_ignore_ascii_case("nop") {
            let _ = writeln!(body_out, "    intrin.asm_nop");
        } else if let Some(word) = parse_raw_asm_word_directive(trimmed) {
            if opts.target_is_x86_64 {
                return Err(format!(
                    "Kova backend: `raw_asm(\"{}\")` fixed-width machine word is unsupported on x86_64 (requires LLVM backend)",
                    trimmed
                ));
            }
            let _ = writeln!(body_out, "    intrin.asm_word 0x{:08x}", word);
        } else {
            return Err(format!(
                "Kova backend: target-specific `raw_asm(\"{}\")` requires LLVM backend (Kova supports `nop` and fixed-width `.inst`/`.word` 32-bit directives)",
                trimmed
            ));
        }
        if mvs_cow.used_vals.contains(dst) {
            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
        }
        emitted_tys.insert(*dst, KirScalar::I64);
    } else if callee == "asm_memory_barrier" && args.is_empty() {
        let _ = writeln!(body_out, "    intrin.asm_barrier");
        if mvs_cow.used_vals.contains(dst) {
            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
        }
        emitted_tys.insert(*dst, KirScalar::I64);
    } else if callee == "atomic_fence" && args.len() == 1 {
        let _ = writeln!(body_out, "    intrin.asm_barrier");
        if mvs_cow.used_vals.contains(dst) {
            let _ = writeln!(body_out, "    {} = const.i64 0", reg_name(*dst));
        }
        emitted_tys.insert(*dst, KirScalar::I64);
    } else if matches!(callee, "chan_bounded" | "taut_chan_bounded") && args.len() == 2 {
        emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_chan_bounded", &[KirScalar::I64, KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
    } else if matches!(callee, "chan_new" | "taut_chan_new") && args.len() == 1 {
        emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_chan_new", &[KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
    } else if matches!(callee, "chan_recv" | "taut_chan_recv") && args.len() == 1 {
        emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_chan_recv", &[KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
    } else if matches!(callee, "chan_try_recv" | "taut_chan_try_recv") && args.len() == 1 {
        emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_chan_try_recv", &[KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
    } else if callee == "__make_closure" && args.len() >= 2 {
        let csym = const_text_vals
            .get(&args[0])
            .ok_or_else(|| format!("Kova backend: `__make_closure` missing const fn name in `{}`", f.name))?;
        let kir_sym = sigs
            .get(csym)
            .map(|s| s.kir_name.clone())
            .unwrap_or_else(|| kir_fn_symbol_name(csym, opts.rename_main_for_c_entry, opts.meta.as_ref()));
        super::closure_rc::emit_make_closure(
            f, body_out, &mut next_tmp, &mut used_bcast, extern_decls, emitted_tys,
            ctx.needed_rec_drop_helpers, ctx.needed_rec_freeze_helpers,
            ctx.custom_taut_drops, ctx.record_drop_graph, ctx.rec_rc, layouts,
            val_ty_names, val_live_local_copy, mvs_cow, unboxed_scalar_records,
            flat_pod_enabled, opts.meta.as_ref(), uses_taut_rt,
            *dst, &kir_sym, &args[2..],
        );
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
        super::closure_rc::emit_cell_new(
            body_out, &mut next_tmp, &mut used_bcast, extern_decls, emitted_tys,
            ctx.needed_rec_drop_helpers, ctx.custom_taut_drops,
            ctx.record_drop_graph, ctx.rec_rc, layouts, val_ty_names,
            val_live_local_copy, mvs_cow, unboxed_scalar_records,
            flat_pod_enabled, opts.meta.as_ref(), uses_taut_rt,
            *dst, args[0],
        );
    } else if callee == "__cell_get" && args.len() == 1 {
        let dty = val_tys.get(dst).copied().unwrap_or(KirScalar::I64);
        let cp = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
        let c40 = next_tmp("c40");
        let fp = next_tmp("cfp");
        let _ = writeln!(body_out, "    {} = const.i64 40", c40);
        let _ = writeln!(body_out, "    {} = ptr_add.ptr<as0> {}, {}", fp, cp, c40);
        if dty == KirScalar::I1 {
            let raw = next_tmp("cgraw");
            let z0 = next_tmp("cgz");
            let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", raw, fp);
            let _ = writeln!(body_out, "    {} = const.i64 0", z0);
            let _ = writeln!(body_out, "    {} = icmp.ne.i1 {}, {}", reg_name(*dst), raw, z0);
        } else {
            let _ = writeln!(body_out, "    {} = load.{} {}, align 8", reg_name(*dst), dty.kir_name(), fp);
        }
        emitted_tys.insert(*dst, dty);
    } else if callee == "__cell_set" && args.len() == 2 {
        super::closure_rc::emit_cell_set(
            body_out, &mut next_tmp, &mut used_bcast, extern_decls, emitted_tys,
            ctx.needed_rec_drop_helpers, ctx.needed_rec_freeze_helpers,
            ctx.custom_taut_drops.module_uses_concurrency,
            ctx.record_drop_graph, ctx.rec_rc,
            layouts, val_ty_names, val_live_local_copy, mvs_cow,
            unboxed_scalar_records, flat_pod_enabled, opts.meta.as_ref(),
            uses_taut_rt, *dst, args[0], args[1],
        );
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
        callee,
        "Console.print" | "Console.println" | "Console.eprint" | "Console.eprintln"
    ) && args.len() == 1
    {
        let cfn = match callee {
            "Console.print" => "kova_taut_print_text",
            "Console.println" => "kova_taut_println_text",
            "Console.eprint" => "kova_taut_eprint_text",
            _ => "kova_taut_eprintln_text",
        };
        emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, cfn, &[KirScalar::Ptr], KirRet::Void, args);
    } else if matches!(callee, "byte_at" | "bytes_get") && args.len() == 2 {
        emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_index_get_i64", &[KirScalar::Ptr, KirScalar::I64], KirRet::Scalar(KirScalar::I64), args);
    } else if callee == "text_to_bytes" && args.len() == 1 {
        emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_text_to_bytes", &[KirScalar::Ptr], KirRet::Scalar(KirScalar::Ptr), args);
    } else if callee == "bytes_to_text" && args.len() == 1 {
        emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_bytes_to_text", &[KirScalar::Ptr], KirRet::Scalar(KirScalar::Ptr), args);
    } else if matches!(callee, "bytes_new" | "__m__Bytes__with_capacity" | "__m__Bytes__new") && args.len() <= 1 {
        if args.len() == 1 {
            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_bytes_new_cap", &[KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
        } else {
            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_bytes_new", &[], KirRet::Scalar(KirScalar::Ptr), &[]);
        }
    } else if callee == "bytes_push" && args.len() == 2 {
        let p0 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
        if uses_taut_rt
            && !mvs_cow.field_rmw_call_dsts.contains(dst)
            && (val_live_local_copy.contains(&args[0])
                || mvs_cow.val_borrowed_extract.contains(&args[0]))
        {
            if let Some(&parent_rec) = mvs_cow.field_rmw_guarded_parent.get(dst) {
                extern_decls.insert("kova_taut_rc_inc_if_rec_shared".to_string(), "extern fn @kova_taut_rc_inc_if_rec_shared(ptr<as0>, ptr<as0>) -> () cc(c)".to_string());
                let _ = writeln!(body_out, "    call.void @kova_taut_rc_inc_if_rec_shared({}, {})", reg_name(parent_rec), p0);
            } else {
                emit_cow_rc_inc(&mut body_out, &mut extern_decls, &p0, Some("Bytes"), flat_pod_enabled, opts.meta.as_ref());
            }
        }
        emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_push_i64", &[KirScalar::Ptr, KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
    } else if (callee == "bytes_append" && args.len() == 2)
        || (callee == "bytes_append_range" && args.len() == 4)
        || (callee == "bytes_clear" && args.len() == 1)
    {
        let p0 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
        if uses_taut_rt
            && !mvs_cow.field_rmw_call_dsts.contains(dst)
            && (val_live_local_copy.contains(&args[0])
                || mvs_cow.val_borrowed_extract.contains(&args[0]))
        {
            if let Some(&parent_rec) = mvs_cow.field_rmw_guarded_parent.get(dst) {
                extern_decls.insert("kova_taut_rc_inc_if_rec_shared".to_string(), "extern fn @kova_taut_rc_inc_if_rec_shared(ptr<as0>, ptr<as0>) -> () cc(c)".to_string());
                let _ = writeln!(body_out, "    call.void @kova_taut_rc_inc_if_rec_shared({}, {})", reg_name(parent_rec), p0);
            } else {
                emit_cow_rc_inc(&mut body_out, &mut extern_decls, &p0, val_ty_names.get(&args[0]).map(String::as_str), flat_pod_enabled, opts.meta.as_ref());
            }
        }
        if callee == "bytes_clear" {
            let mk = microkernels.require("__kova_mk_bytes_clear");
            let _ = writeln!(body_out, "    {} = call.ptr<as0> @{}({})", reg_name(*dst), mk, p0);
            emitted_tys.insert(*dst, KirScalar::Ptr);
        } else if callee == "bytes_append" {
            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_bytes_append", &[KirScalar::Ptr, KirScalar::Ptr], KirRet::Scalar(KirScalar::Ptr), args);
        } else {
            emit_ext_call(&mut body_out, &mut next_tmp, &mut used_bcast, &mut extern_decls, &mut emitted_tys, *dst, "kova_taut_bytes_append_range", &[KirScalar::Ptr, KirScalar::Ptr, KirScalar::I64, KirScalar::I64], KirRet::Scalar(KirScalar::Ptr), args);
        }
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
    } else if args.len() == 2 && inline_scalar_eq_fns.contains(callee) {
        let a0 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
        let a1 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[1]), emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::I64), KirScalar::I64);
        let _ = writeln!(body_out, "    {} = icmp.eq.i1 {}, {}", reg_name(*dst), a0, a1);
        emitted_tys.insert(*dst, KirScalar::I1);
    } else if args.len() == 2 && inline_unit_enum_eq_fns.contains(callee) {
        let a0 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[0]), emitted_tys.get(&args[0]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
        let a1 = coerce_reg(&mut body_out, &mut next_tmp, &mut used_bcast, reg_name(args[1]), emitted_tys.get(&args[1]).copied().unwrap_or(KirScalar::Ptr), KirScalar::Ptr);
        let ta = next_tmp("uta");
        let tb = next_tmp("utb");
        let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", ta, a0);
        let _ = writeln!(body_out, "    {} = load.i64 {}, align 8", tb, a1);
        let _ = writeln!(body_out, "    {} = icmp.eq.i1 {}, {}", reg_name(*dst), ta, tb);
        emitted_tys.insert(*dst, KirScalar::I1);
    } else {
        *ctx.split_counter = split_counter;
        *ctx.used_bcast = used_bcast;
        return Ok(false);
    }

    *ctx.split_counter = split_counter;
    *ctx.used_bcast = used_bcast;
    Ok(true)
}
