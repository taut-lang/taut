//! Call, Builtin, Async Intrinsic, Closure, Raw Atomic, and Direct Taut Call
//! emission for Single-Source `taut-mir` -> Cranelift JIT Codegen.

use super::super::*;
use super::rc::ConsumeSite;
use super::types::{MirValKind, parse_simple_type_expr, resolve_type_name_str};
use super::MirJitEmitter;
use std::collections::BTreeMap;
use taut_mir::{MirType, MirVal};

impl<'a, 'b, 'e> MirJitEmitter<'a, 'b, 'e> {
    /// Emits `MirInst::Call`. Returns `(result_value, block_terminated)`.
    pub(super) fn emit_call(
        &mut self,
        bid: u32,
        ii: usize,
        dst: MirVal,
        callee: &str,
        args: &[MirVal],
    ) -> Result<(Value, bool), String> {
        let zero = self.builder.ins().iconst(types::I64, 0);

        // 1. Static / thread-local mutable globals (`__mir_static_load/store/addr::<name>`)
        if let Some(gname) = callee.strip_prefix("__mir_static_load::") {
            let binding = self
                .env
                .static_bindings
                .get(gname)
                .cloned()
                .ok_or_else(|| format!("unknown static global `{}` in JIT", gname))?;
            let addr = self.static_binding_addr(&binding);
            let ty = match &binding {
                JitStaticBinding::Global { ty, .. } | JitStaticBinding::ThreadLocal { ty, .. } => {
                    ty.clone()
                }
            };
            return Ok((self.emit_c_mem_load_ptr(addr, 0, &ty, false), false));
        }
        if let Some(gname) = callee.strip_prefix("__mir_static_store::")
            && args.len() == 1
        {
            let binding = self
                .env
                .static_bindings
                .get(gname)
                .cloned()
                .ok_or_else(|| format!("unknown static global `{}` in JIT", gname))?;
            let addr = self.static_binding_addr(&binding);
            let ty = match &binding {
                JitStaticBinding::Global { ty, .. } | JitStaticBinding::ThreadLocal { ty, .. } => {
                    ty.clone()
                }
            };
            let vv = self.get_val(args[0])?;
            self.emit_c_mem_store_ptr(addr, 0, vv, &ty, false);
            return Ok((zero, false));
        }
        if let Some(gname) = callee.strip_prefix("__mir_static_addr::") {
            let binding = self
                .env
                .static_bindings
                .get(gname)
                .cloned()
                .ok_or_else(|| format!("unknown static global `{}` in JIT", gname))?;
            return Ok((self.static_binding_addr(&binding), false));
        }

        // 2. Rodata static lookup arrays (`__mir_rodata_load[_chk]::<name>`)
        if let Some(rname) = callee
            .strip_prefix("__mir_rodata_load_chk::")
            .or_else(|| callee.strip_prefix("__mir_rodata_load::"))
            && args.len() == 1
        {
            let (ptr, spec) = self
                .env
                .rodata_array_ptrs
                .get(rname)
                .cloned()
                .ok_or_else(|| format!("unknown rodata array `{}` in JIT", rname))?;
            let checked = callee.starts_with("__mir_rodata_load_chk::");
            let idx = self.get_val(args[0])?;
            return Ok((self.emit_rodata_array_load(ptr, &spec, idx, checked), false));
        }

        // 3. Synthetic MIR / `mir_prep` intrinsics & core builtins
        match callee {
            "__mir_assert" if args.len() == 1 => {
                let cv = self.get_val(args[0])?;
                let is_ok = self.builder.ins().icmp(IntCC::NotEqual, cv, zero);
                let ok_blk = self.builder.create_block();
                let fail_blk = self.builder.create_block();
                self.builder.ins().brif(is_ok, ok_blk, &[], fail_blk, &[]);
                self.builder.switch_to_block(fail_blk);
                let line = self.val_line(dst);
                self.emit_trap_unwind(self.env.rt.assert_fail, line);
                self.builder.switch_to_block(ok_blk);
                return Ok((zero, false));
            }
            "__mir_c_fn_ptr" if args.len() == 1 => {
                let target = self
                    .const_texts
                    .get(&args[0])
                    .cloned()
                    .ok_or_else(|| "`c_fn_ptr` requires a top-level function identifier".to_string())?;
                let fid = *self
                    .env
                    .c_callback_ids
                    .get(&target)
                    .ok_or_else(|| format!("missing C callback trampoline for `{}`", target))?;
                let fref = self.env.module.declare_func_in_func(fid, self.builder.func);
                let fp = self.builder.ins().func_addr(types::I64, fref);
                return Ok((fp, false));
            }
            "__mir_bytes_data_ptr" | "__mir_text_cstr_ptr" | "__mir_list_data_ptr"
                if args.len() == 1 =>
            {
                let v = self.get_val(args[0])?;
                let dp = self.builder.ins().iadd_imm(v, 40);
                return Ok((dp, false));
            }
            "__mir_slice" if args.len() == 3 => {
                let t = self.get_val(args[0])?;
                let s = self.get_val(args[1])?;
                let e = self.get_val(args[2])?;
                let sym = match self.types.val_kinds.get(&args[0]) {
                    Some(MirValKind::Text) => "str_slice",
                    Some(MirValKind::Bytes) => "bytes_slice",
                    _ => "list_slice",
                };
                let fid = *self
                    .env
                    .func_ids
                    .get(sym)
                    .ok_or_else(|| format!("missing JIT slice helper `{}`", sym))?;
                return Ok((self.call_3(fid, t, s, e), false));
            }
            "__mir_to_int" if args.len() == 1 => {
                let v = self.get_val(args[0])?;
                let res = match self.types.val_kinds.get(&args[0]) {
                    Some(MirValKind::Scalar(MirType::Float)) => {
                        let d = self.builder.ins().bitcast(types::F64, MemFlags::new(), v);
                        self.builder.ins().fcvt_to_sint_sat(types::I64, d)
                    }
                    Some(MirValKind::Scalar(MirType::Float32)) => {
                        let t = self.builder.ins().ireduce(types::I32, v);
                        let f = self.builder.ins().bitcast(types::F32, MemFlags::new(), t);
                        self.builder.ins().fcvt_to_sint_sat(types::I64, f)
                    }
                    _ => v,
                };
                return Ok((res, false));
            }
            "__mir_to_float" | "int_to_float" if args.len() == 1 => {
                let v = self.get_val(args[0])?;
                if let Some(is_f16) = self.types.val_f16_or_bf16(args[0], self.env.alias_bases) {
                    let fid = if is_f16 {
                        self.env.rt.f16_to_f64
                    } else {
                        self.env.rt.bf16_to_f64
                    };
                    return Ok((self.call_1(fid, v), false));
                }
                let res = match self.types.val_kinds.get(&args[0]) {
                    Some(MirValKind::Scalar(MirType::Float)) => v,
                    Some(MirValKind::Scalar(MirType::Float32)) => {
                        let t = self.builder.ins().ireduce(types::I32, v);
                        let f = self.builder.ins().bitcast(types::F32, MemFlags::new(), t);
                        let d = self.builder.ins().fpromote(types::F64, f);
                        self.builder.ins().bitcast(types::I64, MemFlags::new(), d)
                    }
                    Some(MirValKind::Scalar(MirType::UInt64)) => {
                        let d = self.builder.ins().fcvt_from_uint(types::F64, v);
                        self.builder.ins().bitcast(types::I64, MemFlags::new(), d)
                    }
                    _ => {
                        let d = self.builder.ins().fcvt_from_sint(types::F64, v);
                        self.builder.ins().bitcast(types::I64, MemFlags::new(), d)
                    }
                };
                return Ok((res, false));
            }
            "u64_to_f64" if args.len() == 1 => {
                let v = self.get_val(args[0])?;
                let d = self.builder.ins().fcvt_from_uint(types::F64, v);
                return Ok((self.builder.ins().bitcast(types::I64, MemFlags::new(), d), false));
            }
            "u64_to_f32" if args.len() == 1 => {
                let v = self.get_val(args[0])?;
                let f = self.builder.ins().fcvt_from_uint(types::F32, v);
                let b = self.builder.ins().bitcast(types::I32, MemFlags::new(), f);
                return Ok((self.builder.ins().uextend(types::I64, b), false));
            }
            "int_to_f32" | "__mir_to_f32" | "float_to_f32" if args.len() == 1 => {
                let v = self.get_val(args[0])?;
                if let Some(is_f16) = self.types.val_f16_or_bf16(args[0], self.env.alias_bases) {
                    let fid = if is_f16 {
                        self.env.rt.f16_to_f64
                    } else {
                        self.env.rt.bf16_to_f64
                    };
                    let d_bits = self.call_1(fid, v);
                    let d = self.builder.ins().bitcast(types::F64, MemFlags::new(), d_bits);
                    let f = self.builder.ins().fdemote(types::F32, d);
                    let b = self.builder.ins().bitcast(types::I32, MemFlags::new(), f);
                    return Ok((self.builder.ins().uextend(types::I64, b), false));
                }
                let res = match self.types.val_kinds.get(&args[0]) {
                    Some(MirValKind::Scalar(MirType::Float32)) => v,
                    Some(MirValKind::Scalar(MirType::Float)) => {
                        let d = self.builder.ins().bitcast(types::F64, MemFlags::new(), v);
                        let f = self.builder.ins().fdemote(types::F32, d);
                        let b = self.builder.ins().bitcast(types::I32, MemFlags::new(), f);
                        self.builder.ins().uextend(types::I64, b)
                    }
                    Some(MirValKind::Scalar(MirType::UInt64)) => {
                        let f = self.builder.ins().fcvt_from_uint(types::F32, v);
                        let b = self.builder.ins().bitcast(types::I32, MemFlags::new(), f);
                        self.builder.ins().uextend(types::I64, b)
                    }
                    _ if callee == "float_to_f32" => {
                        let d = self.builder.ins().bitcast(types::F64, MemFlags::new(), v);
                        let f = self.builder.ins().fdemote(types::F32, d);
                        let b = self.builder.ins().bitcast(types::I32, MemFlags::new(), f);
                        self.builder.ins().uextend(types::I64, b)
                    }
                    _ => {
                        let f = self.builder.ins().fcvt_from_sint(types::F32, v);
                        let b = self.builder.ins().bitcast(types::I32, MemFlags::new(), f);
                        self.builder.ins().uextend(types::I64, b)
                    }
                };
                return Ok((res, false));
            }
            "f32_to_f64" if args.len() == 1 => {
                let v = self.get_val(args[0])?;
                let t = self.builder.ins().ireduce(types::I32, v);
                let f = self.builder.ins().bitcast(types::F32, MemFlags::new(), t);
                let d = self.builder.ins().fpromote(types::F64, f);
                return Ok((self.builder.ins().bitcast(types::I64, MemFlags::new(), d), false));
            }
            "float_to_int" | "float_to_uint" if args.len() == 1 => {
                let v = self.get_val(args[0])?;
                let to_u = callee == "float_to_uint";
                let res = if let Some(is_f16) = self.types.val_f16_or_bf16(args[0], self.env.alias_bases) {
                    let fid = if is_f16 {
                        self.env.rt.f16_to_f64
                    } else {
                        self.env.rt.bf16_to_f64
                    };
                    let db = self.call_1(fid, v);
                    let d = self.builder.ins().bitcast(types::F64, MemFlags::new(), db);
                    if to_u {
                        self.builder.ins().fcvt_to_uint_sat(types::I64, d)
                    } else {
                        self.builder.ins().fcvt_to_sint_sat(types::I64, d)
                    }
                } else if matches!(
                    self.types.val_kinds.get(&args[0]),
                    Some(MirValKind::Scalar(MirType::Float32))
                ) {
                    let t = self.builder.ins().ireduce(types::I32, v);
                    let f = self.builder.ins().bitcast(types::F32, MemFlags::new(), t);
                    if to_u {
                        self.builder.ins().fcvt_to_uint_sat(types::I64, f)
                    } else {
                        self.builder.ins().fcvt_to_sint_sat(types::I64, f)
                    }
                } else {
                    let d = self.builder.ins().bitcast(types::F64, MemFlags::new(), v);
                    if to_u {
                        self.builder.ins().fcvt_to_uint_sat(types::I64, d)
                    } else {
                        self.builder.ins().fcvt_to_sint_sat(types::I64, d)
                    }
                };
                return Ok((res, false));
            }
            "__mir_f16_to_f64" if args.len() == 1 => {
                let v = self.get_val(args[0])?;
                return Ok((self.call_1(self.env.rt.f16_to_f64, v), false));
            }
            "__mir_bf16_to_f64" if args.len() == 1 => {
                let v = self.get_val(args[0])?;
                return Ok((self.call_1(self.env.rt.bf16_to_f64, v), false));
            }
            "__mir_to_f16" | "__mir_to_bf16" if args.len() == 1 => {
                let v = self.get_val(args[0])?;
                let d_bits = if let Some(is_f16) = self.types.val_f16_or_bf16(args[0], self.env.alias_bases) {
                    let fid = if is_f16 {
                        self.env.rt.f16_to_f64
                    } else {
                        self.env.rt.bf16_to_f64
                    };
                    self.call_1(fid, v)
                } else {
                    match self.types.val_kinds.get(&args[0]) {
                        Some(MirValKind::Scalar(MirType::Float)) => v,
                        Some(MirValKind::Scalar(MirType::Float32)) => {
                            let t = self.builder.ins().ireduce(types::I32, v);
                            let f = self.builder.ins().bitcast(types::F32, MemFlags::new(), t);
                            let d = self.builder.ins().fpromote(types::F64, f);
                            self.builder.ins().bitcast(types::I64, MemFlags::new(), d)
                        }
                        Some(MirValKind::Scalar(MirType::UInt64)) => {
                            let d = self.builder.ins().fcvt_from_uint(types::F64, v);
                            self.builder.ins().bitcast(types::I64, MemFlags::new(), d)
                        }
                        _ => {
                            let d = self.builder.ins().fcvt_from_sint(types::F64, v);
                            self.builder.ins().bitcast(types::I64, MemFlags::new(), d)
                        }
                    }
                };
                let fid = if callee == "__mir_to_f16" {
                    self.env.rt.f64_to_f16
                } else {
                    self.env.rt.f64_to_bf16
                };
                return Ok((self.call_1(fid, d_bits), false));
            }
            // Stackless async state machine intrinsics
            "__taut_async_alloc" if args.len() >= 3 => {
                let total_slots = self.get_val(args[0])?;
                let poll_name = self
                    .const_texts
                    .get(&args[1])
                    .cloned()
                    .ok_or_else(|| "__taut_async_alloc expects poll fn name string".to_string())?;
                let poll_fid = *self
                    .env
                    .func_ids
                    .get(&poll_name)
                    .ok_or_else(|| format!("missing async poll fn `{}` in JIT", poll_name))?;
                let fref = self.env.module.declare_func_in_func(poll_fid, self.builder.func);
                let poll_ptr = self.builder.ins().func_addr(types::I64, fref);
                let obj = if args.len() > 3 {
                    let words: Vec<u64> = args[3..]
                        .iter()
                        .map(|a| self.types.const_ints.get(a).copied().unwrap_or(0) as u64)
                        .collect();
                    let bm_ptr = self.env.intern_overflow_rc_mask(&words);
                    let bv = self.builder.ins().iconst(types::I64, bm_ptr);
                    self.call_3(
                        self.env.rt.async_frame_alloc_overflow,
                        total_slots,
                        poll_ptr,
                        bv,
                    )
                } else {
                    let rc_mask = self.types.const_ints.get(&args[2]).copied().unwrap_or(0);
                    let o = self.call_2(self.env.rt.async_frame_alloc, total_slots, poll_ptr);
                    if rc_mask != 0 {
                        let mv = self.builder.ins().iconst(types::I64, rc_mask);
                        self.call_2_void(self.env.rt.rc_set_rc_mask, o, mv);
                    }
                    o
                };
                return Ok((obj, false));
            }
            "__taut_async_slot_get" if args.len() == 2 => {
                let fr = self.get_val(args[0])?;
                let sl = self.get_val(args[1])?;
                return Ok((self.call_2(self.env.rt.rc_get_field, fr, sl), false));
            }
            "__taut_async_slot_set" if args.len() == 3 => {
                let fr = self.get_val(args[0])?;
                let sl = self.get_val(args[1])?;
                let val = self.get_val(args[2])?;
                self.call_3_void(self.env.rt.rc_set_field_raw, fr, sl, val);
                return Ok((zero, false));
            }
            "__taut_async_slot_set_owned" if args.len() == 3 => {
                let fr = self.get_val(args[0])?;
                let sl = self.get_val(args[1])?;
                let val = self.emit_acquire_owned(args[2], ConsumeSite::Inst(bid, ii, 2))?;
                self.call_3_void(self.env.rt.rc_set_field_raw, fr, sl, val);
                return Ok((zero, false));
            }
            "__taut_async_poll_frame" if args.len() == 1 => {
                let cf = self.get_val(args[0])?;
                let r = self.call_1(self.env.rt.async_poll_frame, cf);
                self.emit_check_host_error_abort(r, false);
                return Ok((r, false));
            }
            "__taut_async_rc_dec" if args.len() == 1 => {
                let cf = self.get_val(args[0])?;
                self.call_1_void(self.env.rt.rc_dec, cf);
                return Ok((zero, false));
            }
            "__taut_async_take_owned" if args.len() == 1 => {
                return Ok((self.get_val(args[0])?, false));
            }
            "__taut_async_preempt_check" => {
                let raw = self.call_0(self.env.rt.async_should_preempt);
                let b = self.builder.ins().icmp(IntCC::NotEqual, raw, zero);
                return Ok((self.builder.ins().uextend(types::I64, b), false));
            }
            // Closures & `dyn Interface` boxes
            "__make_closure" if args.len() >= 2 => {
                let csym = self
                    .const_texts
                    .get(&args[0])
                    .cloned()
                    .ok_or_else(|| "__make_closure expects closure fn symbol string".to_string())?;
                let rc_mask = self.types.const_ints.get(&args[1]).copied().unwrap_or(0);
                let captures = &args[2..];
                let tv = self.builder.ins().iconst(types::I64, TAG_CLOSURE);
                let lv = self.builder.ins().iconst(types::I64, (1 + captures.len()) as i64);
                let obj = self.call_2(self.env.rt.rc_alloc, tv, lv);
                if rc_mask != 0 {
                    let mv = self.builder.ins().iconst(types::I64, rc_mask);
                    self.call_2_void(self.env.rt.rc_set_rc_mask, obj, mv);
                }
                let cfid = *self
                    .env
                    .func_ids
                    .get(&csym)
                    .ok_or_else(|| format!("missing closure fn `{}` in JIT", csym))?;
                let fref = self.env.module.declare_func_in_func(cfid, self.builder.func);
                let fptr = self.builder.ins().func_addr(types::I64, fref);
                self.call_3_void(self.env.rt.rc_set_field_raw, obj, zero, fptr);
                for (k, &cap) in captures.iter().enumerate() {
                    let bit = 1i64.checked_shl((k + 1) as u32).unwrap_or(0);
                    let cv = if (rc_mask & bit) != 0 {
                        self.emit_acquire_owned(cap, ConsumeSite::Inst(bid, ii, (k + 2) as u8))?
                    } else {
                        self.get_val(cap)?
                    };
                    let iv = self.builder.ins().iconst(types::I64, (k + 1) as i64);
                    self.call_3_void(self.env.rt.rc_set_field_raw, obj, iv, cv);
                }
                return Ok((obj, false));
            }
            "__closure_get" if args.len() == 2 => {
                let env_v = self.get_val(args[0])?;
                let idx_v = self.get_val(args[1])?;
                return Ok((self.call_2(self.env.rt.rc_get_field, env_v, idx_v), false));
            }
            "__call_closure" | "<indirect>" if !args.is_empty() => {
                let cl_v = self.get_val(args[0])?;
                let fn_ptr = self.call_2(self.env.rt.rc_get_field, cl_v, zero);
                let mut call_args = Vec::with_capacity(args.len());
                call_args.push(cl_v);
                for &a in &args[1..] {
                    call_args.push(self.get_val(a)?);
                }
                let mut sig = self.env.module.make_signature();
                for _ in 0..call_args.len() {
                    sig.params.push(AbiParam::new(types::I64));
                }
                sig.returns.push(AbiParam::new(types::I64));
                let sig_ref = self.builder.import_signature(sig);
                let call = self.builder.ins().call_indirect(sig_ref, fn_ptr, &call_args);
                let ret = self.builder.inst_results(call)[0];
                self.emit_check_host_error_abort(ret, self.types.is_val_rc(dst));
                return Ok((ret, false));
            }
            "__box_dyn" if args.len() == 3 => {
                let vsym = self
                    .const_texts
                    .get(&args[1])
                    .cloned()
                    .ok_or_else(|| "__box_dyn expects vtable symbol string".to_string())?;
                let data_is_rc = self.types.const_ints.get(&args[2]).copied().unwrap_or(0) != 0;
                let data_val = if data_is_rc {
                    self.emit_acquire_owned(args[0], ConsumeSite::Inst(bid, ii, 0))?
                } else {
                    self.get_val(args[0])?
                };
                let tv = self.builder.ins().iconst(types::I64, TAG_DYN);
                let two = self.builder.ins().iconst(types::I64, 2);
                let obj = self.call_2(self.env.rt.rc_alloc, tv, two);
                if data_is_rc {
                    let one = self.builder.ins().iconst(types::I64, 1);
                    self.call_2_void(self.env.rt.rc_set_rc_mask, obj, one);
                }
                self.call_3_void(self.env.rt.rc_set_field_raw, obj, zero, data_val);
                let did = *self
                    .env
                    .vtable_data_ids
                    .get(&vsym)
                    .ok_or_else(|| format!("missing vtable `{}` in JIT", vsym))?;
                let gv = self.env.module.declare_data_in_func(did, self.builder.func);
                let vt_ptr = self.builder.ins().symbol_value(types::I64, gv);
                let one = self.builder.ins().iconst(types::I64, 1);
                self.call_3_void(self.env.rt.rc_set_field_raw, obj, one, vt_ptr);
                return Ok((obj, false));
            }
            // Formatted print intrinsics
            "__print_int"
            | "__print_float"
            | "__print_bool"
            | "__print_text"
            | "__print_int_part"
            | "__print_float_part"
            | "__print_bool_part"
            | "__print_text_part"
                if args.len() == 1 =>
            {
                let fid = *self
                    .env
                    .func_ids
                    .get(callee)
                    .ok_or_else(|| format!("missing print builtin `{}` in JIT", callee))?;
                let av = self.get_val(args[0])?;
                return Ok((self.call_1(fid, av), false));
            }
            "len" if args.len() == 1
                && !self.env.fn_metas.contains_key("len")
                && !self.env.extern_fns.contains_key("len") =>
            {
                if let Some(MirValKind::FixedArray(meta)) = self.types.val_kinds.get(&args[0]) {
                    return Ok((self.builder.ins().iconst(types::I64, meta.len as i64), false));
                }
                let av = self.get_val(args[0])?;
                let is_bytes_slice = self
                    .types
                    .val_type_strs
                    .get(&args[0])
                    .is_some_and(|n| n == "BytesSlice");
                if is_bytes_slice
                    && let Some(&fid) = self.env.func_ids.get("slice_len")
                {
                    return Ok((self.call_1(fid, av), false));
                }
                return Ok((self.call_1(self.env.rt.rc_get_len, av), false));
            }
            "null_ptr" if args.is_empty() => return Ok((zero, false)),
            "ptr_is_null" if args.len() == 1 => {
                let pv = self.get_val(args[0])?;
                let b = self.builder.ins().icmp(IntCC::Equal, pv, zero);
                return Ok((self.builder.ins().uextend(types::I64, b), false));
            }
            "ptr_of" | "mut_ptr_of" if args.len() == 1 => {
                let av = self.get_val(args[0])?;
                let is_buf = matches!(
                    self.types.val_kinds.get(&args[0]),
                    Some(
                        MirValKind::Bytes
                            | MirValKind::Text
                            | MirValKind::FixedArray(_)
                            | MirValKind::Record {
                                is_c_struct: true,
                                ..
                            }
                    )
                );
                if is_buf {
                    if callee == "mut_ptr_of"
                        && let Some(sname) = self.types.load_local_names.get(&args[0]).cloned()
                    {
                        let uniq = self.emit_ensure_unique_cstruct_or_stack(av);
                        self.emit_store_slot_raw(&sname, uniq);
                        return Ok((self.call_1(self.env.rt.cstruct_data_ptr, uniq), false));
                    }
                    return Ok((self.call_1(self.env.rt.cstruct_data_ptr, av), false));
                }
                let ss = self.builder.create_sized_stack_slot(StackSlotData::new(
                    StackSlotKind::ExplicitSlot,
                    8,
                    3,
                ));
                self.builder.ins().stack_store(av, ss, 0);
                return Ok((self.builder.ins().stack_addr(types::I64, ss, 0), false));
            }
            "__ptr_add" if args.len() == 3 => {
                let p = self.get_val(args[0])?;
                let n = self.get_val(args[1])?;
                let sz = self.get_val(args[2])?;
                let off = self.builder.ins().imul(n, sz);
                return Ok((self.builder.ins().iadd(p, off), false));
            }
            "ptr_read" | "volatile_read" if args.len() == 1 => {
                let pv = self.get_val(args[0])?;
                let elem_ty = self.pointee_type_expr_of(args[0]);
                return Ok((
                    self.emit_c_mem_load_ptr(pv, 0, &elem_ty, callee == "volatile_read"),
                    false,
                ));
            }
            "ptr_write" | "volatile_write" if args.len() == 2 => {
                let pv = self.get_val(args[0])?;
                let vv = self.get_val(args[1])?;
                let elem_ty = self.pointee_type_expr_of(args[0]);
                self.emit_c_mem_store_ptr(pv, 0, vv, &elem_ty, callee == "volatile_write");
                return Ok((zero, false));
            }
            "c_call_ptr" | "c_call_ptr_pair" if !args.is_empty() => {
                let fp = self.get_val(args[0])?;
                let mut call_args = Vec::with_capacity(args.len() - 1);
                for &a in &args[1..] {
                    call_args.push(self.get_val(a)?);
                }
                let mut sig = self.env.module.make_signature();
                for _ in 0..call_args.len() {
                    sig.params.push(AbiParam::new(types::I64));
                }
                sig.returns.push(AbiParam::new(types::I64));
                if callee == "c_call_ptr_pair" {
                    sig.returns.push(AbiParam::new(types::I64));
                }
                let sig_ref = self.builder.import_signature(sig);
                let call = self.builder.ins().call_indirect(sig_ref, fp, &call_args);
                let results = self.builder.inst_results(call).to_vec();
                if callee == "c_call_ptr" {
                    return Ok((results[0], false));
                }
                let tv = self.builder.ins().iconst(types::I64, TAG_TUPLE);
                let two = self.builder.ins().iconst(types::I64, 2);
                let tup = self.call_2(self.env.rt.rc_alloc, tv, two);
                let one = self.builder.ins().iconst(types::I64, 1);
                self.call_3_void(self.env.rt.rc_set_field_raw, tup, zero, results[0]);
                self.call_3_void(self.env.rt.rc_set_field_raw, tup, one, results[1]);
                return Ok((tup, false));
            }
            // Raw atomics & fences
            "atomic_fence" if args.len() == 1 => {
                let ord = self.get_val(args[0])?;
                let _ = self.call_1(self.env.rt.raw_atomic_fence, ord);
                return Ok((zero, false));
            }
            "asm_memory_barrier" if args.is_empty() => {
                let seq = self.builder.ins().iconst(types::I64, 4);
                let _ = self.call_1(self.env.rt.raw_atomic_fence, seq);
                return Ok((zero, false));
            }
            "raw_asm" if args.len() == 1 => {
                let seq = self.builder.ins().iconst(types::I64, 4);
                let _ = self.call_1(self.env.rt.raw_atomic_fence, seq);
                return Ok((zero, false));
            }
            "atomic_load_raw" if args.len() == 2 => {
                let p = self.get_val(args[0])?;
                let ord = self.get_val(args[1])?;
                return Ok((self.call_2(self.env.rt.raw_atomic_load, p, ord), false));
            }
            "atomic_store_raw" if args.len() == 3 => {
                let p = self.get_val(args[0])?;
                let v = self.get_val(args[1])?;
                let ord = self.get_val(args[2])?;
                let _ = self.call_3(self.env.rt.raw_atomic_store, p, v, ord);
                return Ok((zero, false));
            }
            "atomic_xchg_raw" | "atomic_fetch_add_raw" | "atomic_fetch_sub_raw"
                if args.len() == 3 =>
            {
                let p = self.get_val(args[0])?;
                let v = self.get_val(args[1])?;
                let ord = self.get_val(args[2])?;
                let fid = match callee {
                    "atomic_xchg_raw" => self.env.rt.raw_atomic_xchg,
                    "atomic_fetch_add_raw" => self.env.rt.raw_atomic_fetch_add,
                    _ => self.env.rt.raw_atomic_fetch_sub,
                };
                return Ok((self.call_3(fid, p, v, ord), false));
            }
            "atomic_cas_raw" | "atomic_cas_val_raw" if args.len() == 5 => {
                let p = self.get_val(args[0])?;
                let exp = self.get_val(args[1])?;
                let des = self.get_val(args[2])?;
                let s_ord = self.get_val(args[3])?;
                let f_ord = self.get_val(args[4])?;
                let fid = if callee == "atomic_cas_raw" {
                    self.env.rt.raw_atomic_cas
                } else {
                    self.env.rt.raw_atomic_cas_val
                };
                return Ok((self.call_5(fid, p, exp, des, s_ord, f_ord), false));
            }
            // Math & bit manipulation intrinsics
            "math_sqrt" if args.len() == 1 => {
                let v = self.get_val(args[0])?;
                if matches!(
                    self.types.val_kinds.get(&args[0]),
                    Some(MirValKind::Scalar(MirType::Float32))
                ) {
                    let t = self.builder.ins().ireduce(types::I32, v);
                    let f = self.builder.ins().bitcast(types::F32, MemFlags::new(), t);
                    let s = self.builder.ins().sqrt(f);
                    let b = self.builder.ins().bitcast(types::I32, MemFlags::new(), s);
                    return Ok((self.builder.ins().uextend(types::I64, b), false));
                }
                let d = self.builder.ins().bitcast(types::F64, MemFlags::new(), v);
                let s = self.builder.ins().sqrt(d);
                return Ok((self.builder.ins().bitcast(types::I64, MemFlags::new(), s), false));
            }
            "f32_from_bits" | "f32_to_bits" if args.len() == 1 => {
                let v = self.get_val(args[0])?;
                let mask = self.builder.ins().iconst(types::I64, 0xFFFF_FFFF);
                return Ok((self.builder.ins().band(v, mask), false));
            }
            "f64_from_bits" | "f64_to_bits" if args.len() == 1 => {
                return Ok((self.get_val(args[0])?, false));
            }
            "clz" | "ctz" | "popcnt" | "bswap16" | "bswap32" | "bswap64" if args.len() == 1 => {
                let v = self.get_val(args[0])?;
                let res = match callee {
                    "clz" => self.builder.ins().clz(v),
                    "ctz" => self.builder.ins().ctz(v),
                    "popcnt" => self.builder.ins().popcnt(v),
                    "bswap16" => {
                        let t = self.builder.ins().ireduce(types::I16, v);
                        let b = self.builder.ins().bswap(t);
                        self.builder.ins().uextend(types::I64, b)
                    }
                    "bswap32" => {
                        let t = self.builder.ins().ireduce(types::I32, v);
                        let b = self.builder.ins().bswap(t);
                        self.builder.ins().uextend(types::I64, b)
                    }
                    _ => self.builder.ins().bswap(v),
                };
                return Ok((res, false));
            }
            "rotl64" | "rotr64" if args.len() == 2 => {
                let x = self.get_val(args[0])?;
                let n = self.get_val(args[1])?;
                let res = if callee == "rotl64" {
                    self.builder.ins().rotl(x, n)
                } else {
                    self.builder.ins().rotr(x, n)
                };
                return Ok((res, false));
            }
            "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "saturating_add"
            | "saturating_sub" | "saturating_mul"
                if args.len() == 2 =>
            {
                return Ok((self.emit_wrapping_or_sat_binop(dst, callee, args[0], args[1])?, false));
            }
            // Collections & Perceus primitives
            "push" | "list_push" if args.len() == 2 => {
                let xs = self.emit_acquire_owned(args[0], ConsumeSite::Inst(bid, ii, 0))?;
                let elem_rc = self
                    .types
                    .val_kinds
                    .get(&args[0])
                    .is_some_and(MirValKind::list_elem_is_rc)
                    || self.types.is_val_rc(args[1]);
                let ev = if elem_rc {
                    let mv = self.builder.ins().iconst(types::I64, RC_MASK_ALL as i64);
                    self.call_2_void(self.env.rt.rc_set_rc_mask, xs, mv);
                    self.emit_acquire_owned(args[1], ConsumeSite::Inst(bid, ii, 1))?
                } else {
                    self.get_val(args[1])?
                };
                return Ok((self.call_2(self.env.rt.list_push, xs, ev), false));
            }
            "list_filled" if args.len() == 2 => {
                if let Some(MirValKind::FixedArray(meta)) = self.types.val_kinds.get(&dst).cloned() {
                    let (ss, obj, stride, data_off, _) = self.emit_stack_array_slot(&meta);
                    let dp = self.builder.ins().stack_addr(types::I64, ss, data_off);
                    let elem_ty = parse_simple_type_expr(&meta.elem_ty_name);
                    let iv = self.get_val(args[1])?;
                    if meta.len <= 16 {
                        for k in 0..meta.len {
                            self.emit_c_mem_store_ptr(dp, (k * stride) as i32, iv, &elem_ty, false);
                        }
                    } else {
                        let loop_b = self.builder.create_block();
                        let done_b = self.builder.create_block();
                        let idx_var = self.builder.declare_var(types::I64);
                        self.builder.def_var(idx_var, zero);
                        self.builder.ins().jump(loop_b, &[]);
                        self.builder.switch_to_block(loop_b);
                        let cur = self.builder.use_var(idx_var);
                        let sv = self.builder.ins().iconst(types::I64, stride as i64);
                        let boff = self.builder.ins().imul(cur, sv);
                        let ep = self.builder.ins().iadd(dp, boff);
                        self.emit_c_mem_store_ptr(ep, 0, iv, &elem_ty, false);
                        let nxt = self.builder.ins().iadd_imm(cur, 1);
                        self.builder.def_var(idx_var, nxt);
                        let lim = self.builder.ins().iconst(types::I64, meta.len as i64);
                        let more = self.builder.ins().icmp(IntCC::UnsignedLessThan, nxt, lim);
                        self.builder.ins().brif(more, loop_b, &[], done_b, &[]);
                        self.builder.switch_to_block(done_b);
                    }
                    return Ok((obj, false));
                }
                let count = self.get_val(args[0])?;
                let init_v = self.get_val(args[1])?;
                let elem_rc = match self.types.val_kinds.get(&dst) {
                    Some(MirValKind::List { flat, .. }) => flat.is_rc_ptr(),
                    _ => self.types.is_val_rc(args[1]),
                };
                let flag = self.builder.ins().iconst(types::I64, if elem_rc { 1 } else { 0 });
                return Ok((self.call_3(self.env.rt.list_filled, count, init_v, flag), false));
            }
            "list_pop_shrink" if args.len() == 1 => {
                let xs = self.emit_acquire_owned(args[0], ConsumeSite::Inst(bid, ii, 0))?;
                return Ok((self.call_1(self.env.rt.list_pop_shrink, xs), false));
            }
            "__rc_tag" if args.len() == 1 => {
                let v = self.get_val(args[0])?;
                return Ok((self.call_1(self.env.rt.rc_get_tag, v), false));
            }
            "panic" if args.len() == 1 => {
                let msg = self.get_val(args[0])?;
                let file_s = self.env.source_file_for_span(self.f.span);
                let fptr = self.env.intern_cstr_ptr(&file_s);
                let fv = self.builder.ins().iconst(types::I64, fptr);
                let line = self.val_line(dst);
                let lv = self.builder.ins().iconst(types::I64, line);
                let ret = self.call_3(self.env.rt.rt_panic, msg, fv, lv);
                self.emit_check_host_error_abort(ret, false);
                return Ok((ret, false));
            }
            "yield_val" if args.len() == 1 => {
                let v = self.get_val(args[0])?;
                return Ok((self.call_1(self.env.rt.async_yield_create, v), false));
            }
            "block_on" if args.len() == 1 => {
                let fut = self.emit_acquire_owned(args[0], ConsumeSite::Inst(bid, ii, 0))?;
                let ret = self.call_1(self.env.rt.async_block_on, fut);
                self.emit_check_host_error_abort(ret, self.types.is_val_rc(dst));
                return Ok((ret, false));
            }
            "async_task" if args.len() == 1 => {
                let fut = self.emit_acquire_owned(args[0], ConsumeSite::Inst(bid, ii, 0))?;
                return Ok((fut, false));
            }
            "future_poll" if args.len() == 1 => {
                let fut = self.get_val(args[0])?;
                let rdy = self.call_1(self.env.rt.async_poll_frame, fut);
                let b = self.builder.ins().icmp(IntCC::NotEqual, rdy, zero);
                let out = self.builder.ins().uextend(types::I64, b);
                self.emit_check_host_error_abort(out, false);
                return Ok((out, false));
            }
            "future_result" if args.len() == 1 => {
                let fut = self.get_val(args[0])?;
                return Ok((self.call_1(self.env.rt.async_take_result, fut), false));
            }
            "future_wait_hint" if args.len() == 1 => {
                let fut = self.get_val(args[0])?;
                return Ok((self.call_1(self.env.rt.async_wait_hint, fut), false));
            }
            "rc_freeze_immortal" if args.len() == 1 => {
                let av = self.get_val(args[0])?;
                if self.types.is_val_rc(args[0]) || self.types.is_val_rc(dst) {
                    return Ok((self.call_1(self.env.rt.rc_freeze_immortal, av), false));
                }
                return Ok((av, false));
            }
            "rc_is_immortal" if args.len() == 1 => {
                let av = self.get_val(args[0])?;
                if self.types.is_val_rc(args[0]) {
                    let raw = self.call_1(self.env.rt.rc_is_immortal, av);
                    let b = self.builder.ins().icmp(IntCC::NotEqual, raw, zero);
                    return Ok((self.builder.ins().uextend(types::I64, b), false));
                }
                return Ok((zero, false));
            }
            _ => {}
        }

        // 4. `extern "C"` declarations (full AAPCS64/SysV/Win64 struct & scalar ABI)
        if let Some(ef) = self.env.extern_fns.get(callee).cloned() {
            let fid = *self
                .env
                .extern_func_ids
                .get(callee)
                .ok_or_else(|| format!("missing extern fn id for `{}` in JIT", callee))?;
            return Ok((self.emit_extern_c_call(&ef, fid, args)?, false));
        }

        // 5. Consuming COW builtins registered in `func_ids` (via `CORE_SYSCALLS`)
        if taut_mir::rc_analysis::is_consuming_cow_builtin(callee)
            && !args.is_empty()
            && let Some(&fid) = self.env.func_ids.get(callee)
        {
            let mut cargs = Vec::with_capacity(args.len());
            cargs.push(self.emit_acquire_owned(args[0], ConsumeSite::Inst(bid, ii, 0))?);
            for &a in &args[1..] {
                cargs.push(self.get_val(a)?);
            }
            let fref = self.env.module.declare_func_in_func(fid, self.builder.func);
            let call = self.builder.ins().call(fref, &cargs);
            let ret = self.builder.inst_results(call)[0];
            return Ok((ret, false));
        }

        // 6. Standard `CORE_SYSCALLS` or direct user Taut function
        if let Some(meta) = self.env.fn_metas.get(callee).cloned() {
            let fid = *self
                .env
                .func_ids
                .get(callee)
                .ok_or_else(|| format!("missing JIT FuncId for `{}`", callee))?;
            return Ok((self.emit_direct_taut_call(dst, fid, &meta, args)?, false));
        }
        if let Some(&fid) = self.env.func_ids.get(callee) {
            let mut cargs = Vec::with_capacity(args.len());
            for &a in args {
                cargs.push(self.get_val(a)?);
            }
            let fref = self.env.module.declare_func_in_func(fid, self.builder.func);
            let call = self.builder.ins().call(fref, &cargs);
            let ret = self.builder.inst_results(call)[0];
            if matches!(
                callee,
                "tg_host_unsupported"
                    | "thread_join"
                    | "task_join"
                    | "chan_recv"
                    | "mutex_lock"
                    | "thread_sleep_ms"
                    | "task_yield"
            ) {
                self.emit_check_host_error_abort(ret, self.types.is_val_rc(dst));
            }
            return Ok((ret, false));
        }

        Err(format!(
            "unknown MIR call target `{}` in JIT function `{}`",
            callee, self.f.name
        ))
    }

    fn emit_direct_taut_call(
        &mut self,
        dst: MirVal,
        fid: FuncId,
        meta: &FnMeta,
        args: &[MirVal],
    ) -> Result<Value, String> {
        let wbs = self
            .mfn
            .call_inout_writebacks
            .get(&dst)
            .cloned()
            .unwrap_or_default();
        let wb_by_idx: BTreeMap<usize, String> = wbs.into_iter().collect();

        let mut call_args = Vec::with_capacity(args.len());
        let mut temp_writebacks: Vec<(String, StackSlot)> = Vec::new();
        for (idx, &a) in args.iter().enumerate() {
            let is_inout = meta.params_inout.get(idx).copied().unwrap_or(false);
            if is_inout {
                let ss = self.builder.create_sized_stack_slot(StackSlotData::new(
                    StackSlotKind::ExplicitSlot,
                    8,
                    3,
                ));
                if let Some(sname) = wb_by_idx.get(&idx) {
                    let cur = self.emit_load_slot_current(sname)?;
                    self.builder.ins().stack_store(cur, ss, 0);
                    temp_writebacks.push((sname.clone(), ss));
                } else {
                    let av = self.get_val(a)?;
                    self.builder.ins().stack_store(av, ss, 0);
                }
                call_args.push(self.builder.ins().stack_addr(types::I64, ss, 0));
            } else {
                call_args.push(self.get_val(a)?);
            }
        }

        let fref = self.env.module.declare_func_in_func(fid, self.builder.func);
        let call = self.builder.ins().call(fref, &call_args);
        let ret = self.builder.inst_results(call)[0];

        // Write back `inout` slots BEFORE checking host error so unwind cleanup drops current handles.
        for (sname, ss) in temp_writebacks {
            let updated = self.builder.ins().stack_load(types::I64, ss, 0);
            self.emit_store_slot_raw(&sname, updated);
        }
        self.emit_check_host_error_abort(ret, meta.returns_rc);
        Ok(ret)
    }

    pub(super) fn pointee_type_expr_of(&self, ptr_val: MirVal) -> TypeExpr {
        if let Some(ts) = self.types.val_type_strs.get(&ptr_val) {
            let res = resolve_type_name_str(ts, self.env.alias_bases);
            if let Some(inner) = res
                .strip_prefix("Ptr[")
                .or_else(|| res.strip_prefix("MutPtr["))
                .and_then(|s| s.strip_suffix(']'))
            {
                return parse_simple_type_expr(inner.trim());
            }
        }
        named_ty("Int")
    }
}
