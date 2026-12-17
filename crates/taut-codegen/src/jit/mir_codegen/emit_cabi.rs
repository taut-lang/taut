//! `extern "C"` Struct/Scalar ABI, `dyn Trait` Method Dispatch, Wrapping/Saturating
//! Ops, and Rodata Array Indexing for Single-Source `taut-mir` -> Cranelift JIT Codegen.

use super::super::*;
use super::compile::c_abi_scalar_to_clif;
use super::types::MirValKind;
use super::MirJitEmitter;
use std::collections::BTreeMap;
use taut_lower::layout::{CAbiArch, CAbiStructClass, c_struct_layout_of_ty, classify_c_struct_abi};
use taut_mir::MirVal;

impl<'a, 'b, 'e> MirJitEmitter<'a, 'b, 'e> {
    pub(super) fn emit_extern_c_call(
        &mut self,
        ef: &ExternFnDecl,
        fid: FuncId,
        args: &[MirVal],
    ) -> Result<Value, String> {
        let host_c_abi = CAbiArch::host();
        let ret_cstruct = ef.ret_ty.as_ref().and_then(|rt| {
            c_struct_layout_of_ty(rt, self.env.alias_bases, self.env.records)
        });
        let ret_abi = ret_cstruct.as_ref().map(|lay| {
            classify_c_struct_abi(host_c_abi, lay, self.env.alias_bases, self.env.records)
        });

        let mut c_args = Vec::with_capacity(args.len() + 2);
        let mut sret_obj: Option<Value> = None;
        if let (Some(rlay), Some(CAbiStructClass::Indirect { .. })) = (&ret_cstruct, &ret_abi) {
            let out_obj = self.call_cstruct_alloc(rlay.size.max(1), rlay.align);
            let out_ptr = self.call_1(self.env.rt.cstruct_data_ptr, out_obj);
            c_args.push(out_ptr);
            sret_obj = Some(out_obj);
        }

        for (i, &a) in args.iter().enumerate() {
            let raw = self.get_val(a)?;
            let pty = ef.params.get(i).map(|p| &p.ty);
            if let Some(pt) = pty {
                if let Some(play) =
                    c_struct_layout_of_ty(pt, self.env.alias_bases, self.env.records)
                {
                    let src_ptr = self.call_1(self.env.rt.cstruct_data_ptr, raw);
                    let sz = play.size.max(1);
                    let padded = ((sz + 7) & !7).max(16) as u32;
                    let align_shift = play.align.max(8).trailing_zeros() as u8;
                    let slot = self.builder.create_sized_stack_slot(StackSlotData::new(
                        StackSlotKind::ExplicitSlot,
                        padded,
                        align_shift,
                    ));
                    let slot_addr = self.builder.ins().stack_addr(types::I64, slot, 0);
                    let zero64 = self.builder.ins().iconst(types::I64, 0);
                    let mut zoff = 0i32;
                    while (zoff as u32) < padded {
                        self.builder.ins().stack_store(zero64, slot, zoff);
                        zoff += 8;
                    }
                    let sz_v = self.builder.ins().iconst(types::I64, sz as i64);
                    let _ = self.call_3(self.env.rt.raw_memcpy, slot_addr, src_ptr, sz_v);
                    match classify_c_struct_abi(
                        host_c_abi,
                        &play,
                        self.env.alias_bases,
                        self.env.records,
                    ) {
                        CAbiStructClass::Direct { elem, count, .. } => {
                            let cty = c_abi_scalar_to_clif(elem);
                            let mut off = 0i32;
                            for _ in 0..count {
                                let v = self.builder.ins().stack_load(cty, slot, off);
                                c_args.push(v);
                                off += cty.bytes() as i32;
                            }
                        }
                        CAbiStructClass::Pair { eb0, eb1 } => {
                            let v0 = self.builder.ins().stack_load(c_abi_scalar_to_clif(eb0), slot, 0);
                            let v1 = self.builder.ins().stack_load(c_abi_scalar_to_clif(eb1), slot, 8);
                            c_args.push(v0);
                            c_args.push(v1);
                        }
                        CAbiStructClass::Indirect { .. } => {
                            c_args.push(slot_addr);
                        }
                    }
                    continue;
                }
                let pb = resolve_alias_ty(pt, self.env.alias_bases);
                let cval = match scalar_kind_of_ty(&pb, self.env.alias_bases) {
                    Some(ScalarKind::I8 | ScalarKind::U8) => self.builder.ins().ireduce(types::I8, raw),
                    Some(ScalarKind::I16 | ScalarKind::U16 | ScalarKind::F16 | ScalarKind::BF16) => {
                        self.builder.ins().ireduce(types::I16, raw)
                    }
                    Some(ScalarKind::I32 | ScalarKind::U32) => {
                        self.builder.ins().ireduce(types::I32, raw)
                    }
                    Some(ScalarKind::F32) => {
                        let i32v = self.builder.ins().ireduce(types::I32, raw);
                        self.builder.ins().bitcast(types::F32, MemFlags::new(), i32v)
                    }
                    Some(ScalarKind::F64) => {
                        self.builder.ins().bitcast(types::F64, MemFlags::new(), raw)
                    }
                    _ if matches!(&pb, TypeExpr::Named { name, .. } if name == "Bool") => {
                        self.builder.ins().ireduce(types::I8, raw)
                    }
                    _ => raw,
                };
                c_args.push(cval);
            } else {
                c_args.push(raw);
            }
        }

        let callee = self.env.module.declare_func_in_func(fid, self.builder.func);
        let call = self.builder.ins().call(callee, &c_args);
        let results = self.builder.inst_results(call).to_vec();

        if let Some(out_obj) = sret_obj {
            return Ok(out_obj);
        }
        if let (Some(rlay), Some(ret_class @ (CAbiStructClass::Direct { .. } | CAbiStructClass::Pair { .. }))) =
            (&ret_cstruct, &ret_abi)
        {
            let sz = rlay.size.max(1);
            let padded = ((sz + 7) & !7).max(16) as u32;
            let align_shift = rlay.align.max(8).trailing_zeros() as u8;
            let slot = self.builder.create_sized_stack_slot(StackSlotData::new(
                StackSlotKind::ExplicitSlot,
                padded,
                align_shift,
            ));
            match ret_class {
                CAbiStructClass::Direct { elem, count, .. } => {
                    let cty = c_abi_scalar_to_clif(*elem);
                    let mut off = 0i32;
                    for idx in 0..*count {
                        if let Some(&rv) = results.get(idx) {
                            self.builder.ins().stack_store(rv, slot, off);
                        }
                        off += cty.bytes() as i32;
                    }
                }
                CAbiStructClass::Pair { .. } => {
                    if let Some(&rv0) = results.first() {
                        self.builder.ins().stack_store(rv0, slot, 0);
                    }
                    if let Some(&rv1) = results.get(1) {
                        self.builder.ins().stack_store(rv1, slot, 8);
                    }
                }
                CAbiStructClass::Indirect { .. } => unreachable!(),
            }
            let sz_v = self.builder.ins().iconst(types::I64, sz as i64);
            let out_obj = self.call_cstruct_alloc(sz, rlay.align);
            let dst_ptr = self.call_1(self.env.rt.cstruct_data_ptr, out_obj);
            let slot_addr = self.builder.ins().stack_addr(types::I64, slot, 0);
            let _ = self.call_3(self.env.rt.raw_memcpy, dst_ptr, slot_addr, sz_v);
            return Ok(out_obj);
        }

        if let (Some(&rval), Some(rt)) = (results.first(), &ef.ret_ty) {
            let rb = resolve_alias_ty(rt, self.env.alias_bases);
            let out = match scalar_kind_of_ty(&rb, self.env.alias_bases) {
                Some(ScalarKind::I8 | ScalarKind::I16 | ScalarKind::I32) => {
                    self.builder.ins().sextend(types::I64, rval)
                }
                Some(
                    ScalarKind::U8
                    | ScalarKind::U16
                    | ScalarKind::U32
                    | ScalarKind::F16
                    | ScalarKind::BF16,
                ) => self.builder.ins().uextend(types::I64, rval),
                Some(ScalarKind::F32) => {
                    let i32v = self.builder.ins().bitcast(types::I32, MemFlags::new(), rval);
                    self.builder.ins().uextend(types::I64, i32v)
                }
                Some(ScalarKind::F64) => {
                    self.builder.ins().bitcast(types::I64, MemFlags::new(), rval)
                }
                _ if matches!(&rb, TypeExpr::Named { name, .. } if name == "Bool") => {
                    self.builder.ins().uextend(types::I64, rval)
                }
                _ => rval,
            };
            Ok(out)
        } else {
            Ok(self.builder.ins().iconst(types::I64, 0))
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn emit_method_call(
        &mut self,
        bid: u32,
        ii: usize,
        dst: MirVal,
        receiver: MirVal,
        method: &str,
        args: &[MirVal],
        inout_slot: Option<&str>,
        inout_field: Option<(&str, &str)>,
    ) -> Result<Value, String> {
        // 1. Dynamic interface dispatch (`dyn Interface`)
        let iface_opt = match self.types.val_kinds.get(&receiver) {
            Some(MirValKind::DynBox { iface }) if !iface.is_empty() => Some(iface.clone()),
            _ => self.types.val_type_strs.get(&receiver).and_then(|ts| {
                let r = super::types::resolve_type_name_str(ts, self.env.alias_bases);
                r.strip_prefix("dyn ").map(|s| s.trim().to_string())
            }),
        };
        let dm_opt = iface_opt
            .as_deref()
            .and_then(|iface| self.env.dyn_interfaces.get(iface))
            .and_then(|di| di.methods.iter().find(|m| m.name == method))
            .cloned()
            .or_else(|| {
                let mut found = None;
                for di in self.env.dyn_interfaces.values() {
                    if let Some(m) = di.methods.iter().find(|m| m.name == method) {
                        if found.is_some() {
                            return None;
                        }
                        found = Some(m.clone());
                    }
                }
                found
            });
        if let Some(dm) = dm_opt {
            return self.emit_dyn_method_call(dst, receiver, &dm, args, inout_slot, inout_field);
        }

        // 2. Primitive wrapping / saturating / rotate / bit-manipulation methods
        if args.len() == 1
            && matches!(
                method,
                "wrapping_add"
                    | "wrapping_sub"
                    | "wrapping_mul"
                    | "saturating_add"
                    | "saturating_sub"
                    | "saturating_mul"
            )
        {
            return self.emit_wrapping_or_sat_binop(dst, method, receiver, args[0]);
        }
        if args.len() == 1 && matches!(method, "rotl" | "rotr") {
            let x = self.get_val(receiver)?;
            let n = self.get_val(args[0])?;
            return Ok(if method == "rotl" {
                self.builder.ins().rotl(x, n)
            } else {
                self.builder.ins().rotr(x, n)
            });
        }

        // 2b. Builtin container / Text / Bytes method fallbacks (DEF-150)
        let recv_kind = self.types.val_kinds.get(&receiver).cloned();
        if args.is_empty()
            && method == "len"
            && matches!(
                recv_kind,
                Some(
                    MirValKind::Text
                        | MirValKind::Bytes
                        | MirValKind::List { .. }
                        | MirValKind::FixedArray(_)
                )
            )
        {
            let (v, _) = self.emit_call(bid, ii, dst, "len", &[receiver])?;
            return Ok(v);
        }
        if args.is_empty()
            && method == "is_empty"
            && matches!(
                recv_kind,
                Some(
                    MirValKind::Text
                        | MirValKind::Bytes
                        | MirValKind::List { .. }
                        | MirValKind::FixedArray(_)
                )
            )
        {
            let (len_v, _) = self.emit_call(bid, ii, dst, "len", &[receiver])?;
            let zero = self.builder.ins().iconst(types::I64, 0);
            let b = self.builder.ins().icmp(IntCC::Equal, len_v, zero);
            return Ok(self.builder.ins().uextend(types::I64, b));
        }
        if matches!(recv_kind, Some(MirValKind::Text)) {
            if method == "byte_at" && args.len() == 1 {
                let (v, _) = self.emit_call(bid, ii, dst, "byte_at", &[receiver, args[0]])?;
                return Ok(v);
            }
            if method == "to_bytes" && args.is_empty() {
                let (v, _) = self.emit_call(bid, ii, dst, "text_to_bytes", &[receiver])?;
                return Ok(v);
            }
        }
        if matches!(recv_kind, Some(MirValKind::Bytes)) {
            if method == "get" && args.len() == 1 {
                let (v, _) = self.emit_call(bid, ii, dst, "bytes_get", &[receiver, args[0]])?;
                return Ok(v);
            }
            if method == "to_text" && args.is_empty() {
                let (v, _) = self.emit_call(bid, ii, dst, "bytes_to_text", &[receiver])?;
                return Ok(v);
            }
        }

        // 3. Fallback: mangled inherent method `__m__<Type>__<method>`
        let recv_type_name = match self.types.val_kinds.get(&receiver) {
            Some(MirValKind::Record { name, .. }) | Some(MirValKind::Enum { name }) => {
                Some(name.clone())
            }
            Some(MirValKind::Text) => Some("Text".to_string()),
            Some(MirValKind::Bytes) => Some("Bytes".to_string()),
            _ => self.types.val_type_strs.get(&receiver).cloned(),
        };
        if let Some(tn) = recv_type_name {
            let mangled = format!("__m__{}__{}", tn, method);
            if self.env.fn_metas.contains_key(&mangled) {
                let mut all_args = Vec::with_capacity(1 + args.len());
                all_args.push(receiver);
                all_args.extend_from_slice(args);
                let (v, _) = self.emit_call(bid, ii, dst, &mangled, &all_args)?;
                return Ok(v);
            }
        }
        Err(format!(
            "unresolved MIR MethodCall `.{}` (recv={:?}) in JIT function `{}`",
            method,
            self.types.val_kinds.get(&receiver),
            self.f.name
        ))
    }

    fn emit_dyn_method_call(
        &mut self,
        dst: MirVal,
        receiver: MirVal,
        dm: &DynMethodLayout,
        args: &[MirVal],
        inout_slot: Option<&str>,
        inout_field: Option<(&str, &str)>,
    ) -> Result<Value, String> {
        let zero = self.builder.ins().iconst(types::I64, 0);
        let one = self.builder.ins().iconst(types::I64, 1);
        let mut d_val = self.get_val(receiver)?;
        let mut call_args = Vec::with_capacity(1 + args.len());
        let mut inout_dyn_slot: Option<(Value, StackSlot)> = None;
        let mut temp_dyn_drop: Option<Value> = None;

        if dm.is_inout_self {
            let eff_inout_slot: Option<String> = inout_slot
                .map(str::to_string)
                .or_else(|| self.types.load_local_names.get(&receiver).cloned());
            let moved_from_slot = eff_inout_slot.as_deref().is_some_and(|sn| {
                self.rc
                    .slot_ownership
                    .get(sn)
                    .is_some_and(|o| o.is_owned_rc_cell())
            });
            let d_in = if moved_from_slot {
                let sn = eff_inout_slot.as_deref().unwrap();
                self.emit_store_slot_raw(sn, zero);
                d_val
            } else {
                self.call_1(self.env.rt.rc_inc, d_val)
            };
            let d_uniq = self.call_1(self.env.rt.rc_ensure_unique, d_in);
            if let Some(ref sname) = eff_inout_slot {
                self.emit_store_slot_raw(sname, d_uniq);
            } else if let Some((sname, fname)) = inout_field {
                let outer = self.emit_load_slot_current(sname)?;
                let outer_inc = self.call_1(self.env.rt.rc_inc, outer);
                let outer_u = self.call_1(self.env.rt.rc_ensure_unique, outer_inc);
                self.emit_store_rc_into_slot(sname, outer_u);
                if let Some(&fidx) = self.env.field_to_idx.get(fname) {
                    let iv = self.builder.ins().iconst(types::I64, fidx as i64);
                    let old_f = self.call_2(self.env.rt.rc_get_field, outer_u, iv);
                    self.call_3_void(self.env.rt.rc_set_field_raw, outer_u, iv, d_uniq);
                    self.call_1_void(self.env.rt.rc_dec, old_f);
                } else {
                    temp_dyn_drop = Some(d_uniq);
                }
            } else {
                temp_dyn_drop = Some(d_uniq);
            }
            d_val = d_uniq;
            let data_val = self.call_2(self.env.rt.rc_get_field, d_val, zero);
            let ss = self.builder.create_sized_stack_slot(StackSlotData::new(
                StackSlotKind::ExplicitSlot,
                8,
                3,
            ));
            self.builder.ins().stack_store(data_val, ss, 0);
            call_args.push(self.builder.ins().stack_addr(types::I64, ss, 0));
            inout_dyn_slot = Some((d_uniq, ss));
        } else {
            let data_val = self.call_2(self.env.rt.rc_get_field, d_val, zero);
            call_args.push(data_val);
        }

        let wbs = self
            .mfn
            .call_inout_writebacks
            .get(&dst)
            .cloned()
            .unwrap_or_default();
        let wb_by_pidx: BTreeMap<usize, String> = wbs.into_iter().collect();
        let mut temp_writebacks: Vec<(String, StackSlot)> = Vec::new();
        for (idx, &a) in args.iter().enumerate() {
            let is_inout = dm.params_inout.get(idx).copied().unwrap_or(false);
            if is_inout {
                let ss = self.builder.create_sized_stack_slot(StackSlotData::new(
                    StackSlotKind::ExplicitSlot,
                    8,
                    3,
                ));
                if let Some(sname) = wb_by_pidx.get(&(idx + 1)) {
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

        let vt_ptr = self.call_2(self.env.rt.rc_get_field, d_val, one);
        let fn_ptr = self.builder.ins().load(
            types::I64,
            MemFlags::new(),
            vt_ptr,
            (dm.slot_idx * 8) as i32,
        );
        let mut sig = self.env.module.make_signature();
        for _ in 0..call_args.len() {
            sig.params.push(AbiParam::new(types::I64));
        }
        sig.returns.push(AbiParam::new(types::I64));
        let sig_ref = self.builder.import_signature(sig);
        let call = self.builder.ins().call_indirect(sig_ref, fn_ptr, &call_args);
        let ret = self.builder.inst_results(call)[0];

        if let Some((d_uniq, ss)) = inout_dyn_slot {
            let updated = self.builder.ins().stack_load(types::I64, ss, 0);
            self.call_3_void(self.env.rt.rc_set_field_raw, d_uniq, zero, updated);
        }
        if let Some(td) = temp_dyn_drop {
            self.call_1_void(self.env.rt.rc_dec, td);
        }
        for (sname, ss) in temp_writebacks {
            let updated = self.builder.ins().stack_load(types::I64, ss, 0);
            self.emit_store_slot_raw(&sname, updated);
        }
        self.emit_check_host_error_abort(ret, dm.returns_rc);
        Ok(ret)
    }

    pub(super) fn emit_wrapping_or_sat_binop(
        &mut self,
        dst: MirVal,
        op: &str,
        lhs: MirVal,
        rhs: MirVal,
    ) -> Result<Value, String> {
        let a = self.get_val(lhs)?;
        let b = self.get_val(rhs)?;
        let width = self
            .mfn
            .val_int_widths
            .get(&dst)
            .copied()
            .or_else(|| self.mfn.val_int_widths.get(&lhs).copied())
            .or_else(|| match self.types.val_kinds.get(&lhs) {
                Some(MirValKind::Scalar(m)) => m.int_spec(),
                _ => None,
            })
            .unwrap_or((64, true));
        let (bits, signed) = width;
        match op {
            "wrapping_add" | "wrapping_sub" | "wrapping_mul" => {
                let raw = match op {
                    "wrapping_add" => self.builder.ins().iadd(a, b),
                    "wrapping_sub" => self.builder.ins().isub(a, b),
                    _ => self.builder.ins().imul(a, b),
                };
                Ok(if bits < 64 {
                    self.emit_cast_int(raw, bits, signed)
                } else {
                    raw
                })
            }
            "saturating_add" | "saturating_sub" | "saturating_mul" => {
                if bits < 64 {
                    let raw = match op {
                        "saturating_add" => self.builder.ins().iadd(a, b),
                        "saturating_sub" => self.builder.ins().isub(a, b),
                        _ => self.builder.ins().imul(a, b),
                    };
                    if signed {
                        let lo = self.builder.ins().iconst(types::I64, -(1i64 << (bits - 1)));
                        let hi = self
                            .builder
                            .ins()
                            .iconst(types::I64, (1i64 << (bits - 1)) - 1);
                        let is_lo = self.builder.ins().icmp(IntCC::SignedLessThan, raw, lo);
                        let c1 = self.builder.ins().select(is_lo, lo, raw);
                        let is_hi = self.builder.ins().icmp(IntCC::SignedGreaterThan, c1, hi);
                        Ok(self.builder.ins().select(is_hi, hi, c1))
                    } else {
                        let hi = self
                            .builder
                            .ins()
                            .iconst(types::I64, ((1u64 << bits) - 1) as i64);
                        let z = self.builder.ins().iconst(types::I64, 0);
                        if op == "saturating_sub" {
                            let under = self.builder.ins().icmp(IntCC::UnsignedLessThan, a, b);
                            Ok(self.builder.ins().select(under, z, raw))
                        } else {
                            let over = self.builder.ins().icmp(IntCC::UnsignedGreaterThan, raw, hi);
                            Ok(self.builder.ins().select(over, hi, raw))
                        }
                    }
                } else if !signed {
                    let z = self.builder.ins().iconst(types::I64, 0);
                    let umax = self.builder.ins().iconst(types::I64, -1);
                    match op {
                        "saturating_add" => {
                            let sum = self.builder.ins().iadd(a, b);
                            let ov = self.builder.ins().icmp(IntCC::UnsignedLessThan, sum, a);
                            Ok(self.builder.ins().select(ov, umax, sum))
                        }
                        "saturating_sub" => {
                            let diff = self.builder.ins().isub(a, b);
                            let under = self.builder.ins().icmp(IntCC::UnsignedLessThan, a, b);
                            Ok(self.builder.ins().select(under, z, diff))
                        }
                        _ => {
                            let lo = self.builder.ins().imul(a, b);
                            let hi = self.builder.ins().umulhi(a, b);
                            let ov = self.builder.ins().icmp(IntCC::NotEqual, hi, z);
                            Ok(self.builder.ins().select(ov, umax, lo))
                        }
                    }
                } else {
                    let z = self.builder.ins().iconst(types::I64, 0);
                    let imax = self.builder.ins().iconst(types::I64, i64::MAX);
                    let imin = self.builder.ins().iconst(types::I64, i64::MIN);
                    match op {
                        "saturating_add" => {
                            let sum = self.builder.ins().iadd(a, b);
                            let xa = self.builder.ins().bxor(sum, a);
                            let xb = self.builder.ins().bxor(sum, b);
                            let both = self.builder.ins().band(xa, xb);
                            let ov = self.builder.ins().icmp(IntCC::SignedLessThan, both, z);
                            let neg_a = self.builder.ins().icmp(IntCC::SignedLessThan, a, z);
                            let sat = self.builder.ins().select(neg_a, imin, imax);
                            Ok(self.builder.ins().select(ov, sat, sum))
                        }
                        "saturating_sub" => {
                            let diff = self.builder.ins().isub(a, b);
                            let x1 = self.builder.ins().bxor(a, b);
                            let x2 = self.builder.ins().bxor(a, diff);
                            let both = self.builder.ins().band(x1, x2);
                            let ov = self.builder.ins().icmp(IntCC::SignedLessThan, both, z);
                            let neg_a = self.builder.ins().icmp(IntCC::SignedLessThan, a, z);
                            let sat = self.builder.ins().select(neg_a, imin, imax);
                            Ok(self.builder.ins().select(ov, sat, diff))
                        }
                        _ => {
                            let lo = self.builder.ins().imul(a, b);
                            let hi = self.builder.ins().smulhi(a, b);
                            let sext = self.builder.ins().sshr_imm(lo, 63);
                            let ov = self.builder.ins().icmp(IntCC::NotEqual, hi, sext);
                            let xsign = self.builder.ins().bxor(a, b);
                            let neg = self.builder.ins().icmp(IntCC::SignedLessThan, xsign, z);
                            let sat = self.builder.ins().select(neg, imin, imax);
                            Ok(self.builder.ins().select(ov, sat, lo))
                        }
                    }
                }
            }
            _ => Err(format!("unknown wrapping/sat op `{}`", op)),
        }
    }

    pub(super) fn emit_rodata_array_load(
        &mut self,
        base_ptr: i64,
        spec: &taut_syntax::ast_helpers::RodataArraySpec,
        idx: Value,
        checked: bool,
    ) -> Value {
        let do_load = |this: &mut Self| -> Value {
            let base = this.builder.ins().iconst(types::I64, base_ptr);
            let flags = MemFlags::new();
            match spec.elem_bytes {
                1 => {
                    let p = this.builder.ins().iadd(base, idx);
                    if spec.signed {
                        this.builder.ins().sload8(types::I64, flags, p, 0)
                    } else {
                        this.builder.ins().uload8(types::I64, flags, p, 0)
                    }
                }
                2 => {
                    let off = this.builder.ins().ishl_imm(idx, 1);
                    let p = this.builder.ins().iadd(base, off);
                    if spec.signed {
                        this.builder.ins().sload16(types::I64, flags, p, 0)
                    } else {
                        this.builder.ins().uload16(types::I64, flags, p, 0)
                    }
                }
                4 => {
                    let off = this.builder.ins().ishl_imm(idx, 2);
                    let p = this.builder.ins().iadd(base, off);
                    if spec.signed {
                        this.builder.ins().sload32(flags, p, 0)
                    } else {
                        this.builder.ins().uload32(flags, p, 0)
                    }
                }
                _ => {
                    let off = this.builder.ins().ishl_imm(idx, 3);
                    let p = this.builder.ins().iadd(base, off);
                    this.builder.ins().load(types::I64, flags, p, 0)
                }
            }
        };
        if !checked {
            return do_load(self);
        }
        let len_v = self.builder.ins().iconst(types::I64, spec.len as i64);
        let in_b = self.builder.ins().icmp(IntCC::UnsignedLessThan, idx, len_v);
        let ok_blk = self.builder.create_block();
        let oob_blk = self.builder.create_block();
        let done_blk = self.builder.create_block();
        self.builder.append_block_param(done_blk, types::I64);
        self.builder.ins().brif(in_b, ok_blk, &[], oob_blk, &[]);
        self.builder.switch_to_block(ok_blk);
        let lv = do_load(self);
        self.builder.ins().jump(done_blk, &[lv.into()]);
        self.builder.switch_to_block(oob_blk);
        let z = self.builder.ins().iconst(types::I64, 0);
        self.builder.ins().jump(done_blk, &[z.into()]);
        self.builder.switch_to_block(done_blk);
        self.builder.block_params(done_blk)[0]
    }
}
