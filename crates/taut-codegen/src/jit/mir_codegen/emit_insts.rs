//! Local slot, raw/typed memory, cast, unary, and binary arithmetic instruction
//! emission for Single-Source `taut-mir` -> Cranelift JIT Codegen.

use super::super::*;
use super::rc::{ConsumeSite, SlotOwnership};
use super::types::{MirValKind, stack_array_layout};
use super::MirJitEmitter;
use taut_mir::{MirType, MirVal};

impl<'a, 'b, 'e> MirJitEmitter<'a, 'b, 'e> {
    pub(super) fn emit_load_local(&mut self, name: &str) -> Result<Value, String> {
        if let Some(&(ss, _, _, _, _)) = self.stack_array_slots.get(name) {
            return Ok(self.builder.ins().stack_addr(types::I64, ss, 0));
        }
        if let Some(&(ss, width_bytes, signed, is_float)) = self.addr_slots.get(name) {
            let addr = self.builder.ins().stack_addr(types::I64, ss, 0);
            let is_bool = matches!(
                self.types.slot_kinds.get(name),
                Some(MirValKind::Scalar(MirType::Bool))
            );
            return Ok(self.emit_narrow_mem_load(addr, width_bytes, signed, is_float, is_bool, false));
        }
        self.emit_load_slot_current(name)
    }

    pub(super) fn emit_store_local(
        &mut self,
        bid: u32,
        ii: usize,
        name: &str,
        val: MirVal,
    ) -> Result<(), String> {
        let own = self
            .rc
            .slot_ownership
            .get(name)
            .copied()
            .unwrap_or(SlotOwnership::Scalar);
        if let Some(MirValKind::FixedArray(meta)) = self.types.slot_kinds.get(name).cloned() {
            let src_obj = self.get_val(val)?;
            let (_, total_bytes, _, _) =
                stack_array_layout(&meta, self.env.records, self.env.layout_engine);
            let dst_dp = if let Some(&(ss, _, _, data_off, _)) = self.stack_array_slots.get(name) {
                self.builder.ins().stack_addr(types::I64, ss, data_off)
            } else {
                let cur_obj = self.emit_load_slot_current(name)?;
                let uniq = self.emit_ensure_unique_cstruct_or_stack(cur_obj);
                self.emit_store_slot_raw(name, uniq);
                self.call_1(self.env.rt.cstruct_data_ptr, uniq)
            };
            let src_dp = self.call_1(self.env.rt.cstruct_data_ptr, src_obj);
            self.emit_memcpy_bytes(dst_dp, src_dp, total_bytes);
            return Ok(());
        }
        if own.is_owned_rc_cell() {
            if matches!(own, SlotOwnership::AsyncFrameVar { is_rc: true })
                && self.async_slot_get_vals.contains(&val)
            {
                let raw = self.get_val(val)?;
                self.emit_store_slot_raw(name, raw);
            } else {
                let new_owned = self.emit_acquire_owned(val, ConsumeSite::Inst(bid, ii, 0))?;
                self.emit_store_rc_into_slot(name, new_owned);
            }
        } else {
            let raw = self.get_val(val)?;
            self.emit_store_slot_raw(name, raw);
        }
        Ok(())
    }

    pub(super) fn emit_addr_of_local(&mut self, name: &str) -> Result<Value, String> {
        if let Some(&(ss, _, _, data_off, _)) = self.stack_array_slots.get(name) {
            return Ok(self.builder.ins().stack_addr(types::I64, ss, data_off));
        }
        let is_cstruct_or_arr = matches!(
            self.types.slot_kinds.get(name),
            Some(
                MirValKind::Record {
                    is_c_struct: true,
                    ..
                } | MirValKind::FixedArray(_)
                    | MirValKind::Bytes
                    | MirValKind::Text
            )
        );
        if is_cstruct_or_arr {
            let cur = self.emit_load_slot_current(name)?;
            return Ok(self.call_1(self.env.rt.cstruct_data_ptr, cur));
        }
        if let Some(&(ss, _, _, _)) = self.addr_slots.get(name) {
            return Ok(self.builder.ins().stack_addr(types::I64, ss, 0));
        }
        let own = self
            .rc
            .slot_ownership
            .get(name)
            .copied()
            .unwrap_or(SlotOwnership::Scalar);
        if matches!(own, SlotOwnership::InoutParam { .. }) {
            let var = *self
                .local_vars
                .get(name)
                .ok_or_else(|| format!("missing inout local `{}` in `{}`", name, self.f.name))?;
            return Ok(self.builder.use_var(var));
        }
        Err(format!(
            "cannot take address of non-addressable local `{}` in `{}`",
            name, self.f.name
        ))
    }

    pub(super) fn emit_narrow_mem_load(
        &mut self,
        ptr: Value,
        width_bytes: u8,
        signed: bool,
        _is_float: bool,
        is_bool: bool,
        volatile: bool,
    ) -> Value {
        let raw = if volatile {
            let ws: i64 = match (width_bytes, signed) {
                (1, true) => -1,
                (1, false) => 1,
                (2, true) => -2,
                (2, false) => 2,
                (4, true) => -4,
                (4, false) => 4,
                _ => 8,
            };
            let wv = self.builder.ins().iconst(types::I64, ws);
            self.call_2(self.env.rt.volatile_read, ptr, wv)
        } else {
            let flags = MemFlags::new();
            match (width_bytes, signed) {
                (1, true) => self.builder.ins().sload8(types::I64, flags, ptr, 0),
                (1, false) => self.builder.ins().uload8(types::I64, flags, ptr, 0),
                (2, true) => self.builder.ins().sload16(types::I64, flags, ptr, 0),
                (2, false) => self.builder.ins().uload16(types::I64, flags, ptr, 0),
                (4, true) => self.builder.ins().sload32(flags, ptr, 0),
                (4, false) => self.builder.ins().uload32(flags, ptr, 0),
                _ => self.builder.ins().load(types::I64, flags, ptr, 0),
            }
        };
        if is_bool {
            let z = self.builder.ins().iconst(types::I64, 0);
            let nz = self.builder.ins().icmp(IntCC::NotEqual, raw, z);
            self.builder.ins().uextend(types::I64, nz)
        } else {
            raw
        }
    }

    pub(super) fn emit_narrow_mem_store(
        &mut self,
        ptr: Value,
        val: Value,
        width_bytes: u8,
        _is_float: bool,
        volatile: bool,
    ) {
        if volatile {
            let wv = self.builder.ins().iconst(types::I64, width_bytes as i64);
            let _ = self.call_3(self.env.rt.volatile_write, ptr, val, wv);
            return;
        }
        let flags = MemFlags::new();
        match width_bytes {
            1 => {
                self.builder.ins().istore8(flags, val, ptr, 0);
            }
            2 => {
                self.builder.ins().istore16(flags, val, ptr, 0);
            }
            4 => {
                self.builder.ins().istore32(flags, val, ptr, 0);
            }
            _ => {
                self.builder.ins().store(flags, val, ptr, 0);
            }
        }
    }

    pub(super) fn is_c_value_ty(&self, ty: &TypeExpr) -> bool {
        let resolved = resolve_alias_ty(ty, self.env.alias_bases);
        match &resolved {
            TypeExpr::Array { .. } => true,
            TypeExpr::Named { name, .. } => self
                .env
                .records
                .get(name)
                .is_some_and(|r| r.c_layout.is_some()),
            _ => false,
        }
    }

    pub(super) fn emit_c_mem_load_ptr(
        &mut self,
        base_ptr: Value,
        byte_off: i32,
        ty: &TypeExpr,
        volatile: bool,
    ) -> Value {
        let resolved = resolve_alias_ty(ty, self.env.alias_bases);
        if self.is_c_value_ty(&resolved) {
            let (sz, al) = self.env.layout_engine.size_and_align(&resolved);
            let src = if byte_off == 0 {
                base_ptr
            } else {
                self.builder.ins().iadd_imm(base_ptr, byte_off as i64)
            };
            if matches!(&resolved, TypeExpr::Array { .. })
                && let Some(MirValKind::FixedArray(meta)) = super::types::classify_type_name_str(
                    &resolved.display_name(),
                    self.env.alias_bases,
                    self.env.records,
                    self.env.record_names,
                    self.env.enum_names,
                )
            {
                let (ss, obj, _, data_off, _) = self.emit_stack_array_slot(&meta);
                let dst = self.builder.ins().stack_addr(types::I64, ss, data_off);
                let sz_v = self.builder.ins().iconst(types::I64, sz as i64);
                let _ = self.call_3(self.env.rt.raw_memcpy, dst, src, sz_v);
                return obj;
            }
            let obj = self.call_cstruct_alloc(sz, al);
            let dst = self.call_1(self.env.rt.cstruct_data_ptr, obj);
            let sz_v = self.builder.ins().iconst(types::I64, sz as i64);
            let _ = self.call_3(self.env.rt.raw_memcpy, dst, src, sz_v);
            return obj;
        }
        let ptr = if byte_off == 0 {
            base_ptr
        } else {
            self.builder.ins().iadd_imm(base_ptr, byte_off as i64)
        };
        let sk = scalar_kind_of_ty(&resolved, self.env.alias_bases);
        let is_bool = matches!(&resolved, TypeExpr::Named { name, .. } if name == "Bool");
        let (w, signed, is_float) = match sk {
            Some(ScalarKind::I8) => (1, true, false),
            Some(ScalarKind::U8) => (1, false, false),
            Some(ScalarKind::I16) => (2, true, false),
            Some(ScalarKind::U16 | ScalarKind::F16 | ScalarKind::BF16) => (2, false, false),
            Some(ScalarKind::I32) => (4, true, false),
            Some(ScalarKind::U32) => (4, false, false),
            Some(ScalarKind::F32) => (4, false, true),
            Some(ScalarKind::F64) => (8, false, true),
            None if is_bool => (1, false, false),
            _ => (8, true, false),
        };
        self.emit_narrow_mem_load(ptr, w, signed, is_float, is_bool, volatile)
    }

    pub(super) fn emit_c_mem_store_ptr(
        &mut self,
        base_ptr: Value,
        byte_off: i32,
        val: Value,
        ty: &TypeExpr,
        volatile: bool,
    ) {
        let resolved = resolve_alias_ty(ty, self.env.alias_bases);
        if self.is_c_value_ty(&resolved) {
            let (sz, _) = self.env.layout_engine.size_and_align(&resolved);
            let dst = if byte_off == 0 {
                base_ptr
            } else {
                self.builder.ins().iadd_imm(base_ptr, byte_off as i64)
            };
            let src = self.call_1(self.env.rt.cstruct_data_ptr, val);
            let sz_v = self.builder.ins().iconst(types::I64, sz as i64);
            let _ = self.call_3(self.env.rt.raw_memcpy, dst, src, sz_v);
            return;
        }
        let ptr = if byte_off == 0 {
            base_ptr
        } else {
            self.builder.ins().iadd_imm(base_ptr, byte_off as i64)
        };
        let sk = scalar_kind_of_ty(&resolved, self.env.alias_bases);
        let is_bool = matches!(&resolved, TypeExpr::Named { name, .. } if name == "Bool");
        let (w, is_float) = match sk {
            Some(ScalarKind::I8 | ScalarKind::U8) => (1, false),
            Some(ScalarKind::I16 | ScalarKind::U16 | ScalarKind::F16 | ScalarKind::BF16) => {
                (2, false)
            }
            Some(ScalarKind::I32 | ScalarKind::U32) => (4, false),
            Some(ScalarKind::F32) => (4, true),
            Some(ScalarKind::F64) => (8, true),
            None if is_bool => (1, false),
            _ => (8, false),
        };
        self.emit_narrow_mem_store(ptr, val, w, is_float, volatile);
    }

    pub(super) fn emit_cast_int(&mut self, val: Value, bits: u8, signed: bool) -> Value {
        match (bits, signed) {
            (8, true) => {
                let t = self.builder.ins().ireduce(types::I8, val);
                self.builder.ins().sextend(types::I64, t)
            }
            (8, false) => {
                let t = self.builder.ins().ireduce(types::I8, val);
                self.builder.ins().uextend(types::I64, t)
            }
            (16, true) => {
                let t = self.builder.ins().ireduce(types::I16, val);
                self.builder.ins().sextend(types::I64, t)
            }
            (16, false) => {
                let t = self.builder.ins().ireduce(types::I16, val);
                self.builder.ins().uextend(types::I64, t)
            }
            (32, true) => {
                let t = self.builder.ins().ireduce(types::I32, val);
                self.builder.ins().sextend(types::I64, t)
            }
            (32, false) => {
                let t = self.builder.ins().ireduce(types::I32, val);
                self.builder.ins().uextend(types::I64, t)
            }
            _ => val,
        }
    }

    pub(super) fn emit_overflow_guard(&mut self, bad_cond: Value, line: i64) {
        let trap_b = self.builder.create_block();
        let ok_b = self.builder.create_block();
        self.builder.ins().brif(bad_cond, trap_b, &[], ok_b, &[]);
        self.builder.switch_to_block(trap_b);
        self.emit_trap_unwind(self.env.rt.overflow_trap, line);
        self.builder.switch_to_block(ok_b);
    }

    fn emit_half_to_f64_val(&mut self, bits_i64: Value, is_f16: bool) -> Value {
        let fid = if is_f16 {
            self.env.rt.f16_to_f64
        } else {
            self.env.rt.bf16_to_f64
        };
        let f64_bits = self.call_1(fid, bits_i64);
        self.builder
            .ins()
            .bitcast(types::F64, MemFlags::new(), f64_bits)
    }

    fn emit_f64_to_half_bits(&mut self, f64_val: Value, is_f16: bool) -> Value {
        let f64_bits = self
            .builder
            .ins()
            .bitcast(types::I64, MemFlags::new(), f64_val);
        let fid = if is_f16 {
            self.env.rt.f64_to_f16
        } else {
            self.env.rt.f64_to_bf16
        };
        self.call_1(fid, f64_bits)
    }

    pub(super) fn emit_unary_op(
        &mut self,
        dst: MirVal,
        op: &str,
        operand: MirVal,
        ty: MirType,
    ) -> Result<Value, String> {
        let ov = self.get_val(operand)?;
        let op_kind = self.types.val_kinds.get(&operand).cloned();
        let half_kind = self.types.val_f16_or_bf16(operand, self.env.alias_bases);
        let is_f32 = half_kind.is_none()
            && (ty == MirType::Float32
                || matches!(op_kind, Some(MirValKind::Scalar(MirType::Float32))));
        let is_f64 = half_kind.is_none()
            && !is_f32
            && (ty == MirType::Float || matches!(op_kind, Some(MirValKind::Scalar(MirType::Float))));

        match op {
            "Copy" => Ok(ov),
            "Not" => {
                let z = self.builder.ins().iconst(types::I64, 0);
                let b = self.builder.ins().icmp(IntCC::Equal, ov, z);
                Ok(self.builder.ins().uextend(types::I64, b))
            }
            "BitNot" => {
                let inv = self.builder.ins().bnot(ov);
                let width = self.mfn.val_int_widths.get(&dst).copied().or_else(|| {
                    match self.types.val_kinds.get(&dst) {
                        Some(MirValKind::Scalar(m)) => m.int_spec(),
                        _ => None,
                    }
                });
                Ok(match width {
                    Some((b @ (8 | 16 | 32), s)) => self.emit_cast_int(inv, b, s),
                    _ => inv,
                })
            }
            "Neg" if half_kind.is_some() => {
                let is_f16 = half_kind.unwrap();
                let fv = self.emit_half_to_f64_val(ov, is_f16);
                let nf = self.builder.ins().fneg(fv);
                Ok(self.emit_f64_to_half_bits(nf, is_f16))
            }
            "Neg" if is_f32 => {
                let t = self.builder.ins().ireduce(types::I32, ov);
                let fv = self.builder.ins().bitcast(types::F32, MemFlags::new(), t);
                let nf = self.builder.ins().fneg(fv);
                let b = self.builder.ins().bitcast(types::I32, MemFlags::new(), nf);
                Ok(self.builder.ins().uextend(types::I64, b))
            }
            "Neg" if is_f64 => {
                let fv = self.builder.ins().bitcast(types::F64, MemFlags::new(), ov);
                let nf = self.builder.ins().fneg(fv);
                Ok(self.builder.ins().bitcast(types::I64, MemFlags::new(), nf))
            }
            "Neg" => {
                let proved = self.mfn.proved_no_overflow_vals.contains(&dst);
                let width = self.mfn.val_int_widths.get(&dst).copied().or_else(|| {
                    match self.types.val_kinds.get(&dst) {
                        Some(MirValKind::Scalar(m)) => m.int_spec(),
                        _ => None,
                    }
                });
                if self.env.checked_overflow && !proved {
                    let line = self.val_line(dst);
                    match width {
                        Some((bits @ (8 | 16 | 32), true)) => {
                            let min_v = self.builder.ins().iconst(types::I64, -(1i64 << (bits - 1)));
                            let is_min = self.builder.ins().icmp(IntCC::Equal, ov, min_v);
                            self.emit_overflow_guard(is_min, line);
                        }
                        Some((_, false)) => {
                            let z = self.builder.ins().iconst(types::I64, 0);
                            let nz = self.builder.ins().icmp(IntCC::NotEqual, ov, z);
                            self.emit_overflow_guard(nz, line);
                        }
                        _ => {
                            let min_v = self.builder.ins().iconst(types::I64, i64::MIN);
                            let is_min = self.builder.ins().icmp(IntCC::Equal, ov, min_v);
                            self.emit_overflow_guard(is_min, line);
                        }
                    }
                }
                let z = self.builder.ins().iconst(types::I64, 0);
                let neg = self.builder.ins().isub(z, ov);
                Ok(match width {
                    Some((b @ (8 | 16 | 32), s)) => self.emit_cast_int(neg, b, s),
                    _ => neg,
                })
            }
            other => Err(format!(
                "unsupported MIR unary op `{}` in JIT function `{}`",
                other, self.f.name
            )),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn emit_bin_op(
        &mut self,
        dst: MirVal,
        op: &str,
        lhs: MirVal,
        rhs: MirVal,
        ty: MirType,
        proved_no_overflow: bool,
        proved_nonzero_div: bool,
    ) -> Result<Value, String> {
        let lv = self.get_val(lhs)?;
        let rv = self.get_val(rhs)?;

        // Text operations
        if op == "Concat" {
            return Ok(self.call_2(self.env.rt.str_concat, lv, rv));
        }
        let is_text = self.mfn.text_cmp_vals.contains(&dst)
            || self.types.val_kinds.get(&lhs).is_some_and(MirValKind::is_text)
            || self.types.val_kinds.get(&rhs).is_some_and(MirValKind::is_text)
            || ty == MirType::Text;
        if is_text && matches!(op, "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge") {
            let z = self.builder.ins().iconst(types::I64, 0);
            let b = match op {
                "Eq" => {
                    let r = self.call_2(self.env.rt.text_eq, lv, rv);
                    self.builder.ins().icmp(IntCC::NotEqual, r, z)
                }
                "Ne" => {
                    let r = self.call_2(self.env.rt.text_eq, lv, rv);
                    self.builder.ins().icmp(IntCC::Equal, r, z)
                }
                "Lt" => {
                    let c = self.call_2(self.env.rt.text_cmp, lv, rv);
                    self.builder.ins().icmp(IntCC::SignedLessThan, c, z)
                }
                "Le" => {
                    let c = self.call_2(self.env.rt.text_cmp, lv, rv);
                    self.builder.ins().icmp(IntCC::SignedLessThanOrEqual, c, z)
                }
                "Gt" => {
                    let c = self.call_2(self.env.rt.text_cmp, lv, rv);
                    self.builder.ins().icmp(IntCC::SignedGreaterThan, c, z)
                }
                _ => {
                    let c = self.call_2(self.env.rt.text_cmp, lv, rv);
                    self.builder.ins().icmp(IntCC::SignedGreaterThanOrEqual, c, z)
                }
            };
            return Ok(self.builder.ins().uextend(types::I64, b));
        }

        // Float16 / BFloat16 arithmetic & comparisons via f64 conversion
        let half_kind = self
            .types
            .val_f16_or_bf16(lhs, self.env.alias_bases)
            .or_else(|| self.types.val_f16_or_bf16(rhs, self.env.alias_bases));
        if let Some(is_f16) = half_kind {
            let fl = self.emit_half_to_f64_val(lv, is_f16);
            let fr = self.emit_half_to_f64_val(rv, is_f16);
            return self.emit_float64_bin_op(op, fl, fr, Some(is_f16));
        }

        // Float32
        let is_f32 = ty == MirType::Float32
            || self.types.val_kinds.get(&lhs).is_some_and(MirValKind::is_f32)
            || self.types.val_kinds.get(&rhs).is_some_and(MirValKind::is_f32);
        if is_f32 {
            let lt = self.builder.ins().ireduce(types::I32, lv);
            let rt = self.builder.ins().ireduce(types::I32, rv);
            let fl = self.builder.ins().bitcast(types::F32, MemFlags::new(), lt);
            let fr = self.builder.ins().bitcast(types::F32, MemFlags::new(), rt);
            return self.emit_float32_bin_op(op, fl, fr);
        }

        // Float64
        let is_f64 = ty == MirType::Float
            || self.types.val_kinds.get(&lhs).is_some_and(MirValKind::is_float)
            || self.types.val_kinds.get(&rhs).is_some_and(MirValKind::is_float);
        if is_f64 {
            let fl = self.builder.ins().bitcast(types::F64, MemFlags::new(), lv);
            let fr = self.builder.ins().bitcast(types::F64, MemFlags::new(), rv);
            return self.emit_float64_bin_op(op, fl, fr, None);
        }

        // Integer & boolean operations (matches `taut-llvm` exact width semantics: arithmetic uses
        // destination width only; unsigned comparisons detect `U*` ops or `UInt64` operands).
        let width = self.mfn.val_int_widths.get(&dst).copied().or_else(|| ty.int_spec());
        let is_unsigned = width.is_some_and(|(_, s)| !s)
            || matches!(
                self.mfn.val_int_widths.get(&lhs),
                Some(&(64, false))
            )
            || matches!(
                self.mfn.val_int_widths.get(&rhs),
                Some(&(64, false))
            )
            || matches!(
                self.types.val_kinds.get(&lhs),
                Some(MirValKind::Scalar(MirType::UInt64))
            )
            || matches!(
                self.types.val_kinds.get(&rhs),
                Some(MirValKind::Scalar(MirType::UInt64))
            );
        let proved = proved_no_overflow || self.mfn.proved_no_overflow_vals.contains(&dst);
        let line = self.val_line(dst);

        match op {
            "Add" | "Sub" | "Mul" => Ok(self.emit_checked_int_arith(op, lv, rv, width, proved, line)),
            "Div" | "Mod" | "UDiv" | "UMod" => {
                let u_op = op == "UDiv" || op == "UMod" || is_unsigned;
                if !proved_nonzero_div {
                    let z = self.builder.ins().iconst(types::I64, 0);
                    let is_z = self.builder.ins().icmp(IntCC::Equal, rv, z);
                    self.emit_overflow_guard(is_z, line);
                }
                if !u_op && !proved {
                    let min_c = match width {
                        Some((bits @ (8 | 16 | 32), true)) => -(1i64 << (bits - 1)),
                        _ => i64::MIN,
                    };
                    let min_v = self.builder.ins().iconst(types::I64, min_c);
                    let neg1 = self.builder.ins().iconst(types::I64, -1);
                    let c1 = self.builder.ins().icmp(IntCC::Equal, lv, min_v);
                    let c2 = self.builder.ins().icmp(IntCC::Equal, rv, neg1);
                    let ov = self.builder.ins().band(c1, c2);
                    self.emit_overflow_guard(ov, line);
                }
                let res = match (op, u_op) {
                    ("Div" | "UDiv", true) => self.builder.ins().udiv(lv, rv),
                    ("Div" | "UDiv", false) => self.builder.ins().sdiv(lv, rv),
                    (_, true) => self.builder.ins().urem(lv, rv),
                    (_, false) => self.builder.ins().srem(lv, rv),
                };
                Ok(match width {
                    Some((b @ (8 | 16 | 32), s)) => self.emit_cast_int(res, b, s),
                    _ => res,
                })
            }
            "Shl" => {
                if self.env.checked_overflow && !proved {
                    let lim = self
                        .builder
                        .ins()
                        .iconst(types::I64, width.map(|(b, _)| b as i64).unwrap_or(64));
                    let bad = self
                        .builder
                        .ins()
                        .icmp(IntCC::UnsignedGreaterThanOrEqual, rv, lim);
                    self.emit_overflow_guard(bad, line);
                }
                let res = self.builder.ins().ishl(lv, rv);
                Ok(match width {
                    Some((b @ (8 | 16 | 32), s)) => self.emit_cast_int(res, b, s),
                    _ => res,
                })
            }
            "Shr" => {
                if self.env.checked_overflow && !proved {
                    let lim = self
                        .builder
                        .ins()
                        .iconst(types::I64, width.map(|(b, _)| b as i64).unwrap_or(64));
                    let bad = self
                        .builder
                        .ins()
                        .icmp(IntCC::UnsignedGreaterThanOrEqual, rv, lim);
                    self.emit_overflow_guard(bad, line);
                }
                let res = if is_unsigned {
                    self.builder.ins().ushr(lv, rv)
                } else {
                    self.builder.ins().sshr(lv, rv)
                };
                Ok(match width {
                    Some((b @ (8 | 16 | 32), s)) => self.emit_cast_int(res, b, s),
                    _ => res,
                })
            }
            "UShr" => {
                if self.env.checked_overflow && !proved {
                    let lim = self
                        .builder
                        .ins()
                        .iconst(types::I64, width.map(|(b, _)| b as i64).unwrap_or(64));
                    let bad = self
                        .builder
                        .ins()
                        .icmp(IntCC::UnsignedGreaterThanOrEqual, rv, lim);
                    self.emit_overflow_guard(bad, line);
                }
                let res = self.builder.ins().ushr(lv, rv);
                Ok(match width {
                    Some((b @ (8 | 16 | 32), s)) => self.emit_cast_int(res, b, s),
                    _ => res,
                })
            }
            "BitAnd" => Ok(self.builder.ins().band(lv, rv)),
            "BitOr" => Ok(self.builder.ins().bor(lv, rv)),
            "BitXor" => Ok(self.builder.ins().bxor(lv, rv)),
            "And" => {
                let z = self.builder.ins().iconst(types::I64, 0);
                let a = self.builder.ins().icmp(IntCC::NotEqual, lv, z);
                let b = self.builder.ins().icmp(IntCC::NotEqual, rv, z);
                let c = self.builder.ins().band(a, b);
                Ok(self.builder.ins().uextend(types::I64, c))
            }
            "Or" => {
                let z = self.builder.ins().iconst(types::I64, 0);
                let a = self.builder.ins().icmp(IntCC::NotEqual, lv, z);
                let b = self.builder.ins().icmp(IntCC::NotEqual, rv, z);
                let c = self.builder.ins().bor(a, b);
                Ok(self.builder.ins().uextend(types::I64, c))
            }
            "Implies" => {
                let z = self.builder.ins().iconst(types::I64, 0);
                let a = self.builder.ins().icmp(IntCC::Equal, lv, z);
                let b = self.builder.ins().icmp(IntCC::NotEqual, rv, z);
                let c = self.builder.ins().bor(a, b);
                Ok(self.builder.ins().uextend(types::I64, c))
            }
            "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" | "ULt" | "ULe" | "UGt" | "UGe" => {
                let cc = match (op, is_unsigned) {
                    ("Eq", _) => IntCC::Equal,
                    ("Ne", _) => IntCC::NotEqual,
                    ("ULt", _) | ("Lt", true) => IntCC::UnsignedLessThan,
                    ("ULe", _) | ("Le", true) => IntCC::UnsignedLessThanOrEqual,
                    ("UGt", _) | ("Gt", true) => IntCC::UnsignedGreaterThan,
                    ("UGe", _) | ("Ge", true) => IntCC::UnsignedGreaterThanOrEqual,
                    ("Lt", false) => IntCC::SignedLessThan,
                    ("Le", false) => IntCC::SignedLessThanOrEqual,
                    ("Gt", false) => IntCC::SignedGreaterThan,
                    _ => IntCC::SignedGreaterThanOrEqual,
                };
                let b = self.builder.ins().icmp(cc, lv, rv);
                Ok(self.builder.ins().uextend(types::I64, b))
            }
            other => Err(format!(
                "unsupported MIR binary op `{}` in JIT function `{}`",
                other, self.f.name
            )),
        }
    }

    fn emit_float32_bin_op(&mut self, op: &str, fl: Value, fr: Value) -> Result<Value, String> {
        match op {
            "Add" | "Sub" | "Mul" | "Div" => {
                let r = match op {
                    "Add" => self.builder.ins().fadd(fl, fr),
                    "Sub" => self.builder.ins().fsub(fl, fr),
                    "Mul" => self.builder.ins().fmul(fl, fr),
                    _ => self.builder.ins().fdiv(fl, fr),
                };
                let b = self.builder.ins().bitcast(types::I32, MemFlags::new(), r);
                Ok(self.builder.ins().uextend(types::I64, b))
            }
            "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" => {
                let cc = match op {
                    "Eq" => FloatCC::Equal,
                    "Ne" => FloatCC::NotEqual,
                    "Lt" => FloatCC::LessThan,
                    "Le" => FloatCC::LessThanOrEqual,
                    "Gt" => FloatCC::GreaterThan,
                    _ => FloatCC::GreaterThanOrEqual,
                };
                let b = self.builder.ins().fcmp(cc, fl, fr);
                Ok(self.builder.ins().uextend(types::I64, b))
            }
            other => Err(format!("unsupported f32 op `{}` in `{}`", other, self.f.name)),
        }
    }

    fn emit_float64_bin_op(
        &mut self,
        op: &str,
        fl: Value,
        fr: Value,
        repack_half: Option<bool>,
    ) -> Result<Value, String> {
        match op {
            "Add" | "Sub" | "Mul" | "Div" => {
                let r = match op {
                    "Add" => self.builder.ins().fadd(fl, fr),
                    "Sub" => self.builder.ins().fsub(fl, fr),
                    "Mul" => self.builder.ins().fmul(fl, fr),
                    _ => self.builder.ins().fdiv(fl, fr),
                };
                if let Some(is_f16) = repack_half {
                    Ok(self.emit_f64_to_half_bits(r, is_f16))
                } else {
                    Ok(self.builder.ins().bitcast(types::I64, MemFlags::new(), r))
                }
            }
            "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" => {
                let cc = match op {
                    "Eq" => FloatCC::Equal,
                    "Ne" => FloatCC::NotEqual,
                    "Lt" => FloatCC::LessThan,
                    "Le" => FloatCC::LessThanOrEqual,
                    "Gt" => FloatCC::GreaterThan,
                    _ => FloatCC::GreaterThanOrEqual,
                };
                let b = self.builder.ins().fcmp(cc, fl, fr);
                Ok(self.builder.ins().uextend(types::I64, b))
            }
            other => Err(format!("unsupported f64 op `{}` in `{}`", other, self.f.name)),
        }
    }

    fn emit_checked_int_arith(
        &mut self,
        op: &str,
        l: Value,
        r: Value,
        width: Option<(u8, bool)>,
        proved: bool,
        line: i64,
    ) -> Value {
        if self.env.checked_overflow && !proved {
            match width {
                Some((64, false)) => match op {
                    "Add" => {
                        let sum = self.builder.ins().iadd(l, r);
                        let ov = self.builder.ins().icmp(IntCC::UnsignedLessThan, sum, l);
                        self.emit_overflow_guard(ov, line);
                        return sum;
                    }
                    "Sub" => {
                        let ov = self.builder.ins().icmp(IntCC::UnsignedLessThan, l, r);
                        self.emit_overflow_guard(ov, line);
                        return self.builder.ins().isub(l, r);
                    }
                    _ => {
                        let lo = self.builder.ins().imul(l, r);
                        let hi = self.builder.ins().umulhi(l, r);
                        let z = self.builder.ins().iconst(types::I64, 0);
                        let ov = self.builder.ins().icmp(IntCC::NotEqual, hi, z);
                        self.emit_overflow_guard(ov, line);
                        return lo;
                    }
                },
                Some((bits @ (8 | 16 | 32), true)) => {
                    let res = match op {
                        "Add" => self.builder.ins().iadd(l, r),
                        "Sub" => self.builder.ins().isub(l, r),
                        _ => self.builder.ins().imul(l, r),
                    };
                    let lo_c = self.builder.ins().iconst(types::I64, -(1i64 << (bits - 1)));
                    let hi_c = self
                        .builder
                        .ins()
                        .iconst(types::I64, (1i64 << (bits - 1)) - 1);
                    let under = self.builder.ins().icmp(IntCC::SignedLessThan, res, lo_c);
                    let over = self.builder.ins().icmp(IntCC::SignedGreaterThan, res, hi_c);
                    let ov = self.builder.ins().bor(under, over);
                    self.emit_overflow_guard(ov, line);
                    return res;
                }
                Some((bits @ (8 | 16 | 32), false)) => {
                    if op == "Sub" {
                        let ov = self.builder.ins().icmp(IntCC::UnsignedLessThan, l, r);
                        self.emit_overflow_guard(ov, line);
                        return self.builder.ins().isub(l, r);
                    }
                    let res = if op == "Add" {
                        self.builder.ins().iadd(l, r)
                    } else {
                        self.builder.ins().imul(l, r)
                    };
                    let hi_c = self
                        .builder
                        .ins()
                        .iconst(types::I64, ((1u64 << bits) - 1) as i64);
                    let ov = self.builder.ins().icmp(IntCC::UnsignedGreaterThan, res, hi_c);
                    self.emit_overflow_guard(ov, line);
                    return res;
                }
                _ => match op {
                    "Add" => {
                        let sum = self.builder.ins().iadd(l, r);
                        let xa = self.builder.ins().bxor(sum, l);
                        let xb = self.builder.ins().bxor(sum, r);
                        let both = self.builder.ins().band(xa, xb);
                        let z = self.builder.ins().iconst(types::I64, 0);
                        let ov = self.builder.ins().icmp(IntCC::SignedLessThan, both, z);
                        self.emit_overflow_guard(ov, line);
                        return sum;
                    }
                    "Sub" => {
                        let diff = self.builder.ins().isub(l, r);
                        let x1 = self.builder.ins().bxor(l, r);
                        let x2 = self.builder.ins().bxor(l, diff);
                        let both = self.builder.ins().band(x1, x2);
                        let z = self.builder.ins().iconst(types::I64, 0);
                        let ov = self.builder.ins().icmp(IntCC::SignedLessThan, both, z);
                        self.emit_overflow_guard(ov, line);
                        return diff;
                    }
                    _ => {
                        let lo = self.builder.ins().imul(l, r);
                        let hi = self.builder.ins().smulhi(l, r);
                        let sign_ext = self.builder.ins().sshr_imm(lo, 63);
                        let ov = self.builder.ins().icmp(IntCC::NotEqual, hi, sign_ext);
                        self.emit_overflow_guard(ov, line);
                        return lo;
                    }
                },
            }
        }
        let raw = match op {
            "Add" => self.builder.ins().iadd(l, r),
            "Sub" => self.builder.ins().isub(l, r),
            _ => self.builder.ins().imul(l, r),
        };
        match width {
            Some((b @ (8 | 16 | 32), s)) => self.emit_cast_int(raw, b, s),
            _ => raw,
        }
    }
}
