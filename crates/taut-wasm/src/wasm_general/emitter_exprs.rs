//! Expression and call lowering for `wasm_general`.

use super::emitter::WasmFnEmitter;
use super::{
    conversion, resolve_alias_base, ty_to_scalar_kind,
    ty_to_wasm, WasmTy,
};
use taut_syntax::*;

impl<'a> WasmFnEmitter<'a> {
    pub(super) fn emit_alloc_enum(&mut self, tag: i64, args: &[CallArg]) -> Result<WasmTy, String> {
        let ptr = self.alloc_temp(WasmTy::I64);
        self.emit_alloc_bytes(((1 + args.len()) * 8) as i32);
        self.emit_local_set(ptr);
        self.emit_i64_const(tag);
        self.emit_store_slot_to_local(ptr, 0, WasmTy::I64);
        for (i, a) in args.iter().enumerate() {
            let aty = self.emit_expr(&a.value)?;
            self.emit_store_slot_to_local(ptr, ((1 + i) * 8) as u32, aty);
        }
        self.emit_local_get(ptr);
        Ok(WasmTy::I64)
    }

    pub(super) fn emit_expr(&mut self, expr: &Expr) -> Result<WasmTy, String> {
        match &expr.kind {
            ExprKind::Int(n) => {
                self.emit_i64_const(*n);
                Ok(WasmTy::I64)
            }
            ExprKind::UnitValue { value, unit } => {
                self.emit_i64_const(taut_syntax::unit_value_scaled(*value, unit));
                Ok(WasmTy::I64)
            }
            ExprKind::Float(x) => {
                self.code.push(0x44); // f64.const
                self.code.extend_from_slice(&x.to_le_bytes());
                Ok(WasmTy::F64)
            }
            ExprKind::Bool(b) => {
                self.emit_i64_const(if *b { 1 } else { 0 });
                Ok(WasmTy::I64)
            }
            ExprKind::Str(s) => {
                let off = *self
                    .meta
                    .string_offsets
                    .get(s)
                    .ok_or_else(|| format!("uninterned string literal `{}`", s))?;
                self.emit_i64_const(off as i64);
                Ok(WasmTy::I64)
            }
            ExprKind::CStr(bytes) => {
                let key = super::cstr_intern_key(bytes);
                let off = *self
                    .meta
                    .string_offsets
                    .get(&key)
                    .ok_or_else(|| "uninterned cstr literal".to_string())?;
                self.emit_i64_const(off as i64);
                Ok(WasmTy::I64)
            }
            ExprKind::Ident(s) => {
                if self.locals.contains_key(s) {
                    return self.emit_read_named_local(s);
                }
                if let Some(&tag) = self.meta.enum_tags.get(s) {
                    return self.emit_alloc_enum(tag, &[]);
                }
                Err(format!("unknown identifier `{}` in wasm32 backend", s))
            }
            ExprKind::Unary { op, expr: inner } => {
                let sk = self.scalar_kind_of_expr(inner);
                let ty = self.emit_expr(inner)?;
                match (ty, op) {
                    (WasmTy::I64, UnOp::Neg) => {
                        let tmp = self.alloc_temp(WasmTy::I64);
                        self.emit_local_set(tmp);
                        if !self.is_proved_no_ov(expr.id) {
                            if sk.is_some_and(|k| k.is_unsigned()) {
                                self.emit_local_get(tmp);
                                self.emit_i64_const(0);
                                self.code.push(0x52);
                                self.emit_trap_if_top_i32();
                            } else {
                                let ty_min =
                                    sk.and_then(|k| k.min_i128()).unwrap_or(i64::MIN as i128) as i64;
                                self.emit_local_get(tmp);
                                self.emit_i64_const(ty_min);
                                self.code.push(0x51);
                                self.emit_trap_if_top_i32();
                            }
                        }
                        self.emit_i64_const(0);
                        self.emit_local_get(tmp);
                        self.code.push(0x7D);
                        if let Some(k) = sk {
                            self.emit_normalize_int_scalar(k);
                        }
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::F32, UnOp::Neg) => {
                        self.code.push(0x8C);
                        Ok(WasmTy::F32)
                    }
                    (WasmTy::F64, UnOp::Neg) => {
                        self.code.push(0x9A);
                        Ok(WasmTy::F64)
                    }
                    (WasmTy::I64, UnOp::Not) => {
                        self.code.push(0x50);
                        self.code.push(0xAD);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::I64, UnOp::BitNot) => {
                        self.emit_i64_const(-1);
                        self.code.push(0x85);
                        if let Some(k) = sk {
                            self.emit_normalize_int_scalar(k);
                        }
                        Ok(WasmTy::I64)
                    }
                    _ => Err(format!("unsupported unary op {:?} in wasm32", op)),
                }
            }
            ExprKind::Binary { op, left, right } => {
                if matches!(op, BinOp::And | BinOp::Or) {
                    let lt = self.emit_expr(left)?;
                    if lt != WasmTy::I64 {
                        return Err(format!("logical {:?} requires Bool/I64 operand in wasm32", op));
                    }
                    self.code.extend_from_slice(&[0x42, 0x00, 0x52]);
                    self.code.extend_from_slice(&[0x04, WasmTy::I64.byte()]);
                    self.nesting += 1;
                    if *op == BinOp::And {
                        let rt = self.emit_expr(right)?;
                        if rt != WasmTy::I64 {
                            return Err("logical && RHS must be Bool/I64 in wasm32".into());
                        }
                        self.code.extend_from_slice(&[0x42, 0x00, 0x52, 0xAD]);
                        self.code.push(0x05);
                        self.code.extend_from_slice(&[0x42, 0x00]);
                    } else {
                        self.code.extend_from_slice(&[0x42, 0x01]);
                        self.code.push(0x05);
                        let rt = self.emit_expr(right)?;
                        if rt != WasmTy::I64 {
                            return Err("logical || RHS must be Bool/I64 in wasm32".into());
                        }
                        self.code.extend_from_slice(&[0x42, 0x00, 0x52, 0xAD]);
                    }
                    self.nesting -= 1;
                    self.code.push(0x0B);
                    return Ok(WasmTy::I64);
                }
                if *op == BinOp::Concat {
                    let is_text = self
                        .infer_expr_taut_ty(left)
                        .is_some_and(|t| self.is_text_ty(&t))
                        || self
                            .infer_expr_taut_ty(right)
                            .is_some_and(|t| self.is_text_ty(&t));
                    self.emit_as(left, WasmTy::I64)?;
                    self.emit_as(right, WasmTy::I64)?;
                    self.emit_call(if is_text {
                        self.rt.str_concat
                    } else {
                        self.rt.list_concat
                    });
                    return Ok(WasmTy::I64);
                }
                if matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) {
                    let hir_text_cmp = matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
                        && self.text_cmp_nodes.is_some_and(|s| s.contains(&expr.id));
                    let is_text = hir_text_cmp
                        || self
                            .infer_expr_taut_ty(left)
                            .is_some_and(|t| self.is_text_ty(&t))
                        || self
                            .infer_expr_taut_ty(right)
                            .is_some_and(|t| self.is_text_ty(&t));
                    if is_text {
                        self.emit_as(left, WasmTy::I64)?;
                        self.emit_as(right, WasmTy::I64)?;
                        if matches!(op, BinOp::Eq | BinOp::Ne) {
                            self.emit_call(self.rt.str_eq);
                            if *op == BinOp::Ne {
                                self.code.push(0x50); // eqz
                                self.code.push(0xAD); // extend_i32_u
                            }
                        } else {
                            self.emit_call(self.rt.str_cmp);
                            self.code.extend_from_slice(&[0x42, 0x00]); // i64.const 0
                            let cmp_op = match op {
                                BinOp::Lt => 0x53, // i64.lt_s
                                BinOp::Gt => 0x55, // i64.gt_s
                                BinOp::Le => 0x57, // i64.le_s
                                _ => 0x59,         // i64.ge_s
                            };
                            self.code.extend_from_slice(&[cmp_op, 0xAD]);
                        }
                        return Ok(WasmTy::I64);
                    }
                }
                let lt = self.emit_expr(left)?;
                let left_end = self.code.len();
                let rt = self.emit_expr(right)?;
                let op_ty = if lt == WasmTy::F32 || rt == WasmTy::F32 {
                    if let Some(insn) = conversion(lt, WasmTy::F32) {
                        self.code.insert(left_end, insn);
                    }
                    self.code.extend(conversion(rt, WasmTy::F32));
                    WasmTy::F32
                } else {
                    lt
                };
                let eff_sk = match (
                    self.scalar_kind_of_expr(left),
                    self.scalar_kind_of_expr(right),
                ) {
                    (Some(k), _) if k != ScalarKind::I64 => Some(k),
                    (_, Some(k)) if k != ScalarKind::I64 => Some(k),
                    (Some(k), _) | (_, Some(k)) => Some(k),
                    _ => None,
                };
                let is_unsigned = eff_sk.is_some_and(|k| k.is_unsigned());
                let proved = self.is_proved_no_ov(expr.id);
                match (op_ty, op) {
                    (WasmTy::I64, BinOp::Add | BinOp::Sub | BinOp::Mul) => {
                        self.emit_checked_i64_arith(*op, eff_sk, proved);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::I64, BinOp::Div) => {
                        self.emit_checked_i64_div_rem(false, eff_sk, proved);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::I64, BinOp::Mod) => {
                        self.emit_checked_i64_div_rem(true, eff_sk, proved);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::I64, BinOp::BitAnd) => {
                        self.code.push(0x83);
                        if let Some(k) = eff_sk {
                            self.emit_normalize_int_scalar(k);
                        }
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::I64, BinOp::BitOr) => {
                        self.code.push(0x84);
                        if let Some(k) = eff_sk {
                            self.emit_normalize_int_scalar(k);
                        }
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::I64, BinOp::BitXor) => {
                        self.code.push(0x85);
                        if let Some(k) = eff_sk {
                            self.emit_normalize_int_scalar(k);
                        }
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::I64, BinOp::Shl) => {
                        self.emit_checked_i64_shift(true, eff_sk, proved);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::I64, BinOp::Shr) => {
                        self.emit_checked_i64_shift(false, eff_sk, proved);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::I64, BinOp::Eq) => {
                        self.code.extend_from_slice(&[0x51, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::I64, BinOp::Ne) => {
                        self.code.extend_from_slice(&[0x52, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::I64, BinOp::Lt) => {
                        self.code
                            .extend_from_slice(&[if is_unsigned { 0x54 } else { 0x53 }, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::I64, BinOp::Gt) => {
                        self.code
                            .extend_from_slice(&[if is_unsigned { 0x56 } else { 0x55 }, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::I64, BinOp::Le) => {
                        self.code
                            .extend_from_slice(&[if is_unsigned { 0x58 } else { 0x57 }, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::I64, BinOp::Ge) => {
                        self.code
                            .extend_from_slice(&[if is_unsigned { 0x5A } else { 0x59 }, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::F32, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div) => {
                        self.code.push(match op {
                            BinOp::Add => 0x92,
                            BinOp::Sub => 0x93,
                            BinOp::Mul => 0x94,
                            _ => 0x95,
                        });
                        if let Some(k) = eff_sk {
                            self.emit_normalize_float_scalar(k);
                        }
                        Ok(WasmTy::F32)
                    }
                    (WasmTy::F32, BinOp::Eq) => {
                        self.code.extend_from_slice(&[0x5B, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::F32, BinOp::Ne) => {
                        self.code.extend_from_slice(&[0x5C, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::F32, BinOp::Lt) => {
                        self.code.extend_from_slice(&[0x5D, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::F32, BinOp::Gt) => {
                        self.code.extend_from_slice(&[0x5E, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::F32, BinOp::Le) => {
                        self.code.extend_from_slice(&[0x5F, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::F32, BinOp::Ge) => {
                        self.code.extend_from_slice(&[0x60, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::F64, BinOp::Add) => {
                        self.code.push(0xA0);
                        Ok(WasmTy::F64)
                    }
                    (WasmTy::F64, BinOp::Sub) => {
                        self.code.push(0xA1);
                        Ok(WasmTy::F64)
                    }
                    (WasmTy::F64, BinOp::Mul) => {
                        self.code.push(0xA2);
                        Ok(WasmTy::F64)
                    }
                    (WasmTy::F64, BinOp::Div) => {
                        self.code.push(0xA3);
                        Ok(WasmTy::F64)
                    }
                    (WasmTy::F64, BinOp::Eq) => {
                        self.code.extend_from_slice(&[0x61, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::F64, BinOp::Ne) => {
                        self.code.extend_from_slice(&[0x62, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::F64, BinOp::Lt) => {
                        self.code.extend_from_slice(&[0x63, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::F64, BinOp::Gt) => {
                        self.code.extend_from_slice(&[0x64, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::F64, BinOp::Le) => {
                        self.code.extend_from_slice(&[0x65, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    (WasmTy::F64, BinOp::Ge) => {
                        self.code.extend_from_slice(&[0x66, 0xAD]);
                        Ok(WasmTy::I64)
                    }
                    _ => Err(format!("unsupported binary op {:?} in wasm32", op)),
                }
            }
            ExprKind::Cast { expr: inner, ty } => {
                let src = self.emit_expr(inner)?;
                let dst = ty_to_wasm(ty, &self.meta.aliases);
                self.code.extend(conversion(src, dst));
                if dst == WasmTy::I64 {
                    if let Some(k) = ty_to_scalar_kind(ty, &self.meta.aliases) {
                        self.emit_normalize_int_scalar(k);
                    }
                } else if dst == WasmTy::F32 {
                    if let Some(k) = ty_to_scalar_kind(ty, &self.meta.aliases) {
                        self.emit_normalize_float_scalar(k);
                    }
                }
                Ok(dst)
            }
            ExprKind::TryCast { expr: inner, ty } => {
                // Returns Result[T, Text]: Ok(v) (tag=0, payload=v) if in range, else Err("cast overflow") (tag=1)
                let err_msg_off = self
                    .meta
                    .string_offsets
                    .get("cast overflow")
                    .copied()
                    .unwrap_or(16) as i64;
                let src_sk = self.scalar_kind_of_expr(inner);
                let src_ty = self.emit_expr(inner)?;
                let dst_sk = ty_to_scalar_kind(ty, &self.meta.aliases);
                let dst_ty = ty_to_wasm(ty, &self.meta.aliases);
                let out_res = self.alloc_temp(WasmTy::I64);
                if src_ty == WasmTy::I64 && dst_ty == WasmTy::I64 {
                    let vtmp = self.alloc_temp(WasmTy::I64);
                    self.emit_local_set(vtmp);
                    let src_unsigned = src_sk.is_some_and(|k| k.is_unsigned());
                    if let Some(k) = dst_sk {
                        let lo = k.min_i128().unwrap_or(i64::MIN as i128);
                        let hi = k.max_i128().unwrap_or(i64::MAX as i128);
                        if src_unsigned {
                            self.emit_local_get(vtmp);
                            self.emit_i64_const(hi as i64);
                            self.code.push(0x58); // le_u
                        } else if k == ScalarKind::U64 {
                            self.emit_local_get(vtmp);
                            self.emit_i64_const(0);
                            self.code.push(0x59); // ge_s
                        } else {
                            self.emit_local_get(vtmp);
                            self.emit_i64_const(lo as i64);
                            self.code.push(0x59); // ge_s
                            self.emit_local_get(vtmp);
                            self.emit_i64_const(hi as i64);
                            self.code.push(0x57); // le_s
                            self.code.push(0x71); // i32.and
                        }
                    } else {
                        self.emit_i32_const(1);
                    }
                    self.code.extend_from_slice(&[0x04, 0x40]);
                    // Ok(normalized(vtmp)) -> tag = 0
                    self.emit_alloc_bytes(16);
                    self.emit_local_set(out_res);
                    self.emit_i64_const(0);
                    self.emit_store_slot_to_local(out_res, 0, WasmTy::I64);
                    self.emit_local_get(vtmp);
                    if let Some(k) = dst_sk {
                        self.emit_normalize_int_scalar(k);
                    }
                    self.emit_store_slot_to_local(out_res, 8, WasmTy::I64);
                    self.code.push(0x05); // else Err("cast overflow") -> tag = 1
                    self.emit_alloc_bytes(16);
                    self.emit_local_set(out_res);
                    self.emit_i64_const(1);
                    self.emit_store_slot_to_local(out_res, 0, WasmTy::I64);
                    self.emit_i64_const(err_msg_off);
                    self.emit_store_slot_to_local(out_res, 8, WasmTy::I64);
                    self.code.push(0x0B);
                } else {
                    self.code.extend(conversion(src_ty, dst_ty));
                    if dst_ty == WasmTy::F32 {
                        if let Some(k) = dst_sk {
                            self.emit_normalize_float_scalar(k);
                        }
                    }
                    let vtmp = self.alloc_temp(dst_ty);
                    self.emit_local_set(vtmp);
                    self.emit_alloc_bytes(16);
                    self.emit_local_set(out_res);
                    self.emit_i64_const(0);
                    self.emit_store_slot_to_local(out_res, 0, WasmTy::I64);
                    self.emit_local_get(vtmp);
                    self.emit_store_slot_to_local(out_res, 8, dst_ty);
                }
                self.emit_local_get(out_res);
                Ok(WasmTy::I64)
            }
            ExprKind::RecordLit { name, fields, .. } => {
                let decl_fields = self
                    .meta
                    .records
                    .get(name)
                    .cloned()
                    .ok_or_else(|| format!("unknown record `{}` in wasm32 backend", name))?;
                let ptr = self.alloc_temp(WasmTy::I64);
                self.emit_alloc_bytes((decl_fields.len().max(1) * 8) as i32);
                self.emit_local_set(ptr);
                for (fname, fexpr) in fields {
                    let Some((fidx, (_, fty))) = decl_fields
                        .iter()
                        .enumerate()
                        .find(|(_, (dn, _))| dn == fname)
                    else {
                        continue;
                    };
                    let fwty = ty_to_wasm(fty, &self.meta.aliases);
                    let fsk = ty_to_scalar_kind(fty, &self.meta.aliases);
                    self.emit_as(fexpr, fwty)?;
                    if fwty == WasmTy::I64 {
                        if let Some(k) = fsk {
                            self.emit_normalize_int_scalar(k);
                        }
                    } else if fwty == WasmTy::F32 {
                        if let Some(k) = fsk {
                            self.emit_normalize_float_scalar(k);
                        }
                    }
                    self.emit_store_slot_to_local(ptr, (fidx * 8) as u32, fwty);
                }
                self.emit_local_get(ptr);
                Ok(WasmTy::I64)
            }
            ExprKind::RecordUpdate { name, base, fields, .. } => {
                let decl_fields = self
                    .meta
                    .records
                    .get(name)
                    .cloned()
                    .ok_or_else(|| format!("unknown record `{}` in wasm32 update", name))?;
                let base_ptr = self.alloc_temp(WasmTy::I64);
                self.emit_as(base, WasmTy::I64)?;
                self.emit_local_set(base_ptr);
                let new_ptr = self.alloc_temp(WasmTy::I64);
                self.emit_alloc_bytes((decl_fields.len().max(1) * 8) as i32);
                self.emit_local_set(new_ptr);
                for i in 0..decl_fields.len() {
                    self.emit_load_slot_from_local(base_ptr, (i * 8) as u32, WasmTy::I64);
                    self.emit_store_slot_to_local(new_ptr, (i * 8) as u32, WasmTy::I64);
                }
                for (fname, fexpr) in fields {
                    let Some((fidx, (_, fty))) = decl_fields
                        .iter()
                        .enumerate()
                        .find(|(_, (dn, _))| dn == fname)
                    else {
                        continue;
                    };
                    let fwty = ty_to_wasm(fty, &self.meta.aliases);
                    let fsk = ty_to_scalar_kind(fty, &self.meta.aliases);
                    self.emit_as(fexpr, fwty)?;
                    if fwty == WasmTy::I64 {
                        if let Some(k) = fsk {
                            self.emit_normalize_int_scalar(k);
                        }
                    } else if fwty == WasmTy::F32 {
                        if let Some(k) = fsk {
                            self.emit_normalize_float_scalar(k);
                        }
                    }
                    self.emit_store_slot_to_local(new_ptr, (fidx * 8) as u32, fwty);
                }
                self.emit_local_get(new_ptr);
                Ok(WasmTy::I64)
            }
            ExprKind::Field { target, field } => {
                // Unit enum variant `Enum.Variant` / `Option.None`
                if let ExprKind::Ident(en) = &target.kind {
                    let qual = format!("{en}.{field}");
                    if let Some(&tag) = self.meta.enum_tags.get(&qual) {
                        return self.emit_alloc_enum(tag, &[]);
                    }
                }
                let rec_ty = self
                    .infer_expr_taut_ty(target)
                    .ok_or_else(|| format!("cannot infer record type for `.{}` in wasm32", field))?;
                let (fidx, fty) = self
                    .resolve_record_field(&rec_ty, field)
                    .ok_or_else(|| format!("unknown record field `{}` in wasm32", field))?;
                let fwty = ty_to_wasm(&fty, &self.meta.aliases);
                let ptr = self.alloc_temp(WasmTy::I64);
                self.emit_as(target, WasmTy::I64)?;
                self.emit_local_set(ptr);
                self.emit_load_slot_from_local(ptr, (fidx * 8) as u32, fwty);
                Ok(fwty)
            }
            ExprKind::Tuple(elems) => {
                let ptr = self.alloc_temp(WasmTy::I64);
                self.emit_alloc_bytes((elems.len().max(1) * 8) as i32);
                self.emit_local_set(ptr);
                for (i, el) in elems.iter().enumerate() {
                    let ety = self.emit_expr(el)?;
                    self.emit_store_slot_to_local(ptr, (i * 8) as u32, ety);
                }
                self.emit_local_get(ptr);
                Ok(WasmTy::I64)
            }
            ExprKind::TupleIndex { target, index } => {
                let tup_ty = self.infer_expr_taut_ty(target);
                let ewty = match tup_ty
                    .as_ref()
                    .map(|t| resolve_alias_base(t, &self.meta.aliases))
                {
                    Some(TypeExpr::Tuple(ts, _)) => ts
                        .get(*index)
                        .map(|t| ty_to_wasm(t, &self.meta.aliases))
                        .unwrap_or(WasmTy::I64),
                    _ => WasmTy::I64,
                };
                let ptr = self.alloc_temp(WasmTy::I64);
                self.emit_as(target, WasmTy::I64)?;
                self.emit_local_set(ptr);
                self.emit_load_slot_from_local(ptr, (*index * 8) as u32, ewty);
                Ok(ewty)
            }
            ExprKind::List(elems) => {
                let hdr = self.alloc_temp(WasmTy::I64);
                self.emit_alloc_bytes(24);
                self.emit_local_set(hdr);
                let cap = elems.len().max(4);
                let data = self.alloc_temp(WasmTy::I64);
                self.emit_alloc_bytes((cap * 8) as i32);
                self.emit_local_set(data);
                self.emit_i64_const(elems.len() as i64);
                self.emit_store_slot_to_local(hdr, 0, WasmTy::I64);
                self.emit_i64_const(cap as i64);
                self.emit_store_slot_to_local(hdr, 8, WasmTy::I64);
                self.emit_local_get(data);
                self.emit_store_slot_to_local(hdr, 16, WasmTy::I64);
                for (i, el) in elems.iter().enumerate() {
                    let ety = self.emit_expr(el)?;
                    self.emit_store_slot_to_local(data, (i * 8) as u32, ety);
                }
                self.emit_local_get(hdr);
                Ok(WasmTy::I64)
            }
            ExprKind::ArrayRepeat { value, len } => {
                let val_ty = self.emit_expr(value)?;
                let val_bits = self.alloc_temp(WasmTy::I64);
                self.emit_pack_to_i64_bits(val_ty);
                self.emit_local_set(val_bits);
                let hdr = self.alloc_temp(WasmTy::I64);
                self.emit_alloc_bytes(24);
                self.emit_local_set(hdr);
                let cap = (*len).max(1);
                let data = self.alloc_temp(WasmTy::I64);
                self.emit_alloc_bytes((cap * 8) as i32);
                self.emit_local_set(data);
                self.emit_i64_const(*len as i64);
                self.emit_store_slot_to_local(hdr, 0, WasmTy::I64);
                self.emit_i64_const(cap as i64);
                self.emit_store_slot_to_local(hdr, 8, WasmTy::I64);
                self.emit_local_get(data);
                self.emit_store_slot_to_local(hdr, 16, WasmTy::I64);
                // Fill loop 0..len
                let i_var = self.alloc_temp(WasmTy::I64);
                self.emit_i64_const(0);
                self.emit_local_set(i_var);
                self.code.extend_from_slice(&[0x02, 0x40, 0x03, 0x40]);
                self.emit_local_get(i_var);
                self.emit_i64_const(*len as i64);
                self.code.push(0x59); // ge_s
                self.code.extend_from_slice(&[0x0D, 0x01]);
                self.emit_local_get(data);
                self.emit_local_get(i_var);
                self.emit_i64_const(3);
                self.code.push(0x86);
                self.code.push(0x7C);
                self.code.push(0xA7); // i32.wrap_i64
                self.emit_local_get(val_bits);
                self.code.extend_from_slice(&[0x37, 0x00, 0x00]);
                self.emit_local_get(i_var);
                self.emit_i64_const(1);
                self.code.push(0x7C);
                self.emit_local_set(i_var);
                self.code.extend_from_slice(&[0x0C, 0x00, 0x0B, 0x0B]);
                self.emit_local_get(hdr);
                Ok(WasmTy::I64)
            }
            ExprKind::Index { target, index } => {
                if let ExprKind::Range { start, end } = &index.kind {
                    // List slice xs[start..end]
                    let hdr = self.alloc_temp(WasmTy::I64);
                    self.emit_as(target, WasmTy::I64)?;
                    self.emit_local_set(hdr);
                    let s_var = self.alloc_temp(WasmTy::I64);
                    let e_var = self.alloc_temp(WasmTy::I64);
                    self.emit_as(start, WasmTy::I64)?;
                    self.emit_local_set(s_var);
                    self.emit_as(end, WasmTy::I64)?;
                    self.emit_local_set(e_var);
                    let slen = self.alloc_temp(WasmTy::I64);
                    self.emit_local_get(e_var);
                    self.emit_local_get(s_var);
                    self.code.push(0x7D); // sub
                    self.emit_local_set(slen);
                    let nhdr = self.alloc_temp(WasmTy::I64);
                    self.emit_alloc_bytes(24);
                    self.emit_local_set(nhdr);
                    let ndata = self.alloc_temp(WasmTy::I64);
                    self.emit_local_get(slen);
                    self.emit_i64_const(1);
                    self.code.push(0x7C);
                    self.emit_i64_const(3);
                    self.code.push(0x86);
                    self.code.push(0xA7);
                    self.emit_call(self.rt.alloc);
                    self.emit_local_set(ndata);
                    self.emit_local_get(slen);
                    self.emit_store_slot_to_local(nhdr, 0, WasmTy::I64);
                    self.emit_local_get(slen);
                    self.emit_i64_const(1);
                    self.code.push(0x7C);
                    self.emit_store_slot_to_local(nhdr, 8, WasmTy::I64);
                    self.emit_local_get(ndata);
                    self.emit_store_slot_to_local(nhdr, 16, WasmTy::I64);
                    let src_data = self.alloc_temp(WasmTy::I64);
                    self.emit_load_slot_from_local(hdr, 16, WasmTy::I64);
                    self.emit_local_set(src_data);
                    let i_var = self.alloc_temp(WasmTy::I64);
                    self.emit_i64_const(0);
                    self.emit_local_set(i_var);
                    self.code.extend_from_slice(&[0x02, 0x40, 0x03, 0x40]);
                    self.emit_local_get(i_var);
                    self.emit_local_get(slen);
                    self.code.push(0x59);
                    self.code.extend_from_slice(&[0x0D, 0x01]);
                    self.emit_local_get(ndata);
                    self.emit_local_get(i_var);
                    self.emit_i64_const(3);
                    self.code.push(0x86);
                    self.code.push(0x7C);
                    self.code.push(0xA7);
                    self.emit_local_get(src_data);
                    self.emit_local_get(s_var);
                    self.emit_local_get(i_var);
                    self.code.push(0x7C);
                    self.emit_i64_const(3);
                    self.code.push(0x86);
                    self.code.push(0x7C);
                    self.code.push(0xA7);
                    self.code.extend_from_slice(&[0x29, 0x00, 0x00]);
                    self.code.extend_from_slice(&[0x37, 0x00, 0x00]);
                    self.emit_local_get(i_var);
                    self.emit_i64_const(1);
                    self.code.push(0x7C);
                    self.emit_local_set(i_var);
                    self.code.extend_from_slice(&[0x0C, 0x00, 0x0B, 0x0B]);
                    self.emit_local_get(nhdr);
                    return Ok(WasmTy::I64);
                }
                let elem_ty = self
                    .infer_expr_taut_ty(target)
                    .and_then(|t| self.list_elem_ty(&t));
                let ewty = elem_ty
                    .as_ref()
                    .map(|t| ty_to_wasm(t, &self.meta.aliases))
                    .unwrap_or(WasmTy::I64);
                let hdr = self.alloc_temp(WasmTy::I64);
                self.emit_as(target, WasmTy::I64)?;
                self.emit_local_set(hdr);
                let idx_tmp = self.alloc_temp(WasmTy::I64);
                self.emit_as(index, WasmTy::I64)?;
                self.emit_local_set(idx_tmp);
                // Bounds check
                self.emit_local_get(idx_tmp);
                self.emit_i64_const(0);
                self.code.push(0x53);
                self.emit_local_get(idx_tmp);
                self.emit_load_slot_from_local(hdr, 0, WasmTy::I64);
                self.code.push(0x59);
                self.code.push(0x72);
                self.emit_trap_if_top_i32();
                let slot_ptr = self.alloc_temp(WasmTy::I64);
                self.emit_load_slot_from_local(hdr, 16, WasmTy::I64);
                self.emit_local_get(idx_tmp);
                self.emit_i64_const(3);
                self.code.push(0x86);
                self.code.push(0x7C);
                self.emit_local_set(slot_ptr);
                self.emit_load_slot_from_local(slot_ptr, 0, ewty);
                Ok(ewty)
            }
            ExprKind::Try(inner) => {
                let inner_ty = self.infer_expr_taut_ty(inner);
                let is_result = inner_ty
                    .as_ref()
                    .is_some_and(|t| matches!(resolve_alias_base(t, &self.meta.aliases), TypeExpr::Named { name, .. } if name == "Result"))
                    || self.return_taut_ty.as_ref().is_some_and(|t| matches!(resolve_alias_base(t, &self.meta.aliases), TypeExpr::Named { name, .. } if name == "Result"));
                let err_tag = if is_result { 1i64 } else { 0i64 };
                let ok_ty = inner_ty
                    .as_ref()
                    .and_then(|t| match resolve_alias_base(t, &self.meta.aliases) {
                        TypeExpr::Named { args, .. } if !args.is_empty() => {
                            Some(ty_to_wasm(&args[0], &self.meta.aliases))
                        }
                        _ => None,
                    })
                    .unwrap_or(WasmTy::I64);
                let ptr = self.alloc_temp(WasmTy::I64);
                self.emit_as(inner, WasmTy::I64)?;
                self.emit_local_set(ptr);
                self.emit_load_slot_from_local(ptr, 0, WasmTy::I64);
                self.emit_i64_const(err_tag);
                self.code.push(0x51); // eq -> early return
                self.code.extend_from_slice(&[0x04, 0x40]);
                self.nesting += 1;
                self.emit_defers_from(0)?;
                self.emit_local_get(ptr);
                self.code.push(0x0F); // return Option/Result ptr
                self.nesting -= 1;
                self.code.push(0x0B);
                self.emit_load_slot_from_local(ptr, 8, ok_ty);
                Ok(ok_ty)
            }
            ExprKind::Match { scrutinee, arms } => self.emit_match(scrutinee, arms, true),
            ExprKind::If { .. }
            | ExprKind::Block(_)
            | ExprKind::Unsafe(_)
            | ExprKind::Comptime(_) => Ok(self.emit_expr_opt(expr)?.unwrap_or(WasmTy::I64)),
            ExprKind::Call { callee, args } => self.emit_call_expr(callee, args),
            _ => Err(format!(
                "unsupported expr in general wasm32 MVP: {:?}",
                expr.kind
            )),
        }
    }

    pub(super) fn emit_call_expr(&mut self, callee: &Expr, args: &[CallArg]) -> Result<WasmTy, String> {
        // Method calls & qualified enum constructors `X.m(...)`
        if let ExprKind::Field { target, field } = &callee.kind {
            if let ExprKind::Ident(en) = &target.kind {
                let qual = format!("{en}.{field}");
                if let Some(&tag) = self.meta.enum_tags.get(&qual) {
                    return self.emit_alloc_enum(tag, args);
                }
            }
            match field.as_str() {
                "len" if args.is_empty() => {
                    let hdr = self.alloc_temp(WasmTy::I64);
                    self.emit_as(target, WasmTy::I64)?;
                    self.emit_local_set(hdr);
                    self.emit_load_slot_from_local(hdr, 0, WasmTy::I64);
                    return Ok(WasmTy::I64);
                }
                "abs" if args.is_empty() => {
                    let ty = self.emit_expr(target)?;
                    match ty {
                        WasmTy::F32 => {
                            self.code.push(0x8B);
                            return Ok(WasmTy::F32);
                        }
                        WasmTy::F64 => {
                            self.code.push(0x99);
                            return Ok(WasmTy::F64);
                        }
                        WasmTy::I64 => {
                            let tmp = self.alloc_temp(WasmTy::I64);
                            self.emit_local_set(tmp);
                            self.emit_local_get(tmp);
                            self.emit_i64_const(0);
                            self.code.push(0x53);
                            self.code.extend_from_slice(&[0x04, WasmTy::I64.byte()]);
                            self.emit_i64_const(0);
                            self.emit_local_get(tmp);
                            self.code.push(0x7D);
                            self.code.push(0x05);
                            self.emit_local_get(tmp);
                            self.code.push(0x0B);
                            return Ok(WasmTy::I64);
                        }
                    }
                }
                "push" if args.len() == 1 => {
                    self.emit_as(target, WasmTy::I64)?;
                    let ety = self.emit_expr(&args[0].value)?;
                    self.emit_pack_to_i64_bits(ety);
                    self.emit_call(self.rt.list_push);
                    return Ok(WasmTy::I64);
                }
                "pop" if args.is_empty() => {
                    let hdr = self.alloc_temp(WasmTy::I64);
                    self.emit_as(target, WasmTy::I64)?;
                    self.emit_local_set(hdr);
                    let len_v = self.alloc_temp(WasmTy::I64);
                    self.emit_load_slot_from_local(hdr, 0, WasmTy::I64);
                    self.emit_local_set(len_v);
                    let out_opt = self.alloc_temp(WasmTy::I64);
                    self.emit_local_get(len_v);
                    self.emit_i64_const(0);
                    self.code.push(0x55); // gt_s
                    self.code.extend_from_slice(&[0x04, 0x40]);
                    // decrement len, load last slot, wrap in Some
                    let nlen = self.alloc_temp(WasmTy::I64);
                    self.emit_local_get(len_v);
                    self.emit_i64_const(1);
                    self.code.push(0x7D);
                    self.emit_local_set(nlen);
                    self.emit_local_get(nlen);
                    self.emit_store_slot_to_local(hdr, 0, WasmTy::I64);
                    let slot_ptr = self.alloc_temp(WasmTy::I64);
                    self.emit_load_slot_from_local(hdr, 16, WasmTy::I64);
                    self.emit_local_get(nlen);
                    self.emit_i64_const(3);
                    self.code.push(0x86);
                    self.code.push(0x7C);
                    self.emit_local_set(slot_ptr);
                    let val_bits = self.alloc_temp(WasmTy::I64);
                    self.emit_load_slot_from_local(slot_ptr, 0, WasmTy::I64);
                    self.emit_local_set(val_bits);
                    self.emit_alloc_bytes(16);
                    self.emit_local_set(out_opt);
                    self.emit_i64_const(1);
                    self.emit_store_slot_to_local(out_opt, 0, WasmTy::I64);
                    self.emit_local_get(val_bits);
                    self.emit_store_slot_to_local(out_opt, 8, WasmTy::I64);
                    self.code.push(0x05); // else None
                    self.emit_alloc_bytes(8);
                    self.emit_local_set(out_opt);
                    self.emit_i64_const(0);
                    self.emit_store_slot_to_local(out_opt, 0, WasmTy::I64);
                    self.code.push(0x0B);
                    self.emit_local_get(out_opt);
                    return Ok(WasmTy::I64);
                }
                _ => {}
            }
            return Err(format!(
                "unsupported method call `.{}` in general wasm32 MVP",
                field
            ));
        }

        let ExprKind::Ident(fname) = &callee.kind else {
            return Err("indirect calls not yet supported in general wasm32 MVP".into());
        };

        // Built-in functions & unqualified enum constructors
        match fname.as_str() {
            "buf_new" if args.is_empty() => {
                let empty_off = self.meta.string_offsets.get("").copied().unwrap_or(16) as i64;
                let cell = self.alloc_temp(WasmTy::I64);
                self.emit_alloc_bytes(8);
                self.emit_local_set(cell);
                self.emit_i64_const(empty_off);
                self.emit_store_slot_to_local(cell, 0, WasmTy::I64);
                self.emit_local_get(cell);
                return Ok(WasmTy::I64);
            }
            "buf_push" | "buf_push_str" | "buf_push_text" if args.len() == 2 => {
                let cell = self.alloc_temp(WasmTy::I64);
                self.emit_as(&args[0].value, WasmTy::I64)?;
                self.emit_local_set(cell);
                let rhs = self.alloc_temp(WasmTy::I64);
                self.emit_as(&args[1].value, WasmTy::I64)?;
                self.emit_local_set(rhs);
                self.emit_load_slot_from_local(cell, 0, WasmTy::I64);
                self.emit_local_get(rhs);
                self.emit_call(self.rt.str_concat);
                self.emit_store_slot_to_local(cell, 0, WasmTy::I64);
                self.emit_local_get(cell);
                return Ok(WasmTy::I64);
            }
            "buf_to_text" | "buf_finish" if args.len() == 1 => {
                let cell = self.alloc_temp(WasmTy::I64);
                self.emit_as(&args[0].value, WasmTy::I64)?;
                self.emit_local_set(cell);
                self.emit_load_slot_from_local(cell, 0, WasmTy::I64);
                return Ok(WasmTy::I64);
            }
            "len" if args.len() == 1 => {
                let hdr = self.alloc_temp(WasmTy::I64);
                self.emit_as(&args[0].value, WasmTy::I64)?;
                self.emit_local_set(hdr);
                self.emit_load_slot_from_local(hdr, 0, WasmTy::I64);
                return Ok(WasmTy::I64);
            }
            "push" | "list_push" if args.len() == 2 => {
                self.emit_as(&args[0].value, WasmTy::I64)?;
                let ety = self.emit_expr(&args[1].value)?;
                self.emit_pack_to_i64_bits(ety);
                self.emit_call(self.rt.list_push);
                return Ok(WasmTy::I64);
            }
            "pop" | "list_pop" if args.len() == 1 => {
                let hdr = self.alloc_temp(WasmTy::I64);
                self.emit_as(&args[0].value, WasmTy::I64)?;
                self.emit_local_set(hdr);
                let len_v = self.alloc_temp(WasmTy::I64);
                self.emit_load_slot_from_local(hdr, 0, WasmTy::I64);
                self.emit_local_set(len_v);
                let out_opt = self.alloc_temp(WasmTy::I64);
                self.emit_local_get(len_v);
                self.emit_i64_const(0);
                self.code.push(0x55);
                self.code.extend_from_slice(&[0x04, 0x40]);
                let nlen = self.alloc_temp(WasmTy::I64);
                self.emit_local_get(len_v);
                self.emit_i64_const(1);
                self.code.push(0x7D);
                self.emit_local_set(nlen);
                self.emit_local_get(nlen);
                self.emit_store_slot_to_local(hdr, 0, WasmTy::I64);
                let slot_ptr = self.alloc_temp(WasmTy::I64);
                self.emit_load_slot_from_local(hdr, 16, WasmTy::I64);
                self.emit_local_get(nlen);
                self.emit_i64_const(3);
                self.code.push(0x86);
                self.code.push(0x7C);
                self.emit_local_set(slot_ptr);
                let val_bits = self.alloc_temp(WasmTy::I64);
                self.emit_load_slot_from_local(slot_ptr, 0, WasmTy::I64);
                self.emit_local_set(val_bits);
                self.emit_alloc_bytes(16);
                self.emit_local_set(out_opt);
                self.emit_i64_const(1);
                self.emit_store_slot_to_local(out_opt, 0, WasmTy::I64);
                self.emit_local_get(val_bits);
                self.emit_store_slot_to_local(out_opt, 8, WasmTy::I64);
                self.code.push(0x05);
                self.emit_alloc_bytes(8);
                self.emit_local_set(out_opt);
                self.emit_i64_const(0);
                self.emit_store_slot_to_local(out_opt, 0, WasmTy::I64);
                self.code.push(0x0B);
                self.emit_local_get(out_opt);
                return Ok(WasmTy::I64);
            }
            "list_new" if args.is_empty() => {
                let hdr = self.alloc_temp(WasmTy::I64);
                self.emit_alloc_bytes(24);
                self.emit_local_set(hdr);
                let data = self.alloc_temp(WasmTy::I64);
                self.emit_alloc_bytes(32);
                self.emit_local_set(data);
                self.emit_i64_const(0);
                self.emit_store_slot_to_local(hdr, 0, WasmTy::I64);
                self.emit_i64_const(4);
                self.emit_store_slot_to_local(hdr, 8, WasmTy::I64);
                self.emit_local_get(data);
                self.emit_store_slot_to_local(hdr, 16, WasmTy::I64);
                self.emit_local_get(hdr);
                return Ok(WasmTy::I64);
            }
            "list_filled" if args.len() == 2 => {
                let n_var = self.alloc_temp(WasmTy::I64);
                self.emit_as(&args[0].value, WasmTy::I64)?;
                self.emit_local_set(n_var);
                let val_ty = self.emit_expr(&args[1].value)?;
                let val_bits = self.alloc_temp(WasmTy::I64);
                self.emit_pack_to_i64_bits(val_ty);
                self.emit_local_set(val_bits);
                let hdr = self.alloc_temp(WasmTy::I64);
                self.emit_alloc_bytes(24);
                self.emit_local_set(hdr);
                let data = self.alloc_temp(WasmTy::I64);
                self.emit_local_get(n_var);
                self.emit_i64_const(1);
                self.code.push(0x7C);
                self.emit_i64_const(3);
                self.code.push(0x86);
                self.code.push(0xA7);
                self.emit_call(self.rt.alloc);
                self.emit_local_set(data);
                self.emit_local_get(n_var);
                self.emit_store_slot_to_local(hdr, 0, WasmTy::I64);
                self.emit_local_get(n_var);
                self.emit_i64_const(1);
                self.code.push(0x7C);
                self.emit_store_slot_to_local(hdr, 8, WasmTy::I64);
                self.emit_local_get(data);
                self.emit_store_slot_to_local(hdr, 16, WasmTy::I64);
                let i_var = self.alloc_temp(WasmTy::I64);
                self.emit_i64_const(0);
                self.emit_local_set(i_var);
                self.code.extend_from_slice(&[0x02, 0x40, 0x03, 0x40]);
                self.emit_local_get(i_var);
                self.emit_local_get(n_var);
                self.code.push(0x59);
                self.code.extend_from_slice(&[0x0D, 0x01]);
                self.emit_local_get(data);
                self.emit_local_get(i_var);
                self.emit_i64_const(3);
                self.code.push(0x86);
                self.code.push(0x7C);
                self.code.push(0xA7);
                self.emit_local_get(val_bits);
                self.code.extend_from_slice(&[0x37, 0x00, 0x00]);
                self.emit_local_get(i_var);
                self.emit_i64_const(1);
                self.code.push(0x7C);
                self.emit_local_set(i_var);
                self.code.extend_from_slice(&[0x0C, 0x00, 0x0B, 0x0B]);
                self.emit_local_get(hdr);
                return Ok(WasmTy::I64);
            }
            "abs" if args.len() == 1 => {
                let ty = self.emit_expr(&args[0].value)?;
                match ty {
                    WasmTy::F32 => {
                        self.code.push(0x8B); // f32.abs
                        return Ok(WasmTy::F32);
                    }
                    WasmTy::F64 => {
                        self.code.push(0x99); // f64.abs
                        return Ok(WasmTy::F64);
                    }
                    WasmTy::I64 => {
                        let tmp = self.alloc_temp(WasmTy::I64);
                        self.emit_local_set(tmp);
                        self.emit_local_get(tmp);
                        self.emit_i64_const(0);
                        self.code.push(0x53); // lt_s
                        self.code.extend_from_slice(&[0x04, WasmTy::I64.byte()]);
                        self.emit_i64_const(0);
                        self.emit_local_get(tmp);
                        self.code.push(0x7D);
                        self.code.push(0x05);
                        self.emit_local_get(tmp);
                        self.code.push(0x0B);
                        return Ok(WasmTy::I64);
                    }
                }
            }
            "min" | "max" if args.len() == 2 => {
                let lt = self.emit_expr(&args[0].value)?;
                let a = self.alloc_temp(lt);
                self.emit_local_set(a);
                self.emit_as(&args[1].value, lt)?;
                let b = self.alloc_temp(lt);
                self.emit_local_set(b);
                match lt {
                    WasmTy::F32 => {
                        self.emit_local_get(a);
                        self.emit_local_get(b);
                        self.code.push(if fname == "min" { 0x96 } else { 0x97 });
                    }
                    WasmTy::F64 => {
                        self.emit_local_get(a);
                        self.emit_local_get(b);
                        self.code.push(if fname == "min" { 0xA4 } else { 0xA5 });
                    }
                    WasmTy::I64 => {
                        self.emit_local_get(a);
                        self.emit_local_get(b);
                        self.emit_local_get(a);
                        self.emit_local_get(b);
                        self.code.push(if fname == "min" { 0x53 } else { 0x55 }); // lt_s / gt_s
                        self.code.push(0x1B); // select
                    }
                }
                return Ok(lt);
            }
            _ => {}
        }

        if let Some(&tag) = self.meta.enum_tags.get(fname) {
            return self.emit_alloc_enum(tag, args);
        }

        let Some(sig) = self.sigs.get(fname) else {
            return Err(format!("unknown wasm32 function `{}`", fname));
        };
        if sig.params.len() != args.len() {
            return Err(format!("wrong argument count for wasm32 function `{fname}`"));
        }

        // Handle `inout` arguments by boxing into an 8-byte linear-memory cell before the call
        // and writing the mutated value back into the caller's variable after the call!
        let mut writebacks: Vec<(String, u32, WasmTy)> = Vec::new();
        for ((arg, &pty), (&is_io, ptaut)) in args
            .iter()
            .zip(&sig.params)
            .zip(sig.param_is_inout.iter().zip(&sig.param_taut_tys))
        {
            if is_io {
                let val_wty = ty_to_wasm(ptaut, &self.meta.aliases);
                if let ExprKind::Ident(vname) = &arg.value.kind {
                    if self.inout_locals.contains(vname) {
                        // Already boxed: forward the pointer directly!
                        let &(pidx, _) = self.locals.get(vname).unwrap();
                        self.emit_local_get(pidx);
                        continue;
                    }
                    let cell = self.alloc_temp(WasmTy::I64);
                    self.emit_alloc_bytes(8);
                    self.emit_local_set(cell);
                    self.emit_as(&arg.value, val_wty)?;
                    self.emit_store_slot_to_local(cell, 0, val_wty);
                    self.emit_local_get(cell);
                    writebacks.push((vname.clone(), cell, val_wty));
                } else {
                    let cell = self.alloc_temp(WasmTy::I64);
                    self.emit_alloc_bytes(8);
                    self.emit_local_set(cell);
                    self.emit_as(&arg.value, val_wty)?;
                    self.emit_store_slot_to_local(cell, 0, val_wty);
                    self.emit_local_get(cell);
                }
            } else {
                self.emit_as(&arg.value, pty)?;
            }
        }
        self.emit_call(sig.idx);
        let ret_ty = sig.ret;
        if !writebacks.is_empty() {
            let ret_tmp = ret_ty.map(|rt| {
                let t = self.alloc_temp(rt);
                self.emit_local_set(t);
                t
            });
            for (vname, cell, val_wty) in writebacks {
                self.emit_load_slot_from_local(cell, 0, val_wty);
                self.emit_write_named_local(&vname)?;
            }
            if let (Some(t), Some(rt)) = (ret_tmp, ret_ty) {
                self.emit_local_get(t);
                return Ok(rt);
            }
            self.emit_i64_const(0);
            return Ok(WasmTy::I64);
        }
        if let Some(rt) = ret_ty {
            Ok(rt)
        } else {
            self.emit_i64_const(0);
            Ok(WasmTy::I64)
        }
    }
}
