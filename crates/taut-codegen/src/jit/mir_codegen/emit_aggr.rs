//! Record, Enum, Tuple, List, Bytes, and FixedArray aggregate allocation and
//! access emission for Single-Source `taut-mir` -> Cranelift JIT Codegen.

use super::super::*;
use super::rc::ConsumeSite;
use super::types::{MirValKind, parse_simple_type_expr, stack_array_layout};
use super::MirJitEmitter;
use taut_mir::MirVal;

impl<'a, 'b, 'e> MirJitEmitter<'a, 'b, 'e> {
    fn emit_ancestors_unique(&mut self, ancs: &[MirVal]) -> Result<Value, String> {
        if ancs.is_empty() {
            return Ok(self.builder.ins().iconst(types::I64, 1));
        }
        let one = self.builder.ins().iconst(types::I64, 1);
        let mut acc: Option<Value> = None;
        for &a in ancs {
            let av = self.get_val(a)?;
            let rc = self.builder.ins().load(types::I64, MemFlags::new(), av, 0);
            let is_u = self.builder.ins().icmp(IntCC::Equal, rc, one);
            acc = Some(match acc {
                Some(prev) => self.builder.ins().band(prev, is_u),
                None => is_u,
            });
        }
        Ok(self.builder.ins().uextend(types::I64, acc.unwrap()))
    }

    pub(super) fn emit_alloc_record(
        &mut self,
        bid: u32,
        ii: usize,
        record: &str,
        fields: &[(String, MirVal)],
    ) -> Result<Value, String> {
        let lay = self
            .env
            .records
            .get(record)
            .cloned()
            .ok_or_else(|| format!("unknown record `{}` in JIT function `{}`", record, self.f.name))?;

        if let Some(ref cl) = lay.c_layout {
            let obj = self.call_cstruct_alloc(cl.size, cl.align);
            let base = self.call_1(self.env.rt.cstruct_data_ptr, obj);
            for (fname, fval) in fields {
                if let Some(cfl) = cl.fields.iter().find(|cf| cf.name == *fname) {
                    let fv = self.get_val(*fval)?;
                    self.emit_c_mem_store_ptr(base, cfl.byte_offset as i32, fv, &cfl.ty, false);
                }
            }
            return Ok(obj);
        }

        let nfields = lay.fields.len();
        let obj = if !lay.rc_mask_words.is_empty() {
            let bm_ptr = self.env.intern_overflow_rc_mask(&lay.rc_mask_words);
            let tv = self.builder.ins().iconst(types::I64, lay.tag);
            let lv = self.builder.ins().iconst(types::I64, nfields as i64);
            let bv = self.builder.ins().iconst(types::I64, bm_ptr);
            self.call_3(self.env.rt.rc_alloc_overflow, tv, lv, bv)
        } else {
            let tv = self.builder.ins().iconst(types::I64, lay.tag);
            let lv = self.builder.ins().iconst(types::I64, nfields as i64);
            let o = self.call_2(self.env.rt.rc_alloc, tv, lv);
            if lay.rc_mask != 0 {
                let mv = self.builder.ins().iconst(types::I64, lay.rc_mask);
                self.call_2_void(self.env.rt.rc_set_rc_mask, o, mv);
            }
            o
        };

        for (fi, (fname, fval)) in fields.iter().enumerate() {
            let Some((fidx, fl)) = lay
                .fields
                .iter()
                .enumerate()
                .find(|(_, fl)| fl.name == *fname)
            else {
                continue;
            };
            let fv = if fl.is_rc {
                self.emit_acquire_owned(*fval, ConsumeSite::Inst(bid, ii, fi as u8))?
            } else {
                self.get_val(*fval)?
            };
            let iv = self.builder.ins().iconst(types::I64, fidx as i64);
            self.call_3_void(self.env.rt.rc_set_field_raw, obj, iv, fv);
        }
        Ok(obj)
    }

    pub(super) fn emit_field_load(
        &mut self,
        dst: MirVal,
        target: MirVal,
        field: &str,
    ) -> Result<Value, String> {
        let tv = self.get_val(target)?;
        if let Some(MirValKind::Record {
            name,
            is_c_struct: true,
        }) = self.types.val_kinds.get(&target).cloned()
            && let Some(cfl) = self
                .env
                .records
                .get(&name)
                .and_then(|r| r.c_layout.as_ref())
                .and_then(|cl| cl.fields.iter().find(|cf| cf.name == field))
                .cloned()
        {
            let base = self.call_1(self.env.rt.cstruct_data_ptr, tv);
            return Ok(self.emit_c_mem_load_ptr(base, cfl.byte_offset as i32, &cfl.ty, false));
        }
        let fidx = self.resolve_field_idx(target, field)?;
        let iv = self.builder.ins().iconst(types::I64, fidx as i64);
        if let Some(ancs) = self.rc.rmw_move_out_loads.get(&dst).cloned() {
            let anc_u = self.emit_ancestors_unique(&ancs)?;
            return Ok(self.call_3(self.env.rt.rc_take_slot, tv, iv, anc_u));
        }
        Ok(self.call_2(self.env.rt.rc_get_field, tv, iv))
    }

    pub(super) fn emit_field_store(
        &mut self,
        bid: u32,
        ii: usize,
        target: MirVal,
        field: &str,
        val: MirVal,
    ) -> Result<Value, String> {
        let owned_target = self.emit_acquire_owned(target, ConsumeSite::Inst(bid, ii, 0))?;
        if let Some(MirValKind::Record {
            name,
            is_c_struct: true,
        }) = self.types.val_kinds.get(&target).cloned()
            && let Some(cfl) = self
                .env
                .records
                .get(&name)
                .and_then(|r| r.c_layout.as_ref())
                .and_then(|cl| cl.fields.iter().find(|cf| cf.name == field))
                .cloned()
        {
            let uniq = self.call_1(self.env.rt.rc_ensure_unique, owned_target);
            let base = self.call_1(self.env.rt.cstruct_data_ptr, uniq);
            let vv = self.get_val(val)?;
            self.emit_c_mem_store_ptr(base, cfl.byte_offset as i32, vv, &cfl.ty, false);
            return Ok(uniq);
        }

        let uniq = self.call_1(self.env.rt.rc_ensure_unique, owned_target);
        let fidx = self.resolve_field_idx(target, field)?;
        let val_is_rc = match self.types.val_kinds.get(&target) {
            Some(MirValKind::Record {
                name,
                is_c_struct: false,
            }) => self
                .env
                .records
                .get(name)
                .and_then(|lay| lay.fields.iter().find(|fl| fl.name == field))
                .is_some_and(|fl| fl.is_rc),
            _ => false,
        };
        let vv = if val_is_rc {
            self.emit_acquire_owned(val, ConsumeSite::Inst(bid, ii, 1))?
        } else {
            self.get_val(val)?
        };
        let iv = self.builder.ins().iconst(types::I64, fidx as i64);
        self.call_3_void(self.env.rt.rc_set_field, uniq, iv, vv);
        Ok(uniq)
    }

    pub(super) fn emit_alloc_enum(
        &mut self,
        bid: u32,
        ii: usize,
        enum_name: &str,
        variant: &str,
        fields: &[MirVal],
    ) -> Result<Value, String> {
        let tag = self.resolve_enum_tag(enum_name, variant);
        if fields.is_empty()
            && let Some(&did) = self.env.unit_enum_data_ids.get(&tag)
        {
            let gv = self.env.module.declare_data_in_func(did, self.builder.func);
            return Ok(self.builder.ins().symbol_value(types::I64, gv));
        }

        let n = fields.len();
        let rc_flags: Vec<bool> = fields.iter().map(|f| self.types.is_val_rc(*f)).collect();
        let obj = if n > 64 {
            let nwords = n.div_ceil(64);
            let mut words = vec![0u64; nwords];
            for (idx, &is_rc) in rc_flags.iter().enumerate() {
                if is_rc {
                    words[idx >> 6] |= 1u64 << (idx & 63);
                }
            }
            let bm_ptr = self.env.intern_overflow_rc_mask(&words);
            let tv = self.builder.ins().iconst(types::I64, tag);
            let lv = self.builder.ins().iconst(types::I64, n as i64);
            let bv = self.builder.ins().iconst(types::I64, bm_ptr);
            self.call_3(self.env.rt.rc_alloc_overflow, tv, lv, bv)
        } else {
            let mut mask = 0u64;
            for (idx, &is_rc) in rc_flags.iter().enumerate() {
                if is_rc {
                    mask |= 1u64 << idx;
                }
            }
            let tv = self.builder.ins().iconst(types::I64, tag);
            let lv = self.builder.ins().iconst(types::I64, n as i64);
            let o = self.call_2(self.env.rt.rc_alloc, tv, lv);
            if mask != 0 {
                let mv = self.builder.ins().iconst(types::I64, mask as i64);
                self.call_2_void(self.env.rt.rc_set_rc_mask, o, mv);
            }
            o
        };

        for (ei, &fv) in fields.iter().enumerate() {
            let v = if rc_flags[ei] {
                self.emit_acquire_owned(fv, ConsumeSite::Inst(bid, ii, ei as u8))?
            } else {
                self.get_val(fv)?
            };
            let iv = self.builder.ins().iconst(types::I64, ei as i64);
            self.call_3_void(self.env.rt.rc_set_field_raw, obj, iv, v);
        }
        Ok(obj)
    }

    pub(super) fn emit_enum_tag_eq(
        &mut self,
        target: MirVal,
        variant: &str,
    ) -> Result<Value, String> {
        let tv = self.get_val(target)?;
        let enum_name = match self.types.val_kinds.get(&target) {
            Some(MirValKind::Enum { name }) => name.as_str(),
            _ => "",
        };
        let want_tag = self.resolve_enum_tag(enum_name, variant);
        let got_tag = self.call_1(self.env.rt.rc_get_tag, tv);
        let wt = self.builder.ins().iconst(types::I64, want_tag);
        let eq = self.builder.ins().icmp(IntCC::Equal, got_tag, wt);
        Ok(self.builder.ins().uextend(types::I64, eq))
    }

    pub(super) fn emit_alloc_tuple(
        &mut self,
        bid: u32,
        ii: usize,
        elems: &[MirVal],
    ) -> Result<Value, String> {
        let n = elems.len();
        let rc_flags: Vec<bool> = elems.iter().map(|e| self.types.is_val_rc(*e)).collect();
        let obj = if n > 64 {
            let nwords = n.div_ceil(64);
            let mut words = vec![0u64; nwords];
            for (idx, &is_rc) in rc_flags.iter().enumerate() {
                if is_rc {
                    words[idx >> 6] |= 1u64 << (idx & 63);
                }
            }
            let bm_ptr = self.env.intern_overflow_rc_mask(&words);
            let tv = self.builder.ins().iconst(types::I64, TAG_TUPLE);
            let lv = self.builder.ins().iconst(types::I64, n as i64);
            let bv = self.builder.ins().iconst(types::I64, bm_ptr);
            self.call_3(self.env.rt.rc_alloc_overflow, tv, lv, bv)
        } else {
            let mut mask = 0u64;
            for (idx, &is_rc) in rc_flags.iter().enumerate() {
                if is_rc {
                    mask |= 1u64 << idx;
                }
            }
            let tv = self.builder.ins().iconst(types::I64, TAG_TUPLE);
            let lv = self.builder.ins().iconst(types::I64, n as i64);
            let o = self.call_2(self.env.rt.rc_alloc, tv, lv);
            if mask != 0 {
                let mv = self.builder.ins().iconst(types::I64, mask as i64);
                self.call_2_void(self.env.rt.rc_set_rc_mask, o, mv);
            }
            o
        };

        for (ei, &ev) in elems.iter().enumerate() {
            let v = if rc_flags[ei] {
                self.emit_acquire_owned(ev, ConsumeSite::Inst(bid, ii, ei as u8))?
            } else {
                self.get_val(ev)?
            };
            let iv = self.builder.ins().iconst(types::I64, ei as i64);
            self.call_3_void(self.env.rt.rc_set_field_raw, obj, iv, v);
        }
        Ok(obj)
    }

    pub(super) fn emit_alloc_list(
        &mut self,
        bid: u32,
        ii: usize,
        dst: MirVal,
        elems: &[MirVal],
    ) -> Result<Value, String> {
        if let Some(MirValKind::FixedArray(meta)) = self.types.val_kinds.get(&dst).cloned() {
            let (ss, obj, stride, data_off, _) = self.emit_stack_array_slot(&meta);
            let dp = self.builder.ins().stack_addr(types::I64, ss, data_off);
            let elem_ty = parse_simple_type_expr(&meta.elem_ty_name);
            for (ei, &ev) in elems.iter().enumerate() {
                let v = self.get_val(ev)?;
                self.emit_c_mem_store_ptr(dp, (ei * stride) as i32, v, &elem_ty, false);
            }
            return Ok(obj);
        }

        let elem_is_rc = matches!(
            self.types.val_kinds.get(&dst),
            Some(MirValKind::List { elem_is_rc: true, .. })
        ) || elems.iter().any(|e| self.types.is_val_rc(*e));
        let tv = self.builder.ins().iconst(types::I64, TAG_LIST);
        let lv = self.builder.ins().iconst(types::I64, elems.len() as i64);
        let obj = self.call_2(self.env.rt.rc_alloc, tv, lv);
        if elem_is_rc {
            let mv = self.builder.ins().iconst(types::I64, RC_MASK_ALL as i64);
            self.call_2_void(self.env.rt.rc_set_rc_mask, obj, mv);
        }
        for (ei, &ev) in elems.iter().enumerate() {
            let v = if elem_is_rc {
                self.emit_acquire_owned(ev, ConsumeSite::Inst(bid, ii, ei as u8))?
            } else {
                self.get_val(ev)?
            };
            let iv = self.builder.ins().iconst(types::I64, ei as i64);
            self.call_3_void(self.env.rt.rc_set_field_raw, obj, iv, v);
        }
        Ok(obj)
    }

    pub(super) fn emit_load_index(
        &mut self,
        dst: MirVal,
        target: MirVal,
        index: MirVal,
        proved_in_bounds: bool,
    ) -> Result<Value, String> {
        let tv = self.get_val(target)?;
        let iv = self.get_val(index)?;
        let line = self.val_line(dst);

        let is_range_slice = match self.types.val_kinds.get(&index) {
            Some(MirValKind::Tuple { .. }) => true,
            Some(MirValKind::Record { name, .. }) if name == "Range" => true,
            _ => false,
        };
        if is_range_slice {
            let zero = self.builder.ins().iconst(types::I64, 0);
            let one = self.builder.ins().iconst(types::I64, 1);
            let start = self.call_2(self.env.rt.rc_get_field, iv, zero);
            let end = self.call_2(self.env.rt.rc_get_field, iv, one);
            let sym = match self.types.val_kinds.get(&target) {
                Some(MirValKind::Text) => "str_slice",
                Some(MirValKind::Bytes) => "bytes_slice",
                _ => "list_slice",
            };
            let fid = *self
                .env
                .func_ids
                .get(sym)
                .ok_or_else(|| format!("missing JIT slice helper `{}`", sym))?;
            return Ok(self.call_3(fid, tv, start, end));
        }

        if self
            .types
            .val_type_strs
            .get(&target)
            .is_some_and(|n| n == "BytesSlice")
            && let Some(&fid) = self.env.func_ids.get("slice_get")
        {
            return Ok(self.call_2(fid, tv, iv));
        }

        match self.types.val_kinds.get(&target).cloned() {
            Some(MirValKind::Text) => {
                if let Some(&fid) = self.env.func_ids.get("byte_at") {
                    return Ok(self.call_2(fid, tv, iv));
                }
                let len = self.call_1(self.env.rt.rc_get_len, tv);
                if !proved_in_bounds {
                    let oob = self
                        .builder
                        .ins()
                        .icmp(IntCC::UnsignedGreaterThanOrEqual, iv, len);
                    self.emit_overflow_guard(oob, line);
                }
                let data_ptr = self.builder.ins().iadd_imm(tv, 40);
                let bp = self.builder.ins().iadd(data_ptr, iv);
                Ok(self.builder.ins().uload8(types::I64, MemFlags::new(), bp, 0))
            }
            Some(MirValKind::Bytes) => {
                if let Some(&fid) = self.env.func_ids.get("bytes_get") {
                    return Ok(self.call_2(fid, tv, iv));
                }
                let len = self.call_1(self.env.rt.rc_get_len, tv);
                if !proved_in_bounds {
                    let oob = self
                        .builder
                        .ins()
                        .icmp(IntCC::UnsignedGreaterThanOrEqual, iv, len);
                    self.emit_overflow_guard(oob, line);
                }
                let data_ptr = self.builder.ins().iadd_imm(tv, 40);
                let bp = self.builder.ins().iadd(data_ptr, iv);
                Ok(self.builder.ins().uload8(types::I64, MemFlags::new(), bp, 0))
            }
            Some(MirValKind::FixedArray(meta)) => {
                if !proved_in_bounds {
                    let len_v = self.builder.ins().iconst(types::I64, meta.len as i64);
                    let oob = self
                        .builder
                        .ins()
                        .icmp(IntCC::UnsignedGreaterThanOrEqual, iv, len_v);
                    self.emit_overflow_guard(oob, line);
                }
                let (stride, _, _, _) =
                    stack_array_layout(&meta, self.env.records, self.env.layout_engine);
                let base = self.call_1(self.env.rt.cstruct_data_ptr, tv);
                let sv = self.builder.ins().iconst(types::I64, stride as i64);
                let boff = self.builder.ins().imul(iv, sv);
                let eptr = self.builder.ins().iadd(base, boff);
                let elem_ty = parse_simple_type_expr(&meta.elem_ty_name);
                Ok(self.emit_c_mem_load_ptr(eptr, 0, &elem_ty, false))
            }
            _ => {
                if let Some(ancs) = self.rc.rmw_move_out_loads.get(&dst).cloned() {
                    let anc_u = self.emit_ancestors_unique(&ancs)?;
                    return Ok(self.call_3(self.env.rt.rc_take_slot, tv, iv, anc_u));
                }
                if !proved_in_bounds {
                    let len = self.call_1(self.env.rt.rc_get_len, tv);
                    let oob = self
                        .builder
                        .ins()
                        .icmp(IntCC::UnsignedGreaterThanOrEqual, iv, len);
                    self.emit_overflow_guard(oob, line);
                }
                Ok(self.call_2(self.env.rt.rc_get_field, tv, iv))
            }
        }
    }

    pub(super) fn emit_store_index(
        &mut self,
        bid: u32,
        ii: usize,
        target_name: &str,
        index: MirVal,
        val: MirVal,
        proved_in_bounds: bool,
    ) -> Result<(), String> {
        let iv = self.get_val(index)?;
        let line = self.val_line(index);

        match self.types.slot_kinds.get(target_name).cloned() {
            Some(MirValKind::FixedArray(meta)) => {
                if !proved_in_bounds {
                    let len_v = self.builder.ins().iconst(types::I64, meta.len as i64);
                    let oob = self
                        .builder
                        .ins()
                        .icmp(IntCC::UnsignedGreaterThanOrEqual, iv, len_v);
                    self.emit_overflow_guard(oob, line);
                }
                let (stride, _, _, _) =
                    stack_array_layout(&meta, self.env.records, self.env.layout_engine);
                let base = if let Some(&(ss, _, _, data_off, _)) =
                    self.stack_array_slots.get(target_name)
                {
                    self.builder.ins().stack_addr(types::I64, ss, data_off)
                } else {
                    let cur = self.emit_load_slot_current(target_name)?;
                    let uniq = self.emit_ensure_unique_cstruct_or_stack(cur);
                    self.emit_store_slot_raw(target_name, uniq);
                    self.call_1(self.env.rt.cstruct_data_ptr, uniq)
                };
                let sv = self.builder.ins().iconst(types::I64, stride as i64);
                let boff = self.builder.ins().imul(iv, sv);
                let eptr = self.builder.ins().iadd(base, boff);
                let vv = self.get_val(val)?;
                let elem_ty = parse_simple_type_expr(&meta.elem_ty_name);
                self.emit_c_mem_store_ptr(eptr, 0, vv, &elem_ty, false);
                Ok(())
            }
            Some(MirValKind::Bytes) => {
                let cur = self.emit_load_slot_current(target_name)?;
                let vv = self.get_val(val)?;
                if let Some(&fid) = self.env.func_ids.get("bytes_set") {
                    let zero = self.builder.ins().iconst(types::I64, 0);
                    self.emit_store_slot_raw(target_name, zero);
                    let updated = self.call_3(fid, cur, iv, vv);
                    self.emit_store_slot_raw(target_name, updated);
                    return Ok(());
                }
                let uniq = self.call_1(self.env.rt.rc_ensure_unique, cur);
                self.emit_store_slot_raw(target_name, uniq);
                let data_ptr = self.builder.ins().iadd_imm(uniq, 40);
                let bp = self.builder.ins().iadd(data_ptr, iv);
                self.builder.ins().istore8(MemFlags::new(), vv, bp, 0);
                Ok(())
            }
            kind => {
                let elem_is_rc = matches!(kind, Some(MirValKind::List { elem_is_rc: true, .. }))
                    || self.types.is_val_rc(val);
                let cur = self.emit_load_slot_current(target_name)?;
                let uniq = self.call_1(self.env.rt.rc_ensure_unique, cur);
                self.emit_store_slot_raw(target_name, uniq);
                if elem_is_rc {
                    let mv = self.builder.ins().iconst(types::I64, RC_MASK_ALL as i64);
                    self.call_2_void(self.env.rt.rc_set_rc_mask, uniq, mv);
                }
                if !proved_in_bounds {
                    let len = self.call_1(self.env.rt.rc_get_len, uniq);
                    let oob = self
                        .builder
                        .ins()
                        .icmp(IntCC::UnsignedGreaterThanOrEqual, iv, len);
                    self.emit_overflow_guard(oob, line);
                }
                let vv = if elem_is_rc {
                    self.emit_acquire_owned(val, ConsumeSite::Inst(bid, ii, 1))?
                } else {
                    self.get_val(val)?
                };
                self.call_3_void(self.env.rt.rc_set_field, uniq, iv, vv);
                Ok(())
            }
        }
    }
}
