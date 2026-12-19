//! Aggregate & Container Emission for Single-Source `taut-mir` -> LLVM 22 IR Codegen.
//!
//! Handles `AllocRecord` (Taut heap records, >64-field overflow rc_masks, `@repr(C)` structs/unions),
//! `FieldLoad`, `FieldStore` (with Perceus COW), `AllocEnum`, `EnumTagEq`, `AllocTuple`,
//! `AllocList` (flat Scalar2/Scalar4/Simd/Pod, `List[Prim]`, `List[RC]`, stack `[T; N]`),
//! `LoadIndex`, and `StoreIndex` — strictly preserving `DEF-01` TBAA discipline (`!10` for
//! record/enum/tuple slots, `!16` for list/bytes elements).

use super::rc::ConsumeSite;
use super::types::MirValKind;
use super::*;
use taut_mir::{MirStackArrayMeta, MirVal};

impl<'a, 'b, 'e> MirFnEmitter<'a, 'b, 'e> {
    pub(super) fn resolve_enum_tag(&self, enum_name: &str, variant: &str) -> i64 {
        let qk = format!("{}.{}", enum_name, variant);
        if let Some(&t) = self.env.enum_tags.get(&qk) {
            return t;
        }
        if let Some(&t) = self.env.enum_tags.get(variant) {
            return t;
        }
        match variant {
            "Err" => TAG_ERR,
            "Ok" => TAG_OK,
            "None" => TAG_NONE,
            "Some" => TAG_SOME,
            _ => 100,
        }
    }

    pub(super) fn emit_stack_array_alloca(
        &mut self,
        meta: &MirStackArrayMeta,
    ) -> (String, String, String, &'static str, usize) {
        let (stride, total_bytes, elem_align, is_elem_composite) =
            types::stack_array_layout(meta, self.env.records, self.env.layout_engine);
        let payload_words = (total_bytes + 7).div_ceil(8).max(1);
        let elem_ir: &'static str = if is_elem_composite {
            "i8"
        } else {
            match stride {
                1 => "i8",
                2 => "i16",
                4 => "i32",
                _ => "i64",
            }
        };
        let arr_count = if is_elem_composite {
            total_bytes.max(1)
        } else {
            meta.len.max(1)
        };
        let align = elem_align.max(8);
        let (tag_val, hdr_words, pad_meta) = if align > 8 {
            let data_off = (40 + align - 1) & !(align - 1);
            let pad_bytes = data_off - 40;
            (
                26i64,
                data_off / 8,
                Some((pad_bytes as u64) | ((align as u64) << 32)),
            )
        } else {
            (12i64, 5usize, None)
        };
        let agg_ty = format!("{{ [{} x i64], [{} x {}] }}", hdr_words, arr_count, elem_ir);
        self.slot_id += 1;
        let stka = format!("%stka_{}", self.slot_id);
        self.entry_allocas
            .push_str(&format!("  {} = alloca {}, align {}\n", stka, agg_ty, align));
        let p_rc = self.fresh_tmp();
        let p_tag = self.fresh_tmp();
        let p_len = self.fresh_tmp();
        let p_cap = self.fresh_tmp();
        let p_mask = self.fresh_tmp();
        let data_ptr = self.fresh_tmp();
        let obj = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = getelementptr inbounds {}, ptr {}, i64 0, i32 0, i64 0\n  store i64 -2, ptr {}, align 8\n  {} = getelementptr inbounds {}, ptr {}, i64 0, i32 0, i64 1\n  store i64 {}, ptr {}, align 8\n  {} = getelementptr inbounds {}, ptr {}, i64 0, i32 0, i64 2\n  store i64 {}, ptr {}, align 8\n  {} = getelementptr inbounds {}, ptr {}, i64 0, i32 0, i64 3\n  store i64 {}, ptr {}, align 8\n  {} = getelementptr inbounds {}, ptr {}, i64 0, i32 0, i64 4\n  store i64 0, ptr {}, align 8\n",
            p_rc, agg_ty, stka, p_rc,
            p_tag, agg_ty, stka, tag_val, p_tag,
            p_len, agg_ty, stka, total_bytes, p_len,
            p_cap, agg_ty, stka, (hdr_words - 5) + payload_words, p_cap,
            p_mask, agg_ty, stka, p_mask,
        ));
        if let Some(pmeta) = pad_meta {
            let p_meta = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = getelementptr inbounds {}, ptr {}, i64 0, i32 0, i64 5\n  store i64 {}, ptr {}, align 8\n",
                p_meta, agg_ty, stka, pmeta as i64, p_meta
            ));
        }
        self.code.push_str(&format!(
            "  {} = getelementptr inbounds {}, ptr {}, i64 0, i32 1, i64 0\n  {} = ptrtoint ptr {} to i64\n",
            data_ptr, agg_ty, stka, obj, stka
        ));
        (stka, data_ptr, obj, elem_ir, hdr_words)
    }

    pub(super) fn emit_ensure_unique_cstruct_or_stack(&mut self, obj_val: &str) -> String {
        if self.env.no_runtime {
            return obj_val.to_string();
        }
        let p = self.fresh_tmp();
        let rc = self.fresh_tmp();
        let is_shared = self.fresh_tmp();
        let cow_lbl = self.fresh_lbl("cs_cow");
        let done_lbl = self.fresh_lbl("cs_uniq");
        let chk_lbl = self.fresh_lbl("cs_chk");
        let cloned = self.fresh_tmp();
        let res = self.fresh_tmp();
        self.code.push_str(&format!(
            "  br label %{}\n{}:\n  {} = inttoptr i64 {} to ptr\n  {} = load i64, ptr {}, align 8\n  {} = icmp sgt i64 {}, 1\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = call i64 @__tn_rc_ensure_unique(i64 {})\n  br label %{}\n{}:\n  {} = phi i64 [ {}, %{} ], [ {}, %{} ]\n",
            chk_lbl, chk_lbl, p, obj_val, rc, p, is_shared, rc, is_shared, cow_lbl, done_lbl,
            cow_lbl, cloned, obj_val, done_lbl,
            done_lbl, res, obj_val, chk_lbl, cloned, cow_lbl
        ));
        self.cur_lbl = done_lbl;
        res
    }

    pub(super) fn is_c_value_ty(&self, ty: &TypeExpr) -> bool {
        match resolve_alias_ty(ty, self.env.alias_bases) {
            TypeExpr::Named { name, .. } => self
                .env
                .records
                .get(&name)
                .is_some_and(|r| r.c_layout.is_some()),
            TypeExpr::Array { elem, .. } => {
                !is_rc_type_expr(
                    &elem,
                    self.env.alias_bases,
                    self.env.record_names,
                    self.env.enum_names,
                ) || self.is_c_value_ty(&elem)
            }
            _ => false,
        }
    }

    pub(super) fn emit_c_mem_load_ptr(
        &mut self,
        base_ptr: &str,
        byte_off: i64,
        ty: &TypeExpr,
        volatile: bool,
    ) -> String {
        let resolved = resolve_alias_ty(ty, self.env.alias_bases);
        let ptr = if byte_off == 0 {
            base_ptr.to_string()
        } else {
            let gp = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                gp, base_ptr, byte_off
            ));
            gp
        };
        if self.is_c_value_ty(&resolved) {
            let (sz, al) = self.env.layout_engine.size_and_align(&resolved);
            // Inline fixed-size array `[T; N]` field read from a C-struct: allocate on stack
            // (`rc = -2`, ZERO `@taut_cstruct_alloc` heap allocation — preserves `@mem.no_heap`!).
            if matches!(&resolved, TypeExpr::Array { .. })
                && let Some(MirValKind::FixedArray(meta)) = types::classify_type_name_str(
                    &resolved.display_name(),
                    self.env.alias_bases,
                    self.env.records,
                    self.env.record_names,
                    self.env.enum_names,
                    self.env.c_abi_arch.pointer_bits() as u8,
                )
            {
                let (_stka, dst_p, obj, _, _) = self.emit_stack_array_alloca(&meta);
                self.emit_memcpy_bytes(&dst_p, &ptr, sz);
                return obj;
            }
            let obj = self.emit_cstruct_alloc(sz, al);
            let dst_i = self.fresh_tmp();
            let dst_p = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n",
                dst_i, obj, dst_p, dst_i
            ));
            self.emit_memcpy_bytes(&dst_p, &ptr, sz);
            return obj;
        }
        let vol = if volatile { "volatile " } else { "" };
        let sk = scalar_kind_of_ty(&resolved, self.env.alias_bases);
        let (ity, ext) = match sk {
            Some(ScalarKind::I8) => ("i8", Some("sext")),
            Some(ScalarKind::U8) => ("i8", Some("zext")),
            Some(ScalarKind::I16) => ("i16", Some("sext")),
            Some(ScalarKind::U16 | ScalarKind::F16 | ScalarKind::BF16) => ("i16", Some("zext")),
            Some(ScalarKind::I32) => ("i32", Some("sext")),
            Some(ScalarKind::U32 | ScalarKind::F32) => ("i32", Some("zext")),
            None if matches!(&resolved, TypeExpr::Named { name, .. } if name == "Bool") => {
                ("i8", Some("zext"))
            }
            _ => ("i64", None),
        };
        let ld = self.fresh_tmp();
        self.code
            .push_str(&format!("  {} = load {}{}, ptr {}, align 1\n", ld, vol, ity, ptr));
        if let Some(ex_op) = ext {
            let out = self.fresh_tmp();
            self.code
                .push_str(&format!("  {} = {} {} {} to i64\n", out, ex_op, ity, ld));
            out
        } else {
            ld
        }
    }

    pub(super) fn emit_c_mem_store_ptr(
        &mut self,
        base_ptr: &str,
        byte_off: i64,
        val_i64: &str,
        ty: &TypeExpr,
        volatile: bool,
    ) {
        let resolved = resolve_alias_ty(ty, self.env.alias_bases);
        let ptr = if byte_off == 0 {
            base_ptr.to_string()
        } else {
            let gp = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                gp, base_ptr, byte_off
            ));
            gp
        };
        if self.is_c_value_ty(&resolved) {
            let (sz, _) = self.env.layout_engine.size_and_align(&resolved);
            let src_i = self.fresh_tmp();
            let src_p = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n",
                src_i, val_i64, src_p, src_i
            ));
            self.emit_memcpy_bytes(&ptr, &src_p, sz);
            return;
        }
        let vol = if volatile { "volatile " } else { "" };
        let sk = scalar_kind_of_ty(&resolved, self.env.alias_bases);
        let ity = match sk {
            Some(ScalarKind::I8 | ScalarKind::U8) => "i8",
            Some(ScalarKind::I16 | ScalarKind::U16 | ScalarKind::F16 | ScalarKind::BF16) => "i16",
            Some(ScalarKind::I32 | ScalarKind::U32 | ScalarKind::F32) => "i32",
            None if matches!(&resolved, TypeExpr::Named { name, .. } if name == "Bool") => "i8",
            _ => "i64",
        };
        if ity == "i64" {
            self.code.push_str(&format!(
                "  store {}i64 {}, ptr {}, align 1\n",
                vol, val_i64, ptr
            ));
        } else {
            let tr = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = trunc i64 {} to {}\n  store {}{} {}, ptr {}, align 1\n",
                tr, val_i64, ity, vol, ity, tr, ptr
            ));
        }
    }

    pub(super) fn emit_alloc_record(
        &mut self,
        bid: u32,
        ii: usize,
        dst: MirVal,
        record: &str,
        fields: &[(String, MirVal)],
        _reuse_from: Option<&str>,
    ) -> Result<(), String> {
        if self.opt.fused_pod_allocs.contains_key(&dst) {
            return Ok(());
        }
        let lay = self
            .env
            .records
            .get(record)
            .cloned()
            .ok_or_else(|| format!("missing record layout `{}` in `{}`", record, self.f.name))?;
        if let Some(lname) = self.opt.cstruct_alloc_into_local.get(&dst).cloned()
            && let Some((cslot, _, sz, align)) = self.stack_cstruct_slots.get(&lname).cloned()
            && let Some(cl) = &lay.c_layout
        {
            self.code.push_str(&format!(
                "  store [{} x i8] zeroinitializer, ptr {}, align {}\n",
                sz, cslot, align
            ));
            for (fname, fval) in fields {
                if let Some(cf) = cl.fields.iter().find(|fl| fl.name == *fname) {
                    let vr = self.val_reg(*fval);
                    self.emit_c_mem_store_ptr(&cslot, cf.byte_offset as i64, &vr, &cf.ty, false);
                }
            }
            return Ok(());
        }
        if let Some(lname) = self.opt.pod_alloc_into_sret_local.get(&dst).cloned()
            && let Some((sslot, nf)) = self.stack_pod_sret_slots.get(&lname).cloned()
        {
            for (fname, fval) in fields {
                if let Some(fidx) = lay.fields.iter().position(|fl| fl.name == *fname) {
                    let fv = self.val_reg(*fval);
                    let dp = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n  store i64 {}, ptr {}, align 8, !tbaa !10\n",
                        dp, nf, sslot, fidx, fv, dp
                    ));
                }
            }
            return Ok(());
        }
        if let Some(cl) = &lay.c_layout {
            let obj = self.emit_cstruct_alloc(cl.size, cl.align);
            let dpi = self.fresh_tmp();
            let dp = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n",
                dpi, obj, dp, dpi
            ));
            for (fname, fval) in fields {
                if let Some(cf) = cl.fields.iter().find(|fl| fl.name == *fname) {
                    let vr = self.val_reg(*fval);
                    self.emit_c_mem_store_ptr(&dp, cf.byte_offset as i64, &vr, &cf.ty, false);
                }
            }
            self.code
                .push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, obj));
            return Ok(());
        }

        let nfields = lay.fields.len();
        if self.rc.stack_promoted_vals.contains(&dst) {
            let total_words = 5 + nfields;
            self.slot_id += 1;
            let stka = format!("%stkrec_{}", self.slot_id);
            self.entry_allocas.push_str(&format!(
                "  {} = alloca [{} x i64], align 8\n",
                stka, total_words
            ));
            let p_rc = self.fresh_tmp();
            let p_tag = self.fresh_tmp();
            let p_len = self.fresh_tmp();
            let p_cap = self.fresh_tmp();
            let p_mask = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 0\n  store i64 -2, ptr {}, align 8\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 1\n  store i64 {}, ptr {}, align 8\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 2\n  store i64 {}, ptr {}, align 8\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 3\n  store i64 {}, ptr {}, align 8\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 4\n  store i64 0, ptr {}, align 8\n",
                p_rc, total_words, stka, p_rc,
                p_tag, total_words, stka, lay.tag, p_tag,
                p_len, total_words, stka, nfields, p_len,
                p_cap, total_words, stka, nfields, p_cap,
                p_mask, total_words, stka, p_mask,
            ));
            for (fname, fval) in fields {
                let fidx = lay
                    .fields
                    .iter()
                    .position(|fl| fl.name == *fname)
                    .ok_or_else(|| format!("missing field `{}` on `{}`", fname, record))?;
                let fv = self.val_reg(*fval);
                let fp = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n  store i64 {}, ptr {}, align 8, !tbaa !10\n",
                    fp, total_words, stka, 5 + fidx, fv, fp
                ));
            }
            self.code
                .push_str(&format!("  %mv_{} = ptrtoint ptr {} to i64\n", dst.0, stka));
            return Ok(());
        }
        if !lay.rc_mask_words.is_empty() {
            let gname = self.env.intern_rcmask_global(&lay.rc_mask_words);
            let bm = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = ptrtoint ptr @{} to i64\n  %mv_{} = call i64 @taut_rc_alloc_overflow(i64 {}, i64 {}, i64 {})\n",
                bm, gname, dst.0, lay.tag, nfields, bm
            ));
        } else {
            self.code.push_str(&format!(
                "  %mv_{} = call i64 @taut_rc_alloc(i64 {}, i64 {})\n",
                dst.0, lay.tag, nfields
            ));
            if lay.rc_mask != 0 {
                self.code.push_str(&format!(
                    "  call void @__tn_rc_set_rc_mask(i64 %mv_{}, i64 {})\n",
                    dst.0, lay.rc_mask
                ));
            }
        }
        for (idx, (fname, fval)) in fields.iter().enumerate() {
            let fidx = lay
                .fields
                .iter()
                .position(|fl| fl.name == *fname)
                .ok_or_else(|| format!("missing field `{}` on `{}`", fname, record))?;
            let is_rc = if !lay.rc_mask_words.is_empty() {
                let w = fidx / 64;
                let b = fidx % 64;
                lay.rc_mask_words
                    .get(w)
                    .is_some_and(|word| ((word >> b) & 1) != 0)
            } else {
                fidx < 64 && (((lay.rc_mask as u64) >> fidx) & 1) != 0
            };
            let fv = if is_rc {
                self.emit_acquire_owned(*fval, ConsumeSite::Inst(bid, ii, idx as u8))
            } else {
                self.val_reg(*fval)
            };
            self.code.push_str(&format!(
                "  call void @__tn_slot_set_prim(i64 %mv_{}, i64 {}, i64 {})\n",
                dst.0, fidx, fv
            ));
        }
        Ok(())
    }

    pub(super) fn emit_ancestors_unique_flag(&mut self, ancestors: &[MirVal]) -> String {
        if ancestors.is_empty() {
            return "1".to_string();
        }
        let mut acc: Option<String> = None;
        for &anc in ancestors {
            let ar = self.val_reg(anc);
            let u = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = call i64 @taut_rc_is_unique_abi(i64 {})\n",
                u, ar
            ));
            acc = Some(match acc {
                None => u,
                Some(prev) => {
                    let comb = self.fresh_tmp();
                    self.code
                        .push_str(&format!("  {} = and i64 {}, {}\n", comb, prev, u));
                    comb
                }
            });
        }
        acc.unwrap_or_else(|| "1".to_string())
    }

    pub(super) fn emit_field_load(
        &mut self,
        dst: MirVal,
        target: MirVal,
        field: &str,
    ) -> Result<(), String> {
        // 1. Fused flat-POD `LoadIndex` + `FieldLoad` (`insts[j].op` -> direct narrow `load i32`).
        if let Some((rname, fpod)) = self.opt.fused_pod_loads.get(&target).cloned()
            && let Some(elem_ptr) = self.fused_pod_load_ptrs.get(&target).cloned()
            && let Some(lay) = self.env.records.get(&rname)
            && let Some(fidx) = lay.fields.iter().position(|fl| fl.name == field)
            && let Some(fl) = fpod.fields.get(fidx)
        {
            let fv = self.emit_load_packed_field(&elem_ptr, fl, "!16");
            self.code
                .push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, fv));
            return Ok(());
        }
        // 2. Stack-promoted `@ffi.repr(C)` / `@ffi.packed` local (`run_pkt`).
        if let Some(lname) = self.types.load_local_names.get(&target).cloned()
            && let Some((cslot, rname, _, _)) = self.stack_cstruct_slots.get(&lname).cloned()
            && let Some(lay) = self.env.records.get(&rname).cloned()
            && let Some(cl) = &lay.c_layout
            && let Some(cf) = cl.fields.iter().find(|fl| fl.name == field)
        {
            let lv = self.emit_c_mem_load_ptr(&cslot, cf.byte_offset as i64, &cf.ty, false);
            self.code
                .push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, lv));
            return Ok(());
        }
        // 3. Stack-promoted non-escaping POD `sret` local (`let p = spin_pair(5); p.a`).
        if let Some(lname) = self.types.load_local_names.get(&target).cloned()
            && let Some((sslot, nf)) = self.stack_pod_sret_slots.get(&lname).cloned()
            && let Some((_, lay)) = self.opt.stack_pod_sret_locals.get(&lname).cloned()
            && let Some(fidx) = lay.fields.iter().position(|fl| fl.name == field)
        {
            let dp = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n  %mv_{} = load i64, ptr {}, align 8, !tbaa !10\n",
                dp, nf, sslot, fidx, dst.0, dp
            ));
            return Ok(());
        }
        let tr = self.val_reg(target);
        let move_out_ancs = if self.types.is_val_rc(dst) {
            self.opt.rmw_move_out_loads.get(&dst).cloned()
        } else {
            None
        };
        if let Some(MirValKind::Record { name, .. }) = self.types.val_kinds.get(&target).cloned()
            && let Some(lay) = self.env.records.get(&name).cloned()
        {
            if let Some(cl) = &lay.c_layout {
                if let Some(cf) = cl.fields.iter().find(|fl| fl.name == field) {
                    let dpi = self.fresh_tmp();
                    let dp = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n",
                        dpi, tr, dp, dpi
                    ));
                    let lv = self.emit_c_mem_load_ptr(&dp, cf.byte_offset as i64, &cf.ty, false);
                    self.code
                        .push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, lv));
                    return Ok(());
                }
            }
            if let Some(fidx) = lay.fields.iter().position(|fl| fl.name == field) {
                if let Some(ancs) = move_out_ancs {
                    let anc_u = self.emit_ancestors_unique_flag(&ancs);
                    self.code.push_str(&format!(
                        "  %mv_{} = call i64 @taut_rc_take_slot(i64 {}, i64 {}, i64 {})\n",
                        dst.0, tr, fidx, anc_u
                    ));
                } else {
                    self.code.push_str(&format!(
                        "  %mv_{} = call i64 @__tn_slot_get(i64 {}, i64 {})\n",
                        dst.0, tr, fidx
                    ));
                }
                return Ok(());
            }
        }
        let fidx = self
            .env
            .field_to_idx
            .get(field)
            .copied()
            .ok_or_else(|| format!("unknown field `{}` in `{}`", field, self.f.name))?;
        if let Some(ancs) = move_out_ancs {
            let anc_u = self.emit_ancestors_unique_flag(&ancs);
            self.code.push_str(&format!(
                "  %mv_{} = call i64 @taut_rc_take_slot(i64 {}, i64 {}, i64 {})\n",
                dst.0, tr, fidx, anc_u
            ));
        } else {
            self.code.push_str(&format!(
                "  %mv_{} = call i64 @__tn_slot_get(i64 {}, i64 {})\n",
                dst.0, tr, fidx
            ));
        }
        Ok(())
    }

    pub(super) fn emit_field_store(
        &mut self,
        bid: u32,
        ii: usize,
        dst: MirVal,
        target: MirVal,
        field: &str,
        val: MirVal,
    ) -> Result<(), String> {
        // Stack-promoted `@ffi.repr(C)` / `@ffi.packed` local: direct stack store, ZERO COW!
        if let Some(lname) = self.opt.cstruct_fstore_local.get(&dst).cloned()
            && let Some((cslot, rname, _, _)) = self.stack_cstruct_slots.get(&lname).cloned()
            && let Some(lay) = self.env.records.get(&rname).cloned()
            && let Some(cl) = &lay.c_layout
            && let Some(cf) = cl.fields.iter().find(|fl| fl.name == field)
        {
            let vr = self.val_reg(val);
            self.emit_c_mem_store_ptr(&cslot, cf.byte_offset as i64, &vr, &cf.ty, false);
            return Ok(());
        }
        let t_owned = self.emit_acquire_owned(target, ConsumeSite::Inst(bid, ii, 0));
        if let Some(MirValKind::Record { name, .. }) = self.types.val_kinds.get(&target).cloned()
            && let Some(lay) = self.env.records.get(&name).cloned()
        {
            if let Some(cl) = &lay.c_layout {
                if let Some(cf) = cl.fields.iter().find(|fl| fl.name == field) {
                    let uniq = self.emit_ensure_unique_cstruct_or_stack(&t_owned);
                    let dpi = self.fresh_tmp();
                    let dp = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n",
                        dpi, uniq, dp, dpi
                    ));
                    let vr = self.val_reg(val);
                    self.emit_c_mem_store_ptr(&dp, cf.byte_offset as i64, &vr, &cf.ty, false);
                    self.code
                        .push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, uniq));
                    return Ok(());
                }
            }
            if let Some(fidx) = lay.fields.iter().position(|fl| fl.name == field) {
                let is_rc = if !lay.rc_mask_words.is_empty() {
                    let w = fidx / 64;
                    let b = fidx % 64;
                    lay.rc_mask_words
                        .get(w)
                        .is_some_and(|word| ((word >> b) & 1) != 0)
                } else {
                    fidx < 64 && (((lay.rc_mask as u64) >> fidx) & 1) != 0
                };
                let uniq = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = call i64 @__tn_rc_ensure_unique(i64 {})\n",
                    uniq, t_owned
                ));
                if is_rc {
                    let v_owned = self.emit_acquire_owned(val, ConsumeSite::Inst(bid, ii, 1));
                    self.code.push_str(&format!(
                        "  call void @__tn_slot_set_rc(i64 {}, i64 {}, i64 {})\n  %mv_{} = add i64 {}, 0\n",
                        uniq, fidx, v_owned, dst.0, uniq
                    ));
                } else {
                    let vr = self.val_reg(val);
                    self.code.push_str(&format!(
                        "  call void @__tn_slot_set_prim(i64 {}, i64 {}, i64 {})\n  %mv_{} = add i64 {}, 0\n",
                        uniq, fidx, vr, dst.0, uniq
                    ));
                }
                return Ok(());
            }
        }
        let fidx = self
            .env
            .field_to_idx
            .get(field)
            .copied()
            .ok_or_else(|| format!("unknown FieldStore field `{}` in `{}`", field, self.f.name))?;
        let uniq = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = call i64 @__tn_rc_ensure_unique(i64 {})\n",
            uniq, t_owned
        ));
        if self.types.is_val_rc(val) {
            let v_owned = self.emit_acquire_owned(val, ConsumeSite::Inst(bid, ii, 1));
            self.code.push_str(&format!(
                "  call void @__tn_slot_set_rc(i64 {}, i64 {}, i64 {})\n  %mv_{} = add i64 {}, 0\n",
                uniq, fidx, v_owned, dst.0, uniq
            ));
        } else {
            let vr = self.val_reg(val);
            self.code.push_str(&format!(
                "  call void @__tn_slot_set_prim(i64 {}, i64 {}, i64 {})\n  %mv_{} = add i64 {}, 0\n",
                uniq, fidx, vr, dst.0, uniq
            ));
        }
        Ok(())
    }

    pub(super) fn emit_alloc_tuple(
        &mut self,
        bid: u32,
        ii: usize,
        dst: MirVal,
        elems: &[MirVal],
    ) -> Result<(), String> {
        let mut rc_mask: u64 = 0;
        let mut elem_rc = Vec::with_capacity(elems.len());
        for (i, el) in elems.iter().enumerate() {
            let is_rc = self.types.is_val_rc(*el);
            elem_rc.push(is_rc);
            if is_rc && i < 64 {
                rc_mask |= 1u64 << i;
            }
        }
        if rc_mask == 0 && self.rc.stack_promoted_vals.contains(&dst) {
            let n = elems.len();
            let total = 5 + n;
            self.slot_id += 1;
            let stk = format!("%stkobj_{}", self.slot_id);
            self.entry_allocas
                .push_str(&format!("  {} = alloca [{} x i64], align 8\n", stk, total));
            for (hi, hval) in [-2i64, TAG_TUPLE, n as i64, n as i64, 0i64]
                .into_iter()
                .enumerate()
            {
                let hp = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n  store i64 {}, ptr {}, align 8\n",
                    hp, total, stk, hi, hval, hp
                ));
            }
            for (i, el) in elems.iter().enumerate() {
                let ev = self.val_reg(*el);
                let fp = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n  store i64 {}, ptr {}, align 8\n",
                    fp, total, stk, 5 + i, ev, fp
                ));
            }
            self.code
                .push_str(&format!("  %mv_{} = ptrtoint ptr {} to i64\n", dst.0, stk));
            return Ok(());
        }
        self.code.push_str(&format!(
            "  %mv_{} = call i64 @taut_rc_alloc(i64 {}, i64 {})\n",
            dst.0,
            TAG_TUPLE,
            elems.len()
        ));
        if rc_mask != 0 {
            self.code.push_str(&format!(
                "  call void @__tn_rc_set_rc_mask(i64 %mv_{}, i64 {})\n",
                dst.0, rc_mask as i64
            ));
        }
        for (i, (el, &is_rc)) in elems.iter().zip(elem_rc.iter()).enumerate() {
            let ev = if is_rc {
                self.emit_acquire_owned(*el, ConsumeSite::Inst(bid, ii, i as u8))
            } else {
                self.val_reg(*el)
            };
            self.code.push_str(&format!(
                "  call void @__tn_slot_set_prim(i64 %mv_{}, i64 {}, i64 {})\n",
                dst.0, i, ev
            ));
        }
        Ok(())
    }

    pub(super) fn emit_alloc_enum(
        &mut self,
        bid: u32,
        ii: usize,
        dst: MirVal,
        enum_name: &str,
        variant: &str,
        fields: &[MirVal],
    ) -> Result<(), String> {
        if self.opt.direct_opt_ret_allocs.contains_key(&dst) {
            return Ok(());
        }
        let tag = self.resolve_enum_tag(enum_name, variant);
        if fields.is_empty() {
            let o = self.emit_unit_enum_const(tag);
            self.code
                .push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, o));
            return Ok(());
        }
        let qk = format!("{}.{}", enum_name, variant);
        let ptys = self
            .env
            .enum_variants
            .get(&qk)
            .or_else(|| self.env.enum_variants.get(variant))
            .map(|vl| vl.payload_tys.clone())
            .unwrap_or_default();
        let mut rc_mask: u64 = 0;
        let mut field_rc = Vec::with_capacity(fields.len());
        for (i, fv) in fields.iter().enumerate() {
            let ty_is_rc = ptys.get(i).is_some_and(|t| {
                is_rc_type_expr(
                    t,
                    self.env.alias_bases,
                    self.env.record_names,
                    self.env.enum_names,
                )
            });
            let is_rc = ty_is_rc || self.types.is_val_rc(*fv);
            field_rc.push(is_rc);
            if is_rc && i < 64 {
                rc_mask |= 1u64 << i;
            }
        }
        if rc_mask == 0 && self.rc.stack_promoted_vals.contains(&dst) {
            let n = fields.len();
            let total = 5 + n;
            self.slot_id += 1;
            let stk = format!("%stkobj_{}", self.slot_id);
            self.entry_allocas
                .push_str(&format!("  {} = alloca [{} x i64], align 8\n", stk, total));
            for (hi, hval) in [-2i64, tag, n as i64, n as i64, 0i64]
                .into_iter()
                .enumerate()
            {
                let hp = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n  store i64 {}, ptr {}, align 8\n",
                    hp, total, stk, hi, hval, hp
                ));
            }
            for (i, fv) in fields.iter().enumerate() {
                let vreg = self.val_reg(*fv);
                let fp = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n  store i64 {}, ptr {}, align 8\n",
                    fp, total, stk, 5 + i, vreg, fp
                ));
            }
            self.code
                .push_str(&format!("  %mv_{} = ptrtoint ptr {} to i64\n", dst.0, stk));
            return Ok(());
        }
        self.code.push_str(&format!(
            "  %mv_{} = call i64 @taut_rc_alloc(i64 {}, i64 {})\n",
            dst.0,
            tag,
            fields.len()
        ));
        if rc_mask != 0 {
            self.code.push_str(&format!(
                "  call void @__tn_rc_set_rc_mask(i64 %mv_{}, i64 {})\n",
                dst.0, rc_mask as i64
            ));
        }
        for (i, (fv, &is_rc)) in fields.iter().zip(field_rc.iter()).enumerate() {
            let vreg = if is_rc {
                self.emit_acquire_owned(*fv, ConsumeSite::Inst(bid, ii, i as u8))
            } else {
                self.val_reg(*fv)
            };
            self.code.push_str(&format!(
                "  call void @__tn_slot_set_prim(i64 %mv_{}, i64 {}, i64 {})\n",
                dst.0, i, vreg
            ));
        }
        Ok(())
    }

    pub(super) fn emit_enum_tag_eq(
        &mut self,
        dst: MirVal,
        target: MirVal,
        variant: &str,
    ) -> Result<(), String> {
        if let Some((tag_i1, _)) = self.unboxed_opt_regs.get(&target).cloned() {
            if variant == "Some" {
                self.code
                    .push_str(&format!("  %mv_{} = zext i1 {} to i64\n", dst.0, tag_i1));
            } else {
                let inv = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = xor i1 {}, true\n  %mv_{} = zext i1 {} to i64\n",
                    inv, tag_i1, dst.0, inv
                ));
            }
            return Ok(());
        }
        let en = match self.types.val_kinds.get(&target) {
            Some(MirValKind::Enum { name }) => name.as_str(),
            _ => "",
        };
        let expected_tag = self.resolve_enum_tag(en, variant);
        let tag_range_md = if !self.proofs.is_rt_core_kernel && !self.f.is_unsafe {
            super::opt_proofs::enum_tag_range_md(en, self.env.enum_tags)
        } else {
            None
        };
        let tr = self.val_reg(target);
        let tv = self.fresh_tmp();
        let c = self.fresh_tmp();
        let tag_range_suffix = if let Some(md_expr) = tag_range_md {
            let md_id = self.intern_range_md_expr(md_expr);
            format!(", !range !{}", md_id)
        } else {
            String::new()
        };
        self.code.push_str(&format!(
            "  {} = call i64 @__tn_rc_tag(i64 {}){}\n  {} = icmp eq i64 {}, {}\n  %mv_{} = zext i1 {} to i64\n",
            tv, tr, tag_range_suffix, c, tv, expected_tag, dst.0, c
        ));
        Ok(())
    }

}
