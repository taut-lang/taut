use super::*;

impl<'a> LlvmFnGen<'a> {
    /// Returns `(llvm_vec_ty, elem_byte_size, flat_tag)` if `ty` is `List[SimdVec]`
    /// eligible for contiguous unboxed value-type specialization (zero pointer chasing, zero child RC).
    pub(super) fn flat_simd_list_info(&self, ty: &TypeExpr) -> Option<(&'static str, usize, i64)> {
        let elem = self.list_elem_ty(ty)?;
        self.simd_elem_info(&elem)
    }

    /// Returns `Some(is_signed)` if `ty` is a compact 2-byte scalar list
    /// (`List[Float16]`, `List[BFloat16]`, `List[Int16]`, `List[UInt16]`, stored flat with tag 20, 2 bytes/elem).
    pub(super) fn flat_scalar2_list_info(&self, ty: &TypeExpr) -> Option<bool> {
        let elem = self.list_elem_ty(ty)?;
        self.scalar2_elem_info(&elem)
    }

    pub(super) fn scalar2_elem_info(&self, ty: &TypeExpr) -> Option<bool> {
        match resolve_alias_ty(ty, self.alias_bases) {
            TypeExpr::Named { name, .. } => match name.as_str() {
                "Int16" => Some(true),
                "UInt16" | "Float16" | "BFloat16" => Some(false),
                _ => None,
            },
            _ => None,
        }
    }

    pub(super) fn emit_flat_scalar2_load(
        &mut self,
        list_val: &str,
        idx_val: &str,
        is_signed: bool,
        is_safe: bool,
    ) -> String {
        let ext = if is_signed { "sext" } else { "zext" };
        if is_safe {
            let base = self.fresh_tmp();
            let data = self.fresh_tmp();
            let ep = self.fresh_tmp();
            let v16 = self.fresh_tmp();
            let res = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n  {} = getelementptr inbounds i16, ptr {}, i64 {}\n  {} = load i16, ptr {}, align 2, !tbaa !16\n  {} = {} i16 {} to i64\n",
                base, list_val, data, base, ep, data, idx_val, v16, ep, res, ext, v16
            ));
            res
        } else {
            self.slot_id += 1;
            let rslot = format!("%fs2_{}", self.slot_id);
            self.entry_allocas.push_str(&format!("  {} = alloca i64, align 8\n", rslot));
            let chk_l = self.fresh_lbl("fs2_chk");
            let ok_l = self.fresh_lbl("fs2_ok");
            let oob_l = self.fresh_lbl("fs2_oob");
            let end_l = self.fresh_lbl("fs2_end");
            let nz = self.fresh_tmp();
            let base = self.fresh_tmp();
            let lp = self.fresh_tmp();
            let len_v = self.fresh_tmp();
            let in_b = self.fresh_tmp();
            let data = self.fresh_tmp();
            let ep = self.fresh_tmp();
            let v16 = self.fresh_tmp();
            let v64 = self.fresh_tmp();
            let out = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n  {} = getelementptr inbounds i16, ptr {}, i64 {}\n  {} = load i16, ptr {}, align 2, !tbaa !16\n  {} = {} i16 {} to i64\n  store i64 {}, ptr {}, align 8\n  br label %{}\n{}:\n  store i64 0, ptr {}, align 8\n  br label %{}\n{}:\n  {} = load i64, ptr {}, align 8\n",
                nz, list_val, nz, chk_l, oob_l,
                chk_l, base, list_val, lp, base, len_v, lp, in_b, idx_val, len_v, in_b, ok_l, oob_l,
                ok_l, data, base, ep, data, idx_val, v16, ep, v64, ext, v16, v64, rslot, end_l,
                oob_l, rslot, end_l,
                end_l, out, rslot
            ));
            out
        }
    }

    pub(super) fn emit_flat_scalar2_store(
        &mut self,
        list_val: &str,
        idx_val: &str,
        val_i64: &str,
        is_safe: bool,
    ) {
        let v16 = self.fresh_tmp();
        self.code.push_str(&format!("  {} = trunc i64 {} to i16\n", v16, val_i64));
        let base = self.fresh_tmp();
        let data = self.fresh_tmp();
        let ep = self.fresh_tmp();
        if is_safe {
            self.code.push_str(&format!(
                "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n  {} = getelementptr inbounds i16, ptr {}, i64 {}\n  store i16 {}, ptr {}, align 2, !tbaa !16\n",
                base, list_val, data, base, ep, data, idx_val, v16, ep
            ));
        } else {
            let ok_l = self.fresh_lbl("fs2s_ok");
            let end_l = self.fresh_lbl("fs2s_end");
            let lp = self.fresh_tmp();
            let len_v = self.fresh_tmp();
            let in_b = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n  {} = getelementptr inbounds i16, ptr {}, i64 {}\n  store i16 {}, ptr {}, align 2, !tbaa !16\n  br label %{}\n{}:\n",
                base, list_val, lp, base, len_v, lp, in_b, idx_val, len_v, in_b, ok_l, end_l,
                ok_l, data, base, ep, data, idx_val, v16, ep, end_l, end_l
            ));
        }
    }

    /// Returns `Some(is_signed)` if `ty` is a compact 4-byte scalar list
    /// (`List[Int32]`, `List[UInt32]`, or `List[Float32]`, stored flat with tag 19, 4 bytes/elem).
    pub(super) fn flat_scalar4_list_info(&self, ty: &TypeExpr) -> Option<bool> {
        let elem = self.list_elem_ty(ty)?;
        self.scalar4_elem_info(&elem)
    }

    pub(super) fn scalar4_elem_info(&self, ty: &TypeExpr) -> Option<bool> {
        match resolve_alias_ty(ty, self.alias_bases) {
            TypeExpr::Named { name, .. } => match name.as_str() {
                "Int32" => Some(true),
                "UInt32" | "Float32" => Some(false),
                _ => None,
            },
            _ => None,
        }
    }

    pub(super) fn emit_flat_scalar4_load(
        &mut self,
        list_val: &str,
        idx_val: &str,
        is_signed: bool,
        is_safe: bool,
    ) -> String {
        let ext = if is_signed { "sext" } else { "zext" };
        if is_safe {
            let base = self.fresh_tmp();
            let data = self.fresh_tmp();
            let ep = self.fresh_tmp();
            let v32 = self.fresh_tmp();
            let res = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n  {} = getelementptr inbounds i32, ptr {}, i64 {}\n  {} = load i32, ptr {}, align 4, !tbaa !16\n  {} = {} i32 {} to i64\n",
                base, list_val, data, base, ep, data, idx_val, v32, ep, res, ext, v32
            ));
            res
        } else {
            self.slot_id += 1;
            let rslot = format!("%fs4_{}", self.slot_id);
            self.entry_allocas.push_str(&format!("  {} = alloca i64, align 8\n", rslot));
            let chk_l = self.fresh_lbl("fs4_chk");
            let ok_l = self.fresh_lbl("fs4_ok");
            let oob_l = self.fresh_lbl("fs4_oob");
            let end_l = self.fresh_lbl("fs4_end");
            let nz = self.fresh_tmp();
            let base = self.fresh_tmp();
            let lp = self.fresh_tmp();
            let len_v = self.fresh_tmp();
            let in_b = self.fresh_tmp();
            let data = self.fresh_tmp();
            let ep = self.fresh_tmp();
            let v32 = self.fresh_tmp();
            let v64 = self.fresh_tmp();
            let out = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n  {} = getelementptr inbounds i32, ptr {}, i64 {}\n  {} = load i32, ptr {}, align 4, !tbaa !16\n  {} = {} i32 {} to i64\n  store i64 {}, ptr {}, align 8\n  br label %{}\n{}:\n  store i64 0, ptr {}, align 8\n  br label %{}\n{}:\n  {} = load i64, ptr {}, align 8\n",
                nz, list_val, nz, chk_l, oob_l,
                chk_l, base, list_val, lp, base, len_v, lp, in_b, idx_val, len_v, in_b, ok_l, oob_l,
                ok_l, data, base, ep, data, idx_val, v32, ep, v64, ext, v32, v64, rslot, end_l,
                oob_l, rslot, end_l,
                end_l, out, rslot
            ));
            out
        }
    }

    pub(super) fn emit_flat_scalar4_store(
        &mut self,
        list_val: &str,
        idx_val: &str,
        val_i64: &str,
        is_safe: bool,
    ) {
        let v32 = self.fresh_tmp();
        self.code.push_str(&format!("  {} = trunc i64 {} to i32\n", v32, val_i64));
        let base = self.fresh_tmp();
        let data = self.fresh_tmp();
        let ep = self.fresh_tmp();
        if is_safe {
            self.code.push_str(&format!(
                "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n  {} = getelementptr inbounds i32, ptr {}, i64 {}\n  store i32 {}, ptr {}, align 4, !tbaa !16\n",
                base, list_val, data, base, ep, data, idx_val, v32, ep
            ));
        } else {
            let ok_l = self.fresh_lbl("fs4s_ok");
            let end_l = self.fresh_lbl("fs4s_end");
            let lp = self.fresh_tmp();
            let len_v = self.fresh_tmp();
            let in_b = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n  {} = getelementptr inbounds i32, ptr {}, i64 {}\n  store i32 {}, ptr {}, align 4, !tbaa !16\n  br label %{}\n{}:\n",
                base, list_val, lp, base, len_v, lp, in_b, idx_val, len_v, in_b, ok_l, end_l,
                ok_l, data, base, ep, data, idx_val, v32, ep, end_l, end_l
            ));
        }
    }

    pub(super) fn pod_record_elem_info(&self, ty: &TypeExpr) -> Option<LlvmRecordLayout> {
        pod_record_layout_of_ty(ty, self.alias_bases, self.records)
    }

    /// Returns `Some(layout)` if `ty` is `List[PodRecord]` where `PodRecord` has 1..=8 pure scalar
    /// (non-RC, non-`repr(C)`) fields, stored contiguously inline with `TAG_FLAT_POD_LIST = 21`.
    pub(super) fn flat_pod_record_list_info(&self, ty: &TypeExpr) -> Option<LlvmRecordLayout> {
        match resolve_alias_ty(ty, self.alias_bases) {
            TypeExpr::Named { name, args, .. } if name == "List" && args.len() == 1 => {
                self.pod_record_elem_info(&args[0])
            }
            _ => None,
        }
    }

    /// Computes compact naturally-aligned byte layout for `List[PodRecord]` (`TAG_FLAT_POD_LIST = 21`).
    /// Narrow scalar fields (`Int8`/`UInt8`/`Bool` = 1B, `Int16`/`UInt16`/`Float16`/`BFloat16` = 2B,
    /// `Int32`/`UInt32`/`Float32` = 4B) pack at their native width (e.g., 4x `Int32` -> 16B/elem,
    /// 2x higher L1/L2 cache density than `[4 x i64]`).
    pub(super) fn flat_pod_layout_for(&self, rec: &LlvmRecordLayout) -> FlatPodLayout {
        let mut fields = Vec::with_capacity(rec.fields.len());
        let mut off = 0usize;
        let mut max_align = 1usize;
        let mut sum_widths = 0usize;
        let mut all_wide64 = true;
        for f in &rec.fields {
            let (width, is_signed, llvm_ty) = match resolve_alias_ty(&f.ty, self.alias_bases) {
                TypeExpr::Named { name, .. } => match name.as_str() {
                    "Int8" => (1usize, true, "i8"),
                    "UInt8" | "Bool" => (1usize, false, "i8"),
                    "Int16" => (2usize, true, "i16"),
                    "UInt16" | "Float16" | "BFloat16" => (2usize, false, "i16"),
                    "Int32" => (4usize, true, "i32"),
                    "UInt32" | "Float32" => (4usize, false, "i32"),
                    _ => (8usize, false, "i64"),
                },
                _ => (8usize, false, "i64"),
            };
            if width < 8 {
                all_wide64 = false;
            }
            max_align = max_align.max(width);
            off = (off + width - 1) & !(width - 1);
            fields.push(FlatPodFieldLayout {
                offset: off,
                width,
                is_signed,
                llvm_ty,
            });
            off += width;
            sum_widths += width;
        }
        let elem_bytes = ((off + max_align - 1) & !(max_align - 1)).max(1);
        FlatPodLayout {
            fields,
            elem_bytes,
            has_padding: elem_bytes > sum_widths,
            all_wide64,
        }
    }

    pub(super) fn emit_store_packed_field(
        &mut self,
        elem_base_ptr: &str,
        fl: &FlatPodFieldLayout,
        val_i64: &str,
        tbaa: &str,
    ) {
        let dp = if fl.offset == 0 {
            elem_base_ptr.to_string()
        } else {
            let p = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                p, elem_base_ptr, fl.offset
            ));
            p
        };
        if fl.width < 8 {
            let narrow = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = trunc i64 {} to {}\n  store {} {}, ptr {}, align {}, !tbaa {}\n",
                narrow, val_i64, fl.llvm_ty, fl.llvm_ty, narrow, dp, fl.width, tbaa
            ));
        } else {
            self.code.push_str(&format!(
                "  store i64 {}, ptr {}, align 8, !tbaa {}\n",
                val_i64, dp, tbaa
            ));
        }
    }

    pub(super) fn emit_load_packed_field(
        &mut self,
        elem_base_ptr: &str,
        fl: &FlatPodFieldLayout,
        tbaa: &str,
    ) -> String {
        let sp = if fl.offset == 0 {
            elem_base_ptr.to_string()
        } else {
            let p = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                p, elem_base_ptr, fl.offset
            ));
            p
        };
        if fl.width < 8 {
            let raw = self.fresh_tmp();
            let ext_v = self.fresh_tmp();
            let ext_op = if fl.is_signed { "sext" } else { "zext" };
            self.code.push_str(&format!(
                "  {} = load {}, ptr {}, align {}, !tbaa {}\n  {} = {} {} {} to i64\n",
                raw, fl.llvm_ty, sp, fl.width, tbaa, ext_v, ext_op, fl.llvm_ty, raw
            ));
            ext_v
        } else {
            let fv = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = load i64, ptr {}, align 8, !tbaa {}\n",
                fv, sp, tbaa
            ));
            fv
        }
    }

    /// Packs `[nfields x i64]` (unpacked `TautObj.fields`) into `[elem_bytes x i8]` compact POD element storage.
    pub(super) fn emit_pack_fields_to_packed(
        &mut self,
        fields_ptr: &str,
        packed_ptr: &str,
        fpod: &FlatPodLayout,
        dst_tbaa: &str,
    ) {
        if fpod.has_padding {
            let elem_align = 1usize << fpod.elem_bytes.trailing_zeros().min(3);
            self.code.push_str(&format!(
                "  store [{} x i8] zeroinitializer, ptr {}, align {}\n",
                fpod.elem_bytes, packed_ptr, elem_align
            ));
        }
        for (fi, fl) in fpod.fields.iter().enumerate() {
            let sp = self.fresh_tmp();
            let fv = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = getelementptr inbounds i64, ptr {}, i64 {}\n  {} = load i64, ptr {}, align 8, !tbaa !10\n",
                sp, fields_ptr, fi, fv, sp
            ));
            self.emit_store_packed_field(packed_ptr, fl, &fv, dst_tbaa);
        }
    }

    /// Evaluates a POD record expression directly into a packed `[elem_bytes x i8]` stack buffer
    /// and returns a `ptr` to the packed bytes ready for `@__tn_flat_pod_list_push` / `@taut_flat_pod_list_filled`.
    pub(super) fn emit_eval_pod_into_packed_alloca(
        &mut self,
        expr: &Expr,
        pod_lay: &LlvmRecordLayout,
        fpod: &FlatPodLayout,
        prefix: &str,
    ) -> Result<String, String> {
        let nfields = pod_lay.fields.len();
        self.slot_id += 1;
        let fields_slot = format!("%{}_{}", prefix, self.slot_id);
        self.entry_allocas.push_str(&format!(
            "  {} = alloca [{} x i64], align 8\n",
            fields_slot, nfields
        ));
        let fptr = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 0\n",
            fptr, nfields, fields_slot
        ));
        self.emit_eval_pod_into_fields_ptr(expr, &fptr, pod_lay)?;
        if self.terminated || fpod.all_wide64 {
            return Ok(fptr);
        }
        self.slot_id += 1;
        let packed_slot = format!("%{}p_{}", prefix, self.slot_id);
        self.entry_allocas.push_str(&format!(
            "  {} = alloca [{} x i8], align 8\n",
            packed_slot, fpod.elem_bytes
        ));
        let pptr = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = getelementptr inbounds [{} x i8], ptr {}, i64 0, i64 0\n",
            pptr, fpod.elem_bytes, packed_slot
        ));
        self.emit_pack_fields_to_packed(&fptr, &pptr, fpod, "!10");
        Ok(pptr)
    }

    /// Allocates an entry-block stack `TautObj` (`rc = -2`, immortal sentinel) for a non-escaping
    /// small POD record, returning `(obj_i64_ptrtoint, fields_ptr)`.
    pub(super) fn emit_alloc_stack_unique_record(
        &mut self,
        layout: &LlvmRecordLayout,
    ) -> (String, String) {
        let nfields = layout.fields.len();
        let nwords = 5 + nfields.max(1);
        self.slot_id += 1;
        let stk_arr = format!("%stkuniq_{}", self.slot_id);
        self.entry_allocas
            .push_str(&format!("  {} = alloca [{} x i64], align 8\n", stk_arr, nwords));
        let p_rc = self.fresh_tmp();
        let p_tag = self.fresh_tmp();
        let p_len = self.fresh_tmp();
        let p_cap = self.fresh_tmp();
        let p_mask = self.fresh_tmp();
        let fields_ptr = self.fresh_tmp();
        let obj = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 0\n  store i64 1, ptr {}, align 8, !tbaa !6\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 1\n  store i64 {}, ptr {}, align 8, !tbaa !7\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 2\n  store i64 {}, ptr {}, align 8, !tbaa !8\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 3\n  store i64 {}, ptr {}, align 8, !tbaa !12\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 4\n  store i64 {}, ptr {}, align 8, !tbaa !9\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 5\n  {} = ptrtoint ptr {} to i64\n",
            p_rc, nwords, stk_arr, p_rc,
            p_tag, nwords, stk_arr, layout.tag, p_tag,
            p_len, nwords, stk_arr, nfields, p_len,
            p_cap, nwords, stk_arr, nfields.max(1), p_cap,
            p_mask, nwords, stk_arr, layout.rc_mask, p_mask,
            fields_ptr, nwords, stk_arr,
            obj, stk_arr
        ));
        (obj, fields_ptr)
    }

    pub(super) fn emit_alloc_stack_pod_record(&mut self, layout: &LlvmRecordLayout) -> (String, String, String, usize) {
        let nfields = layout.fields.len();
        let nwords = 5 + nfields.max(1);
        self.slot_id += 1;
        let stk_arr = format!("%stkrec_{}", self.slot_id);
        self.entry_allocas
            .push_str(&format!("  {} = alloca [{} x i64], align 8\n", stk_arr, nwords));
        let p_rc = self.fresh_tmp();
        let p_tag = self.fresh_tmp();
        let p_len = self.fresh_tmp();
        let p_cap = self.fresh_tmp();
        let p_mask = self.fresh_tmp();
        let fields_ptr = self.fresh_tmp();
        let obj = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 0\n  store i64 -2, ptr {}, align 8\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 1\n  store i64 {}, ptr {}, align 8\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 2\n  store i64 {}, ptr {}, align 8\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 3\n  store i64 {}, ptr {}, align 8\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 4\n  store i64 0, ptr {}, align 8\n  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 5\n  {} = ptrtoint ptr {} to i64\n",
            p_rc, nwords, stk_arr, p_rc,
            p_tag, nwords, stk_arr, layout.tag, p_tag,
            p_len, nwords, stk_arr, nfields, p_len,
            p_cap, nwords, stk_arr, nfields.max(1), p_cap,
            p_mask, nwords, stk_arr, p_mask,
            fields_ptr, nwords, stk_arr,
            obj, stk_arr
        ));
        (obj, fields_ptr, stk_arr, nwords)
    }

    pub(super) fn emit_flat_pod_load_to_fields_ptr(
        &mut self,
        list_val: &str,
        idx_val: &str,
        fields_ptr: &str,
        fpod: &FlatPodLayout,
        is_safe: bool,
    ) {
        let nfields = fpod.fields.len();
        let elem_bytes = fpod.elem_bytes;
        if is_safe {
            let base = self.fresh_tmp();
            let data = self.fresh_tmp();
            let off_b = self.fresh_tmp();
            let elem_ptr = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 64\n  {} = mul i64 {}, {}\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                base, list_val, data, base, off_b, idx_val, elem_bytes, elem_ptr, data, off_b
            ));
            for (fi, fl) in fpod.fields.iter().enumerate() {
                let fv = self.emit_load_packed_field(&elem_ptr, fl, "!16");
                let dp = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = getelementptr inbounds i64, ptr {}, i64 {}\n  store i64 {}, ptr {}, align 8, !tbaa !10\n",
                    dp, fields_ptr, fi, fv, dp
                ));
            }
        } else {
            let chk_l = self.fresh_lbl("fpod_chk");
            let ok_l = self.fresh_lbl("fpod_ok");
            let oob_l = self.fresh_lbl("fpod_oob");
            let end_l = self.fresh_lbl("fpod_end");
            let nz = self.fresh_tmp();
            let base = self.fresh_tmp();
            let lp = self.fresh_tmp();
            let len_v = self.fresh_tmp();
            let in_b = self.fresh_tmp();
            let data = self.fresh_tmp();
            let off_b = self.fresh_tmp();
            let elem_ptr = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = getelementptr inbounds i8, ptr {}, i64 64\n  {} = mul i64 {}, {}\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                nz, list_val, nz, chk_l, oob_l,
                chk_l, base, list_val, lp, base, len_v, lp, in_b, idx_val, len_v, in_b, ok_l, oob_l,
                ok_l, data, base, off_b, idx_val, elem_bytes, elem_ptr, data, off_b
            ));
            for (fi, fl) in fpod.fields.iter().enumerate() {
                let fv = self.emit_load_packed_field(&elem_ptr, fl, "!16");
                let dp = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = getelementptr inbounds i64, ptr {}, i64 {}\n  store i64 {}, ptr {}, align 8, !tbaa !10\n",
                    dp, fields_ptr, fi, fv, dp
                ));
            }
            self.code.push_str(&format!("  br label %{}\n{}:\n", end_l, oob_l));
            for fi in 0..nfields {
                let dp = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = getelementptr inbounds i64, ptr {}, i64 {}\n  store i64 0, ptr {}, align 8, !tbaa !10\n",
                    dp, fields_ptr, fi, dp
                ));
            }
            self.code.push_str(&format!("  br label %{}\n{}:\n", end_l, end_l));
        }
    }

    pub(super) fn emit_flat_pod_load_heap(
        &mut self,
        list_val: &str,
        idx_val: &str,
        layout: &LlvmRecordLayout,
        is_safe: bool,
    ) -> String {
        let nfields = layout.fields.len();
        let fpod = self.flat_pod_layout_for(layout);
        let obj = self.fresh_tmp();
        let obj_ptr = self.fresh_tmp();
        let fields_ptr = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = call i64 @taut_rc_alloc(i64 {}, i64 {})\n  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n",
            obj, layout.tag, nfields, obj_ptr, obj, fields_ptr, obj_ptr
        ));
        self.emit_flat_pod_load_to_fields_ptr(list_val, idx_val, &fields_ptr, &fpod, is_safe);
        obj
    }

    pub(super) fn emit_flat_pod_field_load(
        &mut self,
        list_val: &str,
        idx_val: &str,
        fpod: &FlatPodLayout,
        fidx: usize,
        is_safe: bool,
    ) -> String {
        let elem_bytes = fpod.elem_bytes;
        let fl = &fpod.fields[fidx];
        if is_safe {
            let base = self.fresh_tmp();
            let data = self.fresh_tmp();
            let elem_off = self.fresh_tmp();
            let elem_ptr = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 64\n  {} = mul i64 {}, {}\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                base, list_val, data, base, elem_off, idx_val, elem_bytes, elem_ptr, data, elem_off
            ));
            self.emit_load_packed_field(&elem_ptr, fl, "!16")
        } else {
            self.slot_id += 1;
            let rslot = format!("%fpf_{}", self.slot_id);
            self.entry_allocas
                .push_str(&format!("  {} = alloca i64, align 8\n", rslot));
            let chk_l = self.fresh_lbl("fpf_chk");
            let ok_l = self.fresh_lbl("fpf_ok");
            let oob_l = self.fresh_lbl("fpf_oob");
            let end_l = self.fresh_lbl("fpf_end");
            let nz = self.fresh_tmp();
            let base = self.fresh_tmp();
            let lp = self.fresh_tmp();
            let len_v = self.fresh_tmp();
            let in_b = self.fresh_tmp();
            let data = self.fresh_tmp();
            let elem_off = self.fresh_tmp();
            let elem_ptr = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = getelementptr inbounds i8, ptr {}, i64 64\n  {} = mul i64 {}, {}\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                nz, list_val, nz, chk_l, oob_l,
                chk_l, base, list_val, lp, base, len_v, lp, in_b, idx_val, len_v, in_b, ok_l, oob_l,
                ok_l, data, base, elem_off, idx_val, elem_bytes, elem_ptr, data, elem_off
            ));
            let fv = self.emit_load_packed_field(&elem_ptr, fl, "!16");
            let out = self.fresh_tmp();
            self.code.push_str(&format!(
                "  store i64 {}, ptr {}, align 8\n  br label %{}\n{}:\n  store i64 0, ptr {}, align 8\n  br label %{}\n{}:\n  {} = load i64, ptr {}, align 8\n",
                fv, rslot, end_l,
                oob_l, rslot, end_l,
                end_l, out, rslot
            ));
            out
        }
    }

    pub(super) fn emit_flat_pod_store_from_fields_ptr(
        &mut self,
        list_val: &str,
        idx_val: &str,
        fields_ptr: &str,
        fpod: &FlatPodLayout,
        is_safe: bool,
    ) {
        let elem_bytes = fpod.elem_bytes;
        let base = self.fresh_tmp();
        let data = self.fresh_tmp();
        let off_b = self.fresh_tmp();
        let elem_ptr = self.fresh_tmp();
        if is_safe {
            self.code.push_str(&format!(
                "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 64\n  {} = mul i64 {}, {}\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                base, list_val, data, base, off_b, idx_val, elem_bytes, elem_ptr, data, off_b
            ));
            self.emit_pack_fields_to_packed(fields_ptr, &elem_ptr, fpod, "!16");
        } else {
            let ok_l = self.fresh_lbl("fpods_ok");
            let end_l = self.fresh_lbl("fpods_end");
            let lp = self.fresh_tmp();
            let len_v = self.fresh_tmp();
            let in_b = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = getelementptr inbounds i8, ptr {}, i64 64\n  {} = mul i64 {}, {}\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                base, list_val, lp, base, len_v, lp, in_b, idx_val, len_v, in_b, ok_l, end_l,
                ok_l, data, base, off_b, idx_val, elem_bytes, elem_ptr, data, off_b
            ));
            self.emit_pack_fields_to_packed(fields_ptr, &elem_ptr, fpod, "!16");
            self.code.push_str(&format!("  br label %{}\n{}:\n", end_l, end_l));
        }
    }

    /// Evaluates a POD record expression directly into `fields_ptr` (`[nfields x i64]`) with ZERO
    /// heap allocation whenever the expression is a `RecordLit`, an `__sret` call, or a flat
    /// `List[PodRecord]` index.
    pub(super) fn emit_eval_pod_into_fields_ptr(
        &mut self,
        expr: &Expr,
        fields_ptr: &str,
        layout: &LlvmRecordLayout,
    ) -> Result<(), String> {
        let nfields = layout.fields.len();
        match &expr.kind {
            ExprKind::RecordLit { fields, .. } => {
                // Zero-initialize any omitted fields defensively, then write provided fields.
                // When the record holds RC fields (e.g. stack-promoted mutable unique records),
                // track already-evaluated owned RC field values in `temp_rc_scopes` so an early
                // return / `?` / `break` inside a later field expression releases them cleanly!
                let track_rc_fields = layout.rc_mask != 0;
                let tscope = if track_rc_fields {
                    let idx = self.temp_rc_scopes.len();
                    self.temp_rc_scopes.push(Vec::new());
                    Some(idx)
                } else {
                    None
                };
                let mut written = vec![false; nfields];
                for (fname, fexpr) in fields {
                    if let Some((idx, fl)) = layout
                        .fields
                        .iter()
                        .enumerate()
                        .find(|(_, f)| f.name == *fname)
                    {
                        let field_is_rc = ((layout.rc_mask >> idx) & 1) != 0;
                        let fv = if field_is_rc {
                            let v = self.lower_expr_owned(fexpr, Some(&fl.ty))?;
                            if self.terminated {
                                if track_rc_fields {
                                    self.temp_rc_scopes.pop();
                                }
                                return Ok(());
                            }
                            if let Some(ts) = tscope {
                                self.temp_rc_scopes[ts].push(v.clone());
                            }
                            v
                        } else {
                            let mut temps = Vec::new();
                            let v = self.lower_expr_borrowed_expected(fexpr, Some(&fl.ty), &mut temps)?;
                            if self.terminated {
                                if track_rc_fields {
                                    self.temp_rc_scopes.pop();
                                }
                                return Ok(());
                            }
                            self.flush_temps(&temps);
                            v
                        };
                        let dp = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = getelementptr inbounds i64, ptr {}, i64 {}\n  store i64 {}, ptr {}, align 8, !tbaa !10\n",
                            dp, fields_ptr, idx, fv, dp
                        ));
                        written[idx] = true;
                    }
                }
                if track_rc_fields {
                    self.temp_rc_scopes.pop();
                }
                for (idx, w) in written.into_iter().enumerate() {
                    if !w {
                        let dp = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = getelementptr inbounds i64, ptr {}, i64 {}\n  store i64 0, ptr {}, align 8, !tbaa !10\n",
                            dp, fields_ptr, idx, dp
                        ));
                    }
                }
                Ok(())
            }
            ExprKind::Call { callee, args }
                if matches!(&callee.kind, ExprKind::Ident(fname) if self.sret_pod_fns.get(fname).is_some_and(|l| l.tag == layout.tag && l.fields.len() == nfields)) =>
            {
                let ExprKind::Ident(fname) = &callee.kind else {
                    unreachable!()
                };
                let _ = self.emit_direct_call_common(fname, args, DirectCallMode::Sret(fields_ptr))?;
                Ok(())
            }
            ExprKind::Index { target, index }
                if self
                    .flat_pod_record_list_info(&self.infer_expr_type(target))
                    .is_some_and(|l| l.tag == layout.tag && l.fields.len() == nfields) =>
            {
                let mut ttemps = Vec::new();
                let t = self.lower_expr_borrowed(target, &mut ttemps)?;
                if self.terminated {
                    return Ok(());
                }
                self.temp_rc_scopes.push(ttemps);
                let mut itemps = Vec::new();
                let i = self.lower_expr_borrowed(index, &mut itemps)?;
                let ttemps = self.temp_rc_scopes.pop().unwrap();
                if self.terminated {
                    return Ok(());
                }
                let is_safe = self.is_index_proved_safe(expr.id);
                let fpod = self.flat_pod_layout_for(layout);
                self.emit_flat_pod_load_to_fields_ptr(&t, &i, fields_ptr, &fpod, is_safe);
                self.flush_temps(&itemps);
                self.flush_temps(&ttemps);
                Ok(())
            }
            _ => {
                let mut temps = Vec::new();
                let v = self.lower_expr_borrowed(expr, &mut temps)?;
                if self.terminated {
                    return Ok(());
                }
                let ok_l = self.fresh_lbl("cpod_ok");
                let nil_l = self.fresh_lbl("cpod_nil");
                let end_l = self.fresh_lbl("cpod_end");
                let nz = self.fresh_tmp();
                let obj_p = self.fresh_tmp();
                let src_f = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n",
                    nz, v, nz, ok_l, nil_l, ok_l, obj_p, v, src_f, obj_p
                ));
                for fi in 0..nfields {
                    let sp = self.fresh_tmp();
                    let fv = self.fresh_tmp();
                    let dp = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = getelementptr inbounds i64, ptr {}, i64 {}\n  {} = load i64, ptr {}, align 8, !tbaa !10\n  {} = getelementptr inbounds i64, ptr {}, i64 {}\n  store i64 {}, ptr {}, align 8, !tbaa !10\n",
                        sp, src_f, fi, fv, sp, dp, fields_ptr, fi, fv, dp
                    ));
                }
                self.code.push_str(&format!("  br label %{}\n{}:\n", end_l, nil_l));
                for fi in 0..nfields {
                    let dp = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = getelementptr inbounds i64, ptr {}, i64 {}\n  store i64 0, ptr {}, align 8, !tbaa !10\n",
                        dp, fields_ptr, fi, dp
                    ));
                }
                self.code.push_str(&format!("  br label %{}\n{}:\n", end_l, end_l));
                self.flush_temps(&temps);
                Ok(())
            }
        }
    }

    /// Evaluates an `Option[Scalar]` expression into unboxed `(is_some: i1, payload: i64)` with
    /// ZERO heap allocation for `None`, `Some(x)`, and `__opt_unboxed` calls.
    pub(super) fn emit_eval_opt_scalar(&mut self, expr: &Expr) -> Result<(String, String), String> {
        match &expr.kind {
            ExprKind::Ident(s) if s == "None" => Ok(("false".into(), "0".into())),
            ExprKind::Call { callee, args }
                if matches!(&callee.kind, ExprKind::Ident(s) if s == "Some") && args.len() == 1 =>
            {
                let mut temps = Vec::new();
                let v = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                if !self.terminated {
                    self.flush_temps(&temps);
                }
                Ok(("true".into(), v))
            }
            ExprKind::Call { callee, args }
                if matches!(&callee.kind, ExprKind::Ident(fname) if self.opt_unboxed_fns.contains(fname)) =>
            {
                let ExprKind::Ident(fname) = &callee.kind else {
                    unreachable!()
                };
                let opt = self.emit_direct_call_common(fname, args, DirectCallMode::OptUnboxed)?;
                if self.terminated {
                    return Ok(("false".into(), "0".into()));
                }
                let is_some = self.fresh_tmp();
                let payload = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = extractvalue {{ i1, i64 }} {}, 0\n  {} = extractvalue {{ i1, i64 }} {}, 1\n",
                    is_some, opt, payload, opt
                ));
                Ok((is_some, payload))
            }
            _ => {
                let mut temps = Vec::new();
                let obj = self.lower_expr_borrowed(expr, &mut temps)?;
                if self.terminated {
                    return Ok(("false".into(), "0".into()));
                }
                self.slot_id += 1;
                let tslot = format!("%uopt_t_{}", self.slot_id);
                let vslot = format!("%uopt_v_{}", self.slot_id);
                self.entry_allocas.push_str(&format!(
                    "  {} = alloca i1\n  {} = alloca i64\n",
                    tslot, vslot
                ));
                let chk_l = self.fresh_lbl("uopt_chk");
                let some_l = self.fresh_lbl("uopt_some");
                let none_l = self.fresh_lbl("uopt_none");
                let end_l = self.fresh_lbl("uopt_end");
                let nz = self.fresh_tmp();
                let tag = self.fresh_tmp();
                let is_s = self.fresh_tmp();
                let pv = self.fresh_tmp();
                let out_t = self.fresh_tmp();
                let out_v = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = call i64 @taut_rc_get_tag(i64 {})\n  {} = icmp eq i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = call i64 @__tn_slot_get(i64 {}, i64 0)\n  store i1 true, ptr {}\n  store i64 {}, ptr {}\n  br label %{}\n{}:\n  store i1 false, ptr {}\n  store i64 0, ptr {}\n  br label %{}\n{}:\n  {} = load i1, ptr {}\n  {} = load i64, ptr {}\n",
                    nz, obj, nz, chk_l, none_l,
                    chk_l, tag, obj, is_s, tag, TAG_SOME, is_s, some_l, none_l,
                    some_l, pv, obj, tslot, pv, vslot, end_l,
                    none_l, tslot, vslot, end_l,
                    end_l, out_t, tslot, out_v, vslot
                ));
                self.flush_temps(&temps);
                Ok((out_t, out_v))
            }
        }
    }

    pub(super) fn stmts_allow_stack_cstruct(
        stmts: &[Stmt],
        tail: Option<&Expr>,
        name: &str,
    ) -> bool {
        fn expr_ok(e: &Expr, name: &str, allow_ptr_borrow: bool) -> bool {
            match &e.kind {
                ExprKind::Ident(v) => v != name,
                ExprKind::Field { target, .. } => {
                    if target.as_ident() == Some(name) {
                        true
                    } else {
                        expr_ok(target, name, false)
                    }
                }
                ExprKind::Binary { left, right, .. } => {
                    expr_ok(left, name, false) && expr_ok(right, name, false)
                }
                ExprKind::Unary { expr, .. } | ExprKind::Cast { expr, .. } => {
                    expr_ok(expr, name, allow_ptr_borrow)
                }
                ExprKind::Call { callee, args } => {
                    let is_method_on_name = matches!(
                        &callee.kind,
                        ExprKind::Field { target, .. } if target.as_ident() == Some(name)
                    );
                    let is_ptr_of_name = matches!(callee.as_ident(), Some("ptr_of" | "mut_ptr_of"))
                        && args.len() == 1
                        && args[0].value.as_ident() == Some(name);
                    if is_ptr_of_name {
                        return allow_ptr_borrow;
                    }
                    // Allow borrowing `ptr_of(name)` / `mut_ptr_of(name)` strictly as a call arg
                    // (never returned or stored into a container/variable).
                    !is_method_on_name
                        && expr_ok(callee, name, false)
                        && args.iter().all(|a| expr_ok(&a.value, name, true))
                }
                ExprKind::Index { target, index } => {
                    let target_ok = if let Some((rec_e, _)) =
                        taut_syntax::ast_helpers::expr_as_field_access(target)
                        && rec_e.as_ident() == Some(name)
                    {
                        true
                    } else {
                        expr_ok(target, name, false)
                    };
                    target_ok && expr_ok(index, name, false)
                }
                ExprKind::List(xs) => xs.iter().all(|x| expr_ok(x, name, false)),
                ExprKind::RecordLit { fields, .. } => {
                    fields.iter().all(|(_, f)| expr_ok(f, name, false))
                }
                ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
                    LlvmFnGen::stmts_allow_stack_cstruct(&b.stmts, b.tail.as_deref(), name)
                }
                ExprKind::If { cond, then_block, else_branch } => {
                    expr_ok(cond, name, false)
                        && LlvmFnGen::stmts_allow_stack_cstruct(&then_block.stmts, then_block.tail.as_deref(), name)
                        && else_branch.as_deref().is_none_or(|eb| expr_ok(eb, name, false))
                }
                ExprKind::Match { scrutinee, arms } => {
                    expr_ok(scrutinee, name, false)
                        && arms.iter().all(|a| expr_ok(&a.body, name, false))
                }
                _ => true,
            }
        }
        for s in stmts {
            match s {
                Stmt::Let { value, .. } => {
                    if !expr_ok(value, name, false) {
                        return false;
                    }
                }
                Stmt::Assign { target, value, .. } => {
                    let target_ok = match &target.kind {
                        ExprKind::Field { target: obj, .. } if obj.as_ident() == Some(name) => true,
                        ExprKind::Index { target: idx_t, index } => {
                            let base_ok = taut_syntax::ast_helpers::expr_as_field_access(idx_t)
                                .is_some_and(|(obj, _)| obj.as_ident() == Some(name));
                            if base_ok {
                                expr_ok(index, name, false)
                            } else {
                                expr_ok(target, name, false)
                            }
                        }
                        _ => expr_ok(target, name, false),
                    };
                    if !target_ok || !expr_ok(value, name, false) {
                        return false;
                    }
                }
                Stmt::Expr { expr, .. } => {
                    if !expr_ok(expr, name, false) {
                        return false;
                    }
                }
                Stmt::Return { value: Some(v), .. } => {
                    if !expr_ok(v, name, false) {
                        return false;
                    }
                }
                Stmt::While { cond, body, .. } => {
                    if !expr_ok(cond, name, false)
                        || !Self::stmts_allow_stack_cstruct(&body.stmts, body.tail.as_deref(), name)
                    {
                        return false;
                    }
                }
                Stmt::For { iter, body, .. } => {
                    if !expr_ok(iter, name, false)
                        || !Self::stmts_allow_stack_cstruct(&body.stmts, body.tail.as_deref(), name)
                    {
                        return false;
                    }
                }
                Stmt::Mutate { body, .. } | Stmt::Phase { body, .. } => {
                    if !Self::stmts_allow_stack_cstruct(&body.stmts, body.tail.as_deref(), name) {
                        return false;
                    }
                }
                _ => {}
            }
        }
        tail.is_none_or(|t| expr_ok(t, name, false))
    }

    pub(super) fn block_rebinds_whole_var(blk: &Block, name: &str) -> bool {
        fn expr_rebinds(e: &Expr, name: &str) -> bool {
            match &e.kind {
                ExprKind::Block(b) | ExprKind::Unsafe(b) => LlvmFnGen::block_rebinds_whole_var(b, name),
                ExprKind::If { cond, then_block, else_branch } => {
                    expr_rebinds(cond, name)
                        || LlvmFnGen::block_rebinds_whole_var(then_block, name)
                        || else_branch.as_deref().is_some_and(|eb| expr_rebinds(eb, name))
                }
                ExprKind::Match { scrutinee, arms } => {
                    expr_rebinds(scrutinee, name)
                        || arms.iter().any(|a| expr_rebinds(&a.body, name))
                }
                _ => false,
            }
        }
        for s in &blk.stmts {
            match s {
                Stmt::Assign { target, .. } => {
                    if matches!(&target.kind, ExprKind::Ident(v) if v == name) {
                        return true;
                    }
                }
                Stmt::While { cond, body, .. } => {
                    if expr_rebinds(cond, name) || Self::block_rebinds_whole_var(body, name) {
                        return true;
                    }
                }
                Stmt::For { body, .. } | Stmt::Mutate { body, .. } | Stmt::Phase { body, .. } => {
                    if Self::block_rebinds_whole_var(body, name) {
                        return true;
                    }
                }
                Stmt::Expr { expr, .. } | Stmt::Let { value: expr, .. } => {
                    if expr_rebinds(expr, name) {
                        return true;
                    }
                }
                _ => {}
            }
        }
        blk.tail.as_deref().is_some_and(|t| expr_rebinds(t, name))
    }

    /// Finds the first top-level statement index in `blk` that mutates `name` via index write or
    /// forwarding `name` as an `inout` argument (skipping leading pure `let`s and early-return guards),
    /// returning `Some(idx)` only when the function body actually mutates `name` (`>= 1` loop or write).
    pub(super) fn first_inout_list_mutation_stmt(
        blk: &Block,
        name: &str,
        fn_metas: &BTreeMap<String, LlvmFnMeta>,
    ) -> Option<usize> {
        fn expr_mutates(e: &Expr, name: &str, fn_metas: &BTreeMap<String, LlvmFnMeta>) -> bool {
            match &e.kind {
                ExprKind::Call { callee, args } => {
                    if let ExprKind::Ident(g) = &callee.kind {
                        if let Some(meta) = fn_metas.get(g) {
                            for (i, a) in args.iter().enumerate() {
                                if meta.params_inout.get(i).copied().unwrap_or(false)
                                    && matches!(&a.value.kind, ExprKind::Ident(v) if v == name)
                                {
                                    return true;
                                }
                            }
                        }
                    }
                    expr_mutates(callee, name, fn_metas)
                        || args.iter().any(|a| expr_mutates(&a.value, name, fn_metas))
                }
                ExprKind::Block(b) | ExprKind::Unsafe(b) => {
                    b.stmts.iter().any(|s| stmt_mutates(s, name, fn_metas))
                        || b.tail.as_deref().is_some_and(|t| expr_mutates(t, name, fn_metas))
                }
                ExprKind::If { cond, then_block, else_branch } => {
                    expr_mutates(cond, name, fn_metas)
                        || then_block.stmts.iter().any(|s| stmt_mutates(s, name, fn_metas))
                        || then_block.tail.as_deref().is_some_and(|t| expr_mutates(t, name, fn_metas))
                        || else_branch.as_deref().is_some_and(|eb| expr_mutates(eb, name, fn_metas))
                }
                ExprKind::Match { scrutinee, arms } => {
                    expr_mutates(scrutinee, name, fn_metas)
                        || arms.iter().any(|a| expr_mutates(&a.body, name, fn_metas))
                }
                _ => false,
            }
        }
        fn stmt_mutates(s: &Stmt, name: &str, fn_metas: &BTreeMap<String, LlvmFnMeta>) -> bool {
            match s {
                Stmt::Assign { target, value, .. } => {
                    if let ExprKind::Index { target: lt, .. } = &target.kind {
                        if matches!(&lt.kind, ExprKind::Ident(v) if v == name) {
                            return true;
                        }
                    }
                    expr_mutates(value, name, fn_metas)
                }
                Stmt::While { cond, body, .. } => {
                    expr_mutates(cond, name, fn_metas)
                        || body.stmts.iter().any(|st| stmt_mutates(st, name, fn_metas))
                        || body.tail.as_deref().is_some_and(|t| expr_mutates(t, name, fn_metas))
                }
                Stmt::For { body, .. } | Stmt::Mutate { body, .. } | Stmt::Phase { body, .. } => {
                    body.stmts.iter().any(|st| stmt_mutates(st, name, fn_metas))
                        || body.tail.as_deref().is_some_and(|t| expr_mutates(t, name, fn_metas))
                }
                Stmt::Expr { expr, .. } | Stmt::Let { value: expr, .. } => {
                    expr_mutates(expr, name, fn_metas)
                }
                Stmt::Return { value: Some(e), .. } => expr_mutates(e, name, fn_metas),
                _ => false,
            }
        }
        for (idx, s) in blk.stmts.iter().enumerate() {
            if stmt_mutates(s, name, fn_metas) {
                return Some(idx);
            }
        }
        None
    }

    pub(super) fn emit_assume_unique_for_var(&mut self, vname: &str, cur_val: &str) {
        if !self.fresh_heap_unique_vars.contains(vname)
            || self.stack_promoted_locals.contains(vname)
        {
            return;
        }
        let Some(vty) = self.var_types.get(vname).cloned() else {
            return;
        };
        if !self.type_is_rc(&vty) {
            return;
        }
        self.code
            .push_str(&format!("  call void @__tn_assume_unique(i64 {})\n", cur_val));
        let base = resolve_alias_ty(&vty, self.alias_bases);
        if let TypeExpr::Named { name: rname, .. } = base {
            if let Some(layout) = self.records.get(&rname).cloned() {
                if layout.c_layout.is_none() {
                    for (fidx, fl) in layout.fields.iter().enumerate() {
                        if self.type_is_rc(&fl.ty)
                            && self
                                .always_unique_fields
                                .contains(&(vname.to_string(), fl.name.clone()))
                        {
                            let fv = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = call i64 @__tn_slot_get(i64 {}, i64 {})\n  call void @__tn_assume_unique(i64 {})\n",
                                fv, cur_val, fidx, fv
                            ));
                        }
                    }
                }
            }
        }
    }

    pub(super) fn emit_direct_call_common(
        &mut self,
        fname: &str,
        args: &[CallArg],
        mode: DirectCallMode<'_>,
    ) -> Result<String, String> {
        let meta = self.fn_metas.get(fname).cloned();
        let mut avals = Vec::new();
        let mut writebacks: Vec<(String, String)> = Vec::new();
        let mut field_writebacks: Vec<(String, usize, String)> = Vec::new();
        if let DirectCallMode::Sret(out_ptr) = mode {
            avals.push(format!("ptr {}", out_ptr));
        }
        let tscope = self.temp_rc_scopes.len();
        self.temp_rc_scopes.push(Vec::new());
        let mut arg_slots: Vec<Option<String>> = vec![None; args.len()];
        // Phase 1 (DEF-18): Evaluate non-`inout` args BEFORE snapshotting `inout` args.
        for (idx, a) in args.iter().enumerate() {
            let is_inout = meta
                .as_ref()
                .and_then(|m| m.params_inout.get(idx).copied())
                .unwrap_or(false);
            if is_inout {
                continue;
            }
            let pty = meta.as_ref().and_then(|m| m.param_tys.get(idx));
            if matches!(&a.value.kind, ExprKind::List(es) if es.is_empty()) && pty.is_some() {
                let lv = self.lower_expr_owned(&a.value, pty)?;
                if self.terminated {
                    self.temp_rc_scopes.pop();
                    return Ok("0".into());
                }
                self.temp_rc_scopes[tscope].push(lv.clone());
                arg_slots[idx] = Some(format!("i64 {}", lv));
            } else {
                let mut atemps = Vec::new();
                let av = self.lower_expr_borrowed_expected(&a.value, pty, &mut atemps)?;
                if self.terminated {
                    self.temp_rc_scopes.pop();
                    return Ok("0".into());
                }
                self.temp_rc_scopes[tscope].extend(atemps);
                arg_slots[idx] = Some(format!("i64 {}", av));
            }
        }
        // Phase 2 (DEF-18): Snapshot `inout` receiver/args right before the call.
        for (idx, a) in args.iter().enumerate() {
            let is_inout = meta
                .as_ref()
                .and_then(|m| m.params_inout.get(idx).copied())
                .unwrap_or(false);
            if !is_inout {
                continue;
            }
            match &a.value.kind {
                ExprKind::Ident(vn) => {
                    let cur = self.load_ident_val(vn)?;
                    self.emit_assume_unique_for_var(vn, &cur);
                    self.slot_id += 1;
                    let tmp_slot = format!("%io_{}_{}", self.slot_id, idx);
                    self.entry_allocas
                        .push_str(&format!("  {} = alloca i64, align 8\n", tmp_slot));
                    let addr_i = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  store i64 {}, ptr {}, align 8, !tbaa !14\n  {} = ptrtoint ptr {} to i64\n",
                        cur, tmp_slot, addr_i, tmp_slot
                    ));
                    arg_slots[idx] = Some(format!("i64 {}", addr_i));
                    writebacks.push((vn.clone(), tmp_slot));
                }
                ExprKind::Field { target: obj, field }
                    if matches!(&obj.kind, ExprKind::Ident(_)) =>
                {
                    let ExprKind::Ident(vn) = &obj.kind else {
                        unreachable!()
                    };
                    let (fidx, _) = self.resolve_field_layout(obj, field)?;
                    let cur_obj = self.load_ident_val(vn)?;
                    let uniq_obj = if self.always_unique_vars.contains(vn)
                        || self.cur_stack_promotable.contains(vn)
                    {
                        cur_obj
                    } else {
                        let u = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = call i64 @__tn_rc_ensure_unique(i64 {})\n",
                            u, cur_obj
                        ));
                        let vslot = self.var_ptrs[vn].clone();
                        if self.inout_vars.contains(vn) {
                            let ai = self.fresh_tmp();
                            let ap = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n  store i64 {}, ptr {}, align 8, !tbaa !14\n",
                                ai, vslot, ap, ai, u, ap
                            ));
                        } else {
                            self.code.push_str(&format!(
                                "  store i64 {}, ptr {}\n",
                                u, vslot
                            ));
                        }
                        u
                    };
                    let cur_fv = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @__tn_slot_get(i64 {}, i64 {})\n",
                        cur_fv, uniq_obj, fidx
                    ));
                    self.slot_id += 1;
                    let tmp_slot = format!("%iof_{}_{}", self.slot_id, idx);
                    self.entry_allocas
                        .push_str(&format!("  {} = alloca i64, align 8\n", tmp_slot));
                    let addr_i = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  store i64 {}, ptr {}, align 8, !tbaa !14\n  {} = ptrtoint ptr {} to i64\n",
                        cur_fv, tmp_slot, addr_i, tmp_slot
                    ));
                    arg_slots[idx] = Some(format!("i64 {}", addr_i));
                    field_writebacks.push((uniq_obj, fidx, tmp_slot));
                }
                _ => {
                    self.temp_rc_scopes.pop();
                    return Err("inout arg must be variable or record field".into());
                }
            }
        }
        for slot in arg_slots {
            avals.push(slot.unwrap());
        }
        let temps = self.temp_rc_scopes.pop().unwrap();
        let ret_tmp = match mode {
            DirectCallMode::Sret(_) => {
                self.code.push_str(&format!(
                    "  call void @{}({})\n",
                    llvm_sret_symbol(fname),
                    avals.join(", ")
                ));
                "0".into()
            }
            DirectCallMode::OptUnboxed => {
                let res = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = call {{ i1, i64 }} @{}({})\n",
                    res,
                    llvm_opt_unboxed_symbol(fname),
                    avals.join(", ")
                ));
                res
            }
        };
        self.flush_temps(&temps);
        for (vn, tmp_slot) in writebacks {
            let updated = self.fresh_tmp();
            let vslot = self.var_ptrs[&vn].clone();
            self.code.push_str(&format!(
                "  {} = load i64, ptr {}, align 8, !tbaa !14\n",
                updated, tmp_slot
            ));
            if self.inout_vars.contains(&vn) {
                let ai = self.fresh_tmp();
                let ap = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n  store i64 {}, ptr {}, align 8, !tbaa !14\n",
                    ai, vslot, ap, ai, updated, ap
                ));
            } else {
                self.code
                    .push_str(&format!("  store i64 {}, ptr {}\n", updated, vslot));
            }
        }
        for (uniq_obj, fidx, tmp_slot) in field_writebacks {
            let updated = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = load i64, ptr {}, align 8, !tbaa !14\n  call void @__tn_slot_set_prim(i64 {}, i64 {}, i64 {})\n",
                updated, tmp_slot, uniq_obj, fidx, updated
            ));
        }
        Ok(ret_tmp)
    }

}
