//! Flat Scalar/SIMD/POD List, Fixed Stack Array & Indexed Load/Store Emission
//! for Single-Source `taut-mir` -> LLVM 22 IR Codegen.

use super::rc::{ConsumeSite, SlotOwnership};
use super::types::{ListFlatKind, MirValKind};
use super::*;
use taut_mir::MirVal;

impl<'a, 'b, 'e> MirFnEmitter<'a, 'b, 'e> {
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

    pub(super) fn emit_pack_pod_obj_to_packed_ptr(
        &mut self,
        pod_obj_reg: &str,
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
            let fv = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = call i64 @__tn_slot_get(i64 {}, i64 {})\n",
                fv, pod_obj_reg, fi
            ));
            self.emit_store_packed_field(packed_ptr, fl, &fv, dst_tbaa);
        }
    }

    pub(super) fn emit_alloc_list(
        &mut self,
        bid: u32,
        ii: usize,
        dst: MirVal,
        elems: &[MirVal],
    ) -> Result<(), String> {
        // 1. Fixed-size stack `[T; N]` array literal (`[a, b, c]` or `[v; N]` for N <= 64).
        if let Some(MirValKind::FixedArray(meta)) = self.types.val_kinds.get(&dst).cloned() {
            let (_stka, data_ptr, obj, _elem_ir, _hdr_words) = self.emit_stack_array_alloca(&meta);
            let (stride, _, _, is_elem_composite) =
                types::stack_array_layout(&meta, self.env.records, self.env.layout_engine);
            let elem_ty = TypeExpr::Named {
                name: meta.elem_ty_name.clone(),
                version: None,
                args: Vec::new(),
                span: Span::default(),
            };
            for (idx, el) in elems.iter().enumerate() {
                let vr = self.val_reg(*el);
                if is_elem_composite {
                    let dp = if idx == 0 {
                        data_ptr.clone()
                    } else {
                        let p = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                            p,
                            data_ptr,
                            idx * stride
                        ));
                        p
                    };
                    let si = self.fresh_tmp();
                    let sp = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n",
                        si, vr, sp, si
                    ));
                    self.emit_memcpy_bytes(&dp, &sp, stride);
                } else {
                    self.emit_c_mem_store_ptr(
                        &data_ptr,
                        (idx * stride) as i64,
                        &vr,
                        &elem_ty,
                        false,
                    );
                }
            }
            self.code
                .push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, obj));
            return Ok(());
        }

        // 2. Dynamic `List[E]` with exact flat specialization (constant scalar lists -> `.rodata` `@.cobj.`).
        if self.types.is_const_rodata_list(dst, elems)
            && let Some(MirValKind::List { elem_ty_name, flat }) = self.types.val_kinds.get(&dst).cloned()
        {
            let hint = elem_ty_name.as_deref();
            let (tag, stride, cap): (i64, usize, i64) = match flat {
                ListFlatKind::Scalar2 { .. } => {
                    (20, 2, (elems.len() * 2).div_ceil(8).max(1) as i64)
                }
                ListFlatKind::Scalar4 { .. } => {
                    (19, 4, (elems.len() * 4).div_ceil(8).max(1) as i64)
                }
                _ => (TAG_LIST, 8, elems.len() as i64),
            };
            let mut raw_bytes = Vec::with_capacity((cap as usize) * 8);
            let mut all_ok = true;
            for &el in elems {
                let Some(bits) = self.types.try_const_scalar_bits(el, hint) else {
                    all_ok = false;
                    break;
                };
                match stride {
                    2 => raw_bytes.extend_from_slice(&(bits as u16).to_le_bytes()),
                    4 => raw_bytes.extend_from_slice(&(bits as u32).to_le_bytes()),
                    _ => raw_bytes.extend_from_slice(&bits.to_le_bytes()),
                }
            }
            if all_ok {
                let target_len = (cap as usize) * 8;
                if raw_bytes.len() < target_len {
                    raw_bytes.resize(target_len, 0);
                }
                let gname =
                    self.env
                        .intern_const_obj_global(tag, elems.len() as i64, cap, raw_bytes);
                self.code.push_str(&format!(
                    "  %mv_{} = ptrtoint ptr @{} to i64\n",
                    dst.0, gname
                ));
                return Ok(());
            }
        }
        let flat = match self.types.val_kinds.get(&dst).cloned() {
            Some(MirValKind::List { flat, .. }) => flat,
            _ => {
                if elems.iter().any(|e| self.types.is_val_rc(*e)) {
                    ListFlatKind::RcPtr
                } else {
                    ListFlatKind::Prim64
                }
            }
        };
        match flat {
            ListFlatKind::Scalar2 { .. } => {
                self.code.push_str(&format!(
                    "  %mv_{} = call i64 @taut_flat_list_filled(i64 {}, i64 2, ptr null)\n",
                    dst.0,
                    elems.len()
                ));
                if !elems.is_empty() {
                    let base = self.fresh_tmp();
                    let data = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = inttoptr i64 %mv_{} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n",
                        base, dst.0, data, base
                    ));
                    for (idx, el) in elems.iter().enumerate() {
                        let vr = self.val_reg(*el);
                        let v16 = self.fresh_tmp();
                        let ep = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = trunc i64 {} to i16\n  {} = getelementptr inbounds i16, ptr {}, i64 {}\n  store i16 {}, ptr {}, align 2, !tbaa !16\n",
                            v16, vr, ep, data, idx, v16, ep
                        ));
                    }
                }
            }
            ListFlatKind::Scalar4 { .. } => {
                self.code.push_str(&format!(
                    "  %mv_{} = call i64 @taut_flat_list_filled(i64 {}, i64 4, ptr null)\n",
                    dst.0,
                    elems.len()
                ));
                if !elems.is_empty() {
                    let base = self.fresh_tmp();
                    let data = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = inttoptr i64 %mv_{} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n",
                        base, dst.0, data, base
                    ));
                    for (idx, el) in elems.iter().enumerate() {
                        let vr = self.val_reg(*el);
                        let v32 = self.fresh_tmp();
                        let ep = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = trunc i64 {} to i32\n  {} = getelementptr inbounds i32, ptr {}, i64 {}\n  store i32 {}, ptr {}, align 4, !tbaa !16\n",
                            v32, vr, ep, data, idx, v32, ep
                        ));
                    }
                }
            }
            ListFlatKind::Simd(kind) => {
                let (llvm_vec_ty, elem_bytes, _) = super::types::simd_llvm_meta(kind);
                self.code.push_str(&format!(
                    "  %mv_{} = call i64 @taut_flat_list_filled(i64 {}, i64 {}, ptr null)\n",
                    dst.0,
                    elems.len(),
                    elem_bytes
                ));
                if !elems.is_empty() {
                    let base = self.fresh_tmp();
                    let data = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = inttoptr i64 %mv_{} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 64\n",
                        base, dst.0, data, base
                    ));
                    for (idx, el) in elems.iter().enumerate() {
                        let vv = self.load_simd_val_as_vec(*el, llvm_vec_ty);
                        let ep = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = getelementptr inbounds {}, ptr {}, i64 {}\n  store {} {}, ptr {}, align 16, !tbaa !16\n",
                            ep, llvm_vec_ty, data, idx, llvm_vec_ty, vv, ep
                        ));
                    }
                }
            }
            ListFlatKind::Pod { record_name } => {
                let fpod = super::types::compute_flat_pod_layout(
                    &self.env.records[&record_name],
                    self.env.alias_bases,
                );
                let elem_bytes = fpod.elem_bytes;
                self.code.push_str(&format!(
                    "  %mv_{} = call i64 @taut_flat_pod_list_filled(i64 {}, i64 {}, ptr null)\n",
                    dst.0,
                    elems.len(),
                    elem_bytes
                ));
                if !elems.is_empty() {
                    let base = self.fresh_tmp();
                    let data = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = inttoptr i64 %mv_{} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 64\n",
                        base, dst.0, data, base
                    ));
                    for (idx, el) in elems.iter().enumerate() {
                        let er = self.val_reg(*el);
                        let elem_ptr = if idx == 0 {
                            data.clone()
                        } else {
                            let ep = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                                ep,
                                data,
                                idx * elem_bytes
                            ));
                            ep
                        };
                        self.emit_pack_pod_obj_to_packed_ptr(&er, &elem_ptr, &fpod, "!16");
                    }
                }
            }
            ListFlatKind::RcPtr | ListFlatKind::Prim64 => {
                let elem_is_rc = matches!(flat, ListFlatKind::RcPtr);
                self.code.push_str(&format!(
                    "  %mv_{} = call i64 @taut_rc_alloc(i64 {}, i64 {})\n",
                    dst.0,
                    TAG_LIST,
                    elems.len()
                ));
                if elem_is_rc {
                    self.code.push_str(&format!(
                        "  call void @__tn_rc_set_rc_mask(i64 %mv_{}, i64 {})\n",
                        dst.0, RC_MASK_ALL as i64
                    ));
                }
                for (idx, el) in elems.iter().enumerate() {
                    let ev = if elem_is_rc {
                        self.emit_acquire_owned(*el, ConsumeSite::Inst(bid, ii, idx as u8))
                    } else {
                        self.val_reg(*el)
                    };
                    self.code.push_str(&format!(
                        "  call void @__tn_list_set_prim_unchecked(i64 %mv_{}, i64 {}, i64 {})\n",
                        dst.0, idx, ev
                    ));
                }
            }
        }
        Ok(())
    }

    pub(super) fn emit_load_index(
        &mut self,
        dst: MirVal,
        target: MirVal,
        index: MirVal,
        proved_in_bounds: bool,
    ) -> Result<(), String> {
        let tr = self.val_reg(target);
        let ir = self.val_reg(index);
        match self.types.val_kinds.get(&target).cloned() {
            Some(MirValKind::Bytes) => {
                self.code.push_str(&format!(
                    "  %mv_{} = call i64 @__tn_bytes_get(i64 {}, i64 {})\n",
                    dst.0, tr, ir
                ));
                return Ok(());
            }
            Some(MirValKind::FixedArray(meta)) => {
                let (stride, _, elem_align, is_elem_composite) =
                    types::stack_array_layout(&meta, self.env.records, self.env.layout_engine);
                if !proved_in_bounds {
                    self.emit_fixed_array_bounds_check(&ir, meta.len);
                }
                let dpi = self.fresh_tmp();
                let dp = self.fresh_tmp();
                let boff = self.fresh_tmp();
                let ep = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n  {} = mul i64 {}, {}\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                    dpi, tr, dp, dpi, boff, ir, stride, ep, dp, boff
                ));
                if is_elem_composite {
                    let obj = self.emit_cstruct_alloc(stride, elem_align);
                    let d_i = self.fresh_tmp();
                    let d_p = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n",
                        d_i, obj, d_p, d_i
                    ));
                    self.emit_memcpy_bytes(&d_p, &ep, stride);
                    self.code
                        .push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, obj));
                } else {
                    let elem_ty = TypeExpr::Named {
                        name: meta.elem_ty_name.clone(),
                        version: None,
                        args: Vec::new(),
                        span: Span::default(),
                    };
                    let lv = self.emit_c_mem_load_ptr(&ep, 0, &elem_ty, false);
                    self.code
                        .push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, lv));
                }
                return Ok(());
            }
            Some(MirValKind::List { flat, .. }) => match flat {
                ListFlatKind::Scalar2 { is_signed } => {
                    let v = self.emit_flat_scalar_load(&tr, &ir, 2, "i16", is_signed, proved_in_bounds);
                    self.code
                        .push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, v));
                    return Ok(());
                }
                ListFlatKind::Scalar4 { is_signed } => {
                    let v = self.emit_flat_scalar_load(&tr, &ir, 4, "i32", is_signed, proved_in_bounds);
                    self.code
                        .push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, v));
                    return Ok(());
                }
                ListFlatKind::Simd(kind) => {
                    let (llvm_vec_ty, elem_bytes, _) = super::types::simd_llvm_meta(kind);
                    let vec_v = self.emit_flat_simd_load_vec(&tr, &ir, llvm_vec_ty, proved_in_bounds);
                    self.simd_vec_regs.insert(dst, (vec_v.clone(), llvm_vec_ty));
                    let obj = self.emit_box_simd_vec(&vec_v, llvm_vec_ty, elem_bytes);
                    self.code
                        .push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, obj));
                    return Ok(());
                }
                ListFlatKind::Pod { record_name } => {
                    let fpod = super::types::compute_flat_pod_layout(
                        &self.env.records[&record_name],
                        self.env.alias_bases,
                    );
                    if self.opt.fused_pod_loads.contains_key(&dst) {
                        let elem_bytes = fpod.elem_bytes;
                        let base = self.fresh_tmp();
                        if !proved_in_bounds {
                            let lp = self.fresh_tmp();
                            let len_v = self.fresh_tmp();
                            let in_b = self.fresh_tmp();
                            let ok_l = self.fresh_lbl("fpod_fl_ok");
                            let oob_l = self.fresh_lbl("fpod_fl_oob");
                            let line = self.val_line(dst);
                            self.code.push_str(&format!(
                                "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_assert_fail(i64 {})\n  unreachable\n{}:\n",
                                base, tr, lp, base, len_v, lp, in_b, ir, len_v, in_b, ok_l, oob_l,
                                oob_l, line, ok_l
                            ));
                            self.cur_lbl = ok_l;
                        } else {
                            self.code
                                .push_str(&format!("  {} = inttoptr i64 {} to ptr\n", base, tr));
                        }
                        let data = self.fresh_tmp();
                        let off_b = self.fresh_tmp();
                        let elem_ptr = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = getelementptr inbounds i8, ptr {}, i64 64\n  {} = mul i64 {}, {}\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                            data, base, off_b, ir, elem_bytes, elem_ptr, data, off_b
                        ));
                        self.fused_pod_load_ptrs.insert(dst, elem_ptr);
                        return Ok(());
                    }
                    let lay = self.env.records.get(&record_name).cloned().ok_or_else(|| {
                        format!("missing flat POD record `{}`", record_name)
                    })?;
                    let obj = self.emit_flat_pod_load_heap(&tr, &ir, &lay, &fpod, proved_in_bounds);
                    self.code
                        .push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, obj));
                    return Ok(());
                }
                ListFlatKind::Prim64 | ListFlatKind::RcPtr => {}
            },
            _ => {}
        }
        if self.types.is_val_rc(dst)
            && let Some(ancs) = self.opt.rmw_move_out_loads.get(&dst).cloned()
        {
            if !proved_in_bounds {
                let len_v = self.fresh_tmp();
                let ok_b = self.fresh_tmp();
                let ok_lbl = self.fresh_lbl("take_ok");
                let oob_lbl = self.fresh_lbl("take_oob");
                let line = self.val_line(dst);
                self.code.push_str(&format!(
                    "  {} = call i64 @__tn_rc_len(i64 {})\n  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_assert_fail(i64 {})\n  unreachable\n{}:\n",
                    len_v, tr, ok_b, ir, len_v, ok_b, ok_lbl, oob_lbl, oob_lbl, line, ok_lbl
                ));
                self.cur_lbl = ok_lbl;
            }
            let anc_u = self.emit_ancestors_unique_flag(&ancs);
            self.code.push_str(&format!(
                "  %mv_{} = call i64 @taut_rc_take_slot(i64 {}, i64 {}, i64 {})\n",
                dst.0, tr, ir, anc_u
            ));
            return Ok(());
        }
        let helper = if proved_in_bounds {
            "@__tn_list_get_unchecked"
        } else {
            "@__tn_list_get"
        };
        self.code.push_str(&format!(
            "  %mv_{} = call i64 {}(i64 {}, i64 {})\n",
            dst.0, helper, tr, ir
        ));
        Ok(())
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
        let ir = self.val_reg(index);
        let slot = self
            .local_slots
            .get(target_name)
            .cloned()
            .ok_or_else(|| format!("MIR StoreIndex local `{}` missing slot", target_name))?;
        let is_inout = matches!(
            self.rc.slot_ownership.get(target_name),
            Some(SlotOwnership::InoutParam { .. })
        );
        // Load current handle from slot (or caller `inout` cell).
        let cur = self.fresh_tmp();
        if is_inout {
            let ai = self.fresh_tmp();
            let ap = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n  {} = load i64, ptr {}, align 8, !tbaa !14\n",
                ai, slot, ap, ai, cur, ap
            ));
        } else {
            self.code
                .push_str(&format!("  {} = load i64, ptr {}\n", cur, slot));
        }

        let writeback_handle = |emitter: &mut Self, uniq: &str| {
            if is_inout {
                let ai = emitter.fresh_tmp();
                let ap = emitter.fresh_tmp();
                emitter.code.push_str(&format!(
                    "  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n  store i64 {}, ptr {}, align 8, !tbaa !14\n",
                    ai, slot, ap, ai, uniq, ap
                ));
            } else {
                emitter
                    .code
                    .push_str(&format!("  store i64 {}, ptr {}\n", uniq, slot));
            }
        };

        match self.types.slot_kinds.get(target_name).cloned() {
            Some(MirValKind::FixedArray(meta)) => {
                let (stride, _, _, is_elem_composite) =
                    types::stack_array_layout(&meta, self.env.records, self.env.layout_engine);
                // Fixed-size stack arrays (`rc = -2`) are deep-copied on every value binding, so
                // every `FixedArray` slot is unconditionally unique (zero COW, zero runtime ref!).
                let uniq = cur;
                if !proved_in_bounds {
                    self.emit_fixed_array_bounds_check(&ir, meta.len);
                }
                let dpi = self.fresh_tmp();
                let dp = self.fresh_tmp();
                let boff = self.fresh_tmp();
                let ep = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n  {} = mul i64 {}, {}\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                    dpi, uniq, dp, dpi, boff, ir, stride, ep, dp, boff
                ));
                let vr = self.val_reg(val);
                if is_elem_composite {
                    let si = self.fresh_tmp();
                    let sp = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n",
                        si, vr, sp, si
                    ));
                    self.emit_memcpy_bytes(&ep, &sp, stride);
                } else {
                    let elem_ty = TypeExpr::Named {
                        name: meta.elem_ty_name.clone(),
                        version: None,
                        args: Vec::new(),
                        span: Span::default(),
                    };
                    self.emit_c_mem_store_ptr(&ep, 0, &vr, &elem_ty, false);
                }
                return Ok(());
            }
            Some(MirValKind::Bytes) => {
                let vr = self.val_reg(val);
                let uniq = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = call i64 @__tn_bytes_set(i64 {}, i64 {}, i64 {})\n",
                    uniq, cur, ir, vr
                ));
                writeback_handle(self, &uniq);
                return Ok(());
            }
            Some(MirValKind::List { flat, .. }) => {
                let uniq = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = call i64 @__tn_rc_ensure_unique(i64 {})\n",
                    uniq, cur
                ));
                writeback_handle(self, &uniq);
                match flat {
                    ListFlatKind::Scalar2 { .. } => {
                        let vr = self.val_reg(val);
                        self.emit_flat_scalar_store(&uniq, &ir, &vr, 2, "i16", proved_in_bounds);
                        return Ok(());
                    }
                    ListFlatKind::Scalar4 { .. } => {
                        let vr = self.val_reg(val);
                        self.emit_flat_scalar_store(&uniq, &ir, &vr, 4, "i32", proved_in_bounds);
                        return Ok(());
                    }
                    ListFlatKind::Simd(kind) => {
                        let (llvm_vec_ty, _, _) = super::types::simd_llvm_meta(kind);
                        let vv = self.load_simd_val_as_vec(val, llvm_vec_ty);
                        self.emit_flat_simd_store_vec(&uniq, &ir, &vv, llvm_vec_ty, proved_in_bounds);
                        return Ok(());
                    }
                    ListFlatKind::Pod { record_name } => {
                        let fpod = super::types::compute_flat_pod_layout(
                            &self.env.records[&record_name],
                            self.env.alias_bases,
                        );
                        if let Some((rname, fields)) = self.opt.fused_pod_allocs.get(&val).cloned()
                            && let Some(lay) = self.env.records.get(&rname).cloned()
                        {
                            let fvals: Vec<String> = lay
                                .fields
                                .iter()
                                .map(|fl| {
                                    fields
                                        .iter()
                                        .find(|(fnm, _)| fnm == &fl.name)
                                        .map(|(_, fv)| self.val_reg(*fv))
                                        .unwrap_or_else(|| "0".to_string())
                                })
                                .collect();
                            self.emit_flat_pod_store_from_fields(
                                &uniq,
                                &ir,
                                &fvals,
                                &fpod,
                                proved_in_bounds,
                            );
                            return Ok(());
                        }
                        let vr = self.val_reg(val);
                        self.emit_flat_pod_store_from_obj(&uniq, &ir, &vr, &fpod, proved_in_bounds);
                        return Ok(());
                    }
                    ListFlatKind::RcPtr => {
                        let v_owned =
                            self.emit_acquire_owned(val, ConsumeSite::Inst(bid, ii, 1));
                        self.code.push_str(&format!(
                            "  call void @__tn_list_set_rc(i64 {}, i64 {}, i64 {})\n",
                            uniq, ir, v_owned
                        ));
                        return Ok(());
                    }
                    ListFlatKind::Prim64 => {
                        let vr = self.val_reg(val);
                        let helper = if proved_in_bounds {
                            "@__tn_list_set_prim_unchecked"
                        } else {
                            "@__tn_list_set_prim"
                        };
                        self.code.push_str(&format!(
                            "  call void {}(i64 {}, i64 {}, i64 {})\n",
                            helper, uniq, ir, vr
                        ));
                        return Ok(());
                    }
                }
            }
            _ => {}
        }
        let uniq = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = call i64 @__tn_rc_ensure_unique(i64 {})\n",
            uniq, cur
        ));
        writeback_handle(self, &uniq);
        if self.types.is_val_rc(val) {
            let v_owned = self.emit_acquire_owned(val, ConsumeSite::Inst(bid, ii, 1));
            self.code.push_str(&format!(
                "  call void @__tn_list_set_rc(i64 {}, i64 {}, i64 {})\n",
                uniq, ir, v_owned
            ));
        } else {
            let vr = self.val_reg(val);
            let helper = if proved_in_bounds {
                "@__tn_list_set_prim_unchecked"
            } else {
                "@__tn_list_set_prim"
            };
            self.code.push_str(&format!(
                "  call void {}(i64 {}, i64 {}, i64 {})\n",
                helper, uniq, ir, vr
            ));
        }
        Ok(())
    }

    fn emit_fixed_array_bounds_check(&mut self, idx_val: &str, alen: usize) {
        let g = self.env.intern_string_global("index out of bounds");
        let oob_cmp = self.fresh_tmp();
        let ok_lbl = self.fresh_lbl("ab_ok");
        let oob_lbl = self.fresh_lbl("ab_oob");
        let msg_i = self.fresh_tmp();
        let trap = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = ptrtoint ptr @{} to i64\n  {} = call i64 @taut_rt_panic(i64 {}, i64 0, i64 0)\n  unreachable\n{}:\n",
            oob_cmp, idx_val, alen, oob_cmp, ok_lbl, oob_lbl, oob_lbl, msg_i, g, trap, msg_i, ok_lbl
        ));
        self.cur_lbl = ok_lbl;
    }

    fn emit_flat_scalar_load(
        &mut self,
        list_val: &str,
        idx_val: &str,
        align: usize,
        elem_ty: &str,
        is_signed: bool,
        is_safe: bool,
    ) -> String {
        let ext = if is_signed { "sext" } else { "zext" };
        if is_safe {
            let base = self.fresh_tmp();
            let data = self.fresh_tmp();
            let ep = self.fresh_tmp();
            let raw = self.fresh_tmp();
            let res = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n  {} = getelementptr inbounds {}, ptr {}, i64 {}\n  {} = load {}, ptr {}, align {}, !tbaa !16\n  {} = {} {} {} to i64\n",
                base, list_val, data, base, ep, elem_ty, data, idx_val, raw, elem_ty, ep, align, res, ext, elem_ty, raw
            ));
            res
        } else {
            self.slot_id += 1;
            let rslot = format!("%fsl_{}", self.slot_id);
            self.entry_allocas
                .push_str(&format!("  {} = alloca i64, align 8\n", rslot));
            let chk_l = self.fresh_lbl("fsl_chk");
            let ok_l = self.fresh_lbl("fsl_ok");
            let oob_l = self.fresh_lbl("fsl_oob");
            let end_l = self.fresh_lbl("fsl_end");
            let nz = self.fresh_tmp();
            let base = self.fresh_tmp();
            let lp = self.fresh_tmp();
            let len_v = self.fresh_tmp();
            let in_b = self.fresh_tmp();
            let data = self.fresh_tmp();
            let ep = self.fresh_tmp();
            let raw = self.fresh_tmp();
            let v64 = self.fresh_tmp();
            let out = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n  {} = getelementptr inbounds {}, ptr {}, i64 {}\n  {} = load {}, ptr {}, align {}, !tbaa !16\n  {} = {} {} {} to i64\n  store i64 {}, ptr {}, align 8\n  br label %{}\n{}:\n  store i64 0, ptr {}, align 8\n  br label %{}\n{}:\n  {} = load i64, ptr {}, align 8\n",
                nz, list_val, nz, chk_l, oob_l,
                chk_l, base, list_val, lp, base, len_v, lp, in_b, idx_val, len_v, in_b, ok_l, oob_l,
                ok_l, data, base, ep, elem_ty, data, idx_val, raw, elem_ty, ep, align, v64, ext, elem_ty, raw, v64, rslot, end_l,
                oob_l, rslot, end_l,
                end_l, out, rslot
            ));
            self.cur_lbl = end_l;
            out
        }
    }

    fn emit_flat_scalar_store(
        &mut self,
        list_val: &str,
        idx_val: &str,
        val_i64: &str,
        align: usize,
        elem_ty: &str,
        is_safe: bool,
    ) {
        let narrow = self.fresh_tmp();
        let base = self.fresh_tmp();
        let data = self.fresh_tmp();
        let ep = self.fresh_tmp();
        self.code
            .push_str(&format!("  {} = trunc i64 {} to {}\n", narrow, val_i64, elem_ty));
        if is_safe {
            self.code.push_str(&format!(
                "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n  {} = getelementptr inbounds {}, ptr {}, i64 {}\n  store {} {}, ptr {}, align {}, !tbaa !16\n",
                base, list_val, data, base, ep, elem_ty, data, idx_val, elem_ty, narrow, ep, align
            ));
        } else {
            let ok_l = self.fresh_lbl("fss_ok");
            let end_l = self.fresh_lbl("fss_end");
            let lp = self.fresh_tmp();
            let len_v = self.fresh_tmp();
            let in_b = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n  {} = getelementptr inbounds {}, ptr {}, i64 {}\n  store {} {}, ptr {}, align {}, !tbaa !16\n  br label %{}\n{}:\n",
                base, list_val, lp, base, len_v, lp, in_b, idx_val, len_v, in_b, ok_l, end_l,
                ok_l, data, base, ep, elem_ty, data, idx_val, elem_ty, narrow, ep, align, end_l, end_l
            ));
            self.cur_lbl = end_l;
        }
    }

    fn emit_flat_simd_load_vec(
        &mut self,
        list_val: &str,
        idx_val: &str,
        vec_ty: &str,
        is_safe: bool,
    ) -> String {
        if is_safe {
            let base = self.fresh_tmp();
            let data = self.fresh_tmp();
            let ep = self.fresh_tmp();
            let v = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 64\n  {} = getelementptr inbounds {}, ptr {}, i64 {}\n  {} = load {}, ptr {}, align 16, !tbaa !16\n",
                base, list_val, data, base, ep, vec_ty, data, idx_val, v, vec_ty, ep
            ));
            v
        } else {
            self.slot_id += 1;
            let rslot = format!("%fsimd_{}", self.slot_id);
            self.entry_allocas
                .push_str(&format!("  {} = alloca {}, align 16\n", rslot, vec_ty));
            let chk_l = self.fresh_lbl("fsimd_chk");
            let ok_l = self.fresh_lbl("fsimd_ok");
            let oob_l = self.fresh_lbl("fsimd_oob");
            let end_l = self.fresh_lbl("fsimd_end");
            let nz = self.fresh_tmp();
            let base = self.fresh_tmp();
            let lp = self.fresh_tmp();
            let len_v = self.fresh_tmp();
            let in_b = self.fresh_tmp();
            let data = self.fresh_tmp();
            let ep = self.fresh_tmp();
            let lv = self.fresh_tmp();
            let out = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = getelementptr inbounds i8, ptr {}, i64 64\n  {} = getelementptr inbounds {}, ptr {}, i64 {}\n  {} = load {}, ptr {}, align 16, !tbaa !16\n  store {} {}, ptr {}, align 16\n  br label %{}\n{}:\n  store {} zeroinitializer, ptr {}, align 16\n  br label %{}\n{}:\n  {} = load {}, ptr {}, align 16\n",
                nz, list_val, nz, chk_l, oob_l,
                chk_l, base, list_val, lp, base, len_v, lp, in_b, idx_val, len_v, in_b, ok_l, oob_l,
                ok_l, data, base, ep, vec_ty, data, idx_val, lv, vec_ty, ep, vec_ty, lv, rslot, end_l,
                oob_l, vec_ty, rslot, end_l,
                end_l, out, vec_ty, rslot
            ));
            self.cur_lbl = end_l;
            out
        }
    }

    fn emit_flat_simd_store_vec(
        &mut self,
        list_val: &str,
        idx_val: &str,
        vec_val: &str,
        vec_ty: &str,
        is_safe: bool,
    ) {
        let base = self.fresh_tmp();
        let data = self.fresh_tmp();
        let ep = self.fresh_tmp();
        if is_safe {
            self.code.push_str(&format!(
                "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 64\n  {} = getelementptr inbounds {}, ptr {}, i64 {}\n  store {} {}, ptr {}, align 16, !tbaa !16\n",
                base, list_val, data, base, ep, vec_ty, data, idx_val, vec_ty, vec_val, ep
            ));
        } else {
            let ok_l = self.fresh_lbl("fsimds_ok");
            let end_l = self.fresh_lbl("fsimds_end");
            let lp = self.fresh_tmp();
            let len_v = self.fresh_tmp();
            let in_b = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = getelementptr inbounds i8, ptr {}, i64 64\n  {} = getelementptr inbounds {}, ptr {}, i64 {}\n  store {} {}, ptr {}, align 16, !tbaa !16\n  br label %{}\n{}:\n",
                base, list_val, lp, base, len_v, lp, in_b, idx_val, len_v, in_b, ok_l, end_l,
                ok_l, data, base, ep, vec_ty, data, idx_val, vec_ty, vec_val, ep, end_l, end_l
            ));
            self.cur_lbl = end_l;
        }
    }

    fn emit_flat_pod_load_heap(
        &mut self,
        list_val: &str,
        idx_val: &str,
        layout: &LlvmRecordLayout,
        fpod: &FlatPodLayout,
        is_safe: bool,
    ) -> String {
        let nfields = layout.fields.len();
        let elem_bytes = fpod.elem_bytes;
        let obj = self.fresh_tmp();
        let obj_ptr = self.fresh_tmp();
        let fields_ptr = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = call i64 @taut_rc_alloc(i64 {}, i64 {})\n  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n",
            obj, layout.tag, nfields, obj_ptr, obj, fields_ptr, obj_ptr
        ));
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
            self.cur_lbl = end_l;
        }
        obj
    }

    fn emit_flat_pod_store_from_fields(
        &mut self,
        list_val: &str,
        idx_val: &str,
        fvals: &[String],
        fpod: &FlatPodLayout,
        is_safe: bool,
    ) {
        let elem_bytes = fpod.elem_bytes;
        let emit_pack = |this: &mut Self, elem_ptr: &str| {
            if fpod.has_padding {
                let elem_align = 1usize << elem_bytes.trailing_zeros().min(3);
                this.code.push_str(&format!(
                    "  store [{} x i8] zeroinitializer, ptr {}, align {}\n",
                    elem_bytes, elem_ptr, elem_align
                ));
            }
            for (fi, fl) in fpod.fields.iter().enumerate() {
                this.emit_store_packed_field(elem_ptr, fl, &fvals[fi], "!16");
            }
        };
        if is_safe {
            let base = self.fresh_tmp();
            let data = self.fresh_tmp();
            let off_b = self.fresh_tmp();
            let elem_ptr = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 64\n  {} = mul i64 {}, {}\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                base, list_val, data, base, off_b, idx_val, elem_bytes, elem_ptr, data, off_b
            ));
            emit_pack(self, &elem_ptr);
        } else {
            let ok_l = self.fresh_lbl("fpods_ok");
            let end_l = self.fresh_lbl("fpods_end");
            let base = self.fresh_tmp();
            let lp = self.fresh_tmp();
            let len_v = self.fresh_tmp();
            let in_b = self.fresh_tmp();
            let data = self.fresh_tmp();
            let off_b = self.fresh_tmp();
            let elem_ptr = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = getelementptr inbounds i8, ptr {}, i64 64\n  {} = mul i64 {}, {}\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                base, list_val, lp, base, len_v, lp, in_b, idx_val, len_v, in_b, ok_l, end_l,
                ok_l, data, base, off_b, idx_val, elem_bytes, elem_ptr, data, off_b
            ));
            emit_pack(self, &elem_ptr);
            self.code
                .push_str(&format!("  br label %{}\n{}:\n", end_l, end_l));
            self.cur_lbl = end_l;
        }
    }

    fn emit_flat_pod_store_from_obj(
        &mut self,
        list_val: &str,
        idx_val: &str,
        pod_obj: &str,
        fpod: &FlatPodLayout,
        is_safe: bool,
    ) {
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
            self.emit_pack_pod_obj_to_packed_ptr(pod_obj, &elem_ptr, fpod, "!16");
        } else {
            let ok_l = self.fresh_lbl("fpods_ok");
            let end_l = self.fresh_lbl("fpods_end");
            let base = self.fresh_tmp();
            let lp = self.fresh_tmp();
            let len_v = self.fresh_tmp();
            let in_b = self.fresh_tmp();
            let data = self.fresh_tmp();
            let off_b = self.fresh_tmp();
            let elem_ptr = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = getelementptr inbounds i8, ptr {}, i64 64\n  {} = mul i64 {}, {}\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                base, list_val, lp, base, len_v, lp, in_b, idx_val, len_v, in_b, ok_l, end_l,
                ok_l, data, base, off_b, idx_val, elem_bytes, elem_ptr, data, off_b
            ));
            self.emit_pack_pod_obj_to_packed_ptr(pod_obj, &elem_ptr, fpod, "!16");
            self.code
                .push_str(&format!("  br label %{}\n{}:\n", end_l, end_l));
            self.cur_lbl = end_l;
        }
    }
}
