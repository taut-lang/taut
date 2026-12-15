//! Method Dispatch, Dyn Interface, Push/ListFilled, Extern-C ABI, Wrapping/Saturating Ops & Rodata Helpers
//! for Single-Source `taut-mir` -> LLVM 22 IR Codegen.

use super::rc::{ConsumeSite, SlotOwnership};
use super::types::{ListFlatKind, MirValKind};
use super::*;
use taut_mir::{MirType, MirVal};

impl<'a, 'b, 'e> MirFnEmitter<'a, 'b, 'e> {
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
        inout_field: Option<&(String, String)>,
    ) -> Result<(), String> {
        // 1. Dynamic interface dispatch (`dyn Interface`)
        if let Some(MirValKind::DynBox { iface }) = self.types.val_kinds.get(&receiver).cloned()
            && !iface.is_empty()
            && let Some(dm) = self
                .env
                .dyn_interfaces
                .get(&iface)
                .and_then(|l| l.methods.iter().find(|m| m.name == method))
                .cloned()
        {
            return self.emit_dyn_method_call(
                dst,
                receiver,
                &dm,
                args,
                inout_slot,
                inout_field,
            );
        }

        // 2. Primitive wrapping/saturating/rotate methods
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
            self.emit_wrapping_or_sat_binop(dst, method, receiver, args[0]);
            return Ok(());
        }
        if args.len() == 1 && matches!(method, "rotl" | "rotr") {
            let x = self.val_reg(receiver);
            let n = self.val_reg(args[0]);
            let intr = if method == "rotl" {
                "@llvm.fshl.i64"
            } else {
                "@llvm.fshr.i64"
            };
            self.code.push_str(&format!(
                "  %mv_{} = call i64 {}(i64 {}, i64 {}, i64 {})\n",
                dst.0, intr, x, x, n
            ));
            return Ok(());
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
            return self.emit_call(bid, ii, dst, "len", &[receiver]);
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
            if let Some(MirValKind::FixedArray(meta)) = recv_kind {
                let v = if meta.len == 0 { 1 } else { 0 };
                self.code
                    .push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, v));
                return Ok(());
            }
            let ar = self.val_reg(receiver);
            let is_bytes_slice = self
                .types
                .val_type_strs
                .get(&receiver)
                .is_some_and(|n| n == "BytesSlice");
            let sym = if is_bytes_slice {
                "@taut_slice_len"
            } else {
                "@__tn_rc_len"
            };
            let lt = self.fresh_tmp();
            let c = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = call i64 {}(i64 {})\n  {} = icmp eq i64 {}, 0\n  %mv_{} = zext i1 {} to i64\n",
                lt, sym, ar, c, lt, dst.0, c
            ));
            return Ok(());
        }
        if matches!(recv_kind, Some(MirValKind::Text)) {
            if method == "byte_at" && args.len() == 1 {
                return self.emit_call(bid, ii, dst, "byte_at", &[receiver, args[0]]);
            }
            if method == "to_bytes" && args.is_empty() {
                return self.emit_call(bid, ii, dst, "text_to_bytes", &[receiver]);
            }
        }
        if matches!(recv_kind, Some(MirValKind::Bytes)) {
            if method == "get" && args.len() == 1 {
                return self.emit_call(bid, ii, dst, "bytes_get", &[receiver, args[0]]);
            }
            if method == "to_text" && args.is_empty() {
                return self.emit_call(bid, ii, dst, "bytes_to_text", &[receiver]);
            }
        }

        // 3. Fallback: resolve mangled inherent method `__m__<Type>__<method>` if present in `fn_metas`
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
                return self.emit_call(bid, ii, dst, &mangled, &all_args);
            }
        }
        Err(format!(
            "unresolved MIR MethodCall `.{}` (recv={:?}) in `{}`",
            method,
            self.types.val_kinds.get(&receiver),
            self.f.name
        ))
    }

    fn emit_dyn_method_call(
        &mut self,
        dst: MirVal,
        receiver: MirVal,
        dm: &crate::lower_interfaces::DynMethodLayout,
        args: &[MirVal],
        inout_slot: Option<&str>,
        inout_field: Option<&(String, String)>,
    ) -> Result<(), String> {
        let mut d_val = self.val_reg(receiver);
        let mut call_args = Vec::with_capacity(1 + args.len());
        let mut inout_dyn_slot: Option<(String, String)> = None;

        let mut temp_dyn_drop: Option<String> = None;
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
                if let Some(sptr) = self.local_slots.get(sn).cloned() {
                    if matches!(
                        self.rc.slot_ownership.get(sn),
                        Some(rc::SlotOwnership::InoutParam { .. })
                    ) {
                        let ai = self.fresh_tmp();
                        let ap = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n  store i64 0, ptr {}, align 8, !tbaa !14\n",
                            ai, sptr, ap, ai, ap
                        ));
                    } else {
                        self.code.push_str(&format!("  store i64 0, ptr {}\n", sptr));
                    }
                }
                d_val.clone()
            } else {
                let inc = self.fresh_tmp();
                self.code
                    .push_str(&format!("  {} = call i64 @__tn_rc_inc(i64 {})\n", inc, d_val));
                inc
            };
            let d_uniq = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = call i64 @__tn_rc_ensure_unique(i64 {})\n",
                d_uniq, d_in
            ));
            if let Some(ref sname) = eff_inout_slot {
                self.store_slot_raw_val(sname, &d_uniq)?;
            } else if let Some((sname, fname)) = inout_field {
                // Ensure outer record unique & update field with `d_uniq`
                let outer = self.load_slot_current_val(sname)?;
                let outer_inc = self.fresh_tmp();
                let outer_u = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = call i64 @__tn_rc_inc(i64 {})\n  {} = call i64 @__tn_rc_ensure_unique(i64 {})\n",
                    outer_inc, outer, outer_u, outer_inc
                ));
                self.emit_store_rc_into_slot(sname, &outer_u);
                if let Some(&fidx) = self.env.field_to_idx.get(fname) {
                    let old_f = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @__tn_slot_get(i64 {}, i64 {})\n  call void @__tn_slot_set_prim(i64 {}, i64 {}, i64 {})\n  call void @__tn_rc_dec(i64 {})\n",
                        old_f, outer_u, fidx, outer_u, fidx, d_uniq, old_f
                    ));
                } else {
                    temp_dyn_drop = Some(d_uniq.clone());
                }
            } else {
                temp_dyn_drop = Some(d_uniq.clone());
            }
            d_val = d_uniq.clone();
            let data_val = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = call i64 @__tn_slot_get(i64 {}, i64 0)\n",
                data_val, d_val
            ));
            self.slot_id += 1;
            let slot = format!("%dyn_inout_{}", self.slot_id);
            self.entry_allocas.push_str(&format!(
                "  {} = alloca i64, align 8\n  store i64 0, ptr {}, align 8, !tbaa !14\n",
                slot, slot
            ));
            let slot_i64 = self.fresh_tmp();
            self.code.push_str(&format!(
                "  store i64 {}, ptr {}, align 8, !tbaa !14\n  {} = ptrtoint ptr {} to i64\n",
                data_val, slot, slot_i64, slot
            ));
            call_args.push(format!("i64 {}", slot_i64));
            inout_dyn_slot = Some((d_uniq, slot));
        } else {
            let data_val = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = call i64 @__tn_slot_get(i64 {}, i64 0)\n",
                data_val, d_val
            ));
            call_args.push(format!("i64 {}", data_val));
        }

        let wbs = self
            .mfn
            .call_inout_writebacks
            .get(&dst)
            .cloned()
            .unwrap_or_default();
        let wb_by_pidx: BTreeMap<usize, String> = wbs.into_iter().collect();
        let mut temp_writebacks: Vec<(String, String)> = Vec::new();
        for (idx, &a) in args.iter().enumerate() {
            let is_inout = dm.params_inout.get(idx).copied().unwrap_or(false);
            if is_inout {
                let sname = wb_by_pidx.get(&(idx + 1)).cloned();
                let cur = if let Some(ref sn) = sname {
                    self.load_slot_current_val(sn)?
                } else {
                    self.val_reg(a)
                };
                self.slot_id += 1;
                let tmp_slot = format!("%dyn_io_{}_{}", self.slot_id, idx);
                self.entry_allocas.push_str(&format!(
                    "  {} = alloca i64, align 8\n  store i64 0, ptr {}, align 8, !tbaa !14\n",
                    tmp_slot, tmp_slot
                ));
                let addr_i = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  store i64 {}, ptr {}, align 8, !tbaa !14\n  {} = ptrtoint ptr {} to i64\n",
                    cur, tmp_slot, addr_i, tmp_slot
                ));
                call_args.push(format!("i64 {}", addr_i));
                if let Some(sn) = sname {
                    temp_writebacks.push((sn, tmp_slot));
                }
            } else {
                call_args.push(format!("i64 {}", self.val_reg(a)));
            }
        }

        let vt_i64 = self.fresh_tmp();
        let vt_ptr = self.fresh_tmp();
        let slot_ptr = self.fresh_tmp();
        let fn_ptr = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = call i64 @__tn_slot_get(i64 {}, i64 1)\n  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds ptr, ptr {}, i64 {}\n  {} = load ptr, ptr {}\n  %mv_{} = call i64 {}({})\n",
            vt_i64, d_val, vt_ptr, vt_i64, slot_ptr, vt_ptr, dm.slot_idx, fn_ptr, slot_ptr,
            dst.0, fn_ptr, call_args.join(", ")
        ));
        if let Some((d_uniq, slot)) = inout_dyn_slot {
            let updated = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = load i64, ptr {}, align 8, !tbaa !14\n  call void @__tn_slot_set_prim(i64 {}, i64 0, i64 {})\n",
                updated, slot, d_uniq, updated
            ));
        }
        if let Some(td) = temp_dyn_drop {
            self.code
                .push_str(&format!("  call void @__tn_rc_dec(i64 {})\n", td));
        }
        for (sname, tmp_slot) in temp_writebacks {
            let updated = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = load i64, ptr {}, align 8, !tbaa !14\n",
                updated, tmp_slot
            ));
            self.store_slot_raw_val(&sname, &updated)?;
        }
        Ok(())
    }

    pub(super) fn emit_push_call(
        &mut self,
        bid: u32,
        ii: usize,
        dst: MirVal,
        xs_val: MirVal,
        elem_val: MirVal,
    ) -> Result<(), String> {
        let flat = match self.types.val_kinds.get(&xs_val).or_else(|| self.types.val_kinds.get(&dst)).cloned() {
            Some(MirValKind::List { flat, .. }) => flat,
            _ => match self.types.val_kinds.get(&elem_val).cloned() {
                Some(MirValKind::Simd {
                    kind,
                    llvm_vec_ty,
                    elem_bytes,
                    flat_tag,
                }) => ListFlatKind::Simd {
                    kind,
                    llvm_vec_ty,
                    elem_bytes,
                    flat_tag,
                },
                Some(MirValKind::Record {
                    name,
                    is_c_struct: false,
                }) if self
                    .env
                    .records
                    .get(&name)
                    .is_some_and(super::types::is_pod_record_layout) =>
                {
                    let fpod = super::types::compute_flat_pod_layout(
                        &self.env.records[&name],
                        self.env.alias_bases,
                    );
                    ListFlatKind::Pod {
                        record_name: name,
                        layout: fpod,
                    }
                }
                Some(MirValKind::Scalar(MirType::Int16)) => ListFlatKind::Scalar2 { is_signed: true },
                Some(MirValKind::Scalar(MirType::UInt16)) => ListFlatKind::Scalar2 { is_signed: false },
                Some(MirValKind::Scalar(MirType::Int32)) => ListFlatKind::Scalar4 { is_signed: true },
                Some(MirValKind::Scalar(MirType::UInt32 | MirType::Float32)) => {
                    ListFlatKind::Scalar4 { is_signed: false }
                }
                Some(k) if k.is_rc() => ListFlatKind::RcPtr,
                _ => ListFlatKind::Prim64,
            },
        };
        let xs = self.emit_acquire_owned(xs_val, ConsumeSite::Inst(bid, ii, 0));
        match flat {
            ListFlatKind::Simd {
                llvm_vec_ty,
                elem_bytes,
                flat_tag,
                ..
            } => {
                let vv = self.load_simd_val_as_vec(elem_val, llvm_vec_ty);
                self.slot_id += 1;
                let vslot = format!("%fpush_{}", self.slot_id);
                self.entry_allocas
                    .push_str(&format!("  {} = alloca {}, align 8\n", vslot, llvm_vec_ty));
                self.code.push_str(&format!(
                    "  store {} {}, ptr {}, align 8\n  %mv_{} = call i64 @__tn_flat_list_push(i64 {}, i64 {}, i64 {}, ptr {})\n",
                    llvm_vec_ty, vv, vslot, dst.0, xs, flat_tag, elem_bytes, vslot
                ));
            }
            ListFlatKind::Scalar2 { .. } => {
                let vv = self.val_reg(elem_val);
                let v16 = self.fresh_tmp();
                self.slot_id += 1;
                let vslot = format!("%fs2push_{}", self.slot_id);
                self.entry_allocas
                    .push_str(&format!("  {} = alloca i16, align 2\n", vslot));
                self.code.push_str(&format!(
                    "  {} = trunc i64 {} to i16\n  store i16 {}, ptr {}, align 2\n  %mv_{} = call i64 @__tn_flat_list_push(i64 {}, i64 20, i64 2, ptr {})\n",
                    v16, vv, v16, vslot, dst.0, xs, vslot
                ));
            }
            ListFlatKind::Scalar4 { .. } => {
                let vv = self.val_reg(elem_val);
                let v32 = self.fresh_tmp();
                self.slot_id += 1;
                let vslot = format!("%fs4push_{}", self.slot_id);
                self.entry_allocas
                    .push_str(&format!("  {} = alloca i32, align 4\n", vslot));
                self.code.push_str(&format!(
                    "  {} = trunc i64 {} to i32\n  store i32 {}, ptr {}, align 4\n  %mv_{} = call i64 @__tn_flat_list_push(i64 {}, i64 19, i64 4, ptr {})\n",
                    v32, vv, v32, vslot, dst.0, xs, vslot
                ));
            }
            ListFlatKind::Pod {
                record_name,
                layout: fpod,
            } => {
                let elem_bytes = fpod.elem_bytes;
                self.slot_id += 1;
                let pslot = format!("%fpodpush_{}", self.slot_id);
                self.entry_allocas.push_str(&format!(
                    "  {} = alloca [{} x i8], align 8\n",
                    pslot, elem_bytes
                ));
                if let Some((rname, fields)) = self.opt.fused_pod_allocs.get(&elem_val).cloned()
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
                    let loop_cache = self
                        .opt
                        .flat_pod_loops
                        .iter()
                        .find(|lp| lp.push_vals.contains(&dst))
                        .and_then(|lp| self.loop_pod_cache_slots.get(&lp.list_local).cloned());
                    if let Some((len_slot, cap_slot, _)) = loop_cache {
                        // Ultra-fast loop-level `(len, cap)` register-cached flat-POD push!
                        let len_v = self.fresh_tmp();
                        let cap_v = self.fresh_tmp();
                        let cok = self.fresh_tmp();
                        let fast_l = self.fresh_lbl("fpod_c_fast");
                        let slow_l = self.fresh_lbl("fpod_c_slow");
                        let sflush_l = self.fresh_lbl("fpod_c_sflush");
                        let scall_l = self.fresh_lbl("fpod_c_scall");
                        let done_l = self.fresh_lbl("fpod_c_done");
                        let obj = self.fresh_tmp();
                        let base = self.fresh_tmp();
                        let elem_off = self.fresh_tmp();
                        let elem_ptr = self.fresh_tmp();
                        let nlen = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = load i64, ptr {}, align 8\n  {} = load i64, ptr {}, align 8\n  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 64\n  {} = mul i64 {}, {}\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                            len_v, len_slot, cap_v, cap_slot, cok, len_v, cap_v, cok, fast_l, slow_l,
                            fast_l, obj, xs, base, obj, elem_off, len_v, elem_bytes, elem_ptr, base, elem_off
                        ));
                        if fpod.has_padding {
                            let elem_align = 1usize << elem_bytes.trailing_zeros().min(3);
                            self.code.push_str(&format!(
                                "  store [{} x i8] zeroinitializer, ptr {}, align {}\n",
                                elem_bytes, elem_ptr, elem_align
                            ));
                        }
                        for (fi, fl) in fpod.fields.iter().enumerate() {
                            self.emit_store_packed_field(&elem_ptr, fl, &fvals[fi], "!16");
                        }
                        let cap_nz = self.fresh_tmp();
                        let fl_obj = self.fresh_tmp();
                        let fl_lp = self.fresh_tmp();
                        let fptr = self.fresh_tmp();
                        let slow_res = self.fresh_tmp();
                        let sobj = self.fresh_tmp();
                        let slp = self.fresh_tmp();
                        let slen = self.fresh_tmp();
                        let scp = self.fresh_tmp();
                        let scap_w = self.fresh_tmp();
                        let scap_b = self.fresh_tmp();
                        let scap_e = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = add nsw i64 {}, 1\n  store i64 {}, ptr {}, align 8\n  br label %{}\n{}:\n  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  store i64 {}, ptr {}, align 8, !tbaa !8\n  br label %{}\n{}:\n  {} = getelementptr inbounds [{} x i8], ptr {}, i64 0, i64 0\n",
                            nlen, len_v, nlen, len_slot, done_l,
                            slow_l, cap_nz, cap_v, cap_nz, sflush_l, scall_l,
                            sflush_l, fl_obj, xs, fl_lp, fl_obj, len_v, fl_lp, scall_l,
                            scall_l, fptr, elem_bytes, pslot
                        ));
                        if fpod.has_padding {
                            self.code.push_str(&format!(
                                "  store [{} x i8] zeroinitializer, ptr {}, align 8\n",
                                elem_bytes, fptr
                            ));
                        }
                        for (fi, fl) in fpod.fields.iter().enumerate() {
                            self.emit_store_packed_field(&fptr, fl, &fvals[fi], "!10");
                        }
                        self.code.push_str(&format!(
                            "  {} = call i64 @taut_flat_pod_list_push(i64 {}, i64 {}, ptr {})\n  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  store i64 {}, ptr {}, align 8\n  {} = getelementptr inbounds i8, ptr {}, i64 24\n  {} = load i64, ptr {}, align 8, !tbaa !12\n  {} = shl i64 {}, 3\n  {} = udiv i64 {}, {}\n  store i64 {}, ptr {}, align 8\n  br label %{}\n{}:\n  %mv_{} = phi i64 [ {}, %{} ], [ {}, %{} ]\n",
                            slow_res, xs, elem_bytes, fptr,
                            sobj, slow_res,
                            slp, sobj, slen, slp, slen, len_slot,
                            scp, sobj, scap_w, scp,
                            scap_b, scap_w,
                            scap_e, scap_b, elem_bytes, scap_e, cap_slot,
                            done_l,
                            done_l, dst.0, xs, fast_l, slow_res, scall_l
                        ));
                        self.cur_lbl = done_l;
                    } else {
                        // Zero-alloc fused flat-POD push (packs fields straight into stack `[elem_bytes x i8]`,
                        // zero temporary heap `TautObj*` record allocation!).
                        let pptr = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = getelementptr inbounds [{} x i8], ptr {}, i64 0, i64 0\n",
                            pptr, elem_bytes, pslot
                        ));
                        if fpod.has_padding {
                            self.code.push_str(&format!(
                                "  store [{} x i8] zeroinitializer, ptr {}, align 8\n",
                                elem_bytes, pptr
                            ));
                        }
                        for (fi, fl) in fpod.fields.iter().enumerate() {
                            self.emit_store_packed_field(&pptr, fl, &fvals[fi], "!10");
                        }
                        self.code.push_str(&format!(
                            "  %mv_{} = call i64 @taut_flat_pod_list_push(i64 {}, i64 {}, ptr {})\n",
                            dst.0, xs, elem_bytes, pptr
                        ));
                    }
                } else {
                    let _ = record_name;
                    let pod_r = self.val_reg(elem_val);
                    let pptr = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = getelementptr inbounds [{} x i8], ptr {}, i64 0, i64 0\n",
                        pptr, elem_bytes, pslot
                    ));
                    self.emit_pack_pod_obj_to_packed_ptr(&pod_r, &pptr, &fpod, "!10");
                    self.code.push_str(&format!(
                        "  %mv_{} = call i64 @__tn_flat_pod_list_push(i64 {}, i64 {}, ptr {})\n",
                        dst.0, xs, elem_bytes, pptr
                    ));
                }
            }
            ListFlatKind::RcPtr => {
                let ev = self.emit_acquire_owned(elem_val, ConsumeSite::Inst(bid, ii, 1));
                self.code.push_str(&format!(
                    "  call void @__tn_rc_set_rc_mask(i64 {}, i64 {})\n  %mv_{} = call i64 @__tn_list_push(i64 {}, i64 {})\n",
                    xs, RC_MASK_ALL as i64, dst.0, xs, ev
                ));
            }
            ListFlatKind::Prim64 => {
                let ev = self.val_reg(elem_val);
                self.code.push_str(&format!(
                    "  %mv_{} = call i64 @__tn_list_push(i64 {}, i64 {})\n",
                    dst.0, xs, ev
                ));
            }
        }
        Ok(())
    }

    pub(super) fn emit_list_filled_call(
        &mut self,
        dst: MirVal,
        count_val: MirVal,
        init_val: MirVal,
    ) -> Result<(), String> {
        // 1. Fixed-size stack `[T; N]` repeat (`[v; 512]`) -> ZERO heap alloc, ZERO `@memset` (`DEF-77`)!
        if let Some(MirValKind::FixedArray(meta)) = self.types.val_kinds.get(&dst).cloned() {
            let (_stka, data_ptr, obj, _elem_ir, _hdr_words) = self.emit_stack_array_alloca(&meta);
            let vr = self.val_reg(init_val);
            let elem_ty = TypeExpr::Named {
                name: meta.elem_ty_name.clone(),
                version: None,
                args: Vec::new(),
                span: Span::default(),
            };
            self.slot_id += 1;
            let islot = format!("%stkarrep_{}", self.slot_id);
            self.entry_allocas
                .push_str(&format!("  {} = alloca i64\n", islot));
            let hdr = self.fresh_lbl("stkarr_hdr");
            let bdy = self.fresh_lbl("stkarr_bdy");
            let end = self.fresh_lbl("stkarr_end");
            self.code.push_str(&format!(
                "  store i64 0, ptr {}\n  br label %{}\n{}:\n",
                islot, hdr, hdr
            ));
            let (stride, _, _, is_elem_composite) =
                types::stack_array_layout(&meta, self.env.records, self.env.layout_engine);
            let cur = self.fresh_tmp();
            let cmp = self.fresh_tmp();
            let boff = self.fresh_tmp();
            let eptr = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = load i64, ptr {}\n  {} = icmp slt i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = mul i64 {}, {}\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                cur, islot, cmp, cur, meta.len, cmp, bdy, end, bdy, boff, cur, stride, eptr, data_ptr, boff
            ));
            if is_elem_composite {
                let si = self.fresh_tmp();
                let sp = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n",
                    si, vr, sp, si
                ));
                self.emit_memcpy_bytes(&eptr, &sp, stride);
            } else {
                self.emit_c_mem_store_ptr(&eptr, 0, &vr, &elem_ty, false);
            }
            let nxt = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = add i64 {}, 1\n  store i64 {}, ptr {}\n  br label %{}\n{}:\n  %mv_{} = add i64 {}, 0\n",
                nxt, cur, nxt, islot, hdr, end, dst.0, obj
            ));
            self.cur_lbl = end;
            return Ok(());
        }

        let count_r = self.val_reg(count_val);
        let flat = match self.types.val_kinds.get(&dst).cloned() {
            Some(MirValKind::List { flat, .. }) => flat,
            _ => match self.types.val_kinds.get(&init_val).cloned() {
                Some(MirValKind::Simd {
                    kind,
                    llvm_vec_ty,
                    elem_bytes,
                    flat_tag,
                }) => ListFlatKind::Simd {
                    kind,
                    llvm_vec_ty,
                    elem_bytes,
                    flat_tag,
                },
                Some(MirValKind::Record {
                    name,
                    is_c_struct: false,
                }) if self
                    .env
                    .records
                    .get(&name)
                    .is_some_and(super::types::is_pod_record_layout) =>
                {
                    let fpod = super::types::compute_flat_pod_layout(
                        &self.env.records[&name],
                        self.env.alias_bases,
                    );
                    ListFlatKind::Pod {
                        record_name: name,
                        layout: fpod,
                    }
                }
                Some(MirValKind::Scalar(MirType::Int16)) => ListFlatKind::Scalar2 { is_signed: true },
                Some(MirValKind::Scalar(MirType::UInt16)) => ListFlatKind::Scalar2 { is_signed: false },
                Some(MirValKind::Scalar(MirType::Int32)) => ListFlatKind::Scalar4 { is_signed: true },
                Some(MirValKind::Scalar(MirType::UInt32 | MirType::Float32)) => {
                    ListFlatKind::Scalar4 { is_signed: false }
                }
                Some(k) if k.is_rc() => ListFlatKind::RcPtr,
                _ => ListFlatKind::Prim64,
            },
        };
        match flat {
            ListFlatKind::Simd {
                llvm_vec_ty,
                elem_bytes,
                ..
            } => {
                let vv = self.load_simd_val_as_vec(init_val, llvm_vec_ty);
                self.slot_id += 1;
                let islot = format!("%ffill_{}", self.slot_id);
                self.entry_allocas
                    .push_str(&format!("  {} = alloca {}, align 8\n", islot, llvm_vec_ty));
                self.code.push_str(&format!(
                    "  store {} {}, ptr {}, align 8\n  %mv_{} = call i64 @taut_flat_list_filled(i64 {}, i64 {}, ptr {})\n",
                    llvm_vec_ty, vv, islot, dst.0, count_r, elem_bytes, islot
                ));
            }
            ListFlatKind::Scalar2 { .. } => {
                let vv = self.val_reg(init_val);
                let v16 = self.fresh_tmp();
                self.slot_id += 1;
                let islot = format!("%fs2fill_{}", self.slot_id);
                self.entry_allocas
                    .push_str(&format!("  {} = alloca i16, align 2\n", islot));
                self.code.push_str(&format!(
                    "  {} = trunc i64 {} to i16\n  store i16 {}, ptr {}, align 2\n  %mv_{} = call i64 @taut_flat_list_filled(i64 {}, i64 2, ptr {})\n",
                    v16, vv, v16, islot, dst.0, count_r, islot
                ));
            }
            ListFlatKind::Scalar4 { .. } => {
                let vv = self.val_reg(init_val);
                let v32 = self.fresh_tmp();
                self.slot_id += 1;
                let islot = format!("%fs4fill_{}", self.slot_id);
                self.entry_allocas
                    .push_str(&format!("  {} = alloca i32, align 4\n", islot));
                self.code.push_str(&format!(
                    "  {} = trunc i64 {} to i32\n  store i32 {}, ptr {}, align 4\n  %mv_{} = call i64 @taut_flat_list_filled(i64 {}, i64 4, ptr {})\n",
                    v32, vv, v32, islot, dst.0, count_r, islot
                ));
            }
            ListFlatKind::Pod { layout: fpod, .. } => {
                let elem_bytes = fpod.elem_bytes;
                let pod_r = self.val_reg(init_val);
                self.slot_id += 1;
                let pslot = format!("%fpodfill_{}", self.slot_id);
                self.entry_allocas.push_str(&format!(
                    "  {} = alloca [{} x i8], align 8\n",
                    pslot, elem_bytes
                ));
                let pptr = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = getelementptr inbounds [{} x i8], ptr {}, i64 0, i64 0\n",
                    pptr, elem_bytes, pslot
                ));
                self.emit_pack_pod_obj_to_packed_ptr(&pod_r, &pptr, &fpod, "!10");
                self.code.push_str(&format!(
                    "  %mv_{} = call i64 @taut_flat_pod_list_filled(i64 {}, i64 {}, ptr {})\n",
                    dst.0, count_r, elem_bytes, pptr
                ));
            }
            ListFlatKind::RcPtr | ListFlatKind::Prim64 => {
                let is_rc_flag = if matches!(flat, ListFlatKind::RcPtr) { 1 } else { 0 };
                let init_r = self.val_reg(init_val);
                self.code.push_str(&format!(
                    "  %mv_{} = call i64 @taut_list_filled(i64 {}, i64 {}, i64 {})\n",
                    dst.0, count_r, init_r, is_rc_flag
                ));
            }
        }
        // Emit LLVM `@llvm.assume` length facts for loop vectorization & BCE!
        let lf_pos = self.fresh_tmp();
        let lf_exp = self.fresh_tmp();
        let lf_nz = self.fresh_tmp();
        let lf_obj = self.fresh_tmp();
        let lf_lp = self.fresh_tmp();
        let lf_len = self.fresh_tmp();
        let lf_eq = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = icmp sgt i64 {}, 0\n  {} = select i1 {}, i64 {}, i64 0\n  {} = icmp ne i64 %mv_{}, 0\n  call void @llvm.assume(i1 {})\n  {} = inttoptr i64 %mv_{} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  {} = icmp eq i64 {}, {}\n  call void @llvm.assume(i1 {})\n",
            lf_pos, count_r, lf_exp, lf_pos, count_r, lf_nz, dst.0, lf_nz,
            lf_obj, dst.0, lf_lp, lf_obj, lf_len, lf_lp, lf_eq, lf_len, lf_exp, lf_eq
        ));
        Ok(())
    }

    pub(super) fn emit_extern_c_call_mir(
        &mut self,
        dst: MirVal,
        ef: &ExternFnDecl,
        args: &[MirVal],
    ) -> Result<(), String> {
        let mut c_args = Vec::with_capacity(args.len() + 2);
        let ret_struct = ef
            .ret_ty
            .as_ref()
            .and_then(|rt| c_struct_layout_of_ty(rt, self.env.alias_bases, self.env.records))
            .map(|lay| {
                let mode = classify_c_struct_abi(
                    self.env.c_abi_arch,
                    &lay,
                    self.env.alias_bases,
                    self.env.records,
                );
                (lay, mode)
            });

        let mut sret_slot: Option<(String, usize)> = None;
        if let Some((lay, CAbiStructMode::Indirect { size, align, .. })) = &ret_struct {
            self.slot_id += 1;
            let sret_p = format!("%csret_{}", self.slot_id);
            self.entry_allocas.push_str(&format!(
                "  {} = alloca [{} x i8], align {}\n",
                sret_p, size, align
            ));
            c_args.push(format!("ptr sret([{} x i8]) align {} {}", size, align, sret_p));
            sret_slot = Some((sret_p, lay.size));
        }

        let mc = self.env.c_abi_arch.memcpy_intrinsic();
        let sz_ty = self.env.c_abi_arch.size_t_ty();
        for (i, &a) in args.iter().enumerate() {
            let raw = self.val_reg(a);
            if let Some(p) = ef.params.get(i)
                && let Some(lay) =
                    c_struct_layout_of_ty(&p.ty, self.env.alias_bases, self.env.records)
            {
                let mode = classify_c_struct_abi(
                    self.env.c_abi_arch,
                    &lay,
                    self.env.alias_bases,
                    self.env.records,
                );
                let dpi = self.fresh_tmp();
                let dp = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = call i64 @taut_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n",
                    dpi, raw, dp, dpi
                ));
                match mode {
                    CAbiStructMode::Direct {
                        llvm_ty,
                        slot_bytes,
                    } => {
                        let alloc_sz = slot_bytes.max(lay.size).max(8);
                        self.slot_id += 1;
                        let tmp = format!("%carg_s_{}", self.slot_id);
                        self.entry_allocas.push_str(&format!(
                            "  {} = alloca [{} x i8], align {}\n",
                            tmp,
                            alloc_sz,
                            lay.align.max(8)
                        ));
                        let val = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  store [{} x i8] zeroinitializer, ptr {}\n  call void @{}(ptr {}, ptr {}, {} {}, i1 false)\n  {} = load {}, ptr {}\n",
                            alloc_sz, tmp, mc, tmp, dp, sz_ty, lay.size, val, llvm_ty, tmp
                        ));
                        c_args.push(format!("{} {}", llvm_ty, val));
                    }
                    CAbiStructMode::Pair { eb0, eb1 } => {
                        self.slot_id += 1;
                        let tmp = format!("%carg_p_{}", self.slot_id);
                        self.entry_allocas.push_str(&format!(
                            "  {} = alloca [16 x i8], align {}\n",
                            tmp,
                            lay.align.max(8)
                        ));
                        let v0 = self.fresh_tmp();
                        let p1 = self.fresh_tmp();
                        let v1 = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  store [16 x i8] zeroinitializer, ptr {}\n  call void @{}(ptr {}, ptr {}, {} {}, i1 false)\n  {} = load {}, ptr {}\n  {} = getelementptr i8, ptr {}, i64 8\n  {} = load {}, ptr {}\n",
                            tmp, mc, tmp, dp, sz_ty, lay.size, v0, eb0, tmp, p1, tmp, v1, eb1, p1
                        ));
                        c_args.push(format!("{} {}", eb0, v0));
                        c_args.push(format!("{} {}", eb1, v1));
                    }
                    CAbiStructMode::Indirect {
                        size,
                        align,
                        use_byval,
                    } => {
                        self.slot_id += 1;
                        let tmp = format!("%carg_b_{}", self.slot_id);
                        self.entry_allocas.push_str(&format!(
                            "  {} = alloca [{} x i8], align {}\n",
                            tmp, size, align
                        ));
                        self.code.push_str(&format!(
                            "  call void @{}(ptr {}, ptr {}, {} {}, i1 false)\n",
                            mc, tmp, dp, sz_ty, lay.size
                        ));
                        if use_byval {
                            c_args.push(format!("ptr byval([{} x i8]) align {} {}", size, align, tmp));
                        } else {
                            c_args.push(format!("ptr {}", tmp));
                        }
                    }
                }
                continue;
            }
            let cty = if let Some(p) = ef.params.get(i) {
                llvm_c_abi_type_for_arch(&p.ty, self.env.alias_bases, self.env.c_abi_arch)
            } else {
                // Variadic default argument promotions inferred purely from `MirValKind`!
                match self.types.val_kinds.get(&a) {
                    Some(MirValKind::Scalar(MirType::Float | MirType::Float32)) => "double",
                    Some(MirValKind::Scalar(
                        MirType::Int8
                        | MirType::UInt8
                        | MirType::Int16
                        | MirType::UInt16
                        | MirType::Int32
                        | MirType::UInt32
                        | MirType::Bool,
                    )) => "i32",
                    _ if self.types.val_type_strs.get(&a).is_some_and(|n| {
                        n == "CStr" || n.starts_with("Ptr[") || n.starts_with("MutPtr[")
                    }) =>
                    {
                        "ptr"
                    }
                    _ => "i64",
                }
            };
            let cv = match cty {
                "i8" | "i16" | "i32" => {
                    let t = self.fresh_tmp();
                    self.code
                        .push_str(&format!("  {} = trunc i64 {} to {}\n", t, raw, cty));
                    t
                }
                "i1" => {
                    let t = self.fresh_tmp();
                    self.code
                        .push_str(&format!("  {} = icmp ne i64 {}, 0\n", t, raw));
                    t
                }
                "float" => {
                    let t = self.fresh_tmp();
                    let f = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = trunc i64 {} to i32\n  {} = bitcast i32 {} to float\n",
                        t, raw, f, t
                    ));
                    f
                }
                "double" => {
                    if matches!(
                        self.types.val_kinds.get(&a),
                        Some(MirValKind::Scalar(MirType::Float32))
                    ) {
                        let t = self.fresh_tmp();
                        let f = self.fresh_tmp();
                        let d = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = trunc i64 {} to i32\n  {} = bitcast i32 {} to float\n  {} = fpext float {} to double\n",
                            t, raw, f, t, d, f
                        ));
                        d
                    } else {
                        let d = self.fresh_tmp();
                        self.code
                            .push_str(&format!("  {} = bitcast i64 {} to double\n", d, raw));
                        d
                    }
                }
                "ptr" => {
                    let p = self.fresh_tmp();
                    self.code
                        .push_str(&format!("  {} = inttoptr i64 {} to ptr\n", p, raw));
                    p
                }
                _ => raw,
            };
            c_args.push(format!("{} {}", cty, cv));
        }

        let (ret_llvm, decl_ptypes) = llvm_c_decl_sig(
            &ef.params,
            ef.ret_ty.as_ref(),
            ef.is_variadic,
            self.env.c_abi_arch,
            self.env.alias_bases,
            self.env.records,
        );
        let sig_str = if ef.is_variadic {
            format!("{} ({})", ret_llvm, decl_ptypes.join(", "))
        } else {
            ret_llvm.clone()
        };
        let c_sym = ef.link_symbol();
        let out = if let Some((lay, mode)) = ret_struct {
            let dst_dpi = self.fresh_tmp();
            let dst_dp = self.fresh_tmp();
            match mode {
                CAbiStructMode::Direct {
                    llvm_ty,
                    slot_bytes,
                } => {
                    let rv = self.fresh_tmp();
                    self.slot_id += 1;
                    let tmp = format!("%cret_s_{}", self.slot_id);
                    let alloc_sz = slot_bytes.max(lay.size).max(8);
                    self.entry_allocas.push_str(&format!(
                        "  {} = alloca [{} x i8], align {}\n",
                        tmp,
                        alloc_sz,
                        lay.align.max(8)
                    ));
                    self.code.push_str(&format!(
                        "  {} = call {} @{}({})\n  store {} {}, ptr {}\n",
                        rv,
                        sig_str,
                        c_sym,
                        c_args.join(", "),
                        llvm_ty,
                        rv,
                        tmp
                    ));
                    let res_obj = self.emit_cstruct_alloc(lay.size, lay.align);
                    self.code.push_str(&format!(
                        "  {} = call i64 @taut_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n  call void @{}(ptr {}, ptr {}, {} {}, i1 false)\n",
                        dst_dpi, res_obj, dst_dp, dst_dpi, mc, dst_dp, tmp, sz_ty, lay.size
                    ));
                    res_obj
                }
                CAbiStructMode::Pair { eb0, eb1 } => {
                    let rv = self.fresh_tmp();
                    let r0 = self.fresh_tmp();
                    let r1 = self.fresh_tmp();
                    let p1 = self.fresh_tmp();
                    self.slot_id += 1;
                    let tmp = format!("%cret_p_{}", self.slot_id);
                    self.entry_allocas.push_str(&format!(
                        "  {} = alloca [16 x i8], align {}\n",
                        tmp,
                        lay.align.max(8)
                    ));
                    self.code.push_str(&format!(
                        "  {} = call {} @{}({})\n  {} = extractvalue {{ {}, {} }} {}, 0\n  {} = extractvalue {{ {}, {} }} {}, 1\n  store {} {}, ptr {}\n  {} = getelementptr i8, ptr {}, i64 8\n  store {} {}, ptr {}\n",
                        rv, sig_str, c_sym, c_args.join(", "),
                        r0, eb0, eb1, rv, r1, eb0, eb1, rv,
                        eb0, r0, tmp, p1, tmp, eb1, r1, p1
                    ));
                    let res_obj = self.emit_cstruct_alloc(lay.size, lay.align);
                    self.code.push_str(&format!(
                        "  {} = call i64 @taut_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n  call void @{}(ptr {}, ptr {}, {} {}, i1 false)\n",
                        dst_dpi, res_obj, dst_dp, dst_dpi, mc, dst_dp, tmp, sz_ty, lay.size
                    ));
                    res_obj
                }
                CAbiStructMode::Indirect { .. } => {
                    let (sret_p, copy_sz) = sret_slot.unwrap();
                    self.code.push_str(&format!(
                        "  call {} @{}({})\n",
                        sig_str,
                        c_sym,
                        c_args.join(", ")
                    ));
                    let res_obj = self.emit_cstruct_alloc(copy_sz, lay.align);
                    self.code.push_str(&format!(
                        "  {} = call i64 @taut_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n  call void @{}(ptr {}, ptr {}, {} {}, i1 false)\n",
                        dst_dpi, res_obj, dst_dp, dst_dpi, mc, dst_dp, sret_p, sz_ty, copy_sz
                    ));
                    res_obj
                }
            }
        } else if ret_llvm == "void" {
            self.code.push_str(&format!(
                "  call {} @{}({})\n",
                sig_str,
                c_sym,
                c_args.join(", ")
            ));
            "0".to_string()
        } else {
            let rv = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = call {} @{}({})\n",
                rv,
                sig_str,
                c_sym,
                c_args.join(", ")
            ));
            let unsigned = ef
                .ret_ty
                .as_ref()
                .is_some_and(|t| is_unsigned_c_int_ty(t, self.env.alias_bases));
            match ret_llvm.as_str() {
                "i8" | "i16" | "i32" => {
                    let ext = if unsigned { "zext" } else { "sext" };
                    let o = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = {} {} {} to i64\n",
                        o, ext, ret_llvm, rv
                    ));
                    o
                }
                "i1" => {
                    let o = self.fresh_tmp();
                    self.code
                        .push_str(&format!("  {} = zext i1 {} to i64\n", o, rv));
                    o
                }
                "float" => {
                    let b = self.fresh_tmp();
                    let o = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = bitcast float {} to i32\n  {} = zext i32 {} to i64\n",
                        b, rv, o, b
                    ));
                    o
                }
                "double" => {
                    let o = self.fresh_tmp();
                    self.code
                        .push_str(&format!("  {} = bitcast double {} to i64\n", o, rv));
                    o
                }
                "ptr" => {
                    let o = self.fresh_tmp();
                    self.code
                        .push_str(&format!("  {} = ptrtoint ptr {} to i64\n", o, rv));
                    o
                }
                _ => rv,
            }
        };
        self.code
            .push_str(&format!("  %mv_{} = add i64 {}, 0\n", dst.0, out));
        Ok(())
    }

    pub(super) fn emit_wrapping_or_sat_binop(
        &mut self,
        dst: MirVal,
        op: &str,
        lhs: MirVal,
        rhs: MirVal,
    ) {
        let a = self.val_reg(lhs);
        let b = self.val_reg(rhs);
        let (bits, signed) = self
            .mfn
            .val_int_widths
            .get(&dst)
            .or_else(|| self.mfn.val_int_widths.get(&lhs))
            .copied()
            .unwrap_or((64, true));
        if matches!(op, "wrapping_add" | "wrapping_sub" | "wrapping_mul") {
            let iop = match op {
                "wrapping_add" => "add",
                "wrapping_sub" => "sub",
                _ => "mul",
            };
            if bits < 64 {
                let r = self.fresh_tmp();
                let tr = self.fresh_tmp();
                let ext = if signed { "sext" } else { "zext" };
                self.code.push_str(&format!(
                    "  {} = {} i64 {}, {}\n  {} = trunc i64 {} to i{}\n  %mv_{} = {} i{} {} to i64\n",
                    r, iop, a, b, tr, r, bits, dst.0, ext, bits, tr
                ));
            } else {
                self.code
                    .push_str(&format!("  %mv_{} = {} i64 {}, {}\n", dst.0, iop, a, b));
            }
            return;
        }
        if op == "saturating_mul" {
            let (lo, hi): (i64, i64) = match (bits, signed) {
                (8, true) => (-128, 127),
                (8, false) => (0, 255),
                (16, true) => (-32768, 32767),
                (16, false) => (0, 65535),
                (32, true) => (i32::MIN as i64, i32::MAX as i64),
                (32, false) => (0, u32::MAX as i64),
                (_, false) => (0, -1i64),
                _ => (i64::MIN, i64::MAX),
            };
            if bits == 64 {
                let intr = if signed {
                    "@llvm.smul.with.overflow.i64"
                } else {
                    "@llvm.umul.with.overflow.i64"
                };
                let tup = self.fresh_tmp();
                let prod = self.fresh_tmp();
                let ov = self.fresh_tmp();
                if signed {
                    let xr = self.fresh_tmp();
                    let neg = self.fresh_tmp();
                    let sat = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call {{ i64, i1 }} {}(i64 {}, i64 {})\n  {} = extractvalue {{ i64, i1 }} {}, 0\n  {} = extractvalue {{ i64, i1 }} {}, 1\n  {} = xor i64 {}, {}\n  {} = icmp slt i64 {}, 0\n  {} = select i1 {}, i64 {}, i64 {}\n  %mv_{} = select i1 {}, i64 {}, i64 {}\n",
                        tup, intr, a, b, prod, tup, ov, tup, xr, a, b, neg, xr, sat, neg, lo, hi, dst.0, ov, sat, prod
                    ));
                } else {
                    self.code.push_str(&format!(
                        "  {} = call {{ i64, i1 }} {}(i64 {}, i64 {})\n  {} = extractvalue {{ i64, i1 }} {}, 0\n  {} = extractvalue {{ i64, i1 }} {}, 1\n  %mv_{} = select i1 {}, i64 -1, i64 {}\n",
                        tup, intr, a, b, prod, tup, ov, tup, dst.0, ov, prod
                    ));
                }
            } else {
                let prod = self.fresh_tmp();
                let lt = self.fresh_tmp();
                let c1 = self.fresh_tmp();
                let gt = self.fresh_tmp();
                let (lp, gp) = if signed { ("slt", "sgt") } else { ("ult", "ugt") };
                self.code.push_str(&format!(
                    "  {} = mul i64 {}, {}\n  {} = icmp {} i64 {}, {}\n  {} = select i1 {}, i64 {}, i64 {}\n  {} = icmp {} i64 {}, {}\n  %mv_{} = select i1 {}, i64 {}, i64 {}\n",
                    prod, a, b, lt, lp, prod, lo, c1, lt, lo, prod, gt, gp, c1, hi, dst.0, gt, hi, c1
                ));
            }
            return;
        }
        let ity = match bits {
            8 => "i8",
            16 => "i16",
            32 => "i32",
            _ => "i64",
        };
        let prefix = match (op, signed) {
            ("saturating_add", true) => "sadd",
            ("saturating_add", false) => "uadd",
            (_, true) => "ssub",
            (_, false) => "usub",
        };
        if bits == 64 {
            self.code.push_str(&format!(
                "  %mv_{} = call i64 @llvm.{}.sat.i64(i64 {}, i64 {})\n",
                dst.0, prefix, a, b
            ));
        } else {
            let ta = self.fresh_tmp();
            let tb = self.fresh_tmp();
            let sv = self.fresh_tmp();
            let ext = if signed { "sext" } else { "zext" };
            self.code.push_str(&format!(
                "  {} = trunc i64 {} to {}\n  {} = trunc i64 {} to {}\n  {} = call {} @llvm.{}.sat.{}({} {}, {} {})\n  %mv_{} = {} {} {} to i64\n",
                ta, a, ity, tb, b, ity, sv, ity, prefix, ity, ity, ta, ity, tb, dst.0, ext, ity, sv
            ));
        }
    }

    pub(super) fn emit_f16_or_bf16_to_f32(&mut self, vr: &str, is_f16: bool) -> String {
        if is_f16 {
            let t = self.fresh_tmp();
            let h = self.fresh_tmp();
            let f = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = trunc i64 {} to i16\n  {} = bitcast i16 {} to half\n  {} = fpext half {} to float\n",
                t, vr, h, t, f, h
            ));
            f
        } else {
            let t = self.fresh_tmp();
            let z = self.fresh_tmp();
            let s = self.fresh_tmp();
            let f = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = trunc i64 {} to i16\n  {} = zext i16 {} to i32\n  {} = shl i32 {}, 16\n  {} = bitcast i32 {} to float\n",
                t, vr, z, t, s, z, f, s
            ));
            f
        }
    }

    pub(super) fn emit_f32_to_f16_or_bf16(&mut self, fv: &str, is_f16: bool, dst_reg: &str) {
        if is_f16 {
            let h = self.fresh_tmp();
            let b = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = fptrunc float {} to half\n  {} = bitcast half {} to i16\n  {} = zext i16 {} to i64\n",
                h, fv, b, h, dst_reg, b
            ));
        } else {
            let b = self.fresh_tmp();
            let hi = self.fresh_tmp();
            let lsb = self.fresh_tmp();
            let bias = self.fresh_tmp();
            let rnd = self.fresh_tmp();
            let sh = self.fresh_tmp();
            let m = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = bitcast float {} to i32\n  {} = lshr i32 {}, 16\n  {} = and i32 {}, 1\n  {} = add i32 {}, 32767\n  {} = add i32 {}, {}\n  {} = lshr i32 {}, 16\n  {} = and i32 {}, 65535\n  {} = zext i32 {} to i64\n",
                b, fv, hi, b, lsb, hi, bias, lsb, rnd, b, bias, sh, rnd, m, sh, dst_reg, m
            ));
        }
    }

    pub(super) fn emit_val_as_f32(&mut self, v: MirVal, vr: &str) -> String {
        if let Some(is_f16) = self.types.val_f16_or_bf16(v, self.env.alias_bases) {
            return self.emit_f16_or_bf16_to_f32(vr, is_f16);
        }
        match self.types.val_kinds.get(&v) {
            Some(MirValKind::Scalar(MirType::Float32)) => {
                let t = self.fresh_tmp();
                let f = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = trunc i64 {} to i32\n  {} = bitcast i32 {} to float\n",
                    t, vr, f, t
                ));
                f
            }
            Some(MirValKind::Scalar(MirType::Float)) => {
                let d = self.fresh_tmp();
                let f = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = bitcast i64 {} to double\n  {} = fptrunc double {} to float\n",
                    d, vr, f, d
                ));
                f
            }
            Some(MirValKind::Scalar(MirType::UInt64)) => {
                let f = self.fresh_tmp();
                self.code
                    .push_str(&format!("  {} = uitofp i64 {} to float\n", f, vr));
                f
            }
            _ => {
                let f = self.fresh_tmp();
                self.code
                    .push_str(&format!("  {} = sitofp i64 {} to float\n", f, vr));
                f
            }
        }
    }

    pub(super) fn emit_rodata_array_load(
        &mut self,
        spec: &taut_syntax::ast_helpers::RodataArraySpec,
        idx_ir: &str,
    ) -> String {
        let gsym = format!("@__taut_rodata_arr_{}", spec.sanitized_symbol());
        let (ety, align) = match spec.elem_bytes {
            1 => ("i8", 1),
            2 => ("i16", 2),
            4 => ("i32", 4),
            _ => ("i64", 8),
        };
        let ep = self.fresh_tmp();
        let raw = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = getelementptr inbounds [{} x {}], ptr {}, i64 0, i64 {}\n  {} = load {}, ptr {}, align {}\n",
            ep, spec.len, ety, gsym, idx_ir, raw, ety, ep, align
        ));
        if spec.is_float && spec.elem_bytes == 4 {
            let f32v = self.fresh_tmp();
            let f64v = self.fresh_tmp();
            let out = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = bitcast i32 {} to float\n  {} = fpext float {} to double\n  {} = bitcast double {} to i64\n",
                f32v, raw, f64v, f32v, out, f64v
            ));
            return out;
        }
        if spec.elem_bytes < 8 {
            let out = self.fresh_tmp();
            let ext = if spec.signed { "sext" } else { "zext" };
            self.code
                .push_str(&format!("  {} = {} {} {} to i64\n", out, ext, ety, raw));
            out
        } else {
            raw
        }
    }

    pub(super) fn pointee_type_expr_of(&self, ptr_val: MirVal) -> TypeExpr {
        if let Some(tn) = self.types.val_type_strs.get(&ptr_val) {
            if let Some(inner) = tn
                .strip_prefix("Ptr[")
                .or_else(|| tn.strip_prefix("MutPtr["))
                .and_then(|s| s.strip_suffix(']'))
            {
                return named_ty(inner.trim());
            }
            if tn == "CStr" {
                return named_ty("UInt8");
            }
        }
        named_ty("Int64")
    }

    pub(super) fn load_slot_current_val(&mut self, sname: &str) -> Result<String, String> {
        let slot = self
            .local_slots
            .get(sname)
            .cloned()
            .ok_or_else(|| format!("missing slot `{}`", sname))?;
        let res = self.fresh_tmp();
        if matches!(
            self.rc.slot_ownership.get(sname),
            Some(SlotOwnership::InoutParam { .. })
        ) {
            let ai = self.fresh_tmp();
            let ap = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n  {} = load i64, ptr {}, align 8, !tbaa !14\n",
                ai, slot, ap, ai, res, ap
            ));
        } else {
            self.code
                .push_str(&format!("  {} = load i64, ptr {}\n", res, slot));
        }
        Ok(res)
    }

    pub(super) fn store_slot_raw_val(&mut self, sname: &str, new_reg: &str) -> Result<(), String> {
        let slot = self
            .local_slots
            .get(sname)
            .cloned()
            .ok_or_else(|| format!("missing slot `{}`", sname))?;
        if matches!(
            self.rc.slot_ownership.get(sname),
            Some(SlotOwnership::InoutParam { .. })
        ) {
            let ai = self.fresh_tmp();
            let ap = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n  store i64 {}, ptr {}, align 8, !tbaa !14\n",
                ai, slot, ap, ai, new_reg, ap
            ));
        } else {
            self.code
                .push_str(&format!("  store i64 {}, ptr {}\n", new_reg, slot));
        }
        Ok(())
    }
}
