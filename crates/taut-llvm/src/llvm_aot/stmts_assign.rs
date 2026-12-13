use super::*;

impl<'a> LlvmFnGen<'a> {
    pub(super) fn lower_assign_stmt(
        &mut self,
        stmt_id: &NodeId,
        target: &Expr,
        op: &AssignOp,
        value: &Expr,
        assign_span: &Span,
    ) -> Result<(), String> {
        match &target.kind {
                    ExprKind::Ident(name) => {
                        let consuming_push = *op == AssignOp::Set
                            && matches!(
                                &value.kind,
                                ExprKind::Call { callee, args }
                                if matches!(&callee.kind, ExprKind::Ident(f) if f == "push")
                                    && args.len() == 2
                                    && args.first().is_some_and(|a| matches!(&a.value.kind, ExprKind::Ident(s) if s == name))
                                    && expr_safe_for_consuming_in_place(&args[1].value, name)
                            );
                        let consuming_pop = *op == AssignOp::Set
                            && matches!(
                                &value.kind,
                                ExprKind::Call { callee, args }
                                if matches!(&callee.kind, ExprKind::Ident(f) if f == "list_pop_shrink")
                                    && args.len() == 1
                                    && args.first().is_some_and(|a| matches!(&a.value.kind, ExprKind::Ident(s) if s == name))
                            );
                        let consuming_cow = *op == AssignOp::Set
                            && matches!(
                                &value.kind,
                                ExprKind::Call { callee, args }
                                if matches!(&callee.kind, ExprKind::Ident(f) if is_consuming_cow_builtin(f))
                                    && !args.is_empty()
                                    && args.first().is_some_and(|a| matches!(&a.value.kind, ExprKind::Ident(s) if s == name))
                                    && args[1..].iter().all(|a| expr_safe_for_consuming_in_place(&a.value, name))
                            );
                        let consuming_in_place = consuming_push || consuming_pop || consuming_cow;
                        let target_ty = self.var_types.get(name).cloned().or_else(|| {
                            self.static_globals.get(name).map(|(_, ty, _, _)| ty.clone())
                        });
                        if *op == AssignOp::Set
                            && let Some((stka, elem_ir, arr_count, stride, hdr_words)) =
                                self.stack_array_allocas.get(name).cloned()
                            && let Some(tty) = target_ty.as_ref()
                            && let Some((elem_ty, alen, _, false)) = self.array_layout(tty)
                        {
                            let agg_ty = format!("{{ [{} x i64], [{} x {}] }}", hdr_words, arr_count, elem_ir);
                            let dp = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = getelementptr inbounds {}, ptr {}, i64 0, i32 1, i64 0\n",
                                dp, agg_ty, stka
                            ));
                            self.emit_init_fixed_array_into_ptr(&dp, value, &elem_ty, alen, stride)?;
                            return Ok(());
                        }
                        if *op == AssignOp::Set
                            && self.inout_vars.contains(name)
                            && let Some(tty) = target_ty.as_ref()
                            && let Some((elem_ty, alen, stride, false)) = self.array_layout(tty)
                        {
                            let cur_arr = self.load_ident_val(name)?;
                            let uniq_arr = self.emit_ensure_unique_cstruct_or_stack(&cur_arr);
                            let vslot = self.var_ptrs[name].clone();
                            let ai = self.fresh_tmp();
                            let ap = self.fresh_tmp();
                            let di = self.fresh_tmp();
                            let dp = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n  store i64 {}, ptr {}, align 8, !tbaa !14\n  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n",
                                ai, vslot, ap, ai, uniq_arr, ap, di, uniq_arr, dp, di
                            ));
                            self.emit_init_fixed_array_into_ptr(&dp, value, &elem_ty, alen, stride)?;
                            return Ok(());
                        }
                        let is_inout = self.inout_vars.contains(name);
                        let target_is_rc = self.owned_rc_vars.contains(name);
                        let inout_is_rc = is_inout
                            && target_ty.as_ref().is_some_and(|t| self.type_is_rc(t));
                        let rhs = if consuming_push {
                            let ExprKind::Call { args, .. } = &value.kind else {
                                unreachable!()
                            };
                            if let Some((vec_ty, elem_bytes, _)) = target_ty
                                .as_ref()
                                .and_then(|t| self.flat_simd_list_info(t))
                                .or_else(|| self.simd_elem_info(&self.infer_expr_type(&args[1].value)))
                            {
                                let xs_val = self.load_ident_val(name)?;
                                let mut temps = Vec::new();
                                let vv = self.lower_simd_vec_reg(&args[1].value, vec_ty, elem_bytes, &mut temps)?;
                                self.slot_id += 1;
                                let vslot = format!("%fpush_{}", self.slot_id);
                                self.entry_allocas
                                    .push_str(&format!("  {} = alloca {}, align 8\n", vslot, vec_ty));
                                let res = self.fresh_tmp();
                                let tag = if elem_bytes == 16 { 17 } else { 18 };
                                self.code.push_str(&format!(
                                    "  store {} {}, ptr {}, align 8\n  {} = call i64 @__tn_flat_list_push(i64 {}, i64 {}, i64 {}, ptr {})\n",
                                    vec_ty, vv, vslot, res, xs_val, tag, elem_bytes, vslot
                                ));
                                self.flush_temps(&temps);
                                res
                            } else if target_ty
                                .as_ref()
                                .and_then(|t| self.flat_scalar2_list_info(t))
                                .or_else(|| self.scalar2_elem_info(&self.infer_expr_type(&args[1].value)))
                                .is_some()
                            {
                                let elem_ty = target_ty.as_ref().and_then(|t| self.list_elem_ty(t));
                                let xs_val = self.load_ident_val(name)?;
                                let mut temps = Vec::new();
                                let vv = self.lower_expr_borrowed_expected(&args[1].value, elem_ty.as_ref(), &mut temps)?;
                                let v16 = self.fresh_tmp();
                                self.slot_id += 1;
                                let vslot = format!("%fs2push_{}", self.slot_id);
                                self.entry_allocas.push_str(&format!("  {} = alloca i16, align 2\n", vslot));
                                let res = self.fresh_tmp();
                                self.code.push_str(&format!(
                                    "  {} = trunc i64 {} to i16\n  store i16 {}, ptr {}, align 2\n  {} = call i64 @__tn_flat_list_push(i64 {}, i64 20, i64 2, ptr {})\n",
                                    v16, vv, v16, vslot, res, xs_val, vslot
                                ));
                                self.flush_temps(&temps);
                                res
                            } else if target_ty
                                .as_ref()
                                .and_then(|t| self.flat_scalar4_list_info(t))
                                .or_else(|| self.scalar4_elem_info(&self.infer_expr_type(&args[1].value)))
                                .is_some()
                            {
                                let elem_ty = target_ty.as_ref().and_then(|t| self.list_elem_ty(t));
                                let xs_val = self.load_ident_val(name)?;
                                let mut temps = Vec::new();
                                let vv = self.lower_expr_borrowed_expected(&args[1].value, elem_ty.as_ref(), &mut temps)?;
                                let v32 = self.fresh_tmp();
                                self.slot_id += 1;
                                let vslot = format!("%fs4push_{}", self.slot_id);
                                self.entry_allocas.push_str(&format!("  {} = alloca i32, align 4\n", vslot));
                                let res = self.fresh_tmp();
                                self.code.push_str(&format!(
                                    "  {} = trunc i64 {} to i32\n  store i32 {}, ptr {}, align 4\n  {} = call i64 @__tn_flat_list_push(i64 {}, i64 19, i64 4, ptr {})\n",
                                    v32, vv, v32, vslot, res, xs_val, vslot
                                ));
                                self.flush_temps(&temps);
                                res
                            } else if let Some(pod_lay) = target_ty
                                .as_ref()
                                .and_then(|t| self.flat_pod_record_list_info(t))
                                .or_else(|| self.pod_record_elem_info(&self.infer_expr_type(&args[1].value)))
                            {
                                let nfields = pod_lay.fields.len();
                                let fpod = self.flat_pod_layout_for(&pod_lay);
                                let elem_bytes = fpod.elem_bytes;
                                let xs_val = self.load_ident_val(name)?;
                                let is_always_uniq = self.always_unique_vars.contains(name);
                                if let ExprKind::RecordLit { fields, .. } = &args[1].value.kind {
                                    // Direct SSA-register fast path: evaluate POD fields into SSA registers,
                                    // store directly into compact flat POD storage on the hot path (ZERO stack
                                    // round-trip!), and spill to `%fpodpush` ONLY on the cold grow path.
                                    let mut fvals: Vec<String> = vec!["0".to_string(); nfields];
                                    for (fname, fexpr) in fields {
                                        if let Some((fidx, fl)) = pod_lay
                                            .fields
                                            .iter()
                                            .enumerate()
                                            .find(|(_, f)| f.name == *fname)
                                        {
                                            let mut temps = Vec::new();
                                            let fv = self.lower_expr_borrowed_expected(
                                                fexpr,
                                                Some(&fl.ty),
                                                &mut temps,
                                            )?;
                                            if self.terminated {
                                                return Ok(());
                                            }
                                            self.flush_temps(&temps);
                                            fvals[fidx] = fv;
                                        }
                                    }
                                    if self.terminated {
                                        return Ok(());
                                    }
                                    self.slot_id += 1;
                                    let vslot = format!("%fpodpush_{}", self.slot_id);
                                    self.entry_allocas.push_str(&format!(
                                        "  {} = alloca [{} x i8], align 8\n",
                                        vslot, elem_bytes
                                    ));
                                    let chk_rc_l = self.fresh_lbl("fpodp_rc");
                                    let chk_tag_l = self.fresh_lbl("fpodp_tag");
                                    let chk_cap_l = self.fresh_lbl("fpodp_cap");
                                    let fast_l = self.fresh_lbl("fpodp_fast");
                                    let slow_l = self.fresh_lbl("fpodp_slow");
                                    let done_l = self.fresh_lbl("fpodp_done");
                                    let nz = self.fresh_tmp();
                                    let obj = self.fresh_tmp();
                                    let tp = self.fresh_tmp();
                                    let tag = self.fresh_tmp();
                                    let tok = self.fresh_tmp();
                                    let lp = self.fresh_tmp();
                                    let len_v = self.fresh_tmp();
                                    let cp = self.fresh_tmp();
                                    let cap_v = self.fresh_tmp();
                                    let cap_b = self.fresh_tmp();
                                    let end_b = self.fresh_tmp();
                                    let cok = self.fresh_tmp();
                                    let base = self.fresh_tmp();
                                    let elem_off = self.fresh_tmp();
                                    let elem_ptr = self.fresh_tmp();
                                    let nlen = self.fresh_tmp();
                                    let fptr = self.fresh_tmp();
                                    let slow_res = self.fresh_tmp();
                                    let res = self.fresh_tmp();
                                    let is_fresh_pod = is_always_uniq
                                        && self.known_flat_pod_list_vars.contains(name);
                                    let cached_lc = if is_fresh_pod && nfields > 0 {
                                        self.flat_pod_push_cache.get(name).cloned()
                                    } else {
                                        None
                                    };
                                    if is_fresh_pod {
                                        self.code.push_str(&format!(
                                            "  {} = inttoptr i64 {} to ptr\n  br label %{}\n",
                                            obj, xs_val, chk_cap_l
                                        ));
                                    } else if is_always_uniq {
                                        self.code.push_str(&format!(
                                            "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 8\n  {} = load i64, ptr {}, align 8, !tbaa !7\n  {} = icmp eq i64 {}, 21\n  br i1 {}, label %{}, label %{}\n",
                                            nz, xs_val, nz, chk_tag_l, slow_l,
                                            chk_tag_l, obj, xs_val, tp, obj, tag, tp, tok, tag, tok, chk_cap_l, slow_l
                                        ));
                                    } else {
                                        let rc_v = self.fresh_tmp();
                                        let u1 = self.fresh_tmp();
                                        self.code.push_str(&format!(
                                            "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = inttoptr i64 {} to ptr\n  {} = load i64, ptr {}, align 8, !tbaa !6\n  {} = icmp eq i64 {}, 1\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = getelementptr inbounds i8, ptr {}, i64 8\n  {} = load i64, ptr {}, align 8, !tbaa !7\n  {} = icmp eq i64 {}, 21\n  br i1 {}, label %{}, label %{}\n",
                                            nz, xs_val, nz, chk_rc_l, slow_l,
                                            chk_rc_l, obj, xs_val, rc_v, obj, u1, rc_v, u1, chk_tag_l, slow_l,
                                            chk_tag_l, tp, obj, tag, tp, tok, tag, tok, chk_cap_l, slow_l
                                        ));
                                    }
                                    if let Some((ref len_slot, ref cap_slot)) = cached_lc {
                                        let _ = (&cap_b, &end_b);
                                        self.code.push_str(&format!(
                                            "{}:\n  {} = load i64, ptr {}, align 8\n  {} = load i64, ptr {}, align 8\n  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = mul i64 {}, {}\n  {} = getelementptr inbounds i8, ptr {}, i64 64\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                                            chk_cap_l,
                                            len_v, len_slot,
                                            cap_v, cap_slot,
                                            cok, len_v, cap_v,
                                            cok, fast_l, slow_l,
                                            fast_l,
                                            elem_off, len_v, elem_bytes,
                                            base, obj,
                                            elem_ptr, base, elem_off
                                        ));
                                    } else {
                                        self.code.push_str(&format!(
                                            "{}:\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  {} = getelementptr inbounds i8, ptr {}, i64 24\n  {} = load i64, ptr {}, align 8, !tbaa !12\n  {} = shl i64 {}, 3\n  {} = mul i64 {}, {}\n  {} = add i64 {}, {}\n  {} = icmp ule i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = getelementptr inbounds i8, ptr {}, i64 64\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                                            chk_cap_l,
                                            lp, obj, len_v, lp,
                                            cp, obj, cap_v, cp,
                                            cap_b, cap_v,
                                            elem_off, len_v, elem_bytes,
                                            end_b, elem_off, elem_bytes,
                                            cok, end_b, cap_b,
                                            cok, fast_l, slow_l,
                                            fast_l, base, obj,
                                            elem_ptr, base, elem_off
                                        ));
                                    }
                                    if fpod.has_padding {
                                        let elem_align = 1usize << elem_bytes.trailing_zeros().min(3);
                                        self.code.push_str(&format!(
                                            "  store [{} x i8] zeroinitializer, ptr {}, align {}\n",
                                            elem_bytes, elem_ptr, elem_align
                                        ));
                                    }
                                    for (fi, fv) in fvals.iter().enumerate() {
                                        self.emit_store_packed_field(&elem_ptr, &fpod.fields[fi], fv, "!16");
                                    }
                                    if let Some((ref len_slot, ref cap_slot)) = cached_lc {
                                        self.code.push_str(&format!(
                                            "  {} = add nsw i64 {}, 1\n  store i64 {}, ptr {}, align 8\n  br label %{}\n{}:\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  store i64 {}, ptr {}, align 8, !tbaa !8\n  {} = getelementptr inbounds [{} x i8], ptr {}, i64 0, i64 0\n",
                                            nlen, len_v, nlen, len_slot, done_l,
                                            slow_l, lp, obj, len_v, lp,
                                            fptr, elem_bytes, vslot
                                        ));
                                        if fpod.has_padding {
                                            self.code.push_str(&format!(
                                                "  store [{} x i8] zeroinitializer, ptr {}, align 8\n",
                                                elem_bytes, fptr
                                            ));
                                        }
                                        for (fi, fv) in fvals.iter().enumerate() {
                                            self.emit_store_packed_field(&fptr, &fpod.fields[fi], fv, "!10");
                                        }
                                        let sobj = self.fresh_tmp();
                                        let slp = self.fresh_tmp();
                                        let slen = self.fresh_tmp();
                                        let scp = self.fresh_tmp();
                                        let scap_w = self.fresh_tmp();
                                        let scap_b = self.fresh_tmp();
                                        let scap_e = self.fresh_tmp();
                                        self.code.push_str(&format!(
                                            "  {} = call i64 @taut_flat_pod_list_push(i64 {}, i64 {}, ptr {})\n  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  store i64 {}, ptr {}, align 8\n  {} = getelementptr inbounds i8, ptr {}, i64 24\n  {} = load i64, ptr {}, align 8, !tbaa !12\n  {} = shl i64 {}, 3\n  {} = udiv i64 {}, {}\n  store i64 {}, ptr {}, align 8\n  br label %{}\n{}:\n  {} = phi i64 [ {}, %{} ], [ {}, %{} ]\n",
                                            slow_res, xs_val, elem_bytes, fptr,
                                            sobj, slow_res,
                                            slp, sobj, slen, slp, slen, len_slot,
                                            scp, sobj, scap_w, scp,
                                            scap_b, scap_w,
                                            scap_e, scap_b, elem_bytes, scap_e, cap_slot,
                                            done_l,
                                            done_l, res, xs_val, fast_l, slow_res, slow_l
                                        ));
                                    } else {
                                        self.code.push_str(&format!(
                                            "  {} = add nsw i64 {}, 1\n  store i64 {}, ptr {}, align 8, !tbaa !8\n  br label %{}\n{}:\n  {} = getelementptr inbounds [{} x i8], ptr {}, i64 0, i64 0\n",
                                            nlen, len_v, nlen, lp, done_l,
                                            slow_l, fptr, elem_bytes, vslot
                                        ));
                                        if fpod.has_padding {
                                            self.code.push_str(&format!(
                                                "  store [{} x i8] zeroinitializer, ptr {}, align 8\n",
                                                elem_bytes, fptr
                                            ));
                                        }
                                        for (fi, fv) in fvals.iter().enumerate() {
                                            self.emit_store_packed_field(&fptr, &fpod.fields[fi], fv, "!10");
                                        }
                                        self.code.push_str(&format!(
                                            "  {} = call i64 @taut_flat_pod_list_push(i64 {}, i64 {}, ptr {})\n  br label %{}\n{}:\n  {} = phi i64 [ {}, %{} ], [ {}, %{} ]\n",
                                            slow_res, xs_val, elem_bytes, fptr, done_l,
                                            done_l, res, xs_val, fast_l, slow_res, slow_l
                                        ));
                                    }
                                    res
                                } else {
                                    let pptr = self.emit_eval_pod_into_packed_alloca(
                                        &args[1].value,
                                        &pod_lay,
                                        &fpod,
                                        "fpodpush",
                                    )?;
                                    if self.terminated {
                                        return Ok(());
                                    }
                                    let res = self.fresh_tmp();
                                    self.code.push_str(&format!(
                                        "  {} = call i64 @__tn_flat_pod_list_push(i64 {}, i64 {}, ptr {})\n",
                                        res, xs_val, elem_bytes, pptr
                                    ));
                                    res
                                }
                            } else {
                            let elem_is_rc = target_ty
                                .as_ref()
                                .and_then(|t| self.list_elem_ty(t))
                                .is_some_and(|et| self.type_is_rc(&et))
                                || self.expr_produces_rc(&args[1].value);
                            let xs_val = self.load_ident_val(name)?;
                            let val_v = if elem_is_rc {
                                self.code.push_str(&format!(
                                    "  call void @__tn_rc_set_rc_mask(i64 {}, i64 {})\n",
                                    xs_val, RC_MASK_ALL as i64
                                ));
                                self.lower_expr_owned(&args[1].value, None)?
                            } else {
                                let mut temps = Vec::new();
                                let v = self.lower_expr_borrowed(&args[1].value, &mut temps)?;
                                self.flush_temps(&temps);
                                v
                            };
                            let res = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = call i64 @__tn_list_push(i64 {}, i64 {})\n",
                                res, xs_val, val_v
                            ));
                            res
                            }
                        } else if consuming_pop {
                            let xs_val = self.load_ident_val(name)?;
                            let res = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = call i64 @__tn_list_pop_shrink(i64 {})\n",
                                res, xs_val
                            ));
                            res
                        } else if consuming_cow {
                            let ExprKind::Call { callee, args } = &value.kind else {
                                unreachable!()
                            };
                            let ExprKind::Ident(fname) = &callee.kind else {
                                unreachable!()
                            };
                            if fname == "simd_u8x16_set_lane" && args.len() == 3 {
                                let vh = self.load_ident_val(name)?;
                                let mut t1 = Vec::new();
                                let idx = self.lower_expr_borrowed(&args[1].value, &mut t1)?;
                                if self.terminated {
                                    return Ok(());
                                }
                                self.temp_rc_scopes.push(t1);
                                let mut t2 = Vec::new();
                                let val = self.lower_expr_borrowed(&args[2].value, &mut t2)?;
                                let t1 = self.temp_rc_scopes.pop().unwrap();
                                if self.terminated {
                                    return Ok(());
                                }
                                let uniq = self.fresh_tmp();
                                let di = self.fresh_tmp();
                                let dp = self.fresh_tmp();
                                let ep = self.fresh_tmp();
                                let b8 = self.fresh_tmp();
                                self.code.push_str(&format!(
                                    "  {} = call i64 @__tn_rc_ensure_unique(i64 {})\n  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n  {} = trunc i64 {} to i8\n  store i8 {}, ptr {}, align 1\n",
                                    uniq, vh, di, uniq, dp, di, ep, dp, idx, b8, val, b8, ep
                                ));
                                self.flush_temps(&t2);
                                self.flush_temps(&t1);
                                uniq
                            } else {
                                let csym = *self
                                    .syscall_map
                                    .get(fname)
                                    .ok_or_else(|| format!("unknown cow builtin `{}`", fname))?;
                                let tscope = self.temp_rc_scopes.len();
                                self.temp_rc_scopes.push(Vec::new());
                                let mut avals = Vec::with_capacity(args.len());
                                avals.push(format!("i64 {}", self.load_ident_val(name)?));
                                for a in &args[1..] {
                                    let mut atemps = Vec::new();
                                    let av = self.lower_expr_borrowed(&a.value, &mut atemps)?;
                                    if self.terminated {
                                        self.temp_rc_scopes.pop();
                                        return Ok(());
                                    }
                                    self.temp_rc_scopes[tscope].extend(atemps);
                                    avals.push(format!("i64 {}", av));
                                }
                                let temps = self.temp_rc_scopes.pop().unwrap();
                                let target_sym = match csym {
                                    "taut_bytes_set" => "__tn_bytes_set",
                                    _ => csym,
                                };
                                let res = self.fresh_tmp();
                                self.code.push_str(&format!(
                                    "  {} = call i64 @{}({})\n",
                                    res,
                                    target_sym,
                                    avals.join(", ")
                                ));
                                self.flush_temps(&temps);
                                res
                            }
                        } else if (target_is_rc || inout_is_rc) && *op == AssignOp::Set {
                            self.lower_expr_owned(value, target_ty.as_ref())?
                        } else {
                            let mut temps = Vec::new();
                            let v = self.lower_expr_borrowed_expected(value, target_ty.as_ref(), &mut temps)?;
                            if !self.terminated {
                                self.flush_temps(&temps);
                            }
                            v
                        };
                        if self.terminated {
                            return Ok(());
                        }
                        let slot = self
                            .var_ptrs
                            .get(name)
                            .cloned()
                            .or_else(|| {
                                self.static_globals
                                    .get(name)
                                    .map(|(gsym, _, _, _)| format!("@{}", gsym))
                            })
                            .ok_or_else(|| format!("undefined variable `{}` in LLVM assign", name))?;
                        let sk = target_ty
                            .as_ref()
                            .and_then(|t| scalar_kind_of_ty(t, self.alias_bases))
                            .or_else(|| self.scalar_kind_of_expr(value));
                        if target_is_rc && !consuming_in_place && !is_inout {
                            let old = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = load i64, ptr {}\n  store i64 {}, ptr {}\n  call void @__tn_rc_dec(i64 {})\n",
                                old, slot, rhs, slot, old
                            ));
                        } else if is_inout {
                            let ai = self.fresh_tmp();
                            let ap = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n",
                                ai, slot, ap, ai
                            ));
                            if inout_is_rc && !consuming_in_place && *op == AssignOp::Set {
                                let old = self.fresh_tmp();
                                self.code.push_str(&format!(
                                    "  {} = load i64, ptr {}, align 8, !tbaa !14\n  store i64 {}, ptr {}, align 8, !tbaa !14\n  call void @__tn_rc_dec(i64 {})\n",
                                    old, ap, rhs, ap, old
                                ));
                            } else {
                                let is_flt = target_ty
                                    .as_ref()
                                    .is_some_and(|t| is_float_type_expr(t, self.alias_bases))
                                    || self.is_float_expr(value);
                                let new_v = if *op == AssignOp::Set {
                                    if let Some(k) = sk {
                                        if k.is_int() { self.normalize_scalar(&rhs, k) } else { rhs }
                                    } else {
                                        rhs
                                    }
                                } else {
                                    let cur = self.fresh_tmp();
                                    self.code.push_str(&format!(
                                        "  {} = load i64, ptr {}, align 8, !tbaa !14\n",
                                        cur, ap
                                    ));
                                    self.emit_compound_op_nsw(
                                        &cur,
                                        &rhs,
                                        *op,
                                        is_flt,
                                        sk,
                                        self.is_op_proved_no_overflow(*stmt_id),
                                        assign_span.line,
                                    )
                                };
                                self.code.push_str(&format!(
                                    "  store i64 {}, ptr {}, align 8, !tbaa !14\n",
                                    new_v, ap
                                ));
                            }
                        } else {
                            let is_flt = target_ty
                                .as_ref()
                                .is_some_and(|t| is_float_type_expr(t, self.alias_bases))
                                || self.is_float_expr(value);
                            let new_v = if *op == AssignOp::Set {
                                if let Some(k) = sk {
                                    if k.is_int() { self.normalize_scalar(&rhs, k) } else { rhs }
                                } else {
                                    rhs
                                }
                            } else {
                                let cur = self.fresh_tmp();
                                self.code.push_str(&format!("  {} = load i64, ptr {}\n", cur, slot));
                                self.emit_compound_op_nsw(
                                    &cur,
                                    &rhs,
                                    *op,
                                    is_flt,
                                    sk,
                                    self.is_op_proved_no_overflow(*stmt_id),
                                    assign_span.line,
                                )
                            };
                            self.code
                                .push_str(&format!("  store i64 {}, ptr {}\n", new_v, slot));
                        }
                    }
                    ExprKind::Field { target: obj, field } => {
                        if let ExprKind::Ident(vname) = &obj.kind {
                            let c_field_info = match resolve_alias_ty(&self.infer_expr_type(obj), self.alias_bases) {
                                TypeExpr::Named { name: rname, .. } => self
                                    .records
                                    .get(&rname)
                                    .and_then(|rl| rl.c_layout.as_ref())
                                    .and_then(|cl| cl.fields.iter().find(|f| f.name == *field))
                                    .cloned(),
                                _ => None,
                            };
                            if let Some(cfl) = c_field_info {
                                let mut temps = Vec::new();
                                let rhs = self.lower_expr_borrowed(value, &mut temps)?;
                                if self.terminated {
                                    return Ok(());
                                }
                                let sk = scalar_kind_of_ty(&cfl.ty, self.alias_bases);
                                let is_flt = is_float_type_expr(&cfl.ty, self.alias_bases) || self.is_float_expr(value);
                                if let Some((stk_arr, nwords, data_word_idx)) = self.stack_cstruct_allocas.get(vname).cloned() {
                                    let dp = self.fresh_tmp();
                                    self.code.push_str(&format!(
                                        "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n",
                                        dp, nwords, stk_arr, data_word_idx
                                    ));
                                    let new_fv = if *op == AssignOp::Set {
                                        rhs
                                    } else {
                                        let cf = self.emit_mem_load_ptr(&dp, cfl.byte_offset as i64, &cfl.ty, false)?;
                                        self.emit_compound_op_nsw(
                                            &cf,
                                            &rhs,
                                            *op,
                                            is_flt,
                                            sk,
                                            self.is_op_proved_no_overflow(*stmt_id),
                                            assign_span.line,
                                        )
                                    };
                                    self.emit_mem_store_ptr(&dp, cfl.byte_offset as i64, &new_fv, &cfl.ty, false)?;
                                    self.flush_temps(&temps);
                                } else {
                                    let cur_h = self.load_ident_val(vname)?;
                                    let uniq = if self.always_unique_vars.contains(vname) {
                                        cur_h
                                    } else {
                                        let u = self.fresh_tmp();
                                        self.code.push_str(&format!(
                                            "  {} = call i64 @__tn_rc_ensure_unique(i64 {})\n",
                                            u, cur_h
                                        ));
                                        let slot = self.var_ptrs[vname].clone();
                                        if self.inout_vars.contains(vname) {
                                            let addr_i = self.fresh_tmp();
                                            let addr_p = self.fresh_tmp();
                                            self.code.push_str(&format!(
                                                "  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n  store i64 {}, ptr {}, align 8, !tbaa !14\n",
                                                addr_i, slot, addr_p, addr_i, u, addr_p
                                            ));
                                        } else {
                                            self.code.push_str(&format!("  store i64 {}, ptr {}\n", u, slot));
                                        }
                                        u
                                    };
                                    let base = self.fresh_tmp();
                                    self.code.push_str(&format!(
                                        "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n",
                                        base, uniq
                                    ));
                                    let new_fv = if *op == AssignOp::Set {
                                        rhs
                                    } else {
                                        let cf = self.emit_mem_load(&base, cfl.byte_offset as i64, &cfl.ty, false)?;
                                        self.emit_compound_op_nsw(
                                            &cf,
                                            &rhs,
                                            *op,
                                            is_flt,
                                            sk,
                                            self.is_op_proved_no_overflow(*stmt_id),
                                            assign_span.line,
                                        )
                                    };
                                    self.emit_mem_store(&base, cfl.byte_offset as i64, &new_fv, &cfl.ty, false)?;
                                    self.flush_temps(&temps);
                                }
                            } else {
                                let (fidx, fl) = self.resolve_field_layout(obj, field)?;
                                let field_is_rc = fl.as_ref().is_some_and(|f| f.is_rc);
                                let field_ty = fl.as_ref().map(|f| f.ty.clone());
                                let is_same_field = |e: &Expr| -> bool {
                                    matches!(
                                        &e.kind,
                                        ExprKind::Field { target: t, field: f }
                                        if f == field
                                            && matches!(&t.kind, ExprKind::Ident(vn) if vn == vname)
                                    )
                                };
                                let consuming_field_push = *op == AssignOp::Set
                                    && matches!(
                                        &value.kind,
                                        ExprKind::Call { callee, args }
                                        if matches!(&callee.kind, ExprKind::Ident(f) if f == "push")
                                            && args.len() == 2
                                            && is_same_field(&args[0].value)
                                            && expr_safe_for_consuming_in_place(&args[1].value, vname)
                                    );
                                let consuming_field_pop = *op == AssignOp::Set
                                    && matches!(
                                        &value.kind,
                                        ExprKind::Call { callee, args }
                                        if matches!(&callee.kind, ExprKind::Ident(f) if f == "list_pop_shrink")
                                            && args.len() == 1
                                            && is_same_field(&args[0].value)
                                    );
                                let consuming_field_cow = *op == AssignOp::Set
                                    && matches!(
                                        &value.kind,
                                        ExprKind::Call { callee, args }
                                        if matches!(&callee.kind, ExprKind::Ident(f) if is_consuming_cow_builtin(f) && self.syscall_map.contains_key(f))
                                            && !args.is_empty()
                                            && is_same_field(&args[0].value)
                                            && args[1..].iter().all(|a| expr_safe_for_consuming_in_place(&a.value, vname))
                                    );

                                let ensure_unique_field_owner = |this: &mut Self| -> String {
                                    let slot = this.var_ptrs[vname].clone();
                                    let is_inout = this.inout_vars.contains(vname);
                                    let cur_h = if is_inout {
                                        let addr_i = this.fresh_tmp();
                                        let addr_p = this.fresh_tmp();
                                        let val = this.fresh_tmp();
                                        this.code.push_str(&format!(
                                            "  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n  {} = load i64, ptr {}, align 8, !tbaa !14\n",
                                            addr_i, slot, addr_p, addr_i, val, addr_p
                                        ));
                                        val
                                    } else {
                                        let val = this.fresh_tmp();
                                        this.code
                                            .push_str(&format!("  {} = load i64, ptr {}\n", val, slot));
                                        val
                                    };
                                    let is_always_uniq = this.always_unique_vars.contains(vname)
                                        || this.cur_stack_promotable.contains(vname);
                                    if is_always_uniq {
                                        cur_h
                                    } else {
                                        let u = this.fresh_tmp();
                                        this.code.push_str(&format!(
                                            "  {} = call i64 @__tn_rc_ensure_unique(i64 {})\n",
                                            u, cur_h
                                        ));
                                        if is_inout {
                                            let addr_i = this.fresh_tmp();
                                            let addr_p = this.fresh_tmp();
                                            this.code.push_str(&format!(
                                                "  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n  store i64 {}, ptr {}, align 8, !tbaa !14\n",
                                                addr_i, slot, addr_p, addr_i, u, addr_p
                                            ));
                                        } else {
                                            this.code.push_str(&format!(
                                                "  store i64 {}, ptr {}\n",
                                                u, slot
                                            ));
                                        }
                                        u
                                    }
                                };

                                if consuming_field_push {
                                    let ExprKind::Call { args, .. } = &value.kind else {
                                        unreachable!()
                                    };
                                    if let Some((vec_ty, elem_bytes, _)) = field_ty
                                        .as_ref()
                                        .and_then(|t| self.flat_simd_list_info(t))
                                        .or_else(|| self.simd_elem_info(&self.infer_expr_type(&args[1].value)))
                                    {
                                        let mut temps = Vec::new();
                                        let vv = self.lower_simd_vec_reg(&args[1].value, vec_ty, elem_bytes, &mut temps)?;
                                        self.flush_temps(&temps);
                                        let uniq = ensure_unique_field_owner(self);
                                        let xs_val = self.fresh_tmp();
                                        self.code.push_str(&format!(
                                            "  {} = call i64 @__tn_slot_get(i64 {}, i64 {})\n",
                                            xs_val, uniq, fidx
                                        ));
                                        self.slot_id += 1;
                                        let vslot = format!("%ffpush_{}", self.slot_id);
                                        self.entry_allocas
                                            .push_str(&format!("  {} = alloca {}, align 8\n", vslot, vec_ty));
                                        let res = self.fresh_tmp();
                                        let tag = if elem_bytes == 16 { 17 } else { 18 };
                                        self.code.push_str(&format!(
                                            "  store {} {}, ptr {}, align 8\n  {} = call i64 @__tn_flat_list_push(i64 {}, i64 {}, i64 {}, ptr {})\n  call void @__tn_slot_set_prim(i64 {}, i64 {}, i64 {})\n",
                                            vec_ty, vv, vslot, res, xs_val, tag, elem_bytes, vslot, uniq, fidx, res
                                        ));
                                    } else if field_ty
                                        .as_ref()
                                        .and_then(|t| self.flat_scalar2_list_info(t))
                                        .or_else(|| self.scalar2_elem_info(&self.infer_expr_type(&args[1].value)))
                                        .is_some()
                                    {
                                        let mut temps = Vec::new();
                                        let vv = self.lower_expr_borrowed(&args[1].value, &mut temps)?;
                                        self.flush_temps(&temps);
                                        let uniq = ensure_unique_field_owner(self);
                                        let xs_val = self.fresh_tmp();
                                        self.code.push_str(&format!(
                                            "  {} = call i64 @__tn_slot_get(i64 {}, i64 {})\n",
                                            xs_val, uniq, fidx
                                        ));
                                        let v16 = self.fresh_tmp();
                                        self.slot_id += 1;
                                        let vslot = format!("%ffs2push_{}", self.slot_id);
                                        self.entry_allocas.push_str(&format!("  {} = alloca i16, align 2\n", vslot));
                                        let res = self.fresh_tmp();
                                        self.code.push_str(&format!(
                                            "  {} = trunc i64 {} to i16\n  store i16 {}, ptr {}, align 2\n  {} = call i64 @__tn_flat_list_push(i64 {}, i64 20, i64 2, ptr {})\n  call void @__tn_slot_set_prim(i64 {}, i64 {}, i64 {})\n",
                                            v16, vv, v16, vslot, res, xs_val, vslot, uniq, fidx, res
                                        ));
                                    } else if field_ty
                                        .as_ref()
                                        .and_then(|t| self.flat_scalar4_list_info(t))
                                        .or_else(|| self.scalar4_elem_info(&self.infer_expr_type(&args[1].value)))
                                        .is_some()
                                    {
                                        let mut temps = Vec::new();
                                        let vv = self.lower_expr_borrowed(&args[1].value, &mut temps)?;
                                        self.flush_temps(&temps);
                                        let uniq = ensure_unique_field_owner(self);
                                        let xs_val = self.fresh_tmp();
                                        self.code.push_str(&format!(
                                            "  {} = call i64 @__tn_slot_get(i64 {}, i64 {})\n",
                                            xs_val, uniq, fidx
                                        ));
                                        let v32 = self.fresh_tmp();
                                        self.slot_id += 1;
                                        let vslot = format!("%ffs4push_{}", self.slot_id);
                                        self.entry_allocas.push_str(&format!("  {} = alloca i32, align 4\n", vslot));
                                        let res = self.fresh_tmp();
                                        self.code.push_str(&format!(
                                            "  {} = trunc i64 {} to i32\n  store i32 {}, ptr {}, align 4\n  {} = call i64 @__tn_flat_list_push(i64 {}, i64 19, i64 4, ptr {})\n  call void @__tn_slot_set_prim(i64 {}, i64 {}, i64 {})\n",
                                            v32, vv, v32, vslot, res, xs_val, vslot, uniq, fidx, res
                                        ));
                                    } else if let Some(pod_lay) = field_ty
                                        .as_ref()
                                        .and_then(|t| self.flat_pod_record_list_info(t))
                                        .or_else(|| self.pod_record_elem_info(&self.infer_expr_type(&args[1].value)))
                                    {
                                        let fpod = self.flat_pod_layout_for(&pod_lay);
                                        let elem_bytes = fpod.elem_bytes;
                                        let pptr = self.emit_eval_pod_into_packed_alloca(
                                            &args[1].value,
                                            &pod_lay,
                                            &fpod,
                                            "ffpodpush",
                                        )?;
                                        if self.terminated {
                                            return Ok(());
                                        }
                                        let uniq = ensure_unique_field_owner(self);
                                        let xs_val = self.fresh_tmp();
                                        self.code.push_str(&format!(
                                            "  {} = call i64 @__tn_slot_get(i64 {}, i64 {})\n",
                                            xs_val, uniq, fidx
                                        ));
                                        let res = self.fresh_tmp();
                                        self.code.push_str(&format!(
                                            "  {} = call i64 @__tn_flat_pod_list_push(i64 {}, i64 {}, ptr {})\n  call void @__tn_slot_set_prim(i64 {}, i64 {}, i64 {})\n",
                                            res, xs_val, elem_bytes, pptr, uniq, fidx, res
                                        ));
                                    } else {
                                        let elem_is_rc = field_ty
                                            .as_ref()
                                            .and_then(|t| self.list_elem_ty(t))
                                            .is_some_and(|et| self.type_is_rc(&et))
                                            || self.expr_produces_rc(&args[1].value);
                                        let val_v = if elem_is_rc {
                                            self.lower_expr_owned(&args[1].value, None)?
                                        } else {
                                            let mut temps = Vec::new();
                                            let v = self.lower_expr_borrowed(&args[1].value, &mut temps)?;
                                            self.flush_temps(&temps);
                                            v
                                        };
                                        let uniq = ensure_unique_field_owner(self);
                                        let xs_val = self.fresh_tmp();
                                        self.code.push_str(&format!(
                                            "  {} = call i64 @__tn_slot_get(i64 {}, i64 {})\n",
                                            xs_val, uniq, fidx
                                        ));
                                        if elem_is_rc {
                                            self.code.push_str(&format!(
                                                "  call void @__tn_rc_set_rc_mask(i64 {}, i64 {})\n",
                                                xs_val, RC_MASK_ALL as i64
                                            ));
                                        }
                                        let res = self.fresh_tmp();
                                        self.code.push_str(&format!(
                                            "  {} = call i64 @__tn_list_push(i64 {}, i64 {})\n  call void @__tn_slot_set_prim(i64 {}, i64 {}, i64 {})\n",
                                            res, xs_val, val_v, uniq, fidx, res
                                        ));
                                    }
                                } else if consuming_field_pop {
                                    let uniq = ensure_unique_field_owner(self);
                                    let xs_val = self.fresh_tmp();
                                    let res = self.fresh_tmp();
                                    self.code.push_str(&format!(
                                        "  {} = call i64 @__tn_slot_get(i64 {}, i64 {})\n  {} = call i64 @__tn_list_pop_shrink(i64 {})\n  call void @__tn_slot_set_prim(i64 {}, i64 {}, i64 {})\n",
                                        xs_val, uniq, fidx, res, xs_val, uniq, fidx, res
                                    ));
                                } else if consuming_field_cow {
                                    let ExprKind::Call { callee, args } = &value.kind else {
                                        unreachable!()
                                    };
                                    let ExprKind::Ident(fname) = &callee.kind else {
                                        unreachable!()
                                    };
                                    let csym = *self
                                        .syscall_map
                                        .get(fname)
                                        .ok_or_else(|| format!("unknown cow builtin `{}`", fname))?;
                                    let mut temps = Vec::new();
                                    let mut tail_vals = Vec::with_capacity(args.len().saturating_sub(1));
                                    for a in &args[1..] {
                                        self.temp_rc_scopes.push(temps);
                                        let mut atemps = Vec::new();
                                        let v = self.lower_expr_borrowed(&a.value, &mut atemps)?;
                                        temps = self.temp_rc_scopes.pop().unwrap();
                                        if self.terminated {
                                            return Ok(());
                                        }
                                        temps.extend(atemps);
                                        tail_vals.push(v);
                                    }
                                    let uniq = ensure_unique_field_owner(self);
                                    let xs_val = self.fresh_tmp();
                                    self.code.push_str(&format!(
                                        "  {} = call i64 @__tn_slot_get(i64 {}, i64 {})\n",
                                        xs_val, uniq, fidx
                                    ));
                                    let mut avals = Vec::with_capacity(args.len());
                                    avals.push(format!("i64 {}", xs_val));
                                    for tv in tail_vals {
                                        avals.push(format!("i64 {}", tv));
                                    }
                                    let target_sym = match csym {
                                        "taut_bytes_set" => "__tn_bytes_set",
                                        _ => csym,
                                    };
                                    let res = self.fresh_tmp();
                                    self.code.push_str(&format!(
                                        "  {} = call i64 @{}({})\n  call void @__tn_slot_set_prim(i64 {}, i64 {}, i64 {})\n",
                                        res, target_sym, avals.join(", "), uniq, fidx, res
                                    ));
                                    self.flush_temps(&temps);
                                } else {
                                    let rhs = if field_is_rc && *op == AssignOp::Set {
                                        self.lower_expr_owned(value, field_ty.as_ref())?
                                    } else {
                                        let mut temps = Vec::new();
                                        let v = self.lower_expr_borrowed(value, &mut temps)?;
                                        if !self.terminated {
                                            self.flush_temps(&temps);
                                        }
                                        v
                                    };
                                    if self.terminated {
                                        return Ok(());
                                    }
                                    let uniq = ensure_unique_field_owner(self);
                                    let sk = field_ty.as_ref().and_then(|t| scalar_kind_of_ty(t, self.alias_bases));
                                    let is_flt = field_ty
                                        .as_ref()
                                        .is_some_and(|t| is_float_type_expr(t, self.alias_bases))
                                        || self.is_float_expr(value);
                                    let new_fv = if *op == AssignOp::Set {
                                        rhs
                                    } else {
                                        let cf = self.fresh_tmp();
                                        self.code.push_str(&format!(
                                            "  {} = call i64 @__tn_slot_get(i64 {}, i64 {})\n",
                                            cf, uniq, fidx
                                        ));
                                        self.emit_compound_op_nsw(
                                            &cf,
                                            &rhs,
                                            *op,
                                            is_flt,
                                            sk,
                                            self.is_op_proved_no_overflow(*stmt_id),
                                            assign_span.line,
                                        )
                                    };
                                    let setter = if *op != AssignOp::Set {
                                        "@__tn_slot_set_prim"
                                    } else if let Some(ref f) = fl {
                                        if f.is_rc {
                                            "@__tn_slot_set_rc"
                                        } else {
                                            "@__tn_slot_set_prim"
                                        }
                                    } else {
                                        "@taut_rc_set_field"
                                    };
                                    self.code.push_str(&format!(
                                        "  call void {}(i64 {}, i64 {}, i64 {})\n",
                                        setter, uniq, fidx, new_fv
                                    ));
                                }
                            }
                        } else {
                            // Arbitrary-depth nested field assignment (`a.b.c = val`, `a.b.c += val`)
                            // with full Perceus COW uniqueness cascade down the ownership chain!
                            let mut rev_steps: Vec<(&Expr, &str)> = vec![(obj, field.as_str())];
                            let mut cur_e: &Expr = obj;
                            let root_var: Option<String> = loop {
                                match &cur_e.kind {
                                    ExprKind::Ident(vn) => break Some(vn.clone()),
                                    ExprKind::Field { target: parent, field: pf } => {
                                        rev_steps.push((parent, pf.as_str()));
                                        cur_e = parent;
                                    }
                                    _ => break None,
                                }
                            };
                            let Some(vname) = root_var else {
                                return Err("unsupported nested field assignment target in LLVM codegen".into());
                            };
                            rev_steps.reverse();
                            let mut resolved = Vec::with_capacity(rev_steps.len());
                            for (step_obj, step_field) in rev_steps {
                                resolved.push(self.resolve_field_layout(step_obj, step_field)?);
                            }
                            let (leaf_fidx, leaf_fl) = resolved.pop().unwrap();
                            let leaf_is_rc = leaf_fl.as_ref().is_some_and(|f| f.is_rc);
                            let leaf_ty = leaf_fl.as_ref().map(|f| f.ty.clone());
                            let rhs = if leaf_is_rc && *op == AssignOp::Set {
                                self.lower_expr_owned(value, leaf_ty.as_ref())?
                            } else {
                                let mut temps = Vec::new();
                                let v = self.lower_expr_borrowed(value, &mut temps)?;
                                if !self.terminated {
                                    self.flush_temps(&temps);
                                }
                                v
                            };
                            if self.terminated {
                                return Ok(());
                            }
                            // Ensure unique root owner and update root slot
                            let cur_root = self.load_ident_val(&vname)?;
                            let mut cur_h = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = call i64 @__tn_rc_ensure_unique(i64 {})\n",
                                cur_h, cur_root
                            ));
                            let rslot = self.var_ptrs[&vname].clone();
                            if self.inout_vars.contains(&vname) {
                                let ai = self.fresh_tmp();
                                let ap = self.fresh_tmp();
                                self.code.push_str(&format!(
                                    "  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n  store i64 {}, ptr {}, align 8, !tbaa !14\n",
                                    ai, rslot, ap, ai, cur_h, ap
                                ));
                            } else {
                                self.code
                                    .push_str(&format!("  store i64 {}, ptr {}\n", cur_h, rslot));
                            }
                            // Cascade COW uniqueness through each intermediate record field
                            for (mid_fidx, _) in resolved {
                                let child = self.fresh_tmp();
                                let uniq_child = self.fresh_tmp();
                                self.code.push_str(&format!(
                                    "  {} = call i64 @__tn_slot_get(i64 {}, i64 {})\n  {} = call i64 @__tn_rc_ensure_unique(i64 {})\n  call void @__tn_slot_set_prim(i64 {}, i64 {}, i64 {})\n",
                                    child, cur_h, mid_fidx,
                                    uniq_child, child,
                                    cur_h, mid_fidx, uniq_child
                                ));
                                cur_h = uniq_child;
                            }
                            let sk = leaf_ty.as_ref().and_then(|t| scalar_kind_of_ty(t, self.alias_bases));
                            let is_flt = leaf_ty
                                .as_ref()
                                .is_some_and(|t| is_float_type_expr(t, self.alias_bases))
                                || self.is_float_expr(value);
                            let new_fv = if *op == AssignOp::Set {
                                rhs
                            } else {
                                let cf = self.fresh_tmp();
                                self.code.push_str(&format!(
                                    "  {} = call i64 @__tn_slot_get(i64 {}, i64 {})\n",
                                    cf, cur_h, leaf_fidx
                                ));
                                self.emit_compound_op_nsw(
                                    &cf,
                                    &rhs,
                                    *op,
                                    is_flt,
                                    sk,
                                    self.is_op_proved_no_overflow(*stmt_id),
                                    assign_span.line,
                                )
                            };
                            let setter = if *op != AssignOp::Set {
                                "@__tn_slot_set_prim"
                            } else if leaf_is_rc {
                                "@__tn_slot_set_rc"
                            } else {
                                "@__tn_slot_set_prim"
                            };
                            self.code.push_str(&format!(
                                "  call void {}(i64 {}, i64 {}, i64 {})\n",
                                setter, cur_h, leaf_fidx, new_fv
                            ));
                        }
                    }
                    ExprKind::Index {
                        target: list_expr,
                        index,
                    } => {
                        let mut idx_temps = Vec::new();
                        let idx_v = self.lower_expr_borrowed(index, &mut idx_temps)?;
                        if self.terminated {
                            return Ok(());
                        }
                        self.flush_temps(&idx_temps);
                        match &list_expr.kind {
                            ExprKind::Ident(vname) => {
                                let arr_info = self
                                    .var_types
                                    .get(vname)
                                    .cloned()
                                    .and_then(|t| self.array_layout(&t));
                                if let Some((elem_ty, alen, stride, false)) = arr_info {
                                    let mut temps = Vec::new();
                                    let rhs = self.lower_expr_borrowed(value, &mut temps)?;
                                    if self.terminated {
                                        return Ok(());
                                    }
                                    self.emit_fixed_array_bounds_check(&idx_v, alen, target.id);
                                    let sk = scalar_kind_of_ty(&elem_ty, self.alias_bases);
                                    let is_flt = is_float_type_expr(&elem_ty, self.alias_bases) || self.is_float_expr(value);
                                    if let Some((stka, elem_ir, arr_count, _, hdr_words)) =
                                        self.stack_array_allocas.get(vname).cloned()
                                    {
                                        let agg_ty = format!("{{ [{} x i64], [{} x {}] }}", hdr_words, arr_count, elem_ir);
                                        let ep = if self.llvm_stack_array_elem_ty(&elem_ty).is_some() {
                                            let g = self.fresh_tmp();
                                            self.code.push_str(&format!(
                                                "  {} = getelementptr inbounds {}, ptr {}, i64 0, i32 1, i64 {}\n",
                                                g, agg_ty, stka, idx_v
                                            ));
                                            g
                                        } else {
                                            let boff = self.fresh_tmp();
                                            let dp = self.fresh_tmp();
                                            let g = self.fresh_tmp();
                                            self.code.push_str(&format!(
                                                "  {} = mul i64 {}, {}\n  {} = getelementptr inbounds {}, ptr {}, i64 0, i32 1, i64 0\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                                                boff, idx_v, stride, dp, agg_ty, stka, g, dp, boff
                                            ));
                                            g
                                        };
                                        let new_val = if *op == AssignOp::Set {
                                            rhs
                                        } else {
                                            let ce = self.emit_mem_load_ptr(&ep, 0, &elem_ty, false)?;
                                            self.emit_compound_op_nsw(&ce, &rhs, *op, is_flt, sk, self.is_op_proved_no_overflow(*stmt_id), assign_span.line)
                                        };
                                        self.emit_mem_store_ptr(&ep, 0, &new_val, &elem_ty, false)?;
                                        self.flush_temps(&temps);
                                    } else {
                                        let cur_arr = self.load_ident_val(vname)?;
                                        let uniq_arr = self.emit_ensure_unique_cstruct_or_stack(&cur_arr);
                                        let vslot = self.var_ptrs[vname].clone();
                                        if self.inout_vars.contains(vname) {
                                            let ai = self.fresh_tmp();
                                            let ap = self.fresh_tmp();
                                            self.code.push_str(&format!(
                                                "  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n  store i64 {}, ptr {}, align 8, !tbaa !14\n",
                                                ai, vslot, ap, ai, uniq_arr, ap
                                            ));
                                        } else {
                                            self.code.push_str(&format!(
                                                "  store i64 {}, ptr {}\n",
                                                uniq_arr, vslot
                                            ));
                                        }
                                        let base = self.fresh_tmp();
                                        let boff = self.fresh_tmp();
                                        let eptr = self.fresh_tmp();
                                        self.code.push_str(&format!(
                                            "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = mul i64 {}, {}\n  {} = add i64 {}, {}\n",
                                            base, uniq_arr, boff, idx_v, stride, eptr, base, boff
                                        ));
                                        let new_val = if *op == AssignOp::Set {
                                            rhs
                                        } else {
                                            let ce = self.emit_mem_load(&eptr, 0, &elem_ty, false)?;
                                            self.emit_compound_op_nsw(&ce, &rhs, *op, is_flt, sk, self.is_op_proved_no_overflow(*stmt_id), assign_span.line)
                                        };
                                        self.emit_mem_store(&eptr, 0, &new_val, &elem_ty, false)?;
                                        self.flush_temps(&temps);
                                    }
                                } else if let Some((vec_ty, elem_bytes, _)) = self
                                    .var_types
                                    .get(vname)
                                    .and_then(|t| self.flat_simd_list_info(t))
                                {
                                    // Unboxed contiguous flat `List[SimdVec]` element store (zero heap boxing!)
                                    let mut temps = Vec::new();
                                    let vv = self.lower_simd_vec_reg(value, vec_ty, elem_bytes, &mut temps)?;
                                    if self.terminated {
                                        return Ok(());
                                    }
                                    let cur_list = self.load_ident_val(vname)?;
                                    let is_always_uniq = self.always_unique_vars.contains(vname);
                                    let uniq_list = if is_always_uniq {
                                        cur_list
                                    } else {
                                        let u = self.fresh_tmp();
                                        self.code.push_str(&format!(
                                            "  {} = call i64 @__tn_rc_ensure_unique(i64 {})\n",
                                            u, cur_list
                                        ));
                                        let vslot = self.var_ptrs[vname].clone();
                                        if self.inout_vars.contains(vname) {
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
                                    let base = self.fresh_tmp();
                                    let data = self.fresh_tmp();
                                    let ep = self.fresh_tmp();
                                    if self.is_index_proved_safe(target.id) {
                                        self.code.push_str(&format!(
                                            "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 64\n  {} = getelementptr inbounds {}, ptr {}, i64 {}\n  store {} {}, ptr {}, align 16, !tbaa !16\n",
                                            base, uniq_list, data, base, ep, vec_ty, data, idx_v, vec_ty, vv, ep
                                        ));
                                    } else {
                                        let ok_l = self.fresh_lbl("fset_ok");
                                        let end_l = self.fresh_lbl("fset_end");
                                        let lp = self.fresh_tmp();
                                        let len_v = self.fresh_tmp();
                                        let in_b = self.fresh_tmp();
                                        self.code.push_str(&format!(
                                            "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  {} = getelementptr inbounds i8, ptr {}, i64 64\n  {} = getelementptr inbounds {}, ptr {}, i64 {}\n  store {} {}, ptr {}, align 16, !tbaa !16\n  br label %{}\n{}:\n",
                                            base, uniq_list, lp, base, len_v, lp, in_b, idx_v, len_v, in_b, ok_l, end_l,
                                            ok_l, data, base, ep, vec_ty, data, idx_v, vec_ty, vv, ep, end_l, end_l
                                        ));
                                    }
                                    self.flush_temps(&temps);
                                } else if let Some(is_signed) = self
                                    .var_types
                                    .get(vname)
                                    .and_then(|t| self.flat_scalar2_list_info(t))
                                {
                                    let elem_ty = self
                                        .var_types
                                        .get(vname)
                                        .and_then(|t| self.list_elem_ty(t));
                                    let mut temps = Vec::new();
                                    let rhs = self.lower_expr_borrowed_expected(value, elem_ty.as_ref(), &mut temps)?;
                                    if self.terminated {
                                        return Ok(());
                                    }
                                    let cur_list = self.load_ident_val(vname)?;
                                    let is_always_uniq = self.always_unique_vars.contains(vname);
                                    let uniq_list = if is_always_uniq {
                                        cur_list
                                    } else {
                                        let u = self.fresh_tmp();
                                        self.code.push_str(&format!(
                                            "  {} = call i64 @__tn_rc_ensure_unique(i64 {})\n",
                                            u, cur_list
                                        ));
                                        let vslot = self.var_ptrs[vname].clone();
                                        if self.inout_vars.contains(vname) {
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
                                    let is_safe = self.is_index_proved_safe(target.id);
                                    let final_v = if *op == AssignOp::Set {
                                        rhs
                                    } else {
                                        let cur = self.emit_flat_scalar2_load(&uniq_list, &idx_v, is_signed, is_safe);
                                        let sk = elem_ty.as_ref().and_then(|t| scalar_kind_of_ty(t, self.alias_bases));
                                        let is_flt = elem_ty.as_ref().is_some_and(|t| is_float_type_expr(t, self.alias_bases));
                                        self.emit_compound_op_nsw(&cur, &rhs, *op, is_flt, sk, self.is_op_proved_no_overflow(*stmt_id), assign_span.line)
                                    };
                                    self.emit_flat_scalar2_store(&uniq_list, &idx_v, &final_v, is_safe);
                                    self.flush_temps(&temps);
                                } else if let Some(is_signed) = self
                                    .var_types
                                    .get(vname)
                                    .and_then(|t| self.flat_scalar4_list_info(t))
                                {
                                    let elem_ty = self
                                        .var_types
                                        .get(vname)
                                        .and_then(|t| self.list_elem_ty(t));
                                    let mut temps = Vec::new();
                                    let rhs = self.lower_expr_borrowed_expected(value, elem_ty.as_ref(), &mut temps)?;
                                    if self.terminated {
                                        return Ok(());
                                    }
                                    let cur_list = self.load_ident_val(vname)?;
                                    let is_always_uniq = self.always_unique_vars.contains(vname);
                                    let uniq_list = if is_always_uniq {
                                        cur_list
                                    } else {
                                        let u = self.fresh_tmp();
                                        self.code.push_str(&format!(
                                            "  {} = call i64 @__tn_rc_ensure_unique(i64 {})\n",
                                            u, cur_list
                                        ));
                                        let vslot = self.var_ptrs[vname].clone();
                                        if self.inout_vars.contains(vname) {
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
                                    let is_safe = self.is_index_proved_safe(target.id);
                                    let final_v = if *op == AssignOp::Set {
                                        rhs
                                    } else {
                                        let cur = self.emit_flat_scalar4_load(&uniq_list, &idx_v, is_signed, is_safe);
                                        let sk = elem_ty.as_ref().and_then(|t| scalar_kind_of_ty(t, self.alias_bases));
                                        let is_flt = elem_ty.as_ref().is_some_and(|t| is_float_type_expr(t, self.alias_bases));
                                        self.emit_compound_op_nsw(&cur, &rhs, *op, is_flt, sk, self.is_op_proved_no_overflow(*stmt_id), assign_span.line)
                                    };
                                    self.emit_flat_scalar4_store(&uniq_list, &idx_v, &final_v, is_safe);
                                    self.flush_temps(&temps);
                                } else if let Some(pod_lay) = self
                                    .var_types
                                    .get(vname)
                                    .and_then(|t| self.flat_pod_record_list_info(t))
                                {
                                    let nfields = pod_lay.fields.len();
                                    self.slot_id += 1;
                                    let tmp_arr = format!("%fpodst_{}", self.slot_id);
                                    self.entry_allocas.push_str(&format!(
                                        "  {} = alloca [{} x i64], align 8\n",
                                        tmp_arr, nfields
                                    ));
                                    let fptr = self.fresh_tmp();
                                    self.code.push_str(&format!(
                                        "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 0\n",
                                        fptr, nfields, tmp_arr
                                    ));
                                    self.emit_eval_pod_into_fields_ptr(value, &fptr, &pod_lay)?;
                                    if self.terminated {
                                        return Ok(());
                                    }
                                    let cur_list = self.load_ident_val(vname)?;
                                    let is_always_uniq = self.always_unique_vars.contains(vname);
                                    let uniq_list = if is_always_uniq {
                                        cur_list
                                    } else {
                                        let u = self.fresh_tmp();
                                        self.code.push_str(&format!(
                                            "  {} = call i64 @__tn_rc_ensure_unique(i64 {})\n",
                                            u, cur_list
                                        ));
                                        let vslot = self.var_ptrs[vname].clone();
                                        if self.inout_vars.contains(vname) {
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
                                    let is_safe = self.is_index_proved_safe(target.id);
                                    let fpod = self.flat_pod_layout_for(&pod_lay);
                                    self.emit_flat_pod_store_from_fields_ptr(
                                        &uniq_list, &idx_v, &fptr, &fpod, is_safe,
                                    );
                                } else {
                                    let elem_ty = self
                                        .var_types
                                        .get(vname)
                                        .and_then(|t| self.list_elem_ty(t));
                                    let elem_is_rc = elem_ty
                                        .as_ref()
                                        .is_some_and(|et| self.type_is_rc(et))
                                        || self.expr_produces_rc(value);
                                    let rhs = if elem_is_rc && *op == AssignOp::Set {
                                        self.lower_expr_owned(value, elem_ty.as_ref())?
                                    } else {
                                        let mut temps = Vec::new();
                                        let v = self.lower_expr_borrowed(value, &mut temps)?;
                                        if !self.terminated {
                                            self.flush_temps(&temps);
                                        }
                                        v
                                    };
                                    if self.terminated {
                                        return Ok(());
                                    }
                                    let cur_list = self.load_ident_val(vname)?;
                                    let is_always_uniq = self.always_unique_vars.contains(vname);
                                    let uniq_list = if is_always_uniq {
                                        cur_list
                                    } else {
                                        let u = self.fresh_tmp();
                                        self.code.push_str(&format!(
                                            "  {} = call i64 @__tn_rc_ensure_unique(i64 {})\n",
                                            u, cur_list
                                        ));
                                        let vslot = self.var_ptrs[vname].clone();
                                        if self.inout_vars.contains(vname) {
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
                                    if elem_is_rc {
                                        self.code.push_str(&format!(
                                            "  call void @__tn_rc_set_rc_mask(i64 {}, i64 {})\n",
                                            uniq_list, RC_MASK_ALL as i64
                                        ));
                                    }
                                    let is_proved_safe =
                                        self.is_index_proved_safe(target.id);
                                    let getter = if is_proved_safe {
                                        "@__tn_list_get_unchecked"
                                    } else if is_always_uniq {
                                        "@__tn_list_get_nonnull"
                                    } else {
                                        "@__tn_list_get"
                                    };
                                    let sk = elem_ty.as_ref().and_then(|t| scalar_kind_of_ty(t, self.alias_bases));
                                    let is_flt = elem_ty
                                        .as_ref()
                                        .is_some_and(|t| is_float_type_expr(t, self.alias_bases))
                                        || self.is_float_expr(value);
                                    let new_val = if *op == AssignOp::Set {
                                        rhs
                                    } else {
                                        let ce = self.fresh_tmp();
                                        self.code.push_str(&format!(
                                            "  {} = call i64 {}(i64 {}, i64 {})\n",
                                            ce, getter, uniq_list, idx_v
                                        ));
                                        self.emit_compound_op_nsw(&ce, &rhs, *op, is_flt, sk, self.is_op_proved_no_overflow(*stmt_id), assign_span.line)
                                    };
                                    let setter = if *op != AssignOp::Set {
                                        if is_proved_safe {
                                            "@__tn_list_set_prim_unchecked"
                                        } else if is_always_uniq {
                                            "@__tn_list_set_prim_nonnull"
                                        } else {
                                            "@__tn_list_set_prim"
                                        }
                                    } else if elem_is_rc {
                                        "@__tn_list_set_rc"
                                    } else if elem_ty
                                        .as_ref()
                                        .is_some_and(|et| et.display_name() != "Any")
                                    {
                                        if is_proved_safe {
                                            "@__tn_list_set_prim_unchecked"
                                        } else if is_always_uniq {
                                            "@__tn_list_set_prim_nonnull"
                                        } else {
                                            "@__tn_list_set_prim"
                                        }
                                    } else {
                                        "@taut_rc_set_field"
                                    };
                                    self.code.push_str(&format!(
                                        "  call void {}(i64 {}, i64 {}, i64 {})\n",
                                        setter, uniq_list, idx_v, new_val
                                    ));
                                }
                            }
                            ExprKind::Field { target: obj, field }
                                if matches!(&obj.kind, ExprKind::Ident(_)) =>
                            {
                                let ExprKind::Ident(vname) = &obj.kind else {
                                    unreachable!()
                                };
                                let c_arr_field = match resolve_alias_ty(&self.infer_expr_type(obj), self.alias_bases) {
                                    TypeExpr::Named { name: rname, .. } => self
                                        .records
                                        .get(&rname)
                                        .and_then(|rl| rl.c_layout.as_ref())
                                        .and_then(|cl| cl.fields.iter().find(|f| f.name == *field))
                                        .and_then(|cfl| {
                                            self.array_layout(&cfl.ty).and_then(|(et, alen, stride, is_rc)| {
                                                (!is_rc).then_some((cfl.byte_offset, et, alen, stride))
                                            })
                                        }),
                                    _ => None,
                                };
                                if let Some((fld_off, elem_ty, alen, stride)) = c_arr_field {
                                    let mut temps = Vec::new();
                                    let rhs = self.lower_expr_borrowed(value, &mut temps)?;
                                    if self.terminated {
                                        return Ok(());
                                    }
                                    self.emit_fixed_array_bounds_check(&idx_v, alen, target.id);
                                    let sk = scalar_kind_of_ty(&elem_ty, self.alias_bases);
                                    let is_flt = is_float_type_expr(&elem_ty, self.alias_bases) || self.is_float_expr(value);
                                    if let Some((stk_arr, nwords, data_word_idx)) = self.stack_cstruct_allocas.get(vname).cloned() {
                                        let dp = self.fresh_tmp();
                                        let boff = self.fresh_tmp();
                                        let foff = self.fresh_tmp();
                                        let ep = self.fresh_tmp();
                                        self.code.push_str(&format!(
                                            "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n  {} = mul i64 {}, {}\n  {} = add i64 {}, {}\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                                            dp, nwords, stk_arr, data_word_idx, boff, idx_v, stride, foff, boff, fld_off, ep, dp, foff
                                        ));
                                        let new_val = if *op == AssignOp::Set {
                                            rhs
                                        } else {
                                            let ce = self.emit_mem_load_ptr(&ep, 0, &elem_ty, false)?;
                                            self.emit_compound_op_nsw(&ce, &rhs, *op, is_flt, sk, self.is_op_proved_no_overflow(*stmt_id), assign_span.line)
                                        };
                                        self.emit_mem_store_ptr(&ep, 0, &new_val, &elem_ty, false)?;
                                    } else {
                                        let cur_obj = self.load_ident_val(vname)?;
                                        let uniq_obj = self.emit_ensure_unique_cstruct_or_stack(&cur_obj);
                                        let vslot = self.var_ptrs[vname].clone();
                                        if self.inout_vars.contains(vname) {
                                            let ai = self.fresh_tmp();
                                            let ap = self.fresh_tmp();
                                            self.code.push_str(&format!(
                                                "  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n  store i64 {}, ptr {}, align 8, !tbaa !14\n",
                                                ai, vslot, ap, ai, uniq_obj, ap
                                            ));
                                        } else {
                                            self.code.push_str(&format!(
                                                "  store i64 {}, ptr {}\n",
                                                uniq_obj, vslot
                                            ));
                                        }
                                        let base = self.fresh_tmp();
                                        let boff = self.fresh_tmp();
                                        let foff = self.fresh_tmp();
                                        let eptr = self.fresh_tmp();
                                        self.code.push_str(&format!(
                                            "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = mul i64 {}, {}\n  {} = add i64 {}, {}\n  {} = add i64 {}, {}\n",
                                            base, uniq_obj, boff, idx_v, stride, foff, boff, fld_off, eptr, base, foff
                                        ));
                                        let new_val = if *op == AssignOp::Set {
                                            rhs
                                        } else {
                                            let ce = self.emit_mem_load(&eptr, 0, &elem_ty, false)?;
                                            self.emit_compound_op_nsw(&ce, &rhs, *op, is_flt, sk, self.is_op_proved_no_overflow(*stmt_id), assign_span.line)
                                        };
                                        self.emit_mem_store(&eptr, 0, &new_val, &elem_ty, false)?;
                                    }
                                    self.flush_temps(&temps);
                                    return Ok(());
                                }
                                let (fidx, fl) = self.resolve_field_layout(obj, field)?;
                                let ensure_unique_owner_and_list = |this: &mut Self| -> Result<String, String> {
                                    let cur_obj = this.load_ident_val(vname)?;
                                    let owner_uniq = this.always_unique_vars.contains(vname)
                                        || this.cur_stack_promotable.contains(vname);
                                    let uniq_obj = if owner_uniq {
                                        cur_obj
                                    } else {
                                        let u = this.fresh_tmp();
                                        this.code.push_str(&format!(
                                            "  {} = call i64 @__tn_rc_ensure_unique(i64 {})\n",
                                            u, cur_obj
                                        ));
                                        let vslot = this.var_ptrs[vname].clone();
                                        if this.inout_vars.contains(vname) {
                                            let ai = this.fresh_tmp();
                                            let ap = this.fresh_tmp();
                                            this.code.push_str(&format!(
                                                "  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n  store i64 {}, ptr {}, align 8, !tbaa !14\n",
                                                ai, vslot, ap, ai, u, ap
                                            ));
                                        } else {
                                            this.code.push_str(&format!(
                                                "  store i64 {}, ptr {}\n",
                                                u, vslot
                                            ));
                                        }
                                        u
                                    };
                                    let cur_list = this.fresh_tmp();
                                    this.code.push_str(&format!(
                                        "  {} = call i64 @__tn_slot_get(i64 {}, i64 {})\n",
                                        cur_list, uniq_obj, fidx
                                    ));
                                    if this.always_unique_fields.contains(&(vname.clone(), field.clone())) {
                                        Ok(cur_list)
                                    } else {
                                        let uniq_list = this.fresh_tmp();
                                        let chg = this.fresh_tmp();
                                        let wb_l = this.fresh_lbl("fldwb");
                                        let done_l = this.fresh_lbl("fldwbdone");
                                        this.code.push_str(&format!(
                                            "  {} = call i64 @__tn_rc_ensure_unique(i64 {})\n  {} = icmp ne i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @__tn_slot_set_prim(i64 {}, i64 {}, i64 {})\n  br label %{}\n{}:\n",
                                            uniq_list, cur_list, chg, uniq_list, cur_list, chg, wb_l, done_l,
                                            wb_l, uniq_obj, fidx, uniq_list, done_l, done_l
                                        ));
                                        Ok(uniq_list)
                                    }
                                };
                                let is_safe = self.is_index_proved_safe(target.id);
                                if let Some(is_signed) =
                                    fl.as_ref().and_then(|f| self.flat_scalar2_list_info(&f.ty))
                                {
                                    let elem_ty = fl.as_ref().and_then(|f| self.list_elem_ty(&f.ty));
                                    let mut temps = Vec::new();
                                    let rhs = self.lower_expr_borrowed(value, &mut temps)?;
                                    if self.terminated {
                                        return Ok(());
                                    }
                                    let uniq_list = ensure_unique_owner_and_list(self)?;
                                    let final_v = if *op == AssignOp::Set {
                                        rhs
                                    } else {
                                        let cur = self.emit_flat_scalar2_load(&uniq_list, &idx_v, is_signed, is_safe);
                                        let sk = elem_ty.as_ref().and_then(|t| scalar_kind_of_ty(t, self.alias_bases));
                                        let is_flt = elem_ty.as_ref().is_some_and(|t| is_float_type_expr(t, self.alias_bases));
                                        self.emit_compound_op_nsw(&cur, &rhs, *op, is_flt, sk, self.is_op_proved_no_overflow(*stmt_id), assign_span.line)
                                    };
                                    self.emit_flat_scalar2_store(&uniq_list, &idx_v, &final_v, is_safe);
                                    self.flush_temps(&temps);
                                } else if let Some(is_signed) =
                                    fl.as_ref().and_then(|f| self.flat_scalar4_list_info(&f.ty))
                                {
                                    let elem_ty = fl.as_ref().and_then(|f| self.list_elem_ty(&f.ty));
                                    let mut temps = Vec::new();
                                    let rhs = self.lower_expr_borrowed(value, &mut temps)?;
                                    if self.terminated {
                                        return Ok(());
                                    }
                                    let uniq_list = ensure_unique_owner_and_list(self)?;
                                    let final_v = if *op == AssignOp::Set {
                                        rhs
                                    } else {
                                        let cur = self.emit_flat_scalar4_load(&uniq_list, &idx_v, is_signed, is_safe);
                                        let sk = elem_ty.as_ref().and_then(|t| scalar_kind_of_ty(t, self.alias_bases));
                                        let is_flt = elem_ty.as_ref().is_some_and(|t| is_float_type_expr(t, self.alias_bases));
                                        self.emit_compound_op_nsw(&cur, &rhs, *op, is_flt, sk, self.is_op_proved_no_overflow(*stmt_id), assign_span.line)
                                    };
                                    self.emit_flat_scalar4_store(&uniq_list, &idx_v, &final_v, is_safe);
                                    self.flush_temps(&temps);
                                } else if let Some(pod_lay) =
                                    fl.as_ref().and_then(|f| self.flat_pod_record_list_info(&f.ty))
                                {
                                    let nfields = pod_lay.fields.len();
                                    self.slot_id += 1;
                                    let tmp_arr = format!("%fpodfst_{}", self.slot_id);
                                    self.entry_allocas.push_str(&format!(
                                        "  {} = alloca [{} x i64], align 8\n",
                                        tmp_arr, nfields
                                    ));
                                    let fptr = self.fresh_tmp();
                                    self.code.push_str(&format!(
                                        "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 0\n",
                                        fptr, nfields, tmp_arr
                                    ));
                                    self.emit_eval_pod_into_fields_ptr(value, &fptr, &pod_lay)?;
                                    if self.terminated {
                                        return Ok(());
                                    }
                                    let uniq_list = ensure_unique_owner_and_list(self)?;
                                    let fpod = self.flat_pod_layout_for(&pod_lay);
                                    self.emit_flat_pod_store_from_fields_ptr(
                                        &uniq_list, &idx_v, &fptr, &fpod, is_safe,
                                    );
                                } else {
                                    let elem_ty = fl.as_ref().and_then(|f| self.list_elem_ty(&f.ty));
                                    let elem_is_rc = elem_ty
                                        .as_ref()
                                        .is_some_and(|et| self.type_is_rc(et))
                                        || self.expr_produces_rc(value);
                                    let rhs = if elem_is_rc && *op == AssignOp::Set {
                                        self.lower_expr_owned(value, elem_ty.as_ref())?
                                    } else {
                                        let mut temps = Vec::new();
                                        let v = self.lower_expr_borrowed(value, &mut temps)?;
                                        if !self.terminated {
                                            self.flush_temps(&temps);
                                        }
                                        v
                                    };
                                    if self.terminated {
                                        return Ok(());
                                    }
                                    let uniq_list = ensure_unique_owner_and_list(self)?;
                                    if elem_is_rc {
                                        self.code.push_str(&format!(
                                            "  call void @__tn_rc_set_rc_mask(i64 {}, i64 {})\n",
                                            uniq_list, RC_MASK_ALL as i64
                                        ));
                                    }
                                    let sk = elem_ty.as_ref().and_then(|t| scalar_kind_of_ty(t, self.alias_bases));
                                    let is_flt = elem_ty
                                        .as_ref()
                                        .is_some_and(|t| is_float_type_expr(t, self.alias_bases))
                                        || self.is_float_expr(value);
                                    let getter = if is_safe {
                                        "@__tn_list_get_unchecked"
                                    } else {
                                        "@__tn_list_get"
                                    };
                                    let new_val = if *op == AssignOp::Set {
                                        rhs
                                    } else {
                                        let ce = self.fresh_tmp();
                                        self.code.push_str(&format!(
                                            "  {} = call i64 {}(i64 {}, i64 {})\n",
                                            ce, getter, uniq_list, idx_v
                                        ));
                                        self.emit_compound_op_nsw(&ce, &rhs, *op, is_flt, sk, self.is_op_proved_no_overflow(*stmt_id), assign_span.line)
                                    };
                                    let setter = if *op != AssignOp::Set {
                                        if is_safe { "@__tn_list_set_prim_unchecked" } else { "@__tn_list_set_prim" }
                                    } else if elem_is_rc {
                                        "@__tn_list_set_rc"
                                    } else if elem_ty
                                        .as_ref()
                                        .is_some_and(|et| et.display_name() != "Any")
                                    {
                                        if is_safe { "@__tn_list_set_prim_unchecked" } else { "@__tn_list_set_prim" }
                                    } else {
                                        "@taut_rc_set_field"
                                    };
                                    self.code.push_str(&format!(
                                        "  call void {}(i64 {}, i64 {}, i64 {})\n",
                                        setter, uniq_list, idx_v, new_val
                                    ));
                                }
                            }
                            _ => {}
                        }
                    }
                    _ => {}
        }
        Ok(())
    }
}
