use super::*;

impl<'a> LlvmFnGen<'a> {
    pub(super) fn lower_expr_fresh(
        &mut self,
        expr: &Expr,
        expected_ty: Option<&TypeExpr>,
    ) -> Result<String, String> {
        match &expr.kind {
            ExprKind::Int(n) => Ok(n.to_string()),
            ExprKind::UnitValue { value, unit } => {
                Ok(taut_syntax::unit_value_scaled(*value, unit).to_string())
            }
            ExprKind::Float(x) => Ok(self.emit_float_lit_for_expected(*x, expected_ty)),
            ExprKind::Bool(b) => Ok(if *b { "1" } else { "0" }.into()),
            ExprKind::Str(s) => {
                let gname = self.intern_string_global(s);
                let obj = self.fresh_tmp();
                self.code
                    .push_str(&format!("  {} = ptrtoint ptr @{} to i64\n", obj, gname));
                Ok(obj)
            }
            ExprKind::CStr(bytes) => {
                let gname = self.intern_cstr_global(bytes);
                let ptr = self.fresh_tmp();
                self.code
                    .push_str(&format!("  {} = ptrtoint ptr @{} to i64\n", ptr, gname));
                Ok(ptr)
            }
            ExprKind::RecordLit { name, fields, .. } => {
                let layout = self
                    .records
                    .get(name)
                    .cloned()
                    .ok_or_else(|| format!("unknown record `{}`", name))?;
                if let Some(c_lay) = &layout.c_layout {
                    let obj = self.emit_cstruct_alloc(c_lay.size, c_lay.align);
                    let base = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n",
                        base, obj
                    ));
                    self.temp_rc_scopes.push(vec![obj.clone()]);
                    for (fname, fexpr) in fields {
                        if let Some(cfl) = c_lay.fields.iter().find(|f| f.name == *fname) {
                            let mut temps = Vec::new();
                            let v = self.lower_expr_borrowed_expected(fexpr, Some(&cfl.ty), &mut temps)?;
                            if self.terminated {
                                self.temp_rc_scopes.pop();
                                return Ok("0".into());
                            }
                            self.emit_mem_store(&base, cfl.byte_offset as i64, &v, &cfl.ty, false)?;
                            self.flush_temps(&temps);
                        }
                    }
                    self.temp_rc_scopes.pop();
                    return Ok(obj);
                }
                let obj = self.fresh_tmp();
                if !layout.rc_mask_words.is_empty() {
                    let gname = self.intern_rcmask_global(&layout.rc_mask_words);
                    let bm_ptr = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = ptrtoint ptr @{} to i64\n  {} = call i64 @taut_rc_alloc_overflow(i64 {}, i64 {}, i64 {})\n",
                        bm_ptr,
                        gname,
                        obj,
                        layout.tag,
                        layout.fields.len(),
                        bm_ptr
                    ));
                } else {
                    self.code.push_str(&format!(
                        "  {} = call i64 @taut_rc_alloc(i64 {}, i64 {})\n",
                        obj,
                        layout.tag,
                        layout.fields.len()
                    ));
                    if layout.rc_mask != 0 {
                        self.code.push_str(&format!(
                            "  call void @__tn_rc_set_rc_mask(i64 {}, i64 {})\n",
                            obj, layout.rc_mask
                        ));
                    }
                }
                self.temp_rc_scopes.push(vec![obj.clone()]);
                for (fname, fexpr) in fields {
                    if let Some((idx, fl)) = layout
                        .fields
                        .iter()
                        .enumerate()
                        .find(|(_, f)| f.name == *fname)
                    {
                        let fv = if fl.is_rc {
                            self.lower_expr_owned(fexpr, Some(&fl.ty))?
                        } else {
                            let mut temps = Vec::new();
                            let v = self.lower_expr_borrowed_expected(fexpr, Some(&fl.ty), &mut temps)?;
                            if !self.terminated {
                                self.flush_temps(&temps);
                            }
                            v
                        };
                        if self.terminated {
                            self.temp_rc_scopes.pop();
                            return Ok("0".into());
                        }
                        self.code.push_str(&format!(
                            "  call void @__tn_slot_set_prim(i64 {}, i64 {}, i64 {})\n",
                            obj, idx, fv
                        ));
                    }
                }
                self.temp_rc_scopes.pop();
                Ok(obj)
            }
            ExprKind::ArrayRepeat { value, len } => {
                let arr_ty = expected_ty
                    .cloned()
                    .filter(|t| matches!(resolve_alias_ty(t, self.alias_bases), TypeExpr::Array { .. }))
                    .unwrap_or_else(|| TypeExpr::Array {
                        elem: Box::new(self.infer_expr_type(value)),
                        len: *len,
                        span: expr.span,
                    });
                let (elem_ty, alen, stride, elem_is_rc) = self.array_layout(&arr_ty).unwrap();
                if !elem_is_rc {
                    let mut temps = Vec::new();
                    let val = self.lower_expr_borrowed_expected(value, Some(&elem_ty), &mut temps)?;
                    if self.terminated {
                        return Ok("0".into());
                    }
                    let total_bytes = alen * stride;
                    let (_, elem_align) = self.layout_engine.size_and_align(&elem_ty);
                    let obj = self.emit_cstruct_alloc(total_bytes, elem_align);
                    let base = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n",
                        base, obj
                    ));
                    if alen <= 16 {
                        for idx in 0..alen {
                            self.emit_mem_store(&base, (idx * stride) as i64, &val, &elem_ty, false)?;
                        }
                    } else {
                        self.slot_id += 1;
                        let islot = format!("%arrep_{}", self.slot_id);
                        self.entry_allocas.push_str(&format!("  {} = alloca i64\n", islot));
                        let hdr = self.fresh_lbl("arr_hdr");
                        let bdy = self.fresh_lbl("arr_bdy");
                        let end = self.fresh_lbl("arr_end");
                        self.code.push_str(&format!(
                            "  store i64 0, ptr {}\n  br label %{}\n{}:\n",
                            islot, hdr, hdr
                        ));
                        let cur = self.fresh_tmp();
                        let cmp = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = load i64, ptr {}\n  {} = icmp slt i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n",
                            cur, islot, cmp, cur, alen, cmp, bdy, end, bdy
                        ));
                        let boff = self.fresh_tmp();
                        let eptr = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = mul i64 {}, {}\n  {} = add i64 {}, {}\n",
                            boff, cur, stride, eptr, base, boff
                        ));
                        self.emit_mem_store(&eptr, 0, &val, &elem_ty, false)?;
                        let nxt = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = add i64 {}, 1\n  store i64 {}, ptr {}\n  br label %{}\n{}:\n",
                            nxt, cur, nxt, islot, hdr, end
                        ));
                    }
                    self.flush_temps(&temps);
                    return Ok(obj);
                }
                let mut temps = Vec::new();
                let init_v = self.lower_expr_borrowed(value, &mut temps)?;
                if self.terminated {
                    return Ok("0".into());
                }
                let res = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = call i64 @taut_list_filled(i64 {}, i64 {}, i64 1)\n",
                    res, alen, init_v
                ));
                self.flush_temps(&temps);
                Ok(res)
            }
            ExprKind::Cast { expr: inner, ty } | ExprKind::TryCast { expr: inner, ty } => {
                if let ExprKind::Float(x) = &inner.kind {
                    if is_f32_type_expr(ty, self.alias_bases) {
                        return Ok(((*x as f32).to_bits() as i64).to_string());
                    }
                }
                let src_ty = self.infer_expr_type(inner);
                let mut temps = Vec::new();
                let v = self.lower_expr_borrowed(inner, &mut temps)?;
                if self.terminated {
                    return Ok("0".into());
                }
                self.flush_temps(&temps);
                Ok(self.emit_cast(&v, &src_ty, ty))
            }
            ExprKind::List(elems) => {
                if let Some(exp) = expected_ty {
                    if let Some((elem_ty, alen, stride, false)) = self.array_layout(exp) {
                        let (_, elem_align) = self.layout_engine.size_and_align(&elem_ty);
                        if elem_align <= 8 && !elems.is_empty() && elems.len() == alen && matches!(stride, 1 | 2 | 4 | 8) {
                            if let Some(raw_bytes) = self.try_pack_const_scalar_bytes(elems, Some(&elem_ty), stride) {
                                let total_bytes = (alen * stride) as i64;
                                let cap_words = ((alen * stride).div_ceil(8).max(1)) as i64;
                                let gname = self.intern_const_obj_global(12, total_bytes, cap_words, raw_bytes);
                                let obj = self.fresh_tmp();
                                self.code.push_str(&format!("  {} = ptrtoint ptr @{} to i64\n", obj, gname));
                                return Ok(obj);
                            }
                        }
                        let total_bytes = alen * stride;
                        let obj = self.emit_cstruct_alloc(total_bytes, elem_align);
                        let base = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n",
                            base, obj
                        ));
                        self.temp_rc_scopes.push(vec![obj.clone()]);
                        for (idx, e) in elems.iter().enumerate() {
                            let mut temps = Vec::new();
                            let v = self.lower_expr_borrowed_expected(e, Some(&elem_ty), &mut temps)?;
                            if self.terminated {
                                self.temp_rc_scopes.pop();
                                return Ok("0".into());
                            }
                            self.emit_mem_store(&base, (idx * stride) as i64, &v, &elem_ty, false)?;
                            self.flush_temps(&temps);
                        }
                        self.temp_rc_scopes.pop();
                        return Ok(obj);
                    }
                }
                if let Some((vec_ty, elem_bytes, _)) = expected_ty
                    .and_then(|t| self.flat_simd_list_info(t))
                    .or_else(|| elems.first().and_then(|e| self.simd_elem_info(&self.infer_expr_type(e))))
                {
                    let obj = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @taut_flat_list_filled(i64 {}, i64 {}, ptr null)\n",
                        obj,
                        elems.len(),
                        elem_bytes
                    ));
                    let base = self.fresh_tmp();
                    let data = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 64\n",
                        base, obj, data, base
                    ));
                    self.temp_rc_scopes.push(vec![obj.clone()]);
                    for (idx, e) in elems.iter().enumerate() {
                        let mut temps = Vec::new();
                        let vv = self.lower_simd_vec_reg(e, vec_ty, elem_bytes, &mut temps)?;
                        if self.terminated {
                            self.temp_rc_scopes.pop();
                            return Ok("0".into());
                        }
                        let ep = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = getelementptr inbounds {}, ptr {}, i64 {}\n  store {} {}, ptr {}, align 16, !tbaa !16\n",
                            ep, vec_ty, data, idx, vec_ty, vv, ep
                        ));
                        self.flush_temps(&temps);
                    }
                    self.temp_rc_scopes.pop();
                    return Ok(obj);
                }
                if expected_ty
                    .and_then(|t| self.flat_scalar2_list_info(t))
                    .or_else(|| elems.first().and_then(|e| self.scalar2_elem_info(&self.infer_expr_type(e))))
                    .is_some()
                {
                    let exp_et = expected_ty.and_then(|t| self.list_elem_ty(t));
                    if !elems.is_empty() {
                        if let Some(raw_bytes) = self.try_pack_const_scalar_bytes(elems, exp_et.as_ref(), 2) {
                            let cap_words = ((elems.len() * 2).div_ceil(8).max(1)) as i64;
                            let gname = self.intern_const_obj_global(20, elems.len() as i64, cap_words, raw_bytes);
                            let obj = self.fresh_tmp();
                            self.code.push_str(&format!("  {} = ptrtoint ptr @{} to i64\n", obj, gname));
                            return Ok(obj);
                        }
                    }
                    let obj = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @taut_flat_list_filled(i64 {}, i64 2, ptr null)\n",
                        obj,
                        elems.len()
                    ));
                    let base = self.fresh_tmp();
                    let data = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n",
                        base, obj, data, base
                    ));
                    self.temp_rc_scopes.push(vec![obj.clone()]);
                    for (idx, e) in elems.iter().enumerate() {
                        let mut temps = Vec::new();
                        let vv = self.lower_expr_borrowed_expected(e, exp_et.as_ref(), &mut temps)?;
                        if self.terminated {
                            self.temp_rc_scopes.pop();
                            return Ok("0".into());
                        }
                        let v16 = self.fresh_tmp();
                        let ep = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = trunc i64 {} to i16\n  {} = getelementptr inbounds i16, ptr {}, i64 {}\n  store i16 {}, ptr {}, align 2, !tbaa !16\n",
                            v16, vv, ep, data, idx, v16, ep
                        ));
                        self.flush_temps(&temps);
                    }
                    self.temp_rc_scopes.pop();
                    return Ok(obj);
                }
                if expected_ty
                    .and_then(|t| self.flat_scalar4_list_info(t))
                    .or_else(|| elems.first().and_then(|e| self.scalar4_elem_info(&self.infer_expr_type(e))))
                    .is_some()
                {
                    let exp_et = expected_ty.and_then(|t| self.list_elem_ty(t));
                    if !elems.is_empty() {
                        if let Some(raw_bytes) = self.try_pack_const_scalar_bytes(elems, exp_et.as_ref(), 4) {
                            let cap_words = ((elems.len() * 4).div_ceil(8).max(1)) as i64;
                            let gname = self.intern_const_obj_global(19, elems.len() as i64, cap_words, raw_bytes);
                            let obj = self.fresh_tmp();
                            self.code.push_str(&format!("  {} = ptrtoint ptr @{} to i64\n", obj, gname));
                            return Ok(obj);
                        }
                    }
                    let obj = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @taut_flat_list_filled(i64 {}, i64 4, ptr null)\n",
                        obj,
                        elems.len()
                    ));
                    let base = self.fresh_tmp();
                    let data = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 40\n",
                        base, obj, data, base
                    ));
                    self.temp_rc_scopes.push(vec![obj.clone()]);
                    for (idx, e) in elems.iter().enumerate() {
                        let mut temps = Vec::new();
                        let vv = self.lower_expr_borrowed_expected(e, exp_et.as_ref(), &mut temps)?;
                        if self.terminated {
                            self.temp_rc_scopes.pop();
                            return Ok("0".into());
                        }
                        let v32 = self.fresh_tmp();
                        let ep = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = trunc i64 {} to i32\n  {} = getelementptr inbounds i32, ptr {}, i64 {}\n  store i32 {}, ptr {}, align 4, !tbaa !16\n",
                            v32, vv, ep, data, idx, v32, ep
                        ));
                        self.flush_temps(&temps);
                    }
                    self.temp_rc_scopes.pop();
                    return Ok(obj);
                }
                if let Some(pod_lay) = expected_ty
                    .and_then(|t| self.flat_pod_record_list_info(t))
                    .or_else(|| elems.first().and_then(|e| self.pod_record_elem_info(&self.infer_expr_type(e))))
                {
                    let nfields = pod_lay.fields.len();
                    let fpod = self.flat_pod_layout_for(&pod_lay);
                    let elem_bytes = fpod.elem_bytes;
                    let obj = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @taut_flat_pod_list_filled(i64 {}, i64 {}, ptr null)\n",
                        obj,
                        elems.len(),
                        elem_bytes
                    ));
                    if !elems.is_empty() {
                        let base = self.fresh_tmp();
                        let data = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 64\n",
                            base, obj, data, base
                        ));
                        self.temp_rc_scopes.push(vec![obj.clone()]);
                        for (idx, e) in elems.iter().enumerate() {
                            self.slot_id += 1;
                            let tmp_arr = format!("%fpodlit_{}", self.slot_id);
                            self.entry_allocas.push_str(&format!(
                                "  {} = alloca [{} x i64], align 8\n",
                                tmp_arr, nfields
                            ));
                            let fptr = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 0\n",
                                fptr, nfields, tmp_arr
                            ));
                            self.emit_eval_pod_into_fields_ptr(e, &fptr, &pod_lay)?;
                            if self.terminated {
                                self.temp_rc_scopes.pop();
                                return Ok("0".into());
                            }
                            let elem_ptr = if idx == 0 {
                                data.clone()
                            } else {
                                let ep = self.fresh_tmp();
                                self.code.push_str(&format!(
                                    "  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                                    ep, data, idx * elem_bytes
                                ));
                                ep
                            };
                            self.emit_pack_fields_to_packed(&fptr, &elem_ptr, &fpod, "!16");
                        }
                        self.temp_rc_scopes.pop();
                    }
                    return Ok(obj);
                }
                let exp_elem_ty = expected_ty.and_then(|t| self.list_elem_ty(t));
                let elem_is_rc = exp_elem_ty
                    .as_ref()
                    .is_some_and(|et| self.type_is_rc(et))
                    || elems.iter().any(|e| self.expr_produces_rc(e));
                if !elem_is_rc && !elems.is_empty() {
                    if let Some(raw_bytes) = self.try_pack_const_scalar_bytes(elems, exp_elem_ty.as_ref(), 8) {
                        let n = elems.len() as i64;
                        let gname = self.intern_const_obj_global(TAG_LIST, n, n, raw_bytes);
                        let obj = self.fresh_tmp();
                        self.code.push_str(&format!("  {} = ptrtoint ptr @{} to i64\n", obj, gname));
                        return Ok(obj);
                    }
                }
                let obj = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = call i64 @taut_rc_alloc(i64 {}, i64 {})\n",
                    obj,
                    TAG_LIST,
                    elems.len()
                ));
                if elem_is_rc {
                    self.code.push_str(&format!(
                        "  call void @__tn_rc_set_rc_mask(i64 {}, i64 {})\n",
                        obj, RC_MASK_ALL as i64
                    ));
                }
                self.temp_rc_scopes.push(vec![obj.clone()]);
                for (idx, e) in elems.iter().enumerate() {
                    let ev = if elem_is_rc {
                        self.lower_expr_owned(e, exp_elem_ty.as_ref())?
                    } else {
                        let mut temps = Vec::new();
                        let v = self.lower_expr_borrowed(e, &mut temps)?;
                        if !self.terminated {
                            self.flush_temps(&temps);
                        }
                        v
                    };
                    if self.terminated {
                        self.temp_rc_scopes.pop();
                        return Ok("0".into());
                    }
                    self.code.push_str(&format!(
                        "  call void @__tn_list_set_prim_unchecked(i64 {}, i64 {}, i64 {})\n",
                        obj, idx, ev
                    ));
                }
                self.temp_rc_scopes.pop();
                Ok(obj)
            }
            ExprKind::Tuple(elems) => {
                let exp_elems = expected_ty.and_then(|t| match resolve_alias_ty(t, self.alias_bases) {
                    TypeExpr::Tuple(es, _) => Some(es),
                    _ => None,
                });
                let obj = self.fresh_tmp();
                let mut rc_mask = 0u64;
                let mut rc_indices: Vec<usize> = Vec::new();
                for (idx, e) in elems.iter().enumerate() {
                    let ety = exp_elems.as_ref().and_then(|es| es.get(idx));
                    let is_rc = ety.is_some_and(|t| self.type_is_rc(t)) || self.expr_produces_rc(e);
                    if is_rc {
                        rc_indices.push(idx);
                        if idx < 64 {
                            rc_mask |= 1u64 << idx;
                        }
                    }
                }
                if rc_indices.iter().any(|&i| i >= 64) {
                    let num_words = elems.len().div_ceil(64).max(1);
                    let mut words = vec![0u64; num_words];
                    for idx in rc_indices {
                        words[idx >> 6] |= 1u64 << (idx & 63);
                    }
                    let gname = self.intern_rcmask_global(&words);
                    let bm_ptr = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = ptrtoint ptr @{} to i64\n  {} = call i64 @taut_rc_alloc_overflow(i64 {}, i64 {}, i64 {})\n",
                        bm_ptr,
                        gname,
                        obj,
                        TAG_TUPLE,
                        elems.len(),
                        bm_ptr
                    ));
                } else {
                    self.code.push_str(&format!(
                        "  {} = call i64 @taut_rc_alloc(i64 {}, i64 {})\n",
                        obj,
                        TAG_TUPLE,
                        elems.len()
                    ));
                    if rc_mask != 0 {
                        self.code.push_str(&format!(
                            "  call void @__tn_rc_set_rc_mask(i64 {}, i64 {})\n",
                            obj, rc_mask as i64
                        ));
                    }
                }
                self.temp_rc_scopes.push(vec![obj.clone()]);
                for (idx, e) in elems.iter().enumerate() {
                    let ety = exp_elems.as_ref().and_then(|es| es.get(idx));
                    let is_rc = ety.is_some_and(|t| self.type_is_rc(t)) || self.expr_produces_rc(e);
                    let ev = if is_rc {
                        self.lower_expr_owned(e, ety)?
                    } else {
                        let mut temps = Vec::new();
                        let v = self.lower_expr_borrowed(e, &mut temps)?;
                        if !self.terminated {
                            self.flush_temps(&temps);
                        }
                        v
                    };
                    if self.terminated {
                        self.temp_rc_scopes.pop();
                        return Ok("0".into());
                    }
                    self.code.push_str(&format!(
                        "  call void @__tn_slot_set_prim(i64 {}, i64 {}, i64 {})\n",
                        obj, idx, ev
                    ));
                }
                self.temp_rc_scopes.pop();
                Ok(obj)
            }
            ExprKind::Unary { op, expr: inner } => {
                if *op == UnOp::Neg {
                    if matches!(inner.kind, ExprKind::Int(n) if n == i64::MIN) {
                        return Ok("-9223372036854775808".to_string());
                    }
                    if let ExprKind::Float(x) = inner.kind {
                        if matches!(
                            expected_ty.and_then(|t| scalar_kind_of_ty(t, self.alias_bases)),
                            Some(ScalarKind::F32 | ScalarKind::F16 | ScalarKind::BF16)
                        ) {
                            return Ok(self.emit_float_lit_for_expected(-x, expected_ty));
                        }
                    }
                }
                let sk = self.scalar_kind_of_expr(inner);
                let is_flt = self.is_float_expr(inner);
                let mut temps = Vec::new();
                let v = self.lower_expr_borrowed(inner, &mut temps)?;
                if self.terminated {
                    return Ok("0".into());
                }
                self.flush_temps(&temps);
                let r = self.fresh_tmp();
                match op {
                    UnOp::Neg => {
                        if matches!(sk, Some(ScalarKind::F16 | ScalarKind::BF16)) {
                            self.code.push_str(&format!("  {} = xor i64 {}, 32768\n", r, v));
                        } else if sk == Some(ScalarKind::F32) {
                            let t32 = self.fresh_tmp();
                            let fv = self.fresh_tmp();
                            let nf = self.fresh_tmp();
                            let b32 = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = trunc i64 {} to i32\n  {} = bitcast i32 {} to float\n  {} = fneg float {}\n  {} = bitcast float {} to i32\n  {} = zext i32 {} to i64\n",
                                t32, v, fv, t32, nf, fv, b32, nf, r, b32
                            ));
                        } else if is_flt {
                            let fv = self.fresh_tmp();
                            let nf = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = bitcast i64 {} to double\n  {} = fneg double {}\n  {} = bitcast double {} to i64\n",
                                fv, v, nf, fv, r, nf
                            ));
                        } else {
                            let is_proved_no_ov = self.is_op_proved_no_overflow(expr.id);
                            let nr = self.emit_checked_int_neg(&v, sk, is_proved_no_ov, expr.span.line);
                            if let Some(k) = sk {
                                return Ok(self.normalize_scalar(&nr, k));
                            }
                            return Ok(nr);
                        }
                    }
                    UnOp::BitNot => {
                        self.code.push_str(&format!("  {} = xor i64 {}, -1\n", r, v));
                        if let Some(k) = sk {
                            return Ok(self.normalize_scalar(&r, k));
                        }
                    }
                    UnOp::Not => {
                        let c = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = icmp eq i64 {}, 0\n  {} = zext i1 {} to i64\n",
                            c, v, r, c
                        ));
                    }
                }
                Ok(r)
            }
            ExprKind::Binary {
                op: BinOp::And,
                left,
                right,
            } => {
                self.slot_id += 1;
                let slot = format!("%and_{}", self.slot_id);
                self.entry_allocas.push_str(&format!(
                    "  {} = alloca i64\n  store i64 0, ptr {}\n",
                    slot, slot
                ));
                let mut ltemps = Vec::new();
                let l = self.lower_expr_borrowed(left, &mut ltemps)?;
                if self.terminated {
                    return Ok(l);
                }
                self.flush_temps(&ltemps);
                let lb = self.fresh_tmp();
                let rhs_l = self.fresh_lbl("and_rhs");
                let end_l = self.fresh_lbl("and_end");
                self.code.push_str(&format!(
                    "  store i64 0, ptr {}\n  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n",
                    slot, lb, l, lb, rhs_l, end_l, rhs_l
                ));
                let mut rtemps = Vec::new();
                let r = self.lower_expr_borrowed(right, &mut rtemps)?;
                if !self.terminated {
                    self.flush_temps(&rtemps);
                    let rb = self.fresh_tmp();
                    let rz = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = icmp ne i64 {}, 0\n  {} = zext i1 {} to i64\n  store i64 {}, ptr {}\n  br label %{}\n",
                        rb, r, rz, rb, rz, slot, end_l
                    ));
                }
                self.terminated = false;
                self.code.push_str(&format!("{}:\n", end_l));
                let out = self.fresh_tmp();
                self.code
                    .push_str(&format!("  {} = load i64, ptr {}\n", out, slot));
                Ok(out)
            }
            ExprKind::Binary {
                op: BinOp::Or,
                left,
                right,
            } => {
                self.slot_id += 1;
                let slot = format!("%or_{}", self.slot_id);
                self.entry_allocas.push_str(&format!(
                    "  {} = alloca i64\n  store i64 0, ptr {}\n",
                    slot, slot
                ));
                let mut ltemps = Vec::new();
                let l = self.lower_expr_borrowed(left, &mut ltemps)?;
                if self.terminated {
                    return Ok(l);
                }
                self.flush_temps(&ltemps);
                let lb = self.fresh_tmp();
                let rhs_l = self.fresh_lbl("or_rhs");
                let end_l = self.fresh_lbl("or_end");
                self.code.push_str(&format!(
                    "  store i64 1, ptr {}\n  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n",
                    slot, lb, l, lb, end_l, rhs_l, rhs_l
                ));
                let mut rtemps = Vec::new();
                let r = self.lower_expr_borrowed(right, &mut rtemps)?;
                if !self.terminated {
                    self.flush_temps(&rtemps);
                    let rb = self.fresh_tmp();
                    let rz = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = icmp ne i64 {}, 0\n  {} = zext i1 {} to i64\n  store i64 {}, ptr {}\n  br label %{}\n",
                        rb, r, rz, rb, rz, slot, end_l
                    ));
                }
                self.terminated = false;
                self.code.push_str(&format!("{}:\n", end_l));
                let out = self.fresh_tmp();
                self.code
                    .push_str(&format!("  {} = load i64, ptr {}\n", out, slot));
                Ok(out)
            }
            ExprKind::Binary {
                op: BinOp::Implies,
                left,
                right,
            } => {
                self.slot_id += 1;
                let slot = format!("%imp_{}", self.slot_id);
                self.entry_allocas.push_str(&format!(
                    "  {} = alloca i64\n  store i64 0, ptr {}\n",
                    slot, slot
                ));
                let mut ltemps = Vec::new();
                let l = self.lower_expr_borrowed(left, &mut ltemps)?;
                if self.terminated {
                    return Ok(l);
                }
                self.flush_temps(&ltemps);
                let lb = self.fresh_tmp();
                let rhs_l = self.fresh_lbl("imp_rhs");
                let end_l = self.fresh_lbl("imp_end");
                // `left => right`: store 1 (true); if `left != 0`, branch to `rhs_l`, else short-circuit to `end_l`!
                self.code.push_str(&format!(
                    "  store i64 1, ptr {}\n  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n",
                    slot, lb, l, lb, rhs_l, end_l, rhs_l
                ));
                let mut rtemps = Vec::new();
                let r = self.lower_expr_borrowed(right, &mut rtemps)?;
                if !self.terminated {
                    self.flush_temps(&rtemps);
                    let rb = self.fresh_tmp();
                    let rz = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = icmp ne i64 {}, 0\n  {} = zext i1 {} to i64\n  store i64 {}, ptr {}\n  br label %{}\n",
                        rb, r, rz, rb, rz, slot, end_l
                    ));
                }
                self.terminated = false;
                self.code.push_str(&format!("{}:\n", end_l));
                let out = self.fresh_tmp();
                self.code
                    .push_str(&format!("  {} = load i64, ptr {}\n", out, slot));
                Ok(out)
            }
            ExprKind::Binary { op, left, right } => {
                let hir_text_cmp = matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
                    && self.text_cmp_nodes.contains(&expr.id);
                let tcmp = hir_text_cmp || self.is_text_expr(left) || self.is_text_expr(right);
                let lk = self.scalar_kind_of_expr(left);
                let rk = self.scalar_kind_of_expr(right);
                let eff_sk = match (lk, rk) {
                    (Some(ScalarKind::I64), Some(k)) if k != ScalarKind::I64 && matches!(left.kind, ExprKind::Int(_)) => Some(k),
                    (Some(ScalarKind::F32), _) | (_, Some(ScalarKind::F32)) => Some(ScalarKind::F32),
                    (Some(ScalarKind::F16), _) | (_, Some(ScalarKind::F16)) => Some(ScalarKind::F16),
                    (Some(ScalarKind::BF16), _) | (_, Some(ScalarKind::BF16)) => Some(ScalarKind::BF16),
                    (Some(k), _) => Some(k),
                    (None, k) => k,
                };
                let eff_ty_opt: Option<TypeExpr> = match eff_sk {
                    Some(ScalarKind::F32) => Some(named_ty("Float32")),
                    Some(ScalarKind::F16) => Some(named_ty("Float16")),
                    Some(ScalarKind::BF16) => Some(named_ty("BFloat16")),
                    _ => None,
                };
                let float_op = self.is_float_expr(left) || self.is_float_expr(right);
                let mut ltemps = Vec::new();
                let l = self.lower_expr_borrowed_expected(left, eff_ty_opt.as_ref(), &mut ltemps)?;
                if self.terminated {
                    return Ok("0".into());
                }
                self.temp_rc_scopes.push(ltemps);
                let mut rtemps = Vec::new();
                let r = self.lower_expr_borrowed_expected(right, eff_ty_opt.as_ref(), &mut rtemps)?;
                let mut temps = self.temp_rc_scopes.pop().unwrap();
                if self.terminated {
                    return Ok("0".into());
                }
                temps.extend(rtemps);
                if *op == BinOp::Concat {
                    let res = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @taut_str_concat(i64 {}, i64 {})\n",
                        res, l, r
                    ));
                    self.flush_temps(&temps);
                    return Ok(res);
                }
                if tcmp && matches!(op, BinOp::Eq | BinOp::Ne) {
                    let eq = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @__tn_text_eq(i64 {}, i64 {})\n",
                        eq, l, r
                    ));
                    self.flush_temps(&temps);
                    if *op == BinOp::Eq {
                        return Ok(eq);
                    }
                    let c = self.fresh_tmp();
                    let res = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = icmp eq i64 {}, 0\n  {} = zext i1 {} to i64\n",
                        c, eq, res, c
                    ));
                    return Ok(res);
                }
                if tcmp && matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) {
                    let cmp = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @taut_text_cmp(i64 {}, i64 {})\n",
                        cmp, l, r
                    ));
                    self.flush_temps(&temps);
                    let pred = match op {
                        BinOp::Lt => "slt",
                        BinOp::Le => "sle",
                        BinOp::Gt => "sgt",
                        _ => "sge",
                    };
                    let c = self.fresh_tmp();
                    let res = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = icmp {} i64 {}, 0\n  {} = zext i1 {} to i64\n",
                        c, pred, cmp, res, c
                    ));
                    return Ok(res);
                }
                self.flush_temps(&temps);
                if matches!(eff_sk, Some(ScalarKind::F16 | ScalarKind::BF16)) {
                    let is_f16 = eff_sk == Some(ScalarKind::F16);
                    let lf = if is_f16 { self.emit_f16_to_float(&l) } else { self.emit_bf16_to_float(&l) };
                    let rf = if is_f16 { self.emit_f16_to_float(&r) } else { self.emit_bf16_to_float(&r) };
                    match op {
                        BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div => {
                            let fop = match op {
                                BinOp::Add => "fadd",
                                BinOp::Sub => "fsub",
                                BinOp::Mul => "fmul",
                                BinOp::Div => "fdiv",
                                _ => unreachable!(),
                            };
                            let fres = self.fresh_tmp();
                            self.code.push_str(&format!("  {} = {} float {}, {}\n", fres, fop, lf, rf));
                            let out = if is_f16 {
                                self.emit_float_to_f16(&fres)
                            } else {
                                self.emit_float_to_bf16(&fres)
                            };
                            return Ok(out);
                        }
                        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                            let pred = match op {
                                BinOp::Eq => "oeq",
                                BinOp::Ne => "une",
                                BinOp::Lt => "olt",
                                BinOp::Le => "ole",
                                BinOp::Gt => "ogt",
                                BinOp::Ge => "oge",
                                _ => unreachable!(),
                            };
                            let c = self.fresh_tmp();
                            let res = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = fcmp {} float {}, {}\n  {} = zext i1 {} to i64\n",
                                c, pred, lf, rf, res, c
                            ));
                            return Ok(res);
                        }
                        other => return Err(format!("unsupported float16/bfloat16 op {:?} in LLVM codegen", other)),
                    }
                }
                if eff_sk == Some(ScalarKind::F32) {
                    let l32 = self.fresh_tmp();
                    let r32 = self.fresh_tmp();
                    let lf = self.fresh_tmp();
                    let rf = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = trunc i64 {} to i32\n  {} = trunc i64 {} to i32\n  {} = bitcast i32 {} to float\n  {} = bitcast i32 {} to float\n",
                        l32, l, r32, r, lf, l32, rf, r32
                    ));
                    let res = self.fresh_tmp();
                    match op {
                        BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div => {
                            let fop = match op {
                                BinOp::Add => "fadd",
                                BinOp::Sub => "fsub",
                                BinOp::Mul => "fmul",
                                BinOp::Div => "fdiv",
                                _ => unreachable!(),
                            };
                            let fres = self.fresh_tmp();
                            let b32 = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = {} float {}, {}\n  {} = bitcast float {} to i32\n  {} = zext i32 {} to i64\n",
                                fres, fop, lf, rf, b32, fres, res, b32
                            ));
                        }
                        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                            let pred = match op {
                                BinOp::Eq => "oeq",
                                BinOp::Ne => "une",
                                BinOp::Lt => "olt",
                                BinOp::Le => "ole",
                                BinOp::Gt => "ogt",
                                BinOp::Ge => "oge",
                                _ => unreachable!(),
                            };
                            let c = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = fcmp {} float {}, {}\n  {} = zext i1 {} to i64\n",
                                c, pred, lf, rf, res, c
                            ));
                        }
                        other => return Err(format!("unsupported float32 op {:?} in LLVM codegen", other)),
                    }
                    return Ok(res);
                }
                if float_op {
                    let lf = self.fresh_tmp();
                    let rf = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = bitcast i64 {} to double\n  {} = bitcast i64 {} to double\n",
                        lf, l, rf, r
                    ));
                    let res = self.fresh_tmp();
                    match op {
                        BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div => {
                            let fop = match op {
                                BinOp::Add => "fadd",
                                BinOp::Sub => "fsub",
                                BinOp::Mul => "fmul",
                                BinOp::Div => "fdiv",
                                _ => unreachable!(),
                            };
                            let fres = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = {} double {}, {}\n  {} = bitcast double {} to i64\n",
                                fres, fop, lf, rf, res, fres
                            ));
                        }
                        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                            let pred = match op {
                                BinOp::Eq => "oeq",
                                BinOp::Ne => "une",
                                BinOp::Lt => "olt",
                                BinOp::Le => "ole",
                                BinOp::Gt => "ogt",
                                BinOp::Ge => "oge",
                                _ => unreachable!(),
                            };
                            let c = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = fcmp {} double {}, {}\n  {} = zext i1 {} to i64\n",
                                c, pred, lf, rf, res, c
                            ));
                        }
                        other => return Err(format!("unsupported float op {:?} in LLVM codegen", other)),
                    }
                    return Ok(res);
                }
                let is_unsigned = eff_sk.is_some_and(|k| k.is_unsigned());
                let is_cmp = matches!(
                    op,
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
                );
                let is_proved_no_ov = self.is_op_proved_no_overflow(expr.id);
                let is_proved_nonzero_div = self.is_op_proved_nonzero_div(expr.id);
                let res = match op {
                    BinOp::Add | BinOp::Sub | BinOp::Mul => {
                        self.emit_checked_int_arith(&l, &r, *op, eff_sk, is_proved_no_ov, expr.span.line)
                    }
                    BinOp::Div => self.emit_checked_int_div_rem(
                        &l,
                        &r,
                        false,
                        eff_sk,
                        is_proved_no_ov,
                        is_proved_nonzero_div,
                        expr.span.line,
                    ),
                    BinOp::Mod => self.emit_checked_int_div_rem(
                        &l,
                        &r,
                        true,
                        eff_sk,
                        is_proved_no_ov,
                        is_proved_nonzero_div,
                        expr.span.line,
                    ),
                    BinOp::BitAnd => {
                        let out = self.fresh_tmp();
                        self.code.push_str(&format!("  {} = and i64 {}, {}\n", out, l, r));
                        out
                    }
                    BinOp::BitOr => {
                        let out = self.fresh_tmp();
                        self.code.push_str(&format!("  {} = or i64 {}, {}\n", out, l, r));
                        out
                    }
                    BinOp::BitXor => {
                        let out = self.fresh_tmp();
                        self.code.push_str(&format!("  {} = xor i64 {}, {}\n", out, l, r));
                        out
                    }
                    BinOp::Shl => {
                        self.emit_checked_int_shift(&l, &r, true, eff_sk, is_proved_no_ov, expr.span.line)
                    }
                    BinOp::Shr => {
                        self.emit_checked_int_shift(&l, &r, false, eff_sk, is_proved_no_ov, expr.span.line)
                    }
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        let pred = match op {
                            BinOp::Eq => "eq",
                            BinOp::Ne => "ne",
                            BinOp::Lt => if is_unsigned { "ult" } else { "slt" },
                            BinOp::Le => if is_unsigned { "ule" } else { "sle" },
                            BinOp::Gt => if is_unsigned { "ugt" } else { "sgt" },
                            BinOp::Ge => if is_unsigned { "uge" } else { "sge" },
                            _ => unreachable!(),
                        };
                        let c = self.fresh_tmp();
                        let out = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = icmp {} i64 {}, {}\n  {} = zext i1 {} to i64\n",
                            c, pred, l, r, out, c
                        ));
                        out
                    }
                    other => return Err(format!("unsupported op {:?} in LLVM codegen", other)),
                };
                if !is_cmp {
                    if let Some(k) = eff_sk {
                        return Ok(self.normalize_scalar(&res, k));
                    }
                }
                Ok(res)
            }
            ExprKind::Call { callee, args } => {
                self.lower_expr_call_fresh(expr, callee, args, expected_ty)
            }
            _ => Ok("0".into()),
        }
    }
}
