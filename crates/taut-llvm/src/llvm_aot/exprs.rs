use super::*;

impl<'a> LlvmFnGen<'a> {
    pub(super) fn lower_expr_owned(
        &mut self,
        expr: &Expr,
        expected_ty: Option<&TypeExpr>,
    ) -> Result<String, String> {
        match &expr.kind {
            ExprKind::Ident(s) => {
                if s == "self" {
                    if let Some(sv) = self.self_var.clone() {
                        let slot = self.var_ptrs[&sv].clone();
                        let v = self.fresh_tmp();
                        self.code
                            .push_str(&format!("  {} = load i64, ptr {}\n", v, slot));
                        return Ok(v);
                    }
                }
                if s == "None" {
                    return Ok(self.emit_unit_enum_const(TAG_NONE));
                }
                if let Some(&tag) = self.enum_tags.get(s) {
                    if !self.var_ptrs.contains_key(s) {
                        return Ok(self.emit_unit_enum_const(tag));
                    }
                }
                let v = self.load_ident_val(s)?;
                if let Some(vt) = self.var_types.get(s).cloned()
                    && self.is_c_value_type(&vt)
                    && (self.stack_array_allocas.contains_key(s)
                        || self.stack_cstruct_allocas.contains_key(s)
                        || !self.owned_rc_vars.contains(s))
                {
                    let (sz, al) = self.layout_engine.size_and_align(&vt);
                    return Ok(self.emit_materialize_if_stack_cstruct(&v, sz, al));
                }
                let any_into_rc = self
                    .var_types
                    .get(s)
                    .is_some_and(|t| matches!(t, TypeExpr::Named { name, .. } if name == "Any"))
                    && expected_ty.is_some_and(|et| self.type_is_rc(et));
                if self.is_rc_ident(s) || any_into_rc {
                    if self.owned_rc_vars.contains(s)
                        && !self.inout_vars.contains(s)
                        && expr.id.is_valid()
                        && self.cur_last_use_move_nodes.contains(&expr.id)
                    {
                        if let Some(slot) = self.var_ptrs.get(s) {
                            self.code.push_str(&format!("  store i64 0, ptr {}\n", slot));
                        }
                        return Ok(v);
                    }
                    let inc = self.fresh_tmp();
                    self.code
                        .push_str(&format!("  {} = call i64 @__tn_rc_inc(i64 {})\n", inc, v));
                    Ok(inc)
                } else {
                    Ok(v)
                }
            }
            ExprKind::Field { target, field } => {
                if let ExprKind::Ident(ename) = &target.kind {
                    let key = format!("{}.{}", ename, field);
                    if let Some(&tag) = self.enum_tags.get(&key) {
                        return Ok(self.emit_unit_enum_const(tag));
                    }
                }
                let c_field_info = match resolve_alias_ty(&self.infer_expr_type(target), self.alias_bases) {
                    TypeExpr::Named { name: rname, .. } => self
                        .records
                        .get(&rname)
                        .and_then(|rl| rl.c_layout.as_ref())
                        .and_then(|cl| cl.fields.iter().find(|f| f.name == *field))
                        .cloned(),
                    _ => None,
                };
                if let Some(cfl) = c_field_info {
                    if let ExprKind::Ident(vname) = &target.kind {
                        if let Some((stk_arr, nwords, data_word_idx)) = self.stack_cstruct_allocas.get(vname).cloned() {
                            let dp = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n",
                                dp, nwords, stk_arr, data_word_idx
                            ));
                            return self.emit_mem_load_ptr(&dp, cfl.byte_offset as i64, &cfl.ty, false);
                        }
                    }
                    let mut temps = Vec::new();
                    let obj = self.lower_expr_borrowed(target, &mut temps)?;
                    if self.terminated {
                        return Ok("0".into());
                    }
                    let base = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n",
                        base, obj
                    ));
                    let val = self.emit_mem_load(&base, cfl.byte_offset as i64, &cfl.ty, false)?;
                    self.flush_temps(&temps);
                    return Ok(val);
                }
                let (idx, fl) = self.resolve_field_layout(target, field)?;
                if let ExprKind::Ident(vname) = &target.kind {
                    if let Some((stk_arr, nwords)) = self.stack_record_allocas.get(vname).cloned() {
                        let fp = self.fresh_tmp();
                        let mut res = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n  {} = load i64, ptr {}, align 8, !tbaa !10\n",
                            fp, nwords, stk_arr, 5 + idx, res, fp
                        ));
                        if fl.as_ref().is_some_and(|f| f.is_rc) {
                            let inc = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = call i64 @__tn_rc_inc(i64 {})\n",
                                inc, res
                            ));
                            res = inc;
                        }
                        return Ok(res);
                    }
                }
                let mut temps = Vec::new();
                let obj = self.lower_expr_borrowed(target, &mut temps)?;
                if self.terminated {
                    return Ok("0".into());
                }
                let mut res = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = call i64 @__tn_slot_get(i64 {}, i64 {})\n",
                    res, obj, idx
                ));
                if fl.as_ref().is_some_and(|f| f.is_rc) {
                    let inc = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @__tn_rc_inc(i64 {})\n",
                        inc, res
                    ));
                    res = inc;
                }
                self.flush_temps(&temps);
                Ok(res)
            }
            ExprKind::Index { target, index } => {
                let target_ty = self.infer_expr_type(target);
                if let Some((elem_ty, alen, stride, false)) = self.array_layout(&target_ty) {
                    let mut itemps = Vec::new();
                    let i = self.lower_expr_borrowed(index, &mut itemps)?;
                    if self.terminated {
                        return Ok("0".into());
                    }
                    self.emit_fixed_array_bounds_check(&i, alen, expr.id);
                    if let Some(out) = self.try_emit_rodata_index_load(target, &i) {
                        self.flush_temps(&itemps);
                        return Ok(out);
                    }
                    if let Some(vname) = target.as_ident()
                        && let Some((stka, elem_ir, arr_count, _, hdr_words)) =
                            self.stack_array_allocas.get(vname).cloned()
                    {
                        let agg_ty = format!("{{ [{} x i64], [{} x {}] }}", hdr_words, arr_count, elem_ir);
                        let ep = if self.llvm_stack_array_elem_ty(&elem_ty).is_some() {
                            let g = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = getelementptr inbounds {}, ptr {}, i64 0, i32 1, i64 {}\n",
                                g, agg_ty, stka, i
                            ));
                            g
                        } else {
                            let boff = self.fresh_tmp();
                            let dp = self.fresh_tmp();
                            let g = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = mul i64 {}, {}\n  {} = getelementptr inbounds {}, ptr {}, i64 0, i32 1, i64 0\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                                boff, i, stride, dp, agg_ty, stka, g, dp, boff
                            ));
                            g
                        };
                        let res = self.emit_mem_load_ptr(&ep, 0, &elem_ty, false)?;
                        self.flush_temps(&itemps);
                        return Ok(res);
                    }
                    if let Some((rec_e, fld_name)) = taut_syntax::ast_helpers::expr_as_field_access(target)
                        && let TypeExpr::Named { name: rname, .. } =
                            resolve_alias_ty(&self.infer_expr_type(rec_e), self.alias_bases)
                        && let Some(cfl) = self
                            .records
                            .get(&rname)
                            .and_then(|rl| rl.c_layout.as_ref())
                            .and_then(|cl| cl.fields.iter().find(|f| f.name == fld_name))
                            .cloned()
                    {
                        if let Some(vname) = rec_e.as_ident()
                            && let Some((stk_arr, nwords, data_word_idx)) =
                                self.stack_cstruct_allocas.get(vname).cloned()
                        {
                            let dp = self.fresh_tmp();
                            let boff = self.fresh_tmp();
                            let foff = self.fresh_tmp();
                            let ep = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n  {} = mul i64 {}, {}\n  {} = add i64 {}, {}\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                                dp, nwords, stk_arr, data_word_idx, boff, i, stride, foff, boff, cfl.byte_offset, ep, dp, foff
                            ));
                            let res = self.emit_mem_load_ptr(&ep, 0, &elem_ty, false)?;
                            self.flush_temps(&itemps);
                            return Ok(res);
                        }
                        self.temp_rc_scopes.push(itemps);
                        let mut ttemps = Vec::new();
                        let rec_obj = self.lower_expr_borrowed(rec_e, &mut ttemps)?;
                        let itemps = self.temp_rc_scopes.pop().unwrap();
                        if self.terminated {
                            return Ok("0".into());
                        }
                        let base = self.fresh_tmp();
                        let boff = self.fresh_tmp();
                        let foff = self.fresh_tmp();
                        let eptr = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = mul i64 {}, {}\n  {} = add i64 {}, {}\n  {} = add i64 {}, {}\n",
                            base, rec_obj, boff, i, stride, foff, boff, cfl.byte_offset, eptr, base, foff
                        ));
                        let res = self.emit_mem_load(&eptr, 0, &elem_ty, false)?;
                        self.flush_temps(&itemps);
                        self.flush_temps(&ttemps);
                        return Ok(res);
                    }
                    self.temp_rc_scopes.push(itemps);
                    let mut ttemps = Vec::new();
                    let t = self.lower_expr_borrowed(target, &mut ttemps)?;
                    let itemps = self.temp_rc_scopes.pop().unwrap();
                    if self.terminated {
                        return Ok("0".into());
                    }
                    let base = self.fresh_tmp();
                    let boff = self.fresh_tmp();
                    let eptr = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = mul i64 {}, {}\n  {} = add i64 {}, {}\n",
                        base, t, boff, i, stride, eptr, base, boff
                    ));
                    let res = self.emit_mem_load(&eptr, 0, &elem_ty, false)?;
                    self.flush_temps(&itemps);
                    self.flush_temps(&ttemps);
                    return Ok(res);
                }
                if let Some((vec_ty, elem_bytes, _)) = self.flat_simd_list_info(&target_ty) {
                    let mut temps = Vec::new();
                    let vv = self.lower_simd_vec_reg(expr, vec_ty, elem_bytes, &mut temps)?;
                    if self.terminated {
                        return Ok("0".into());
                    }
                    let obj = self.fresh_tmp();
                    let di = self.fresh_tmp();
                    let dp = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @taut_cstruct_alloc(i64 {})\n  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n  store {} {}, ptr {}, align 8\n",
                        obj, elem_bytes, di, obj, dp, di, vec_ty, vv, dp
                    ));
                    self.flush_temps(&temps);
                    return Ok(obj);
                }
                if let Some(is_signed) = self.flat_scalar2_list_info(&target_ty) {
                    let mut ttemps = Vec::new();
                    let t = self.lower_expr_borrowed(target, &mut ttemps)?;
                    if self.terminated {
                        return Ok("0".into());
                    }
                    self.temp_rc_scopes.push(ttemps);
                    let mut itemps = Vec::new();
                    let i = self.lower_expr_borrowed(index, &mut itemps)?;
                    let ttemps = self.temp_rc_scopes.pop().unwrap();
                    if self.terminated {
                        return Ok("0".into());
                    }
                    let is_safe = self.is_index_proved_safe(expr.id);
                    let res = self.emit_flat_scalar2_load(&t, &i, is_signed, is_safe);
                    self.flush_temps(&itemps);
                    self.flush_temps(&ttemps);
                    return Ok(res);
                }
                if let Some(is_signed) = self.flat_scalar4_list_info(&target_ty) {
                    let mut ttemps = Vec::new();
                    let t = self.lower_expr_borrowed(target, &mut ttemps)?;
                    if self.terminated {
                        return Ok("0".into());
                    }
                    self.temp_rc_scopes.push(ttemps);
                    let mut itemps = Vec::new();
                    let i = self.lower_expr_borrowed(index, &mut itemps)?;
                    let ttemps = self.temp_rc_scopes.pop().unwrap();
                    if self.terminated {
                        return Ok("0".into());
                    }
                    let is_safe = self.is_index_proved_safe(expr.id);
                    let res = self.emit_flat_scalar4_load(&t, &i, is_signed, is_safe);
                    self.flush_temps(&itemps);
                    self.flush_temps(&ttemps);
                    return Ok(res);
                }
                if let Some(pod_lay) = self.flat_pod_record_list_info(&target_ty) {
                    let mut ttemps = Vec::new();
                    let t = self.lower_expr_borrowed(target, &mut ttemps)?;
                    if self.terminated {
                        return Ok("0".into());
                    }
                    self.temp_rc_scopes.push(ttemps);
                    let mut itemps = Vec::new();
                    let i = self.lower_expr_borrowed(index, &mut itemps)?;
                    let ttemps = self.temp_rc_scopes.pop().unwrap();
                    if self.terminated {
                        return Ok("0".into());
                    }
                    let is_safe = self.is_index_proved_safe(expr.id);
                    let res = self.emit_flat_pod_load_heap(&t, &i, &pod_lay, is_safe);
                    self.flush_temps(&itemps);
                    self.flush_temps(&ttemps);
                    return Ok(res);
                }
                let elem_is_rc = self
                    .list_elem_ty(&target_ty)
                    .is_some_and(|et| self.type_is_rc(&et));
                let mut ttemps = Vec::new();
                let t = self.lower_expr_borrowed(target, &mut ttemps)?;
                if self.terminated {
                    return Ok("0".into());
                }
                self.temp_rc_scopes.push(ttemps);
                let mut itemps = Vec::new();
                let i = self.lower_expr_borrowed(index, &mut itemps)?;
                let ttemps = self.temp_rc_scopes.pop().unwrap();
                if self.terminated {
                    return Ok("0".into());
                }
                let mut res = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = call i64 @__tn_list_get(i64 {}, i64 {})\n",
                    res, t, i
                ));
                if elem_is_rc {
                    let inc = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @__tn_rc_inc(i64 {})\n",
                        inc, res
                    ));
                    res = inc;
                }
                self.flush_temps(&itemps);
                self.flush_temps(&ttemps);
                Ok(res)
            }
            ExprKind::TupleIndex { target, index } => {
                let elem_is_rc = match resolve_alias_ty(&self.infer_expr_type(target), self.alias_bases) {
                    TypeExpr::Tuple(es, _) => es.get(*index).is_some_and(|et| self.type_is_rc(et)),
                    _ => expected_ty.is_some_and(|t| self.type_is_rc(t)),
                };
                let mut temps = Vec::new();
                let t = self.lower_expr_borrowed(target, &mut temps)?;
                if self.terminated {
                    return Ok("0".into());
                }
                let mut res = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = call i64 @__tn_slot_get(i64 {}, i64 {})\n",
                    res, t, index
                ));
                if elem_is_rc {
                    let inc = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @__tn_rc_inc(i64 {})\n",
                        inc, res
                    ));
                    res = inc;
                }
                self.flush_temps(&temps);
                Ok(res)
            }
            ExprKind::Call { callee, args }
                if matches!(&callee.kind, ExprKind::Ident(f) if f == "__closure_get") && args.len() == 2 =>
            {
                let mut ttemps = Vec::new();
                let env = self.lower_expr_borrowed(&args[0].value, &mut ttemps)?;
                if self.terminated {
                    return Ok("0".into());
                }
                self.temp_rc_scopes.push(ttemps);
                let mut itemps = Vec::new();
                let idx = self.lower_expr_borrowed(&args[1].value, &mut itemps)?;
                let ttemps = self.temp_rc_scopes.pop().unwrap();
                if self.terminated {
                    return Ok("0".into());
                }
                let mut res = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = call i64 @__tn_slot_get(i64 {}, i64 {})\n",
                    res, env, idx
                ));
                if expected_ty.is_some_and(|t| self.type_is_rc(t)) {
                    let inc = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @__tn_rc_inc(i64 {})\n",
                        inc, res
                    ));
                    res = inc;
                }
                self.flush_temps(&itemps);
                self.flush_temps(&ttemps);
                Ok(res)
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                let fallback = expected_ty.is_none().then(|| self.infer_expr_type(expr));
                self.lower_if(
                    cond,
                    then_block,
                    else_branch.as_deref(),
                    BlockMode::Owned,
                    expected_ty.or(fallback.as_ref()),
                )
            }
            ExprKind::Match { scrutinee, arms } => {
                let fallback = expected_ty.is_none().then(|| self.infer_expr_type(expr));
                self.lower_match(scrutinee, arms, BlockMode::Owned, expected_ty.or(fallback.as_ref()))
            }
            ExprKind::Block(blk) | ExprKind::Unsafe(blk) => self.lower_block(blk, BlockMode::Owned, expected_ty),
            _ => self.lower_expr_fresh(expr, expected_ty),
        }
    }

    pub(super) fn lower_expr_discarded(&mut self, expr: &Expr) -> Result<String, String> {
        match &expr.kind {
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => self.lower_if(cond, then_block, else_branch.as_deref(), BlockMode::Discarded, None),
            ExprKind::Match { scrutinee, arms } => self.lower_match(scrutinee, arms, BlockMode::Discarded, None),
            ExprKind::Block(blk) | ExprKind::Unsafe(blk) => self.lower_block(blk, BlockMode::Discarded, None),
            ExprKind::Call { callee, args }
                if matches!(&callee.kind, ExprKind::Ident(fname) if self.opt_unboxed_fns.contains(fname)) =>
            {
                if let ExprKind::Ident(fname) = &callee.kind {
                    let _ = self.emit_direct_call_common(fname, args, DirectCallMode::OptUnboxed)?;
                }
                Ok("0".into())
            }
            _ => {
                let mut temps = Vec::new();
                let _ = self.lower_expr_borrowed(expr, &mut temps)?;
                if !self.terminated {
                    self.flush_temps(&temps);
                }
                Ok("0".into())
            }
        }
    }

    pub(super) fn emit_float_lit_for_expected(
        &mut self,
        x: f64,
        expected_ty: Option<&TypeExpr>,
    ) -> String {
        match expected_ty.and_then(|t| scalar_kind_of_ty(t, self.alias_bases)) {
            Some(ScalarKind::F32) => ((x as f32).to_bits() as i64).to_string(),
            Some(ScalarKind::F16) => {
                let f32_bits = (x as f32).to_bits() as i64;
                let t32 = self.fresh_tmp();
                let fv = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = trunc i64 {} to i32\n  {} = bitcast i32 {} to float\n",
                    t32, f32_bits, fv, t32
                ));
                self.emit_float_to_f16(&fv)
            }
            Some(ScalarKind::BF16) => {
                let f32_bits = (x as f32).to_bits() as i64;
                let t32 = self.fresh_tmp();
                let fv = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = trunc i64 {} to i32\n  {} = bitcast i32 {} to float\n",
                    t32, f32_bits, fv, t32
                ));
                self.emit_float_to_bf16(&fv)
            }
            _ => (x.to_bits() as i64).to_string(),
        }
    }

    pub(super) fn lower_expr_borrowed_expected(
        &mut self,
        expr: &Expr,
        expected_ty: Option<&TypeExpr>,
        temps: &mut Vec<String>,
    ) -> Result<String, String> {
        let narrow_float = matches!(
            expected_ty.and_then(|t| scalar_kind_of_ty(t, self.alias_bases)),
            Some(ScalarKind::F32 | ScalarKind::F16 | ScalarKind::BF16)
        );
        if narrow_float {
            match &expr.kind {
                ExprKind::Float(x) => {
                    return Ok(self.emit_float_lit_for_expected(*x, expected_ty));
                }
                ExprKind::Unary {
                    op: UnOp::Neg,
                    expr: inner,
                } if matches!(inner.kind, ExprKind::Float(_)) => {
                    if let ExprKind::Float(x) = inner.kind {
                        return Ok(self.emit_float_lit_for_expected(-x, expected_ty));
                    }
                }
                ExprKind::If {
                    cond,
                    then_block,
                    else_branch,
                } => {
                    return self.lower_if(
                        cond,
                        then_block,
                        else_branch.as_deref(),
                        BlockMode::Scalar,
                        expected_ty,
                    );
                }
                ExprKind::Match { scrutinee, arms } => {
                    return self.lower_match(scrutinee, arms, BlockMode::Scalar, expected_ty);
                }
                ExprKind::Block(blk) | ExprKind::Unsafe(blk) => {
                    return self.lower_block(blk, BlockMode::Scalar, expected_ty);
                }
                _ => {}
            }
        }
        self.lower_expr_borrowed(expr, temps)
    }

    pub(super) fn lower_expr_borrowed(
        &mut self,
        expr: &Expr,
        temps: &mut Vec<String>,
    ) -> Result<String, String> {
        match &expr.kind {
            ExprKind::Int(n) => Ok(n.to_string()),
            ExprKind::UnitValue { value, unit } => {
                Ok(taut_syntax::unit_value_scaled(*value, unit).to_string())
            }
            ExprKind::Float(x) => Ok((x.to_bits() as i64).to_string()),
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
            ExprKind::Ident(s) => {
                if s == "self" {
                    if let Some(sv) = self.self_var.clone() {
                        let slot = self.var_ptrs[&sv].clone();
                        let v = self.fresh_tmp();
                        self.code
                            .push_str(&format!("  {} = load i64, ptr {}\n", v, slot));
                        return Ok(v);
                    }
                }
                if s == "None" {
                    return Ok(self.emit_unit_enum_const(TAG_NONE));
                }
                if let Some(&tag) = self.enum_tags.get(s) {
                    if !self.var_ptrs.contains_key(s) {
                        let v = self.emit_unit_enum_const(tag);
                        if self.drop_tags.contains(&tag) {
                            temps.push(v.clone());
                        }
                        return Ok(v);
                    }
                }
                self.load_ident_val(s)
            }
            ExprKind::Field { target, field } => {
                if let ExprKind::Ident(ename) = &target.kind {
                    let key = format!("{}.{}", ename, field);
                    if let Some(&tag) = self.enum_tags.get(&key) {
                        let v = self.emit_unit_enum_const(tag);
                        if self.drop_tags.contains(&tag) {
                            temps.push(v.clone());
                        }
                        return Ok(v);
                    }
                }
                let c_field_info = match resolve_alias_ty(&self.infer_expr_type(target), self.alias_bases) {
                    TypeExpr::Named { name: rname, .. } => self
                        .records
                        .get(&rname)
                        .and_then(|rl| rl.c_layout.as_ref())
                        .and_then(|cl| cl.fields.iter().find(|f| f.name == *field))
                        .cloned(),
                    _ => None,
                };
                if let Some(cfl) = c_field_info {
                    if let ExprKind::Ident(vname) = &target.kind {
                        if let Some((stk_arr, nwords, data_word_idx)) = self.stack_cstruct_allocas.get(vname).cloned() {
                            let dp = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n",
                                dp, nwords, stk_arr, data_word_idx
                            ));
                            let val = self.emit_mem_load_ptr(&dp, cfl.byte_offset as i64, &cfl.ty, false)?;
                            if self.is_c_value_type(&cfl.ty) {
                                temps.push(val.clone());
                            }
                            return Ok(val);
                        }
                    }
                    let obj = self.lower_expr_borrowed(target, temps)?;
                    if self.terminated {
                        return Ok("0".into());
                    }
                    let base = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n",
                        base, obj
                    ));
                    let val = self.emit_mem_load(&base, cfl.byte_offset as i64, &cfl.ty, false)?;
                    if self.is_c_value_type(&cfl.ty) {
                        temps.push(val.clone());
                    }
                    return Ok(val);
                }
                // Direct scalar field load from flat inline `List[PodRecord]` (`xs[i].field`) -> ZERO record allocation!
                if let ExprKind::Index { target: list_e, index: idx_e } = &target.kind {
                    if let Some(pod_lay) = self.flat_pod_record_list_info(&self.infer_expr_type(list_e)) {
                        if let Some((fidx, _)) = pod_lay
                            .fields
                            .iter()
                            .enumerate()
                            .find(|(_, f)| f.name == *field)
                        {
                            let mut ttemps = Vec::new();
                            let t = self.lower_expr_borrowed(list_e, &mut ttemps)?;
                            if self.terminated {
                                return Ok("0".into());
                            }
                            self.temp_rc_scopes.push(ttemps);
                            let mut itemps = Vec::new();
                            let i = self.lower_expr_borrowed(idx_e, &mut itemps)?;
                            let ttemps = self.temp_rc_scopes.pop().unwrap();
                            if self.terminated {
                                return Ok("0".into());
                            }
                            temps.extend(ttemps);
                            temps.extend(itemps);
                            let is_safe = self.is_index_proved_safe(target.id);
                            let fpod = self.flat_pod_layout_for(&pod_lay);
                            return Ok(self.emit_flat_pod_field_load(
                                &t,
                                &i,
                                &fpod,
                                fidx,
                                is_safe,
                            ));
                        }
                    }
                }
                let (idx, _) = self.resolve_field_layout(target, field)?;
                if let ExprKind::Ident(vname) = &target.kind {
                    if let Some((stk_arr, nwords)) = self.stack_record_allocas.get(vname).cloned() {
                        let fp = self.fresh_tmp();
                        let res = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n  {} = load i64, ptr {}, align 8, !tbaa !10\n",
                            fp, nwords, stk_arr, 5 + idx, res, fp
                        ));
                        return Ok(res);
                    }
                }
                let obj = self.lower_expr_borrowed(target, temps)?;
                if self.terminated {
                    return Ok("0".into());
                }
                let res = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = call i64 @__tn_slot_get(i64 {}, i64 {})\n",
                    res, obj, idx
                ));
                Ok(res)
            }
            ExprKind::Index { target, index } => {
                let target_ty = self.infer_expr_type(target);
                if let Some((elem_ty, alen, stride, false)) = self.array_layout(&target_ty) {
                    let mut itemps = Vec::new();
                    let i = self.lower_expr_borrowed(index, &mut itemps)?;
                    if self.terminated {
                        return Ok("0".into());
                    }
                    self.emit_fixed_array_bounds_check(&i, alen, expr.id);
                    if let Some(out) = self.try_emit_rodata_index_load(target, &i) {
                        self.flush_temps(&itemps);
                        return Ok(out);
                    }
                    if let Some(vname) = target.as_ident()
                        && let Some((stka, elem_ir, arr_count, _, hdr_words)) =
                            self.stack_array_allocas.get(vname).cloned()
                    {
                        let agg_ty = format!("{{ [{} x i64], [{} x {}] }}", hdr_words, arr_count, elem_ir);
                        let ep = if self.llvm_stack_array_elem_ty(&elem_ty).is_some() {
                            let g = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = getelementptr inbounds {}, ptr {}, i64 0, i32 1, i64 {}\n",
                                g, agg_ty, stka, i
                            ));
                            g
                        } else {
                            let boff = self.fresh_tmp();
                            let dp = self.fresh_tmp();
                            let g = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = mul i64 {}, {}\n  {} = getelementptr inbounds {}, ptr {}, i64 0, i32 1, i64 0\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                                boff, i, stride, dp, agg_ty, stka, g, dp, boff
                            ));
                            g
                        };
                        let val = self.emit_mem_load_ptr(&ep, 0, &elem_ty, false)?;
                        temps.extend(itemps);
                        if self.is_c_value_type(&elem_ty) {
                            temps.push(val.clone());
                        }
                        return Ok(val);
                    }
                    if let Some((rec_e, fld_name)) = taut_syntax::ast_helpers::expr_as_field_access(target)
                        && let TypeExpr::Named { name: rname, .. } =
                            resolve_alias_ty(&self.infer_expr_type(rec_e), self.alias_bases)
                        && let Some(cfl) = self
                            .records
                            .get(&rname)
                            .and_then(|rl| rl.c_layout.as_ref())
                            .and_then(|cl| cl.fields.iter().find(|f| f.name == fld_name))
                            .cloned()
                    {
                        if let Some(vname) = rec_e.as_ident()
                            && let Some((stk_arr, nwords, data_word_idx)) =
                                self.stack_cstruct_allocas.get(vname).cloned()
                        {
                            let dp = self.fresh_tmp();
                            let boff = self.fresh_tmp();
                            let foff = self.fresh_tmp();
                            let ep = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n  {} = mul i64 {}, {}\n  {} = add i64 {}, {}\n  {} = getelementptr inbounds i8, ptr {}, i64 {}\n",
                                dp, nwords, stk_arr, data_word_idx, boff, i, stride, foff, boff, cfl.byte_offset, ep, dp, foff
                            ));
                            let val = self.emit_mem_load_ptr(&ep, 0, &elem_ty, false)?;
                            temps.extend(itemps);
                            if self.is_c_value_type(&elem_ty) {
                                temps.push(val.clone());
                            }
                            return Ok(val);
                        }
                        self.temp_rc_scopes.push(itemps);
                        let mut ttemps = Vec::new();
                        let rec_obj = self.lower_expr_borrowed(rec_e, &mut ttemps)?;
                        let itemps = self.temp_rc_scopes.pop().unwrap();
                        if self.terminated {
                            return Ok("0".into());
                        }
                        temps.extend(ttemps);
                        temps.extend(itemps);
                        let base = self.fresh_tmp();
                        let boff = self.fresh_tmp();
                        let foff = self.fresh_tmp();
                        let eptr = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = mul i64 {}, {}\n  {} = add i64 {}, {}\n  {} = add i64 {}, {}\n",
                            base, rec_obj, boff, i, stride, foff, boff, cfl.byte_offset, eptr, base, foff
                        ));
                        let val = self.emit_mem_load(&eptr, 0, &elem_ty, false)?;
                        if self.is_c_value_type(&elem_ty) {
                            temps.push(val.clone());
                        }
                        return Ok(val);
                    }
                    self.temp_rc_scopes.push(itemps);
                    let mut ttemps = Vec::new();
                    let t = self.lower_expr_borrowed(target, &mut ttemps)?;
                    let itemps = self.temp_rc_scopes.pop().unwrap();
                    if self.terminated {
                        return Ok("0".into());
                    }
                    temps.extend(ttemps);
                    temps.extend(itemps);
                    let base = self.fresh_tmp();
                    let boff = self.fresh_tmp();
                    let eptr = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = mul i64 {}, {}\n  {} = add i64 {}, {}\n",
                        base, t, boff, i, stride, eptr, base, boff
                    ));
                    let val = self.emit_mem_load(&eptr, 0, &elem_ty, false)?;
                    if self.is_c_value_type(&elem_ty) {
                        temps.push(val.clone());
                    }
                    return Ok(val);
                }
                if let Some((vec_ty, elem_bytes, _)) = self.flat_simd_list_info(&target_ty) {
                    let vv = self.lower_simd_vec_reg(expr, vec_ty, elem_bytes, temps)?;
                    if self.terminated {
                        return Ok("0".into());
                    }
                    let obj = self.fresh_tmp();
                    let di = self.fresh_tmp();
                    let dp = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @taut_cstruct_alloc(i64 {})\n  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n  {} = inttoptr i64 {} to ptr\n  store {} {}, ptr {}, align 8\n",
                        obj, elem_bytes, di, obj, dp, di, vec_ty, vv, dp
                    ));
                    temps.push(obj.clone());
                    return Ok(obj);
                }
                if let Some(is_signed) = self.flat_scalar2_list_info(&target_ty) {
                    let mut ttemps = Vec::new();
                    let t = self.lower_expr_borrowed(target, &mut ttemps)?;
                    if self.terminated {
                        return Ok("0".into());
                    }
                    self.temp_rc_scopes.push(ttemps);
                    let mut itemps = Vec::new();
                    let i = self.lower_expr_borrowed(index, &mut itemps)?;
                    let ttemps = self.temp_rc_scopes.pop().unwrap();
                    if self.terminated {
                        return Ok("0".into());
                    }
                    temps.extend(ttemps);
                    temps.extend(itemps);
                    let is_safe = self.is_index_proved_safe(expr.id);
                    return Ok(self.emit_flat_scalar2_load(&t, &i, is_signed, is_safe));
                }
                if let Some(is_signed) = self.flat_scalar4_list_info(&target_ty) {
                    let mut ttemps = Vec::new();
                    let t = self.lower_expr_borrowed(target, &mut ttemps)?;
                    if self.terminated {
                        return Ok("0".into());
                    }
                    self.temp_rc_scopes.push(ttemps);
                    let mut itemps = Vec::new();
                    let i = self.lower_expr_borrowed(index, &mut itemps)?;
                    let ttemps = self.temp_rc_scopes.pop().unwrap();
                    if self.terminated {
                        return Ok("0".into());
                    }
                    temps.extend(ttemps);
                    temps.extend(itemps);
                    let is_safe = self.is_index_proved_safe(expr.id);
                    return Ok(self.emit_flat_scalar4_load(&t, &i, is_signed, is_safe));
                }
                if let Some(pod_lay) = self.flat_pod_record_list_info(&target_ty) {
                    let mut ttemps = Vec::new();
                    let t = self.lower_expr_borrowed(target, &mut ttemps)?;
                    if self.terminated {
                        return Ok("0".into());
                    }
                    self.temp_rc_scopes.push(ttemps);
                    let mut itemps = Vec::new();
                    let i = self.lower_expr_borrowed(index, &mut itemps)?;
                    let ttemps = self.temp_rc_scopes.pop().unwrap();
                    if self.terminated {
                        return Ok("0".into());
                    }
                    temps.extend(ttemps);
                    temps.extend(itemps);
                    let is_safe = self.is_index_proved_safe(expr.id);
                    let obj = self.emit_flat_pod_load_heap(&t, &i, &pod_lay, is_safe);
                    temps.push(obj.clone());
                    return Ok(obj);
                }
                let is_proved_safe = self.is_index_proved_safe(expr.id);
                let is_nonnull = matches!(&target.kind, ExprKind::Ident(n) if self.always_unique_vars.contains(n));
                let mut ttemps = Vec::new();
                let t = self.lower_expr_borrowed(target, &mut ttemps)?;
                if self.terminated {
                    return Ok("0".into());
                }
                self.temp_rc_scopes.push(ttemps);
                let mut itemps = Vec::new();
                let i = self.lower_expr_borrowed(index, &mut itemps)?;
                let ttemps = self.temp_rc_scopes.pop().unwrap();
                if self.terminated {
                    return Ok("0".into());
                }
                temps.extend(ttemps);
                temps.extend(itemps);
                let res = self.fresh_tmp();
                let getter = if is_proved_safe {
                    "@__tn_list_get_unchecked"
                } else if is_nonnull {
                    "@__tn_list_get_nonnull"
                } else {
                    "@__tn_list_get"
                };
                self.code.push_str(&format!(
                    "  {} = call i64 {}(i64 {}, i64 {})\n",
                    res, getter, t, i
                ));
                Ok(res)
            }
            ExprKind::TupleIndex { target, index } => {
                let t = self.lower_expr_borrowed(target, temps)?;
                if self.terminated {
                    return Ok("0".into());
                }
                let res = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = call i64 @__tn_slot_get(i64 {}, i64 {})\n",
                    res, t, index
                ));
                Ok(res)
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                let want_owned = self.expr_produces_rc(expr);
                let mode = if want_owned { BlockMode::Owned } else { BlockMode::Scalar };
                let v = self.lower_if(cond, then_block, else_branch.as_deref(), mode, None)?;
                if want_owned && !self.terminated {
                    temps.push(v.clone());
                }
                Ok(v)
            }
            ExprKind::Match { scrutinee, arms } => {
                let want_owned = self.expr_produces_rc(expr);
                let mode = if want_owned { BlockMode::Owned } else { BlockMode::Scalar };
                let inferred = want_owned.then(|| self.infer_expr_type(expr));
                let v = self.lower_match(scrutinee, arms, mode, inferred.as_ref())?;
                if want_owned && !self.terminated {
                    temps.push(v.clone());
                }
                Ok(v)
            }
            ExprKind::Block(blk) | ExprKind::Unsafe(blk) => {
                let want_owned = self.expr_produces_rc(expr);
                let mode = if want_owned { BlockMode::Owned } else { BlockMode::Scalar };
                let v = self.lower_block(blk, mode, None)?;
                if want_owned && !self.terminated {
                    temps.push(v.clone());
                }
                Ok(v)
            }
            ExprKind::Call { callee, args }
                if args.len() == 1
                    && matches!(
                        &callee.kind,
                        ExprKind::Ident(f) if f == "text_cstr_ptr" || f == "bytes_ptr" || f == "list_data_ptr"
                    ) =>
            {
                let ExprKind::Ident(fname) = &callee.kind else {
                    unreachable!()
                };
                // Keep the backing Text/Bytes/List temporary alive in caller's `temps`
                // until the enclosing call completes (prevents UAF on dynamic buffers)!
                let arg_v = self.lower_expr_borrowed(&args[0].value, temps)?;
                if self.terminated {
                    return Ok("0".into());
                }
                let csym = if fname == "text_cstr_ptr" {
                    "taut_text_cstr_ptr"
                } else if fname == "list_data_ptr" {
                    "taut_list_data_ptr"
                } else {
                    "taut_bytes_ptr"
                };
                let res = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = call i64 @{}(i64 {})\n",
                    res, csym, arg_v
                ));
                Ok(res)
            }
            _ => {
                let v = self.lower_expr_fresh(expr, None)?;
                if self.expr_produces_rc(expr) && !self.terminated {
                    temps.push(v.clone());
                }
                Ok(v)
            }
        }
    }

    pub(super) fn lower_if(
        &mut self,
        cond: &Expr,
        then_block: &Block,
        else_branch: Option<&Expr>,
        mode: BlockMode,
        expected_ty: Option<&TypeExpr>,
    ) -> Result<String, String> {
        let inferred_nf = if expected_ty.is_none() {
            let check_e = |e: &Expr| -> Option<TypeExpr> {
                let ty = self.infer_expr_type(e);
                match scalar_kind_of_ty(&ty, self.alias_bases) {
                    Some(ScalarKind::F32) => Some(named_ty("Float32")),
                    Some(ScalarKind::F16) => Some(named_ty("Float16")),
                    Some(ScalarKind::BF16) => Some(named_ty("BFloat16")),
                    _ => None,
                }
            };
            let t_nf = then_block.tail.as_deref().and_then(check_e);
            let e_nf = else_branch.and_then(|eb| match &eb.kind {
                ExprKind::Block(b) => b.tail.as_deref().and_then(check_e),
                _ => check_e(eb),
            });
            t_nf.or(e_nf)
        } else {
            None
        };
        let eff_expected = expected_ty.or(inferred_nf.as_ref());
        let mut ctemps = Vec::new();
        let c = self.lower_expr_borrowed(cond, &mut ctemps)?;
        if self.terminated {
            return Ok(c);
        }
        self.flush_temps(&ctemps);

        let cmp = self.fresh_tmp();
        self.slot_id += 1;
        let res_slot = format!("%ifres_{}", self.slot_id);
        self.entry_allocas.push_str(&format!(
            "  {} = alloca i64\n  store i64 0, ptr {}\n",
            res_slot, res_slot
        ));
        let tl = self.fresh_lbl("then");
        let el = self.fresh_lbl("else");
        let ml = self.fresh_lbl("endif");
        let then_is_unlikely = block_looks_cold_or_panic(then_block);
        let prof_hint = if then_is_unlikely { ", !prof !17" } else { "" };
        self.code.push_str(&format!(
            "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}{}\n{}:\n",
            cmp, c, cmp, tl, el, prof_hint, tl
        ));
        let tv = self.lower_block(then_block, mode, eff_expected)?;
        let then_term = self.terminated;
        if !then_term {
            self.code.push_str(&format!(
                "  store i64 {}, ptr {}\n  br label %{}\n",
                tv, res_slot, ml
            ));
        }
        self.terminated = false;
        self.code.push_str(&format!("{}:\n", el));
        let ev = match else_branch {
            Some(eb) => match mode {
                BlockMode::Owned => self.lower_expr_owned(eb, eff_expected)?,
                BlockMode::Discarded => self.lower_expr_discarded(eb)?,
                BlockMode::Scalar => {
                    let mut etemps = Vec::new();
                    let v = self.lower_expr_borrowed_expected(eb, eff_expected, &mut etemps)?;
                    if !self.terminated {
                        self.flush_temps(&etemps);
                    }
                    v
                }
            },
            None => "0".into(),
        };
        let else_term = self.terminated;
        if !else_term {
            self.code.push_str(&format!(
                "  store i64 {}, ptr {}\n  br label %{}\n",
                ev, res_slot, ml
            ));
        }
        self.code.push_str(&format!("{}:\n", ml));
        if then_term && else_term {
            self.code.push_str("  unreachable\n");
            self.terminated = true;
            return Ok("0".into());
        }
        self.terminated = false;
        let out = self.fresh_tmp();
        self.code
            .push_str(&format!("  {} = load i64, ptr {}\n", out, res_slot));
        Ok(out)
    }

    fn resolve_enum_tag(&self, name: &str) -> Option<i64> {
        if let Some(&t) = self.enum_tags.get(name) {
            return Some(t);
        }
        if let Some(leaf) = name.rsplit('.').next() {
            if let Some(&t) = self.enum_tags.get(leaf) {
                return Some(t);
            }
        }
        None
    }

    pub(super) fn emit_pattern_check(
        &mut self,
        val: &str,
        ty: &TypeExpr,
        pat: &Pattern,
        fail_lbl: &str,
        bindings: &mut Vec<(String, String, TypeExpr)>,
    ) -> Result<(), String> {
        let base = resolve_alias_ty(ty, self.alias_bases);
        match pat {
            Pattern::Wildcard(_) => Ok(()),
            Pattern::ConstRange { span, .. } => Err(format!(
                "unexpanded ConstRange pattern at {}",
                span
            )),
            Pattern::Ident(name, _) => {
                if name != "_" {
                    bindings.push((name.clone(), val.to_string(), ty.clone()));
                }
                Ok(())
            }
            Pattern::Int(n, _) => {
                let eq = self.fresh_tmp();
                let ok_l = self.fresh_lbl("pok");
                self.code.push_str(&format!(
                    "  {} = icmp eq i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n",
                    eq, val, n, eq, ok_l, fail_lbl, ok_l
                ));
                Ok(())
            }
            Pattern::Range { start, end, inclusive, .. } => {
                let is_unsigned = matches!(
                    &base,
                    TypeExpr::Named { name, .. }
                        if matches!(name.as_str(), "UInt8" | "UInt16" | "UInt32" | "UInt64" | "USize" | "Byte")
                );
                let ge_op = if is_unsigned { "uge" } else { "sge" };
                let hi_op = match (is_unsigned, *inclusive) {
                    (true, true) => "ule",
                    (true, false) => "ult",
                    (false, true) => "sle",
                    (false, false) => "slt",
                };
                let c_lo = self.fresh_tmp();
                let c_hi = self.fresh_tmp();
                let ok = self.fresh_tmp();
                let ok_l = self.fresh_lbl("pok");
                self.code.push_str(&format!(
                    "  {} = icmp {} i64 {}, {}\n  {} = icmp {} i64 {}, {}\n  {} = and i1 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n",
                    c_lo, ge_op, val, start, c_hi, hi_op, val, end, ok, c_lo, c_hi, ok, ok_l, fail_lbl, ok_l
                ));
                Ok(())
            }
            Pattern::Bind { name, pat, .. } => {
                self.emit_pattern_check(val, ty, pat, fail_lbl, bindings)?;
                if name != "_" {
                    bindings.push((name.clone(), val.to_string(), ty.clone()));
                }
                Ok(())
            }
            Pattern::Bool(b, _) => {
                let eq = self.fresh_tmp();
                let ok_l = self.fresh_lbl("pok");
                self.code.push_str(&format!(
                    "  {} = icmp eq i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n",
                    eq,
                    val,
                    if *b { 1 } else { 0 },
                    eq,
                    ok_l,
                    fail_lbl,
                    ok_l
                ));
                Ok(())
            }
            Pattern::Str(s, _) => {
                let gname = self.intern_string_global(s);
                let ptxt = self.fresh_tmp();
                let teq = self.fresh_tmp();
                let eq = self.fresh_tmp();
                let ok_l = self.fresh_lbl("pok");
                self.code.push_str(&format!(
                    "  {} = ptrtoint ptr @{} to i64\n  {} = call i64 @__tn_text_eq(i64 {}, i64 {})\n  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n",
                    ptxt, gname, teq, val, ptxt, eq, teq, eq, ok_l, fail_lbl, ok_l
                ));
                Ok(())
            }
            Pattern::Tuple(subpats, _) => {
                let elems = match &base {
                    TypeExpr::Tuple(es, _) => es.clone(),
                    _ => Vec::new(),
                };
                for (idx, sp) in subpats.iter().enumerate() {
                    if matches!(sp, Pattern::Wildcard(_)) {
                        continue;
                    }
                    let ev = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @__tn_slot_get(i64 {}, i64 {})\n",
                        ev, val, idx
                    ));
                    let ety = elems.get(idx).cloned().unwrap_or_else(|| named_ty("Any"));
                    self.emit_pattern_check(&ev, &ety, sp, fail_lbl, bindings)?;
                }
                Ok(())
            }
            Pattern::Record { name, fields, .. } => {
                let rname = match &base {
                    TypeExpr::Named { name: sn, .. } if self.records.contains_key(sn) => sn.as_str(),
                    _ => name.rsplit('.').next().unwrap_or(name.as_str()),
                };
                let rec = self
                    .records
                    .get(rname)
                    .cloned()
                    .ok_or_else(|| format!("unknown record `{}` in LLVM match pattern", name))?;
                if let Some(cl) = &rec.c_layout {
                    let data_ptr = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n",
                        data_ptr, val
                    ));
                    for (fname, sp) in fields {
                        if matches!(sp, Pattern::Wildcard(_)) {
                            continue;
                        }
                        let cfl = cl
                            .fields
                            .iter()
                            .find(|f| &f.name == fname)
                            .ok_or_else(|| format!("unknown field `{}` on c-struct `{}`", fname, rname))?;
                        let fv = self.emit_mem_load(&data_ptr, cfl.byte_offset as i64, &cfl.ty, false)?;
                        self.emit_pattern_check(&fv, &cfl.ty, sp, fail_lbl, bindings)?;
                    }
                } else {
                    for (fname, sp) in fields {
                        if matches!(sp, Pattern::Wildcard(_)) {
                            continue;
                        }
                        let (idx, fl) = rec
                            .fields
                            .iter()
                            .enumerate()
                            .find(|(_, f)| &f.name == fname)
                            .ok_or_else(|| format!("unknown field `{}` on record `{}`", fname, rname))?;
                        let fv = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = call i64 @__tn_slot_get(i64 {}, i64 {})\n",
                            fv, val, idx
                        ));
                        self.emit_pattern_check(&fv, &fl.ty, sp, fail_lbl, bindings)?;
                    }
                }
                Ok(())
            }
            Pattern::Variant { name, binding, .. } => {
                let t = self
                    .resolve_enum_tag(name)
                    .ok_or_else(|| format!("unknown variant `{}` in LLVM match", name))?;
                let tg = self.fresh_tmp();
                let eq = self.fresh_tmp();
                let ok_l = self.fresh_lbl("vok");
                self.code.push_str(&format!(
                    "  {} = call i64 @__tn_rc_tag(i64 {})\n  {} = icmp eq i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n",
                    tg, val, eq, tg, t, eq, ok_l, fail_lbl, ok_l
                ));
                if let Some(bn) = binding {
                    if bn != "_" {
                        let pay = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = call i64 @__tn_slot_get(i64 {}, i64 0)\n",
                            pay, val
                        ));
                        let bty = self.infer_match_binding_type(ty, name);
                        bindings.push((bn.clone(), pay, bty));
                    }
                }
                Ok(())
            }
            Pattern::VariantMulti { name, patterns, .. } => {
                let t = self
                    .resolve_enum_tag(name)
                    .ok_or_else(|| format!("unknown variant `{}` in LLVM match", name))?;
                let tg = self.fresh_tmp();
                let eq = self.fresh_tmp();
                let ok_l = self.fresh_lbl("vok");
                self.code.push_str(&format!(
                    "  {} = call i64 @__tn_rc_tag(i64 {})\n  {} = icmp eq i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n",
                    tg, val, eq, tg, t, eq, ok_l, fail_lbl, ok_l
                ));
                let ptys = self.resolve_variant_payload_tys(&base, name);
                for (idx, sp) in patterns.iter().enumerate() {
                    if matches!(sp, Pattern::Wildcard(_)) {
                        continue;
                    }
                    let fv = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @__tn_slot_get(i64 {}, i64 {})\n",
                        fv, val, idx
                    ));
                    let pty = ptys.get(idx).cloned().unwrap_or_else(|| named_ty("Any"));
                    self.emit_pattern_check(&fv, &pty, sp, fail_lbl, bindings)?;
                }
                Ok(())
            }
        }
    }

    pub(super) fn lower_match(
        &mut self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        mode: BlockMode,
        expected_ty: Option<&TypeExpr>,
    ) -> Result<String, String> {
        let scrutinee_ty = self.infer_expr_type(scrutinee);
        let inferred_match_nf = if expected_ty.is_none() {
            arms.iter().find_map(|arm| {
                let mut av = BTreeMap::new();
                for p in &arm.patterns {
                    self.bind_pattern_types_for_infer(&scrutinee_ty, p, &mut av);
                }
                let ty = self.infer_expr_type_with(&arm.body, &av);
                match scalar_kind_of_ty(&ty, self.alias_bases) {
                    Some(ScalarKind::F32) => Some(named_ty("Float32")),
                    Some(ScalarKind::F16) => Some(named_ty("Float16")),
                    Some(ScalarKind::BF16) => Some(named_ty("BFloat16")),
                    _ => None,
                }
            })
        } else {
            None
        };
        let expected_ty = expected_ty.or(inferred_match_nf.as_ref());

        // Unboxed `Option[Scalar]` fast path: `match f(args...) { Some(x) => ..., None => ... }`
        // calls `@f__opt_unboxed -> { i1, i64 }` directly with ZERO heap allocation!
        if let ExprKind::Call { callee, args } = &scrutinee.kind {
            if let ExprKind::Ident(fname) = &callee.kind {
                if self.opt_unboxed_fns.contains(fname) && can_lower_unboxed_opt_match(arms) {
                    let opt = self.emit_direct_call_common(
                        fname,
                        args,
                        DirectCallMode::OptUnboxed,
                    )?;
                    if self.terminated {
                        return Ok("0".into());
                    }
                    let is_some = self.fresh_tmp();
                    let payload = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = extractvalue {{ i1, i64 }} {}, 0\n  {} = extractvalue {{ i1, i64 }} {}, 1\n",
                        is_some, opt, payload, opt
                    ));
                    let payload_ty = self.infer_match_binding_type(&scrutinee_ty, "Some");

                    self.slot_id += 1;
                    let res_slot = format!("%mres_{}", self.slot_id);
                    self.entry_allocas.push_str(&format!(
                        "  {} = alloca i64\n  store i64 0, ptr {}\n",
                        res_slot, res_slot
                    ));
                    let end_l = self.fresh_lbl("mend");
                    let mut any_reachable = false;

                    for arm in arms {
                        let pat = &arm.patterns[0];
                        let is_wild = arm.guard.is_none() && matches!(pat, Pattern::Wildcard(_));
                        if is_wild {
                            let v = match mode {
                                BlockMode::Owned => self.lower_expr_owned(&arm.body, expected_ty)?,
                                BlockMode::Discarded => self.lower_expr_discarded(&arm.body)?,
                                BlockMode::Scalar => {
                                    let mut atemps = Vec::new();
                                    let av = self.lower_expr_borrowed_expected(&arm.body, expected_ty, &mut atemps)?;
                                    if !self.terminated {
                                        self.flush_temps(&atemps);
                                    }
                                    av
                                }
                            };
                            if !self.terminated {
                                self.code.push_str(&format!(
                                    "  store i64 {}, ptr {}\n  br label %{}\n",
                                    v, res_slot, end_l
                                ));
                                any_reachable = true;
                            }
                            self.terminated = false;
                            self.code.push_str(&format!("{}:\n", end_l));
                            if !any_reachable {
                                self.code.push_str("  unreachable\n");
                                self.terminated = true;
                                return Ok("0".into());
                            }
                            let out = self.fresh_tmp();
                            self.code
                                .push_str(&format!("  {} = load i64, ptr {}\n", out, res_slot));
                            return Ok(out);
                        }

                        let nxt_l = self.fresh_lbl("mnxt");
                        let saved_arm = self.save_lexical();
                        match pat {
                            Pattern::Wildcard(_) => {}
                            Pattern::Variant { name, binding, .. } if name == "Some" => {
                                let ok_l = self.fresh_lbl("mopt_ok");
                                self.code.push_str(&format!(
                                    "  br i1 {}, label %{}, label %{}\n{}:\n",
                                    is_some, ok_l, nxt_l, ok_l
                                ));
                                if let Some(bname) = binding {
                                    if bname != "_" {
                                        let bslot = self.fresh_var_slot(bname);
                                        self.code.push_str(&format!(
                                            "  store i64 {}, ptr {}\n",
                                            payload, bslot
                                        ));
                                        self.owned_rc_vars.remove(bname);
                                        self.borrowed_rc_vars.remove(bname);
                                        self.var_types.insert(bname.clone(), payload_ty.clone());
                                    }
                                }
                            }
                            Pattern::Variant { name, .. } if name == "None" => {
                                let ok_l = self.fresh_lbl("mopt_none");
                                self.code.push_str(&format!(
                                    "  br i1 {}, label %{}, label %{}\n{}:\n",
                                    is_some, nxt_l, ok_l, ok_l
                                ));
                            }
                            _ => unreachable!("validated by can_lower_unboxed_opt_match"),
                        }
                        if let Some(guard_expr) = &arm.guard {
                            let mut gtemps = Vec::new();
                            let gv = self.lower_expr_borrowed(guard_expr, &mut gtemps)?;
                            if self.terminated {
                                self.restore_lexical(saved_arm);
                                self.terminated = false;
                                self.code.push_str(&format!("{}:\n", nxt_l));
                                continue;
                            }
                            self.flush_temps(&gtemps);
                            let gc = self.fresh_tmp();
                            let body_l = self.fresh_lbl("mgbody");
                            self.code.push_str(&format!(
                                "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n",
                                gc, gv, gc, body_l, nxt_l, body_l
                            ));
                        }
                        let av = match mode {
                            BlockMode::Owned => self.lower_expr_owned(&arm.body, expected_ty)?,
                            BlockMode::Discarded => self.lower_expr_discarded(&arm.body)?,
                            BlockMode::Scalar => {
                                let mut atemps = Vec::new();
                                let v = self.lower_expr_borrowed_expected(&arm.body, expected_ty, &mut atemps)?;
                                if !self.terminated {
                                    self.flush_temps(&atemps);
                                }
                                v
                            }
                        };
                        self.restore_lexical(saved_arm);
                        if !self.terminated {
                            self.code.push_str(&format!(
                                "  store i64 {}, ptr {}\n  br label %{}\n",
                                av, res_slot, end_l
                            ));
                            any_reachable = true;
                        }
                        self.terminated = false;
                        self.code.push_str(&format!("{}:\n", nxt_l));
                    }

                    self.code.push_str(&format!(
                        "  store i64 0, ptr {}\n  br label %{}\n{}:\n",
                        res_slot, end_l, end_l
                    ));
                    let out = self.fresh_tmp();
                    self.code
                        .push_str(&format!("  {} = load i64, ptr {}\n", out, res_slot));
                    return Ok(out);
                }
            }
        }

        let mut mtemps = Vec::new();
        let sv = self.lower_expr_borrowed(scrutinee, &mut mtemps)?;
        if self.terminated {
            return Ok("0".into());
        }
        let temp_idx = self.temp_rc_scopes.len();
        self.temp_rc_scopes.push(mtemps);

        // Fast O(1) LLVM `switch` jump-table lowering for unguarded integer/bool/const
        // or unit-enum tag matches with >= 3 arms (zero chained icmp/br overhead!).
        if let Some(switch_out) =
            self.try_lower_match_switch(&sv, arms, mode, expected_ty)?
        {
            return Ok(switch_out);
        }

        self.slot_id += 1;
        let res_slot = format!("%mres_{}", self.slot_id);
        self.entry_allocas.push_str(&format!(
            "  {} = alloca i64\n  store i64 0, ptr {}\n",
            res_slot, res_slot
        ));
        let end_l = self.fresh_lbl("mend");
        let mut any_reachable = false;

        for arm in arms {
            let is_wild = arm.guard.is_none()
                && arm.patterns.len() == 1
                && matches!(arm.patterns[0], Pattern::Wildcard(_));
            if is_wild {
                let v = match mode {
                    BlockMode::Owned => self.lower_expr_owned(&arm.body, expected_ty)?,
                    BlockMode::Discarded => self.lower_expr_discarded(&arm.body)?,
                    BlockMode::Scalar => {
                        let mut atemps = Vec::new();
                        let av = self.lower_expr_borrowed_expected(&arm.body, expected_ty, &mut atemps)?;
                        if !self.terminated {
                            self.flush_temps(&atemps);
                        }
                        av
                    }
                };
                if !self.terminated {
                    self.code.push_str(&format!(
                        "  store i64 {}, ptr {}\n  br label %{}\n",
                        v, res_slot, end_l
                    ));
                    any_reachable = true;
                }
                self.terminated = false;
                self.code.push_str(&format!("{}:\n", end_l));
                let mt = self.temp_rc_scopes.pop().unwrap();
                if !any_reachable {
                    self.code.push_str("  unreachable\n");
                    self.terminated = true;
                    return Ok("0".into());
                }
                self.flush_temps(&mt);
                let out = self.fresh_tmp();
                self.code
                    .push_str(&format!("  {} = load i64, ptr {}\n", out, res_slot));
                return Ok(out);
            }

            let nxt_l = self.fresh_lbl("mnxt");
            let mut bindings: Vec<(String, String, TypeExpr)> = Vec::new();

            if arm.patterns.len() == 1 {
                self.emit_pattern_check(&sv, &scrutinee_ty, &arm.patterns[0], &nxt_l, &mut bindings)?;
            } else {
                let mat_l = self.fresh_lbl("marm");
                for (pi, p) in arm.patterns.iter().enumerate() {
                    let fail_target = if pi + 1 < arm.patterns.len() {
                        self.fresh_lbl("mor")
                    } else {
                        nxt_l.clone()
                    };
                    let mut pbinds = Vec::new();
                    self.emit_pattern_check(&sv, &scrutinee_ty, p, &fail_target, &mut pbinds)?;
                    self.code.push_str(&format!("  br label %{}\n", mat_l));
                    if pi + 1 < arm.patterns.len() {
                        self.code.push_str(&format!("{}:\n", fail_target));
                    }
                }
                self.code.push_str(&format!("{}:\n", mat_l));
            }

            let saved_arm = self.save_lexical();
            let arm_scope_idx = self.rc_scopes.len();
            self.rc_scopes.push(Vec::new());
            self.stack_rc_scopes.push(Vec::new());
            for (bn, bval, bty) in bindings {
                let bslot = self.fresh_var_slot(&bn);
                if self.type_is_rc(&bty) {
                    let inc = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @__tn_rc_inc(i64 {})\n  store i64 {}, ptr {}\n",
                        inc, bval, inc, bslot
                    ));
                    self.borrowed_rc_vars.remove(&bn);
                    self.owned_rc_vars.insert(bn.clone());
                    self.rc_scopes[arm_scope_idx].push((bn.clone(), bslot));
                } else {
                    self.code
                        .push_str(&format!("  store i64 {}, ptr {}\n", bval, bslot));
                    self.owned_rc_vars.remove(&bn);
                    self.borrowed_rc_vars.remove(&bn);
                }
                self.var_types.insert(bn, bty);
            }
            let arm_has_rc_bindings = !self.rc_scopes[arm_scope_idx].is_empty();
            if let Some(guard_expr) = &arm.guard {
                let mut gtemps = Vec::new();
                let gv = self.lower_expr_borrowed(guard_expr, &mut gtemps)?;
                if self.terminated {
                    self.rc_scopes.pop();
                    self.stack_rc_scopes.pop();
                    self.restore_lexical(saved_arm);
                    self.terminated = false;
                    self.code.push_str(&format!("{}:\n", nxt_l));
                    continue;
                }
                self.flush_temps(&gtemps);
                let gc = self.fresh_tmp();
                let body_l = self.fresh_lbl("mgbody");
                if arm_has_rc_bindings {
                    let gfail_l = self.fresh_lbl("mgfail");
                    self.code.push_str(&format!(
                        "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n",
                        gc, gv, gc, body_l, gfail_l, gfail_l
                    ));
                    self.emit_cleanup_scopes_from(arm_scope_idx, None);
                    self.code
                        .push_str(&format!("  br label %{}\n{}:\n", nxt_l, body_l));
                } else {
                    self.code.push_str(&format!(
                        "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n",
                        gc, gv, gc, body_l, nxt_l, body_l
                    ));
                }
            }
            let mut move_skip_slot: Option<String> = None;
            let av = match mode {
                BlockMode::Owned => {
                    if let ExprKind::Ident(tname) = &arm.body.kind {
                        if !self.inout_vars.contains(tname) {
                            if let Some(slot) = self.var_ptrs.get(tname).cloned() {
                                if self.find_owned_slot_in_scopes(&slot, arm_scope_idx) {
                                    move_skip_slot = Some(slot.clone());
                                    let lv = self.fresh_tmp();
                                    self.code.push_str(&format!(
                                        "  {} = load i64, ptr {}\n",
                                        lv, slot
                                    ));
                                    lv
                                } else {
                                    self.lower_expr_owned(&arm.body, expected_ty)?
                                }
                            } else {
                                self.lower_expr_owned(&arm.body, expected_ty)?
                            }
                        } else {
                            self.lower_expr_owned(&arm.body, expected_ty)?
                        }
                    } else {
                        self.lower_expr_owned(&arm.body, expected_ty)?
                    }
                }
                BlockMode::Discarded => self.lower_expr_discarded(&arm.body)?,
                BlockMode::Scalar => {
                    let mut atemps = Vec::new();
                    let v = self.lower_expr_borrowed_expected(&arm.body, expected_ty, &mut atemps)?;
                    if !self.terminated {
                        self.flush_temps(&atemps);
                    }
                    v
                }
            };
            if !self.terminated {
                self.emit_cleanup_scopes_from(arm_scope_idx, move_skip_slot.as_deref());
            }
            self.rc_scopes.pop();
            self.stack_rc_scopes.pop();
            self.restore_lexical(saved_arm);
            if !self.terminated {
                self.code.push_str(&format!(
                    "  store i64 {}, ptr {}\n  br label %{}\n",
                    av, res_slot, end_l
                ));
                any_reachable = true;
            }
            self.terminated = false;
            self.code.push_str(&format!("{}:\n", nxt_l));
        }

        self.code.push_str(&format!(
            "  store i64 0, ptr {}\n  br label %{}\n{}:\n",
            res_slot, end_l, end_l
        ));
        let mt = self.temp_rc_scopes.remove(temp_idx);
        self.flush_temps(&mt);
        let out = self.fresh_tmp();
        self.code
            .push_str(&format!("  {} = load i64, ptr {}\n", out, res_slot));
        Ok(out)
    }

    /// Emits a single LLVM `switch i64` jump table for unguarded scalar integer/bool/const
    /// or unit-enum tag `match` expressions with >= 3 arms, eliminating chained `icmp`/`br`.
    fn try_lower_match_switch(
        &mut self,
        sv: &str,
        arms: &[MatchArm],
        mode: BlockMode,
        expected_ty: Option<&TypeExpr>,
    ) -> Result<Option<String>, String> {
        if arms.len() < 3 || arms.iter().any(|a| a.guard.is_some()) {
            return Ok(None);
        }
        let mut has_int_bool = false;
        let mut has_unit_variant = false;
        let mut default_arm_idx: Option<usize> = None;
        let mut seen_keys: BTreeSet<i64> = BTreeSet::new();
        let mut arm_cases: Vec<Vec<i64>> = vec![Vec::new(); arms.len()];

        for (ai, arm) in arms.iter().enumerate() {
            let is_wild = arm.patterns.len() == 1 && matches!(arm.patterns[0], Pattern::Wildcard(_));
            if is_wild {
                if ai + 1 != arms.len() {
                    return Ok(None);
                }
                default_arm_idx = Some(ai);
                continue;
            }
            for pat in &arm.patterns {
                match pat {
                    Pattern::Int(n, _) => {
                        has_int_bool = true;
                        if seen_keys.insert(*n) {
                            arm_cases[ai].push(*n);
                        }
                    }
                    Pattern::Bool(b, _) => {
                        has_int_bool = true;
                        let key = if *b { 1 } else { 0 };
                        if seen_keys.insert(key) {
                            arm_cases[ai].push(key);
                        }
                    }
                    Pattern::Variant {
                        name,
                        binding: None,
                        ..
                    } => {
                        let Some(tag) = self.resolve_enum_tag(name) else {
                            return Ok(None);
                        };
                        has_unit_variant = true;
                        if seen_keys.insert(tag) {
                            arm_cases[ai].push(tag);
                        }
                    }
                    _ => return Ok(None),
                }
            }
        }
        if (has_int_bool && has_unit_variant) || (!has_int_bool && !has_unit_variant) {
            return Ok(None);
        }
        if seen_keys.len() < 2 {
            return Ok(None);
        }

        let switch_val = if has_unit_variant {
            let tg = self.fresh_tmp();
            self.code
                .push_str(&format!("  {} = call i64 @__tn_rc_tag(i64 {})\n", tg, sv));
            tg
        } else {
            sv.to_string()
        };

        self.slot_id += 1;
        let res_slot = format!("%mres_{}", self.slot_id);
        self.entry_allocas.push_str(&format!(
            "  {} = alloca i64\n  store i64 0, ptr {}\n",
            res_slot, res_slot
        ));
        let end_l = self.fresh_lbl("mend");
        let arm_lbls: Vec<String> = (0..arms.len()).map(|_| self.fresh_lbl("msw")).collect();
        let def_l = match default_arm_idx {
            Some(di) => arm_lbls[di].clone(),
            None => self.fresh_lbl("msw_def"),
        };

        self.code.push_str(&format!(
            "  switch i64 {}, label %{} [\n",
            switch_val, def_l
        ));
        for (ai, keys) in arm_cases.iter().enumerate() {
            for &k in keys {
                self.code
                    .push_str(&format!("    i64 {}, label %{}\n", k, arm_lbls[ai]));
            }
        }
        self.code.push_str("  ]\n");

        let mut any_reachable = false;
        for (ai, arm) in arms.iter().enumerate() {
            if arm_cases[ai].is_empty() && default_arm_idx != Some(ai) {
                continue;
            }
            self.terminated = false;
            self.code.push_str(&format!("{}:\n", arm_lbls[ai]));
            let saved_arm = self.save_lexical();
            let arm_scope_idx = self.rc_scopes.len();
            self.rc_scopes.push(Vec::new());
            self.stack_rc_scopes.push(Vec::new());
            let av = match mode {
                BlockMode::Owned => self.lower_expr_owned(&arm.body, expected_ty)?,
                BlockMode::Discarded => self.lower_expr_discarded(&arm.body)?,
                BlockMode::Scalar => {
                    let mut atemps = Vec::new();
                    let v = self.lower_expr_borrowed_expected(&arm.body, expected_ty, &mut atemps)?;
                    if !self.terminated {
                        self.flush_temps(&atemps);
                    }
                    v
                }
            };
            if !self.terminated {
                self.emit_cleanup_scopes_from(arm_scope_idx, None);
            }
            self.rc_scopes.pop();
            self.stack_rc_scopes.pop();
            self.restore_lexical(saved_arm);
            if !self.terminated {
                self.code.push_str(&format!(
                    "  store i64 {}, ptr {}\n  br label %{}\n",
                    av, res_slot, end_l
                ));
                any_reachable = true;
            }
        }
        if default_arm_idx.is_none() {
            self.code.push_str(&format!(
                "{}:\n  store i64 0, ptr {}\n  br label %{}\n",
                def_l, res_slot, end_l
            ));
            any_reachable = true;
        }
        self.terminated = false;
        self.code.push_str(&format!("{}:\n", end_l));
        let mt = self.temp_rc_scopes.pop().unwrap();
        if !any_reachable {
            self.code.push_str("  unreachable\n");
            self.terminated = true;
            return Ok(Some("0".into()));
        }
        self.flush_temps(&mt);
        let out = self.fresh_tmp();
        self.code
            .push_str(&format!("  {} = load i64, ptr {}\n", out, res_slot));
        Ok(Some(out))
    }

    pub(super) fn lower_enum_ctor(
        &mut self,
        tag: i64,
        payload_tys: &[TypeExpr],
        args: &[CallArg],
    ) -> Result<String, String> {
        if args.is_empty() {
            return Ok(self.emit_unit_enum_const(tag));
        }
        let o = self.fresh_tmp();
        let mut rc_mask = 0u64;
        let mut rc_indices: Vec<usize> = Vec::new();
        for (i, a) in args.iter().enumerate() {
            let pty = payload_tys.get(i);
            let is_rc = pty.is_some_and(|t| self.type_is_rc(t)) || self.expr_produces_rc(&a.value);
            if is_rc {
                rc_indices.push(i);
                if i < 64 {
                    rc_mask |= 1u64 << i;
                }
            }
        }
        if rc_indices.iter().any(|&i| i >= 64) {
            let num_words = args.len().div_ceil(64).max(1);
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
                o,
                tag,
                args.len(),
                bm_ptr
            ));
        } else {
            self.code.push_str(&format!(
                "  {} = call i64 @taut_rc_alloc(i64 {}, i64 {})\n",
                o,
                tag,
                args.len()
            ));
            if rc_mask != 0 {
                self.code.push_str(&format!(
                    "  call void @__tn_rc_set_rc_mask(i64 {}, i64 {})\n",
                    o, rc_mask as i64
                ));
            }
        }
        self.temp_rc_scopes.push(vec![o.clone()]);
        for (i, a) in args.iter().enumerate() {
            let pty = payload_tys.get(i);
            let is_rc = pty.is_some_and(|t| self.type_is_rc(t)) || self.expr_produces_rc(&a.value);
            let av = if is_rc {
                self.lower_expr_owned(&a.value, pty)?
            } else {
                let mut temps = Vec::new();
                let v = self.lower_expr_borrowed(&a.value, &mut temps)?;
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
                o, i, av
            ));
        }
        self.temp_rc_scopes.pop();
        Ok(o)
    }

    #[inline(never)]
    fn try_emit_rodata_index_load(&mut self, target: &Expr, idx_ir: &str) -> Option<String> {
        let vname = target.as_ident()?;
        if self.var_ptrs.contains_key(vname) {
            return None;
        }
        let spec = self.rodata_arrays.get(vname)?.clone();
        Some(self.emit_rodata_array_load_ir(&spec, idx_ir))
    }
}

/// Heuristic for LLVM `!prof !17` (1:2000) cold branch weights on `if` guards that call `panic`
/// or slow-path container growth/rehash helpers, keeping the hot path free of register spills.
pub(super) fn block_looks_cold_or_panic(blk: &Block) -> bool {
    fn expr_is_cold(e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Call { callee, .. } => match &callee.kind {
                ExprKind::Ident(n) => {
                    n == "panic"
                        || n == "abort"
                        || n.contains("_grow")
                        || n.contains("rehash")
                        || n.contains("overflow")
                }
                ExprKind::Field { field, .. } => {
                    field.contains("grow") || field.contains("rehash")
                }
                _ => false,
            },
            ExprKind::If { then_block, else_branch, .. } => {
                block_looks_cold_or_panic(then_block)
                    || else_branch.as_deref().is_some_and(expr_is_cold)
            }
            ExprKind::Block(b) => block_looks_cold_or_panic(b),
            _ => false,
        }
    }
    for st in &blk.stmts {
        match st {
            Stmt::Expr { expr, .. } | Stmt::Let { value: expr, .. } | Stmt::Assign { value: expr, .. } => {
                if expr_is_cold(expr) {
                    return true;
                }
            }
            Stmt::Mutate { body, .. } => {
                if block_looks_cold_or_panic(body) {
                    return true;
                }
            }
            _ => {}
        }
    }
    blk.tail.as_deref().is_some_and(expr_is_cold)
}
