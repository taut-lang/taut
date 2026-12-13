use super::*;

impl<'a> LlvmFnGen<'a> {
    pub(super) fn lower_expr_call_fresh(
        &mut self,
        expr: &Expr,
        callee: &Expr,
        args: &[CallArg],
        expected_ty: Option<&TypeExpr>,
    ) -> Result<String, String> {
        match &callee.kind {
                ExprKind::Field { target, field } if field == "parse" => {
                    if let ExprKind::Ident(rname) = &target.kind {
                        let tscope = self.temp_rc_scopes.len();
                        self.temp_rc_scopes.push(Vec::new());
                        let mut avals = Vec::new();
                        for a in args {
                            let mut atemps = Vec::new();
                            let av = self.lower_expr_borrowed(&a.value, &mut atemps)?;
                            if self.terminated {
                                self.temp_rc_scopes.pop();
                                return Ok("0".into());
                            }
                            self.temp_rc_scopes[tscope].extend(atemps);
                            avals.push(format!("i64 {}", av));
                        }
                        let temps = self.temp_rc_scopes.pop().unwrap();
                        let res = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = call i64 @taut_fn_{}__parse({})\n",
                            res,
                            sanitize(rname),
                            avals.join(", ")
                        ));
                        self.flush_temps(&temps);
                        return Ok(res);
                    }
                    Err("unsupported `.parse()` target in LLVM".into())
                }
                ExprKind::Field { target, field } => {
                    if let ExprKind::Ident(ename) = &target.kind {
                        let key = format!("{}.{}", ename, field);
                        if let Some(&tag) = self.enum_tags.get(&key) {
                            let ptys = self
                                .enum_variants
                                .get(&key)
                                .map(|vl| vl.payload_tys.clone())
                                .unwrap_or_default();
                            return self.lower_enum_ctor(tag, &ptys, args);
                        }
                    }
                    // Dynamic interface method dispatch: `d.method(args)` where `d: dyn Interface`!
                    let recv_ty = resolve_alias_ty(&self.infer_expr_type(target), self.alias_bases);
                    if let TypeExpr::Dyn { interface, .. } = recv_ty {
                        let dm = self
                            .dyn_interfaces
                            .get(&interface)
                            .and_then(|l| l.methods.iter().find(|m| m.name == *field))
                            .cloned()
                            .ok_or_else(|| {
                                format!("unknown method `{}` on `dyn {}` in LLVM codegen", field, interface)
                            })?;
                        let tscope = self.temp_rc_scopes.len();
                        self.temp_rc_scopes.push(Vec::new());
                        let defer_dyn_recv = dm.is_inout_self && matches!(&target.kind, ExprKind::Ident(_));
                        let mut d_val = if defer_dyn_recv {
                            String::new()
                        } else {
                            let mut dtemps = Vec::new();
                            let v = self.lower_expr_borrowed(target, &mut dtemps)?;
                            if self.terminated {
                                self.temp_rc_scopes.pop();
                                return Ok("0".into());
                            }
                            self.temp_rc_scopes[tscope].extend(dtemps);
                            v
                        };
                        let mut arg_slots: Vec<Option<String>> = vec![None; args.len()];
                        // Phase 1 (DEF-18): Evaluate all non-`inout` value arguments BEFORE
                        // snapshotting `inout self` or any `inout` arguments so nested calls
                        // mutating/CoW-cloning the receiver or an `inout` field stay visible.
                        for (idx, a) in args.iter().enumerate() {
                            let is_inout = dm.params_inout.get(idx).copied().unwrap_or(false);
                            if !is_inout {
                                let mut atemps = Vec::new();
                                let av = self.lower_expr_borrowed(&a.value, &mut atemps)?;
                                if self.terminated {
                                    self.temp_rc_scopes.pop();
                                    return Ok("0".into());
                                }
                                self.temp_rc_scopes[tscope].extend(atemps);
                                arg_slots[idx] = Some(format!("i64 {}", av));
                            }
                        }
                        if defer_dyn_recv {
                            let mut dtemps = Vec::new();
                            d_val = self.lower_expr_borrowed(target, &mut dtemps)?;
                            if self.terminated {
                                self.temp_rc_scopes.pop();
                                return Ok("0".into());
                            }
                            self.temp_rc_scopes[tscope].extend(dtemps);
                        }
                        let mut call_args = Vec::with_capacity(1 + args.len());
                        let mut inout_dyn_slot: Option<(String, String, Option<String>)> = None;

                        if dm.is_inout_self {
                            let d_uniq = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = call i64 @__tn_rc_ensure_unique(i64 {})\n",
                                d_uniq, d_val
                            ));
                            if let ExprKind::Ident(vname) = &target.kind {
                                if let Some(ptr) = self.var_ptrs.get(vname).cloned() {
                                    if self.inout_vars.contains(vname) {
                                        let slot_addr = self.fresh_tmp();
                                        let p = self.fresh_tmp();
                                        self.code.push_str(&format!(
                                            "  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n  store i64 {}, ptr {}, align 8, !tbaa !14\n",
                                            slot_addr, ptr, p, slot_addr, d_uniq, p
                                        ));
                                    } else {
                                        self.code
                                            .push_str(&format!("  store i64 {}, ptr {}\n", d_uniq, ptr));
                                    }
                                }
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
                            inout_dyn_slot = Some((d_uniq, slot, None));
                        } else {
                            let data_val = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = call i64 @__tn_slot_get(i64 {}, i64 0)\n",
                                data_val, d_val
                            ));
                            call_args.push(format!("i64 {}", data_val));
                        }

                        // Phase 2 (DEF-18): Snapshot `inout` arguments right before the call.
                        let mut writebacks: Vec<(String, String)> = Vec::new();
                        let mut field_writebacks: Vec<(String, usize, String)> = Vec::new();
                        for (idx, a) in args.iter().enumerate() {
                            let is_inout = dm.params_inout.get(idx).copied().unwrap_or(false);
                            if is_inout {
                                match &a.value.kind {
                                    ExprKind::Ident(vn) => {
                                        let cur = self.load_ident_val(vn)?;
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
                                        let uniq_obj = self.fresh_tmp();
                                        self.code.push_str(&format!(
                                            "  {} = call i64 @__tn_rc_ensure_unique(i64 {})\n",
                                            uniq_obj, cur_obj
                                        ));
                                        let vslot = self.var_ptrs[vn].clone();
                                        if self.inout_vars.contains(vn) {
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
                                        let cur_fv = self.fresh_tmp();
                                        self.code.push_str(&format!(
                                            "  {} = call i64 @__tn_slot_get(i64 {}, i64 {})\n",
                                            cur_fv, uniq_obj, fidx
                                        ));
                                        self.slot_id += 1;
                                        let tmp_slot = format!("%dyn_iof_{}_{}", self.slot_id, idx);
                                        self.entry_allocas.push_str(&format!(
                                            "  {} = alloca i64, align 8\n  store i64 0, ptr {}, align 8, !tbaa !14\n",
                                            tmp_slot, tmp_slot
                                        ));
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
                                        return Err("dyn method inout arg must be variable or record field".into());
                                    }
                                }
                            }
                        }
                        for slot in arg_slots {
                            call_args.push(slot.unwrap());
                        }
                        let temps = self.temp_rc_scopes.pop().unwrap();

                        let vt_i64 = self.fresh_tmp();
                        let vt_ptr = self.fresh_tmp();
                        let slot_ptr = self.fresh_tmp();
                        let fn_ptr = self.fresh_tmp();
                        let res = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = call i64 @__tn_slot_get(i64 {}, i64 1)\n  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds ptr, ptr {}, i64 {}\n  {} = load ptr, ptr {}\n  {} = call i64 {}({})\n",
                            vt_i64, d_val,
                            vt_ptr, vt_i64,
                            slot_ptr, vt_ptr, dm.slot_idx,
                            fn_ptr, slot_ptr,
                            res, fn_ptr, call_args.join(", ")
                        ));
                        if let Some((d_uniq, slot, _)) = inout_dyn_slot {
                            let updated = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = load i64, ptr {}, align 8, !tbaa !14\n  call void @__tn_slot_set_prim(i64 {}, i64 0, i64 {})\n",
                                updated, slot, d_uniq, updated
                            ));
                        }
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
                        return Ok(res);
                    }
                    Err(format!(
                        "unsupported method call `{}` on `{}` in LLVM codegen",
                        field,
                        recv_ty.display_name()
                    ))
                }
                ExprKind::Ident(fname) => {
                    if fname == "__make_closure" && args.len() >= 2 {
                        let csym = match &args[0].value.kind {
                            ExprKind::Str(s) => s.clone(),
                            _ => return Err("__make_closure expects closure fn symbol".into()),
                        };
                        let rc_mask = match &args[1].value.kind {
                            ExprKind::Int(m) => *m,
                            _ => 0,
                        };
                        let captures = &args[2..];
                        let obj = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = call i64 @taut_rc_alloc(i64 {}, i64 {})\n",
                            obj,
                            TAG_CLOSURE,
                            1 + captures.len()
                        ));
                        if rc_mask != 0 {
                            self.code.push_str(&format!(
                                "  call void @__tn_rc_set_rc_mask(i64 {}, i64 {})\n",
                                obj, rc_mask
                            ));
                        }
                        let fptr = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = ptrtoint ptr @taut_fn_{} to i64\n  call void @__tn_slot_set_prim(i64 {}, i64 0, i64 {})\n",
                            fptr,
                            sanitize(&csym),
                            obj,
                            fptr
                        ));
                        self.temp_rc_scopes.push(vec![obj.clone()]);
                        for (k, cap) in captures.iter().enumerate() {
                            let bit = 1i64.checked_shl((k + 1) as u32).unwrap_or(0);
                            let is_rc = (rc_mask & bit) != 0;
                            let cv = if is_rc {
                                self.lower_expr_owned(&cap.value, None)?
                            } else {
                                let mut temps = Vec::new();
                                let v = self.lower_expr_borrowed(&cap.value, &mut temps)?;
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
                                obj,
                                k + 1,
                                cv
                            ));
                        }
                        self.temp_rc_scopes.pop();
                        return Ok(obj);
                    }
                    if fname == "__closure_get" && args.len() == 2 {
                        let mut etemps = Vec::new();
                        let env = self.lower_expr_borrowed(&args[0].value, &mut etemps)?;
                        if self.terminated {
                            return Ok("0".into());
                        }
                        self.temp_rc_scopes.push(etemps);
                        let mut itemps = Vec::new();
                        let idx = self.lower_expr_borrowed(&args[1].value, &mut itemps)?;
                        let etemps = self.temp_rc_scopes.pop().unwrap();
                        if self.terminated {
                            return Ok("0".into());
                        }
                        let res = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = call i64 @__tn_slot_get(i64 {}, i64 {})\n",
                            res, env, idx
                        ));
                        self.flush_temps(&itemps);
                        self.flush_temps(&etemps);
                        return Ok(res);
                    }
                    if fname == "__call_closure" && !args.is_empty() {
                        let tscope = self.temp_rc_scopes.len();
                        self.temp_rc_scopes.push(Vec::new());
                        let mut ctemps = Vec::new();
                        let cl_val = self.lower_expr_borrowed(&args[0].value, &mut ctemps)?;
                        if self.terminated {
                            self.temp_rc_scopes.pop();
                            return Ok("0".into());
                        }
                        self.temp_rc_scopes[tscope].extend(ctemps);
                        let mut call_args = Vec::with_capacity(args.len());
                        call_args.push(format!("i64 {}", cl_val));
                        for a in &args[1..] {
                            let mut atemps = Vec::new();
                            let av = self.lower_expr_borrowed(&a.value, &mut atemps)?;
                            if self.terminated {
                                self.temp_rc_scopes.pop();
                                return Ok("0".into());
                            }
                            self.temp_rc_scopes[tscope].extend(atemps);
                            call_args.push(format!("i64 {}", av));
                        }
                        let temps = self.temp_rc_scopes.pop().unwrap();
                        let fn_i64 = self.fresh_tmp();
                        let fn_ptr = self.fresh_tmp();
                        let res = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = call i64 @__tn_slot_get(i64 {}, i64 0)\n  {} = inttoptr i64 {} to ptr\n  {} = call i64 {}({})\n",
                            fn_i64,
                            cl_val,
                            fn_ptr,
                            fn_i64,
                            res,
                            fn_ptr,
                            call_args.join(", ")
                        ));
                        self.flush_temps(&temps);
                        return Ok(res);
                    }
                    if fname == "__box_dyn" && args.len() == 3 {
                        let vsym = match &args[1].value.kind {
                            ExprKind::Str(s) => s.clone(),
                            _ => return Err("__box_dyn expects vtable symbol string".into()),
                        };
                        let data_is_rc = matches!(&args[2].value.kind, ExprKind::Int(n) if *n != 0);
                        let data_val = if data_is_rc {
                            self.lower_expr_owned(&args[0].value, None)?
                        } else {
                            let mut temps = Vec::new();
                            let v = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                            if !self.terminated {
                                self.flush_temps(&temps);
                            }
                            v
                        };
                        if self.terminated {
                            return Ok("0".into());
                        }
                        let obj = self.fresh_tmp();
                        let vt_i64 = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = call i64 @taut_rc_alloc(i64 {}, i64 2)\n",
                            obj, TAG_DYN
                        ));
                        if data_is_rc {
                            self.code.push_str(&format!(
                                "  call void @__tn_rc_set_rc_mask(i64 {}, i64 1)\n",
                                obj
                            ));
                        }
                        self.code.push_str(&format!(
                            "  call void @__tn_slot_set_prim(i64 {}, i64 0, i64 {})\n  {} = ptrtoint ptr @{} to i64\n  call void @__tn_slot_set_prim(i64 {}, i64 1, i64 {})\n",
                            obj, data_val,
                            vt_i64, sanitize(&vsym),
                            obj, vt_i64
                        ));
                        return Ok(obj);
                    }
                    if matches!(
                        fname.as_str(),
                        "__print_int"
                            | "__print_float"
                            | "__print_bool"
                            | "__print_text"
                            | "__print_int_part"
                            | "__print_float_part"
                            | "__print_bool_part"
                            | "__print_text_part"
                    ) && args.len() == 1
                    {
                        let rt_sym = match fname.as_str() {
                            "__print_int" => "@taut_rt_print_int",
                            "__print_float" => "@taut_rt_print_float",
                            "__print_bool" => "@taut_rt_print_bool",
                            "__print_text" => "@taut_rt_print_text",
                            "__print_int_part" => "@taut_rt_print_int_part",
                            "__print_float_part" => "@taut_rt_print_float_part",
                            "__print_bool_part" => "@taut_rt_print_bool_part",
                            "__print_text_part" => "@taut_rt_print_text_part",
                            _ => unreachable!(),
                        };
                        let mut temps = Vec::new();
                        let v = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                        if self.terminated {
                            return Ok("0".into());
                        }
                        let res = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = call i64 {}(i64 {})\n",
                            res, rt_sym, v
                        ));
                        self.flush_temps(&temps);
                        return Ok(res);
                    }
                    if fname == "len" && args.len() == 1 {
                        let arg_ty = self.infer_expr_type(&args[0].value);
                        if let Some((_, alen, _, _)) = self.array_layout(&arg_ty) {
                            let mut temps = Vec::new();
                            let _ = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                            if self.terminated {
                                return Ok("0".into());
                            }
                            self.flush_temps(&temps);
                            return Ok(alen.to_string());
                        }
                        if matches!(resolve_alias_ty(&arg_ty, self.alias_bases), TypeExpr::Named { ref name, .. } if name == "BytesSlice") {
                            let mut temps = Vec::new();
                            let v = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                            if self.terminated {
                                return Ok("0".into());
                            }
                            let res = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = call i64 @taut_slice_len(i64 {})\n",
                                res, v
                            ));
                            self.flush_temps(&temps);
                            return Ok(res);
                        }
                        let mut temps = Vec::new();
                        let v = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                        if self.terminated {
                            return Ok("0".into());
                        }
                        let res = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = call i64 @__tn_rc_len(i64 {})\n",
                            res, v
                        ));
                        self.flush_temps(&temps);
                        return Ok(res);
                    }
                    // Native LLVM SIMD vector IR (takes priority over scalar syscall fallback!)
                    if let Some(simd_res) = self.try_emit_simd_builtin(fname, args, expected_ty)? {
                        return Ok(simd_res);
                    }
                    // Zero-cost hardware IEEE-754 square root (`FSQRT` / `SQRTSD` / `f64.sqrt`, exact 0.5-ULP)
                    if fname == "math_sqrt" && args.len() == 1 {
                        let is_f32 = self.scalar_kind_of_expr(&args[0].value) == Some(ScalarKind::F32);
                        let mut temps = Vec::new();
                        let v = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                        if self.terminated {
                            return Ok("0".into());
                        }
                        self.flush_temps(&temps);
                        let res = self.fresh_tmp();
                        if is_f32 {
                            let i32v = self.fresh_tmp();
                            let fv = self.fresh_tmp();
                            let sq = self.fresh_tmp();
                            let out32 = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = trunc i64 {} to i32\n  {} = bitcast i32 {} to float\n  {} = call float @llvm.sqrt.f32(float {})\n  {} = bitcast float {} to i32\n  {} = zext i32 {} to i64\n",
                                i32v, v, fv, i32v, sq, fv, out32, sq, res, out32
                            ));
                        } else {
                            let dv = self.fresh_tmp();
                            let sq = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = bitcast i64 {} to double\n  {} = call double @llvm.sqrt.f64(double {})\n  {} = bitcast double {} to i64\n",
                                dv, v, sq, dv, res, sq
                            ));
                        }
                        return Ok(res);
                    }
                    // Zero-cost IEEE-754 float bitcast intrinsics (all targets: Native/Wasm32/Freestanding)
                    if matches!(
                        fname.as_str(),
                        "f32_from_bits" | "f32_to_bits" | "f64_from_bits" | "f64_to_bits"
                    ) && args.len() == 1
                    {
                        let mut temps = Vec::new();
                        let v = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                        if self.terminated {
                            return Ok("0".into());
                        }
                        self.flush_temps(&temps);
                        if matches!(fname.as_str(), "f32_from_bits" | "f32_to_bits") {
                            let res = self.fresh_tmp();
                            self.code
                                .push_str(&format!("  {} = and i64 {}, 4294967295\n", res, v));
                            return Ok(res);
                        }
                        return Ok(v);
                    }
                    // Native LLVM hardware bit intrinsics
                    if matches!(
                        fname.as_str(),
                        "clz" | "ctz" | "popcnt" | "bswap16" | "bswap32" | "bswap64"
                    ) && args.len() == 1
                    {
                        let mut temps = Vec::new();
                        let v = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                        if self.terminated {
                            return Ok("0".into());
                        }
                        self.flush_temps(&temps);
                        let res = self.fresh_tmp();
                        match fname.as_str() {
                            "clz" => self.code.push_str(&format!(
                                "  {} = call i64 @llvm.ctlz.i64(i64 {}, i1 false)\n",
                                res, v
                            )),
                            "ctz" => self.code.push_str(&format!(
                                "  {} = call i64 @llvm.cttz.i64(i64 {}, i1 false)\n",
                                res, v
                            )),
                            "popcnt" => self.code.push_str(&format!(
                                "  {} = call i64 @llvm.ctpop.i64(i64 {})\n",
                                res, v
                            )),
                            "bswap16" => {
                                let t = self.fresh_tmp();
                                let b = self.fresh_tmp();
                                self.code.push_str(&format!(
                                    "  {} = trunc i64 {} to i16\n  {} = call i16 @llvm.bswap.i16(i16 {})\n  {} = zext i16 {} to i64\n",
                                    t, v, b, t, res, b
                                ));
                            }
                            "bswap32" => {
                                let t = self.fresh_tmp();
                                let b = self.fresh_tmp();
                                self.code.push_str(&format!(
                                    "  {} = trunc i64 {} to i32\n  {} = call i32 @llvm.bswap.i32(i32 {})\n  {} = zext i32 {} to i64\n",
                                    t, v, b, t, res, b
                                ));
                            }
                            _ => self.code.push_str(&format!(
                                "  {} = call i64 @llvm.bswap.i64(i64 {})\n",
                                res, v
                            )),
                        }
                        return Ok(res);
                    }
                    if (fname == "rotl64" || fname == "rotr64") && args.len() == 2 {
                        let mut xtemps = Vec::new();
                        let x = self.lower_expr_borrowed(&args[0].value, &mut xtemps)?;
                        if self.terminated {
                            return Ok("0".into());
                        }
                        self.temp_rc_scopes.push(xtemps);
                        let mut ntemps = Vec::new();
                        let n = self.lower_expr_borrowed(&args[1].value, &mut ntemps)?;
                        let xtemps = self.temp_rc_scopes.pop().unwrap();
                        if self.terminated {
                            return Ok("0".into());
                        }
                        self.flush_temps(&ntemps);
                        self.flush_temps(&xtemps);
                        let res = self.fresh_tmp();
                        let intr = if fname == "rotl64" { "@llvm.fshl.i64" } else { "@llvm.fshr.i64" };
                        self.code.push_str(&format!(
                            "  {} = call i64 {}(i64 {}, i64 {}, i64 {})\n",
                            res, intr, x, x, n
                        ));
                        return Ok(res);
                    }
                    if matches!(
                        fname.as_str(),
                        "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "saturating_add" | "saturating_sub"
                    ) && args.len() == 2
                    {
                        let sk = self
                            .scalar_kind_of_expr(&args[0].value)
                            .or_else(|| self.scalar_kind_of_expr(&args[1].value))
                            .unwrap_or(ScalarKind::I64);
                        let mut atemps = Vec::new();
                        let a = self.lower_expr_borrowed(&args[0].value, &mut atemps)?;
                        if self.terminated {
                            return Ok("0".into());
                        }
                        self.temp_rc_scopes.push(atemps);
                        let mut btemps = Vec::new();
                        let b = self.lower_expr_borrowed(&args[1].value, &mut btemps)?;
                        let atemps = self.temp_rc_scopes.pop().unwrap();
                        if self.terminated {
                            return Ok("0".into());
                        }
                        self.flush_temps(&btemps);
                        self.flush_temps(&atemps);
                        if matches!(fname.as_str(), "wrapping_add" | "wrapping_sub" | "wrapping_mul") {
                            let iop = match fname.as_str() {
                                "wrapping_add" => "add",
                                "wrapping_sub" => "sub",
                                _ => "mul",
                            };
                            let r = self.fresh_tmp();
                            self.code.push_str(&format!("  {} = {} i64 {}, {}\n", r, iop, a, b));
                            return Ok(self.normalize_scalar(&r, sk));
                        }
                        let (ity, bits) = match sk {
                            ScalarKind::I8 | ScalarKind::U8 => ("i8", 8),
                            ScalarKind::I16 | ScalarKind::U16 => ("i16", 16),
                            ScalarKind::I32 | ScalarKind::U32 => ("i32", 32),
                            _ => ("i64", 64),
                        };
                        let prefix = match (fname.as_str(), sk.is_unsigned()) {
                            ("saturating_add", false) => "sadd",
                            ("saturating_add", true) => "uadd",
                            (_, false) => "ssub",
                            (_, true) => "usub",
                        };
                        let res = self.fresh_tmp();
                        if bits == 64 {
                            self.code.push_str(&format!(
                                "  {} = call i64 @llvm.{}.sat.i64(i64 {}, i64 {})\n",
                                res, prefix, a, b
                            ));
                        } else {
                            let ta = self.fresh_tmp();
                            let tb = self.fresh_tmp();
                            let sv = self.fresh_tmp();
                            let ext = if sk.is_unsigned() { "zext" } else { "sext" };
                            self.code.push_str(&format!(
                                "  {} = trunc i64 {} to {}\n  {} = trunc i64 {} to {}\n  {} = call {} @llvm.{}.sat.{}({} {}, {} {})\n  {} = {} {} {} to i64\n",
                                ta, a, ity, tb, b, ity, sv, ity, prefix, ity, ity, ta, ity, tb, res, ext, ity, sv
                            ));
                        }
                        return Ok(res);
                    }
                    if is_consuming_cow_builtin(fname)
                        && !args.is_empty()
                        && self.syscall_map.contains_key(fname)
                    {
                        let csym = *self
                            .syscall_map
                            .get(fname)
                            .ok_or_else(|| format!("unknown cow builtin `{}`", fname))?;
                        let mut avals = Vec::with_capacity(args.len());
                        let a0 = self.lower_expr_owned(&args[0].value, expected_ty)?;
                        if self.terminated {
                            return Ok("0".into());
                        }
                        avals.push(format!("i64 {}", a0));
                        let tscope = self.temp_rc_scopes.len();
                        self.temp_rc_scopes.push(vec![a0]);
                        for a in &args[1..] {
                            let mut atemps = Vec::new();
                            let av = self.lower_expr_borrowed(&a.value, &mut atemps)?;
                            if self.terminated {
                                self.temp_rc_scopes.pop();
                                return Ok("0".into());
                            }
                            self.temp_rc_scopes[tscope].extend(atemps);
                            avals.push(format!("i64 {}", av));
                        }
                        let mut all_temps = self.temp_rc_scopes.pop().unwrap();
                        all_temps.remove(0); // `a0` is consumed by the COW builtin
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
                        self.flush_temps(&all_temps);
                        return Ok(res);
                    }
                    if fname == "task_spawn"
                        && args.len() == 1
                        && self.syscall_map.contains_key("task_spawn")
                    {
                        let cl = self.lower_expr_owned(&args[0].value, None)?;
                        if self.terminated {
                            return Ok("0".into());
                        }
                        let res = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = call i64 @taut_sched_spawn_owned(i64 {})\n",
                            res, cl
                        ));
                        return Ok(res);
                    }
                    if fname == "null_ptr" && args.is_empty() {
                        return Ok("0".to_string());
                    }
                    if fname == "ptr_is_null" && args.len() == 1 {
                        let mut temps = Vec::new();
                        let p = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                        if self.terminated {
                            return Ok("0".into());
                        }
                        self.flush_temps(&temps);
                        let c = self.fresh_tmp();
                        let r = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = icmp eq i64 {}, 0\n  {} = zext i1 {} to i64\n",
                            c, p, r, c
                        ));
                        return Ok(r);
                    }
                    if (fname == "ptr_of" || fname == "mut_ptr_of") && args.len() == 1 {
                        let arg = &args[0].value;
                        let aty = self.infer_expr_type(arg);
                        let abase = resolve_alias_ty(&aty, self.alias_bases);
                        let is_buf = self.is_c_value_type(&abase)
                            || matches!(&abase, TypeExpr::Named { name, .. } if name == "Bytes" || name == "Text");
                        if is_buf {
                            if let Some(vname) = arg.as_ident()
                                && let Some((stk_arr, nwords, data_word_idx)) = self.stack_cstruct_allocas.get(vname).cloned()
                            {
                                let dp_ptr = self.fresh_tmp();
                                let dp = self.fresh_tmp();
                                self.code.push_str(&format!(
                                    "  {} = getelementptr inbounds [{} x i64], ptr {}, i64 0, i64 {}\n  {} = ptrtoint ptr {} to i64\n",
                                    dp_ptr, nwords, stk_arr, data_word_idx, dp, dp_ptr
                                ));
                                return Ok(dp);
                            }
                            if let Some(vname) = arg.as_ident()
                                && let Some((stka, elem_ir, alen, _stride, hdr_words)) =
                                    self.stack_array_allocas.get(vname).cloned()
                            {
                                let agg_ty = format!("{{ [{} x i64], [{} x {}] }}", hdr_words, alen, elem_ir);
                                let dp_ptr = self.fresh_tmp();
                                let dp = self.fresh_tmp();
                                self.code.push_str(&format!(
                                    "  {} = getelementptr inbounds {}, ptr {}, i64 0, i32 1, i64 0\n  {} = ptrtoint ptr {} to i64\n",
                                    dp_ptr, agg_ty, stka, dp, dp_ptr
                                ));
                                return Ok(dp);
                            }
                            if fname == "mut_ptr_of" {
                                if let Some(vname) = arg.as_ident() {
                                    let cur = self.load_ident_val(vname)?;
                                    let uniq = if self.is_c_value_type(&abase) {
                                        self.emit_ensure_unique_cstruct_or_stack(&cur)
                                    } else {
                                        let u = self.fresh_tmp();
                                        self.code.push_str(&format!(
                                            "  {} = call i64 @__tn_rc_ensure_unique(i64 {})\n",
                                            u, cur
                                        ));
                                        u
                                    };
                                    let dp = self.fresh_tmp();
                                    let vslot = self.var_ptrs[vname].clone();
                                    if self.inout_vars.contains(vname) {
                                        let ai = self.fresh_tmp();
                                        let ap = self.fresh_tmp();
                                        self.code.push_str(&format!(
                                            "  {} = load i64, ptr {}\n  {} = inttoptr i64 {} to ptr\n  store i64 {}, ptr {}\n",
                                            ai, vslot, ap, ai, uniq, ap
                                        ));
                                    } else {
                                        self.code.push_str(&format!(
                                            "  store i64 {}, ptr {}\n",
                                            uniq, vslot
                                        ));
                                    }
                                    self.code.push_str(&format!(
                                        "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n",
                                        dp, uniq
                                    ));
                                    return Ok(dp);
                                }
                            }
                            let mut temps = Vec::new();
                            let v = self.lower_expr_borrowed(arg, &mut temps)?;
                            if self.terminated {
                                return Ok("0".into());
                            }
                            let dp = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = call i64 @__tn_cstruct_data_ptr(i64 {})\n",
                                dp, v
                            ));
                            self.flush_temps(&temps);
                            return Ok(dp);
                        }
                        if let ExprKind::Ident(vname) = &arg.kind {
                            if let Some(slot) = self.var_ptrs.get(vname).cloned() {
                                if self.inout_vars.contains(vname) {
                                    let p = self.fresh_tmp();
                                    self.code.push_str(&format!("  {} = load i64, ptr {}\n", p, slot));
                                    return Ok(p);
                                }
                                let p = self.fresh_tmp();
                                self.code.push_str(&format!("  {} = ptrtoint ptr {} to i64\n", p, slot));
                                return Ok(p);
                            }
                        }
                        let mut temps = Vec::new();
                        let v = self.lower_expr_borrowed(arg, &mut temps)?;
                        if self.terminated {
                            return Ok("0".into());
                        }
                        self.slot_id += 1;
                        let s = format!("%ptrof_{}", self.slot_id);
                        self.entry_allocas.push_str(&format!("  {} = alloca i64\n", s));
                        let p = self.fresh_tmp();
                        self.code.push_str(&format!("  {} = ptrtoint ptr {} to i64\n", p, s));
                        self.emit_mem_store(&p, 0, &v, &abase, false)?;
                        self.flush_temps(&temps);
                        return Ok(p);
                    }
                    if fname == "__ptr_add" && args.len() == 3 {
                        let tscope = self.temp_rc_scopes.len();
                        self.temp_rc_scopes.push(Vec::new());
                        let mut t0 = Vec::new();
                        let p = self.lower_expr_borrowed(&args[0].value, &mut t0)?;
                        if self.terminated {
                            self.temp_rc_scopes.pop();
                            return Ok("0".into());
                        }
                        self.temp_rc_scopes[tscope].extend(t0);
                        let mut t1 = Vec::new();
                        let n = self.lower_expr_borrowed(&args[1].value, &mut t1)?;
                        if self.terminated {
                            self.temp_rc_scopes.pop();
                            return Ok("0".into());
                        }
                        self.temp_rc_scopes[tscope].extend(t1);
                        let mut t2 = Vec::new();
                        let sz = self.lower_expr_borrowed(&args[2].value, &mut t2)?;
                        let mut temps = self.temp_rc_scopes.pop().unwrap();
                        if self.terminated {
                            return Ok("0".into());
                        }
                        temps.extend(t2);
                        self.flush_temps(&temps);
                        let off = self.fresh_tmp();
                        let res = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = mul i64 {}, {}\n  {} = add i64 {}, {}\n",
                            off, n, sz, res, p, off
                        ));
                        return Ok(res);
                    }
                    if (fname == "ptr_read" || fname == "volatile_read") && args.len() == 1 {
                        let pty = self.infer_expr_type(&args[0].value);
                        let elem_ty = self
                            .ptr_pointee_ty(&pty)
                            .unwrap_or_else(|| named_ty("Int64"));
                        let mut temps = Vec::new();
                        let p = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                        if self.terminated {
                            return Ok("0".into());
                        }
                        let v = self.emit_mem_load(&p, 0, &elem_ty, fname == "volatile_read")?;
                        self.flush_temps(&temps);
                        return Ok(v);
                    }
                    if (fname == "ptr_write" || fname == "volatile_write") && args.len() == 2 {
                        let pty = self.infer_expr_type(&args[0].value);
                        let elem_ty = self
                            .ptr_pointee_ty(&pty)
                            .unwrap_or_else(|| self.infer_expr_type(&args[1].value));
                        let mut ptemps = Vec::new();
                        let p = self.lower_expr_borrowed(&args[0].value, &mut ptemps)?;
                        if self.terminated {
                            return Ok("0".into());
                        }
                        self.temp_rc_scopes.push(ptemps);
                        let mut vtemps = Vec::new();
                        let v = self.lower_expr_borrowed(&args[1].value, &mut vtemps)?;
                        let ptemps = self.temp_rc_scopes.pop().unwrap();
                        if self.terminated {
                            return Ok("0".into());
                        }
                        self.emit_mem_store(&p, 0, &v, &elem_ty, fname == "volatile_write")?;
                        self.flush_temps(&vtemps);
                        self.flush_temps(&ptemps);
                        return Ok("0".into());
                    }
                    if fname == "c_fn_ptr" && args.len() == 1 {
                        if let ExprKind::Ident(target) = &args[0].value.kind {
                            let res = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = ptrtoint ptr @__taut_ccb_{} to i64\n",
                                res,
                                sanitize(target)
                            ));
                            return Ok(res);
                        }
                        return Err("`c_fn_ptr` requires a top-level function identifier".into());
                    }
                    if (fname == "c_call_ptr" || fname == "c_call_ptr_pair") && !args.is_empty() {
                        let mut lowered_args = Vec::with_capacity(args.len());
                        let mut temps = Vec::new();
                        for a in args {
                            self.temp_rc_scopes.push(temps);
                            let mut atemps = Vec::new();
                            let v = self.lower_expr_borrowed(&a.value, &mut atemps)?;
                            temps = self.temp_rc_scopes.pop().unwrap();
                            temps.extend(atemps);
                            if self.terminated {
                                return Ok("0".into());
                            }
                            lowered_args.push(v);
                        }
                        let fp_ptr = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = inttoptr i64 {} to ptr\n",
                            fp_ptr, lowered_args[0]
                        ));
                        let call_arg_list: Vec<String> = lowered_args[1..]
                            .iter()
                            .map(|v| format!("i64 {}", v))
                            .collect();
                        if fname == "c_call_ptr" {
                            let res = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = call i64 {}({})\n",
                                res,
                                fp_ptr,
                                call_arg_list.join(", ")
                            ));
                            self.flush_temps(&temps);
                            return Ok(res);
                        } else {
                            let pair = self.fresh_tmp();
                            let r0 = self.fresh_tmp();
                            let r1 = self.fresh_tmp();
                            let tup = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = call {{ i64, i64 }} {}({})\n  {} = extractvalue {{ i64, i64 }} {}, 0\n  {} = extractvalue {{ i64, i64 }} {}, 1\n  {} = call i64 @taut_rc_alloc(i64 {}, i64 2)\n  call void @__tn_slot_set_prim(i64 {}, i64 0, i64 {})\n  call void @__tn_slot_set_prim(i64 {}, i64 1, i64 {})\n",
                                pair,
                                fp_ptr,
                                call_arg_list.join(", "),
                                r0,
                                pair,
                                r1,
                                pair,
                                tup,
                                TAG_TUPLE,
                                tup,
                                r0,
                                tup,
                                r1
                            ));
                            self.flush_temps(&temps);
                            return Ok(tup);
                        }
                    }
                    if fname == "static_addr" && args.len() == 1 {
                        if let ExprKind::Ident(target) = &args[0].value.kind
                            && let Some((gsym, _, _, _)) = self.static_globals.get(target)
                        {
                            let res = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = ptrtoint ptr @{} to i64\n",
                                res, gsym
                            ));
                            return Ok(res);
                        }
                        return Err("`static_addr` requires a `@static_global` or `@thread_local` identifier".into());
                    }
                    if fname == "atomic_fence" && args.len() == 1 {
                        let ord_const = args[0].value.const_int_lit();
                        let ord_kw = match ord_const {
                            Some(1) => "acquire",
                            Some(2) => "release",
                            Some(3) => "acq_rel",
                            _ => "seq_cst",
                        };
                        if ord_const.is_none() {
                            let mut temps = Vec::new();
                            let _ = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                            if self.terminated {
                                return Ok("0".into());
                            }
                            self.flush_temps(&temps);
                        }
                        self.code.push_str(&format!("  fence {}\n", ord_kw));
                        return Ok("0".into());
                    }
                    if fname == "asm_memory_barrier" && args.is_empty() {
                        self.code
                            .push_str("  call void asm sideeffect \"\", \"~{memory}\"()\n");
                        return Ok("0".into());
                    }
                    if fname == "raw_asm" && args.len() == 1 {
                        let tmpl_opt = taut_syntax::ast_helpers::expr_as_str_lit(&args[0].value)
                            .map(str::to_string)
                            .or_else(|| {
                                args[0]
                                    .value
                                    .as_ident()
                                    .and_then(|n| self.const_str_lits.get(n).cloned())
                            });
                        let Some(tmpl) = tmpl_opt else {
                            return Err("`raw_asm(tmpl)` requires a compile-time constant string template".into());
                        };
                        let escaped = super::ir_module::escape_llvm_bytes(tmpl.as_bytes());
                        self.code.push_str(&format!(
                            "  call void asm sideeffect \"{}\", \"~{{memory}}\"()\n",
                            escaped
                        ));
                        return Ok("0".into());
                    }
                    if fname == "atomic_load_raw" && args.len() == 2 {
                        let mut temps = Vec::new();
                        let p = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                        if self.terminated {
                            return Ok("0".into());
                        }
                        let ord_kw = match args[1].value.const_int_lit() {
                            Some(0) => "monotonic",
                            Some(1) => "acquire",
                            _ => "seq_cst",
                        };
                        self.flush_temps(&temps);
                        let ptr_r = self.fresh_tmp();
                        let res = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = inttoptr i64 {} to ptr\n  {} = load atomic i64, ptr {} {}, align 8\n",
                            ptr_r, p, res, ptr_r, ord_kw
                        ));
                        return Ok(res);
                    }
                    if fname == "atomic_store_raw" && args.len() == 3 {
                        let mut t1 = Vec::new();
                        let p = self.lower_expr_borrowed(&args[0].value, &mut t1)?;
                        if self.terminated {
                            return Ok("0".into());
                        }
                        self.temp_rc_scopes.push(t1);
                        let mut t2 = Vec::new();
                        let v = self.lower_expr_borrowed(&args[1].value, &mut t2)?;
                        let t1 = self.temp_rc_scopes.pop().unwrap();
                        if self.terminated {
                            return Ok("0".into());
                        }
                        let ord_kw = match args[2].value.const_int_lit() {
                            Some(0) => "monotonic",
                            Some(2) => "release",
                            _ => "seq_cst",
                        };
                        self.flush_temps(&t2);
                        self.flush_temps(&t1);
                        let ptr_r = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = inttoptr i64 {} to ptr\n  store atomic i64 {}, ptr {} {}, align 8\n",
                            ptr_r, p, v, ptr_r, ord_kw
                        ));
                        return Ok("0".into());
                    }
                    if matches!(fname.as_str(), "atomic_xchg_raw" | "atomic_fetch_add_raw" | "atomic_fetch_sub_raw") && args.len() == 3 {
                        let mut t1 = Vec::new();
                        let p = self.lower_expr_borrowed(&args[0].value, &mut t1)?;
                        if self.terminated {
                            return Ok("0".into());
                        }
                        self.temp_rc_scopes.push(t1);
                        let mut t2 = Vec::new();
                        let v = self.lower_expr_borrowed(&args[1].value, &mut t2)?;
                        let t1 = self.temp_rc_scopes.pop().unwrap();
                        if self.terminated {
                            return Ok("0".into());
                        }
                        let op_kw = match fname.as_str() {
                            "atomic_xchg_raw" => "xchg",
                            "atomic_fetch_add_raw" => "add",
                            _ => "sub",
                        };
                        let ord_kw = match args[2].value.const_int_lit() {
                            Some(0) => "monotonic",
                            Some(1) => "acquire",
                            Some(2) => "release",
                            Some(3) => "acq_rel",
                            _ => "seq_cst",
                        };
                        self.flush_temps(&t2);
                        self.flush_temps(&t1);
                        let ptr_r = self.fresh_tmp();
                        let res = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = inttoptr i64 {} to ptr\n  {} = atomicrmw {} ptr {}, i64 {} {}, align 8\n",
                            ptr_r, p, res, op_kw, ptr_r, v, ord_kw
                        ));
                        return Ok(res);
                    }
                    if (fname == "atomic_cas_raw" || fname == "atomic_cas_val_raw") && args.len() == 5 {
                        let mut t1 = Vec::new();
                        let p = self.lower_expr_borrowed(&args[0].value, &mut t1)?;
                        if self.terminated {
                            return Ok("0".into());
                        }
                        self.temp_rc_scopes.push(t1);
                        let mut t2 = Vec::new();
                        let exp = self.lower_expr_borrowed(&args[1].value, &mut t2)?;
                        if self.terminated {
                            self.temp_rc_scopes.pop();
                            return Ok("0".into());
                        }
                        self.temp_rc_scopes.push(t2);
                        let mut t3 = Vec::new();
                        let des = self.lower_expr_borrowed(&args[2].value, &mut t3)?;
                        let t2 = self.temp_rc_scopes.pop().unwrap();
                        let t1 = self.temp_rc_scopes.pop().unwrap();
                        if self.terminated {
                            return Ok("0".into());
                        }
                        let succ_kw = match args[3].value.const_int_lit() {
                            Some(0) => "monotonic",
                            Some(1) => "acquire",
                            Some(2) => "release",
                            Some(3) => "acq_rel",
                            _ => "seq_cst",
                        };
                        let fail_kw = match args[4].value.const_int_lit() {
                            Some(0) => "monotonic",
                            Some(1) => "acquire",
                            _ => "seq_cst",
                        };
                        // Ensure LLVM invariant `fail_ord <= succ_ord` even for dynamic orders
                        let (eff_succ, eff_fail) = match (succ_kw, fail_kw) {
                            ("monotonic", "acquire") | ("monotonic", "seq_cst")
                            | ("acquire", "seq_cst") | ("release", "acquire")
                            | ("release", "seq_cst") | ("acq_rel", "seq_cst") => ("seq_cst", "seq_cst"),
                            pair => pair,
                        };
                        self.flush_temps(&t3);
                        self.flush_temps(&t2);
                        self.flush_temps(&t1);
                        let ptr_r = self.fresh_tmp();
                        let pair_r = self.fresh_tmp();
                        let res = self.fresh_tmp();
                        if fname == "atomic_cas_raw" {
                            let ok_b = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = inttoptr i64 {} to ptr\n  {} = cmpxchg ptr {}, i64 {}, i64 {} {} {}, align 8\n  {} = extractvalue {{ i64, i1 }} {}, 1\n  {} = zext i1 {} to i64\n",
                                ptr_r, p, pair_r, ptr_r, exp, des, eff_succ, eff_fail, ok_b, pair_r, res, ok_b
                            ));
                        } else {
                            self.code.push_str(&format!(
                                "  {} = inttoptr i64 {} to ptr\n  {} = cmpxchg ptr {}, i64 {}, i64 {} {} {}, align 8\n  {} = extractvalue {{ i64, i1 }} {}, 0\n",
                                ptr_r, p, pair_r, ptr_r, exp, des, eff_succ, eff_fail, res, pair_r
                            ));
                        }
                        return Ok(res);
                    }
                    if let Some(ef) = self.extern_fns.get(fname).cloned() {
                        return self.emit_extern_c_call(&ef, args);
                    }
                    if fname == "push" && args.len() == 2 {
                        let xs_ty = self.infer_expr_type(&args[0].value);
                        if let Some((vec_ty, elem_bytes, _)) = self
                            .flat_simd_list_info(&xs_ty)
                            .or_else(|| expected_ty.and_then(|t| self.flat_simd_list_info(t)))
                            .or_else(|| self.simd_elem_info(&self.infer_expr_type(&args[1].value)))
                        {
                            let xs = self.lower_expr_owned(&args[0].value, expected_ty)?;
                            if self.terminated {
                                return Ok("0".into());
                            }
                            self.temp_rc_scopes.push(vec![xs.clone()]);
                            let mut temps = Vec::new();
                            let vv = self.lower_simd_vec_reg(&args[1].value, vec_ty, elem_bytes, &mut temps)?;
                            self.temp_rc_scopes.pop();
                            if self.terminated {
                                return Ok("0".into());
                            }
                            self.slot_id += 1;
                            let vslot = format!("%fpush_{}", self.slot_id);
                            self.entry_allocas
                                .push_str(&format!("  {} = alloca {}, align 8\n", vslot, vec_ty));
                            let res = self.fresh_tmp();
                            let tag = if elem_bytes == 16 { 17 } else { 18 };
                            self.code.push_str(&format!(
                                "  store {} {}, ptr {}, align 8\n  {} = call i64 @__tn_flat_list_push(i64 {}, i64 {}, i64 {}, ptr {})\n",
                                vec_ty, vv, vslot, res, xs, tag, elem_bytes, vslot
                            ));
                            self.flush_temps(&temps);
                            return Ok(res);
                        }
                        if self
                            .flat_scalar2_list_info(&xs_ty)
                            .or_else(|| expected_ty.and_then(|t| self.flat_scalar2_list_info(t)))
                            .or_else(|| self.scalar2_elem_info(&self.infer_expr_type(&args[1].value)))
                            .is_some()
                        {
                            let xs = self.lower_expr_owned(&args[0].value, expected_ty)?;
                            if self.terminated {
                                return Ok("0".into());
                            }
                            self.temp_rc_scopes.push(vec![xs.clone()]);
                            let mut temps = Vec::new();
                            let vv = self.lower_expr_borrowed(&args[1].value, &mut temps)?;
                            self.temp_rc_scopes.pop();
                            if self.terminated {
                                return Ok("0".into());
                            }
                            let v16 = self.fresh_tmp();
                            self.slot_id += 1;
                            let vslot = format!("%fs2push_{}", self.slot_id);
                            self.entry_allocas.push_str(&format!("  {} = alloca i16, align 2\n", vslot));
                            let res = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = trunc i64 {} to i16\n  store i16 {}, ptr {}, align 2\n  {} = call i64 @__tn_flat_list_push(i64 {}, i64 20, i64 2, ptr {})\n",
                                v16, vv, v16, vslot, res, xs, vslot
                            ));
                            self.flush_temps(&temps);
                            return Ok(res);
                        }
                        if self
                            .flat_scalar4_list_info(&xs_ty)
                            .or_else(|| expected_ty.and_then(|t| self.flat_scalar4_list_info(t)))
                            .or_else(|| self.scalar4_elem_info(&self.infer_expr_type(&args[1].value)))
                            .is_some()
                        {
                            let xs = self.lower_expr_owned(&args[0].value, expected_ty)?;
                            if self.terminated {
                                return Ok("0".into());
                            }
                            self.temp_rc_scopes.push(vec![xs.clone()]);
                            let mut temps = Vec::new();
                            let vv = self.lower_expr_borrowed(&args[1].value, &mut temps)?;
                            self.temp_rc_scopes.pop();
                            if self.terminated {
                                return Ok("0".into());
                            }
                            let v32 = self.fresh_tmp();
                            self.slot_id += 1;
                            let vslot = format!("%fs4push_{}", self.slot_id);
                            self.entry_allocas.push_str(&format!("  {} = alloca i32, align 4\n", vslot));
                            let res = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = trunc i64 {} to i32\n  store i32 {}, ptr {}, align 4\n  {} = call i64 @__tn_flat_list_push(i64 {}, i64 19, i64 4, ptr {})\n",
                                v32, vv, v32, vslot, res, xs, vslot
                            ));
                            self.flush_temps(&temps);
                            return Ok(res);
                        }
                        if let Some(pod_lay) = self
                            .flat_pod_record_list_info(&xs_ty)
                            .or_else(|| expected_ty.and_then(|t| self.flat_pod_record_list_info(t)))
                            .or_else(|| self.pod_record_elem_info(&self.infer_expr_type(&args[1].value)))
                        {
                            let fpod = self.flat_pod_layout_for(&pod_lay);
                            let elem_bytes = fpod.elem_bytes;
                            let xs = self.lower_expr_owned(&args[0].value, expected_ty)?;
                            if self.terminated {
                                return Ok("0".into());
                            }
                            self.temp_rc_scopes.push(vec![xs.clone()]);
                            let pptr = self.emit_eval_pod_into_packed_alloca(
                                &args[1].value,
                                &pod_lay,
                                &fpod,
                                "fpodpush",
                            )?;
                            self.temp_rc_scopes.pop();
                            if self.terminated {
                                return Ok("0".into());
                            }
                            let res = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = call i64 @__tn_flat_pod_list_push(i64 {}, i64 {}, ptr {})\n",
                                res, xs, elem_bytes, pptr
                            ));
                            return Ok(res);
                        }
                        let elem_is_rc = self
                            .list_elem_ty(&xs_ty)
                            .is_some_and(|et| self.type_is_rc(&et))
                            || self.expr_produces_rc(&args[1].value);
                        let xs = self.lower_expr_owned(&args[0].value, expected_ty)?;
                        if self.terminated {
                            return Ok("0".into());
                        }
                        self.temp_rc_scopes.push(vec![xs.clone()]);
                        let val = if elem_is_rc {
                            self.lower_expr_owned(&args[1].value, None)?
                        } else {
                            let mut temps = Vec::new();
                            let v = self.lower_expr_borrowed(&args[1].value, &mut temps)?;
                            if !self.terminated {
                                self.flush_temps(&temps);
                            }
                            v
                        };
                        self.temp_rc_scopes.pop();
                        if self.terminated {
                            return Ok("0".into());
                        }
                        if elem_is_rc {
                            self.code.push_str(&format!(
                                "  call void @__tn_rc_set_rc_mask(i64 {}, i64 {})\n",
                                xs, RC_MASK_ALL as i64
                            ));
                        }
                        let res = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = call i64 @__tn_list_push(i64 {}, i64 {})\n",
                            res, xs, val
                        ));
                        return Ok(res);
                    }
                    if fname == "list_filled" && args.len() == 2 {
                        if let Some((vec_ty, elem_bytes, _)) = expected_ty
                            .and_then(|t| self.flat_simd_list_info(t))
                            .or_else(|| self.simd_elem_info(&self.infer_expr_type(&args[1].value)))
                        {
                            let mut ctemps = Vec::new();
                            let count_v = self.lower_expr_borrowed(&args[0].value, &mut ctemps)?;
                            if self.terminated {
                                return Ok("0".into());
                            }
                            self.temp_rc_scopes.push(ctemps);
                            let mut vtemps = Vec::new();
                            let vv = self.lower_simd_vec_reg(&args[1].value, vec_ty, elem_bytes, &mut vtemps)?;
                            let ctemps = self.temp_rc_scopes.pop().unwrap();
                            if self.terminated {
                                return Ok("0".into());
                            }
                            self.slot_id += 1;
                            let islot = format!("%ffill_{}", self.slot_id);
                            self.entry_allocas
                                .push_str(&format!("  {} = alloca {}, align 8\n", islot, vec_ty));
                            let res = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  store {} {}, ptr {}, align 8\n  {} = call i64 @taut_flat_list_filled(i64 {}, i64 {}, ptr {})\n",
                                vec_ty, vv, islot, res, count_v, elem_bytes, islot
                            ));
                            let lf_pos = self.fresh_tmp();
                            let lf_exp = self.fresh_tmp();
                            let lf_nz = self.fresh_tmp();
                            let lf_obj = self.fresh_tmp();
                            let lf_lp = self.fresh_tmp();
                            let lf_len = self.fresh_tmp();
                            let lf_eq = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = icmp sgt i64 {}, 0\n  {} = select i1 {}, i64 {}, i64 0\n  {} = icmp ne i64 {}, 0\n  call void @llvm.assume(i1 {})\n  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  {} = icmp eq i64 {}, {}\n  call void @llvm.assume(i1 {})\n",
                                lf_pos, count_v,
                                lf_exp, lf_pos, count_v,
                                lf_nz, res,
                                lf_nz,
                                lf_obj, res,
                                lf_lp, lf_obj,
                                lf_len, lf_lp,
                                lf_eq, lf_len, lf_exp,
                                lf_eq
                            ));
                            self.flush_temps(&vtemps);
                            self.flush_temps(&ctemps);
                            return Ok(res);
                        }
                        if expected_ty
                            .and_then(|t| self.flat_scalar2_list_info(t))
                            .or_else(|| self.scalar2_elem_info(&self.infer_expr_type(&args[1].value)))
                            .is_some()
                        {
                            let elem_ty = expected_ty.and_then(|t| self.list_elem_ty(t));
                            let mut ctemps = Vec::new();
                            let count_v = self.lower_expr_borrowed(&args[0].value, &mut ctemps)?;
                            if self.terminated {
                                return Ok("0".into());
                            }
                            self.temp_rc_scopes.push(ctemps);
                            let mut vtemps = Vec::new();
                            let vv = self.lower_expr_borrowed_expected(&args[1].value, elem_ty.as_ref(), &mut vtemps)?;
                            let ctemps = self.temp_rc_scopes.pop().unwrap();
                            if self.terminated {
                                return Ok("0".into());
                            }
                            let v16 = self.fresh_tmp();
                            self.slot_id += 1;
                            let islot = format!("%fs2fill_{}", self.slot_id);
                            self.entry_allocas.push_str(&format!("  {} = alloca i16, align 2\n", islot));
                            let res = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = trunc i64 {} to i16\n  store i16 {}, ptr {}, align 2\n  {} = call i64 @taut_flat_list_filled(i64 {}, i64 2, ptr {})\n",
                                v16, vv, v16, islot, res, count_v, islot
                            ));
                            self.flush_temps(&vtemps);
                            self.flush_temps(&ctemps);
                            return Ok(res);
                        }
                        if expected_ty
                            .and_then(|t| self.flat_scalar4_list_info(t))
                            .or_else(|| self.scalar4_elem_info(&self.infer_expr_type(&args[1].value)))
                            .is_some()
                        {
                            let elem_ty = expected_ty.and_then(|t| self.list_elem_ty(t));
                            let mut ctemps = Vec::new();
                            let count_v = self.lower_expr_borrowed(&args[0].value, &mut ctemps)?;
                            if self.terminated {
                                return Ok("0".into());
                            }
                            self.temp_rc_scopes.push(ctemps);
                            let mut vtemps = Vec::new();
                            let vv = self.lower_expr_borrowed_expected(&args[1].value, elem_ty.as_ref(), &mut vtemps)?;
                            let ctemps = self.temp_rc_scopes.pop().unwrap();
                            if self.terminated {
                                return Ok("0".into());
                            }
                            let v32 = self.fresh_tmp();
                            self.slot_id += 1;
                            let islot = format!("%fs4fill_{}", self.slot_id);
                            self.entry_allocas.push_str(&format!("  {} = alloca i32, align 4\n", islot));
                            let res = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = trunc i64 {} to i32\n  store i32 {}, ptr {}, align 4\n  {} = call i64 @taut_flat_list_filled(i64 {}, i64 4, ptr {})\n",
                                v32, vv, v32, islot, res, count_v, islot
                            ));
                            self.flush_temps(&vtemps);
                            self.flush_temps(&ctemps);
                            return Ok(res);
                        }
                        if let Some(pod_lay) = expected_ty
                            .and_then(|t| self.flat_pod_record_list_info(t))
                            .or_else(|| self.pod_record_elem_info(&self.infer_expr_type(&args[1].value)))
                        {
                            let fpod = self.flat_pod_layout_for(&pod_lay);
                            let elem_bytes = fpod.elem_bytes;
                            let mut ctemps = Vec::new();
                            let count_v = self.lower_expr_borrowed(&args[0].value, &mut ctemps)?;
                            if self.terminated {
                                return Ok("0".into());
                            }
                            self.temp_rc_scopes.push(ctemps);
                            let pptr = self.emit_eval_pod_into_packed_alloca(
                                &args[1].value,
                                &pod_lay,
                                &fpod,
                                "fpodfill",
                            )?;
                            let ctemps = self.temp_rc_scopes.pop().unwrap();
                            if self.terminated {
                                return Ok("0".into());
                            }
                            let res = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = call i64 @taut_flat_pod_list_filled(i64 {}, i64 {}, ptr {})\n",
                                res, count_v, elem_bytes, pptr
                            ));
                            self.flush_temps(&ctemps);
                            return Ok(res);
                        }
                        let elem_is_rc = expected_ty
                            .and_then(|t| self.list_elem_ty(t))
                            .is_some_and(|et| self.type_is_rc(&et))
                            || self.type_is_rc(&self.infer_expr_type(&args[1].value))
                            || self.expr_produces_rc(&args[1].value);
                        let mut ctemps = Vec::new();
                        let count_v = self.lower_expr_borrowed(&args[0].value, &mut ctemps)?;
                        if self.terminated {
                            return Ok("0".into());
                        }
                        self.temp_rc_scopes.push(ctemps);
                        let mut itemps = Vec::new();
                        let init_v = self.lower_expr_borrowed(&args[1].value, &mut itemps)?;
                        let ctemps = self.temp_rc_scopes.pop().unwrap();
                        if self.terminated {
                            return Ok("0".into());
                        }
                        let res = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = call i64 @taut_list_filled(i64 {}, i64 {}, i64 {})\n",
                            res,
                            count_v,
                            init_v,
                            if elem_is_rc { 1 } else { 0 }
                        ));
                        let lf_pos = self.fresh_tmp();
                        let lf_exp = self.fresh_tmp();
                        let lf_nz = self.fresh_tmp();
                        let lf_obj = self.fresh_tmp();
                        let lf_lp = self.fresh_tmp();
                        let lf_len = self.fresh_tmp();
                        let lf_eq = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = icmp sgt i64 {}, 0\n  {} = select i1 {}, i64 {}, i64 0\n  {} = icmp ne i64 {}, 0\n  call void @llvm.assume(i1 {})\n  {} = inttoptr i64 {} to ptr\n  {} = getelementptr inbounds i8, ptr {}, i64 16\n  {} = load i64, ptr {}, align 8, !tbaa !8\n  {} = icmp eq i64 {}, {}\n  call void @llvm.assume(i1 {})\n",
                            lf_pos, count_v,
                            lf_exp, lf_pos, count_v,
                            lf_nz, res,
                            lf_nz,
                            lf_obj, res,
                            lf_lp, lf_obj,
                            lf_len, lf_lp,
                            lf_eq, lf_len, lf_exp,
                            lf_eq
                        ));
                        self.flush_temps(&itemps);
                        self.flush_temps(&ctemps);
                        return Ok(res);
                    }
                    if fname == "list_pop_shrink" && args.len() == 1 {
                        let xs = self.lower_expr_owned(&args[0].value, expected_ty)?;
                        if self.terminated {
                            return Ok("0".into());
                        }
                        let res = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = call i64 @__tn_list_pop_shrink(i64 {})\n",
                            res, xs
                        ));
                        return Ok(res);
                    }
                    if fname == "__rc_tag" && args.len() == 1 {
                        let mut temps = Vec::new();
                        let v = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                        if self.terminated {
                            return Ok("0".into());
                        }
                        let res = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = call i64 @taut_rc_get_tag(i64 {})\n",
                            res, v
                        ));
                        self.flush_temps(&temps);
                        return Ok(res);
                    }
                    if fname == "panic" && args.len() == 1 {
                        let mut temps = Vec::new();
                        let msg = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                        if self.terminated {
                            return Ok("0".into());
                        }
                        let file_s = self.source_file_for_span(expr.span);
                        let file_p = self.emit_cstr_ptr_i64(&file_s);
                        let res = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = call i64 @taut_rt_panic(i64 {}, i64 {}, i64 {})\n",
                            res, msg, file_p, expr.span.line
                        ));
                        self.flush_temps(&temps);
                        return Ok(res);
                    }
                    if fname == "yield_val" && args.len() == 1 {
                        let mut temps = Vec::new();
                        let v = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                        if self.terminated {
                            return Ok("0".into());
                        }
                        self.flush_temps(&temps);
                        let res = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = call i64 @taut_async_yield_create(i64 {})\n",
                            res, v
                        ));
                        return Ok(res);
                    }
                    if fname == "block_on" && args.len() == 1 {
                        let f = self.lower_expr_owned(&args[0].value, None)?;
                        if self.terminated {
                            return Ok("0".into());
                        }
                        let res = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = call i64 @taut_async_block_on(i64 {})\n",
                            res, f
                        ));
                        return Ok(res);
                    }
                    if fname == "async_task" && args.len() == 1 {
                        return self.lower_expr_owned(&args[0].value, None);
                    }
                    if fname == "future_poll" && args.len() == 1 {
                        let mut temps = Vec::new();
                        let fut = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                        if self.terminated {
                            return Ok("0".into());
                        }
                        let rdy = self.fresh_tmp();
                        let cmp = self.fresh_tmp();
                        let out = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = call i64 @taut_async_poll_frame(i64 {})\n  {} = icmp ne i64 {}, 0\n  {} = zext i1 {} to i64\n",
                            rdy, fut, cmp, rdy, out, cmp
                        ));
                        self.flush_temps(&temps);
                        return Ok(out);
                    }
                    if fname == "future_result" && args.len() == 1 {
                        let mut temps = Vec::new();
                        let fut = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                        if self.terminated {
                            return Ok("0".into());
                        }
                        let res = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = call i64 @taut_async_take_result(i64 {})\n",
                            res, fut
                        ));
                        self.flush_temps(&temps);
                        return Ok(res);
                    }
                    if fname == "future_wait_hint" && args.len() == 1 {
                        let mut temps = Vec::new();
                        let fut = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                        if self.terminated {
                            return Ok("0".into());
                        }
                        let hint = self.fresh_tmp();
                        self.code.push_str(&format!(
                            "  {} = call i64 @taut_async_wait_hint(i64 {})\n",
                            hint, fut
                        ));
                        self.flush_temps(&temps);
                        return Ok(hint);
                    }
                    if fname == "rc_freeze_immortal" && args.len() == 1 {
                        let arg_ty = self.infer_expr_type(&args[0].value);
                        let arg_is_rc = self.type_is_rc(&arg_ty)
                            || self.expr_produces_rc(&args[0].value)
                            || (arg_ty.display_name() == "Any"
                                && expected_ty.is_some_and(|t| self.type_is_rc(t)));
                        let mut temps = Vec::new();
                        let av = self.lower_expr_borrowed_expected(
                            &args[0].value,
                            expected_ty,
                            &mut temps,
                        )?;
                        if self.terminated {
                            return Ok("0".into());
                        }
                        let res = if arg_is_rc {
                            let r = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = call i64 @taut_rc_freeze_immortal(i64 {})\n",
                                r, av
                            ));
                            r
                        } else {
                            av
                        };
                        self.flush_temps(&temps);
                        return Ok(res);
                    }
                    if fname == "rc_is_immortal" && args.len() == 1 {
                        let arg_ty = self.infer_expr_type(&args[0].value);
                        let arg_is_rc =
                            self.type_is_rc(&arg_ty) || self.expr_produces_rc(&args[0].value);
                        let mut temps = Vec::new();
                        let av = self.lower_expr_borrowed(&args[0].value, &mut temps)?;
                        if self.terminated {
                            return Ok("0".into());
                        }
                        let res = if arg_is_rc {
                            let raw = self.fresh_tmp();
                            let b = self.fresh_tmp();
                            let r = self.fresh_tmp();
                            self.code.push_str(&format!(
                                "  {} = call i64 @taut_rc_is_immortal(i64 {})\n  {} = icmp ne i64 {}, 0\n  {} = zext i1 {} to i64\n",
                                raw, av, b, raw, r, b
                            ));
                            r
                        } else {
                            "0".to_string()
                        };
                        self.flush_temps(&temps);
                        return Ok(res);
                    }
                    if let Some(&csym) = self.syscall_map.get(fname) {
                        let tscope = self.temp_rc_scopes.len();
                        self.temp_rc_scopes.push(Vec::new());
                        let mut avals = Vec::new();
                        for a in args {
                            let mut atemps = Vec::new();
                            let av = self.lower_expr_borrowed(&a.value, &mut atemps)?;
                            if self.terminated {
                                self.temp_rc_scopes.pop();
                                return Ok("0".into());
                            }
                            self.temp_rc_scopes[tscope].extend(atemps);
                            avals.push(format!("i64 {}", av));
                        }
                        let temps = self.temp_rc_scopes.pop().unwrap();
                        let res = self.fresh_tmp();
                        let target_sym = match csym {
                            "taut_byte_at" => "__tn_byte_at",
                            "taut_buf_push_byte" => "__tn_buf_push_byte",
                            "taut_buf_push_str" => "__tn_buf_push_str",
                            "taut_buf_push_slice" => "__tn_buf_push_slice",
                            "taut_bytes_get" => "__tn_bytes_get",
                            "taut_bytes_len" => "__tn_bytes_len",
                            _ => csym,
                        };
                        self.code.push_str(&format!(
                            "  {} = call i64 @{}({})\n",
                            res,
                            target_sym,
                            avals.join(", ")
                        ));
                        self.flush_temps(&temps);
                        return Ok(res);
                    }
                    if let Some(&tag) = self.enum_tags.get(fname) {
                        if !self.fn_metas.contains_key(fname) {
                            let mut ptys = self
                                .enum_variants
                                .get(fname)
                                .map(|vl| vl.payload_tys.clone())
                                .unwrap_or_default();
                            if ptys.is_empty() {
                                if let Some(exp) = expected_ty {
                                    let resolved = resolve_alias_ty(exp, self.alias_bases);
                                    if let TypeExpr::Named { name: tn, args: targs, .. } = resolved {
                                        if fname == "Some" && tn == "Option" && !targs.is_empty() {
                                            ptys.push(targs[0].clone());
                                        } else if fname == "Ok" && tn == "Result" && !targs.is_empty() {
                                            ptys.push(targs[0].clone());
                                        } else if fname == "Err" && tn == "Result" && targs.len() >= 2 {
                                            ptys.push(targs[1].clone());
                                        }
                                    }
                                }
                            }
                            return self.lower_enum_ctor(tag, &ptys, args);
                        }
                    }

                    // Unboxed `Option[Scalar]` method fusion:
                    // `f(...).unwrap_or(def)`, `f(...).is_some()`, `f(...).is_none()` where:
                    //   1. `fname` is proven from its resolved `FnDecl` AST body in `opt_unboxed_methods`
                    //      (never matched by symbol name alone, so user-defined overrides are respected), and
                    //   2. `f` is in `opt_unboxed_fns` -> call `@taut_fn.<f>.opt_unboxed -> { i1, i64 }`
                    //      directly with ZERO heap allocation and ZERO RC traffic!
                    if let Some(opt_kind) = self.opt_unboxed_methods.get(fname).copied() {
                        let expected_arity = match opt_kind {
                            OptUnboxedMethodKind::IsSome | OptUnboxedMethodKind::IsNone => 1,
                            OptUnboxedMethodKind::UnwrapOr => 2,
                        };
                        if args.len() == expected_arity {
                            if let ExprKind::Call {
                                callee: inner_callee,
                                args: inner_args,
                            } = &args[0].value.kind
                            {
                                if let ExprKind::Ident(inner_fn) = &inner_callee.kind {
                                    if self.opt_unboxed_fns.contains(inner_fn) {
                                        let opt = self.emit_direct_call_common(
                                            inner_fn,
                                            inner_args,
                                            DirectCallMode::OptUnboxed,
                                        )?;
                                        if self.terminated {
                                            return Ok("0".into());
                                        }
                                        let is_some = self.fresh_tmp();
                                        self.code.push_str(&format!(
                                            "  {} = extractvalue {{ i1, i64 }} {}, 0\n",
                                            is_some, opt
                                        ));
                                        match opt_kind {
                                            OptUnboxedMethodKind::UnwrapOr => {
                                                let payload = self.fresh_tmp();
                                                self.code.push_str(&format!(
                                                    "  {} = extractvalue {{ i1, i64 }} {}, 1\n",
                                                    payload, opt
                                                ));
                                                let mut dtemps = Vec::new();
                                                let def_v = self
                                                    .lower_expr_borrowed(&args[1].value, &mut dtemps)?;
                                                if !self.terminated {
                                                    self.flush_temps(&dtemps);
                                                }
                                                if self.terminated {
                                                    return Ok("0".into());
                                                }
                                                let res = self.fresh_tmp();
                                                self.code.push_str(&format!(
                                                    "  {} = select i1 {}, i64 {}, i64 {}\n",
                                                    res, is_some, payload, def_v
                                                ));
                                                return Ok(res);
                                            }
                                            OptUnboxedMethodKind::IsSome => {
                                                let res = self.fresh_tmp();
                                                self.code.push_str(&format!(
                                                    "  {} = zext i1 {} to i64\n",
                                                    res, is_some
                                                ));
                                                return Ok(res);
                                            }
                                            OptUnboxedMethodKind::IsNone => {
                                                let not_some = self.fresh_tmp();
                                                let res = self.fresh_tmp();
                                                self.code.push_str(&format!(
                                                    "  {} = xor i1 {}, true\n  {} = zext i1 {} to i64\n",
                                                    not_some, is_some, res, not_some
                                                ));
                                                return Ok(res);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }

                    let meta = self.fn_metas.get(fname).cloned();
                    let tscope = self.temp_rc_scopes.len();
                    self.temp_rc_scopes.push(Vec::new());
                    let mut aval_slots: Vec<Option<String>> = vec![None; args.len()];
                    let mut writebacks: Vec<(String, String)> = Vec::new();
                    let mut field_writebacks: Vec<(String, usize, String)> = Vec::new();
                    // Phase 1 (DEF-18): Evaluate all non-`inout` value arguments BEFORE
                    // snapshotting any `inout` receiver/field/variable so nested calls
                    // (e.g. `st.fb.m(st.fb.m(10) + 1)`) never leave stale pointers in `%iof_*`.
                    for (idx, a) in args.iter().enumerate() {
                        let is_inout = meta
                            .as_ref()
                            .and_then(|m| m.params_inout.get(idx).copied())
                            .unwrap_or(false);
                        if is_inout {
                            continue;
                        }
                        let pty = meta.as_ref().and_then(|m| m.param_tys.get(idx));
                        if matches!(&a.value.kind, ExprKind::List(es) if es.is_empty())
                            && pty.is_some()
                        {
                            let lv = self.lower_expr_owned(&a.value, pty)?;
                            if self.terminated {
                                self.temp_rc_scopes.pop();
                                return Ok("0".into());
                            }
                            self.temp_rc_scopes[tscope].push(lv.clone());
                            aval_slots[idx] = Some(format!("i64 {}", lv));
                        } else {
                            let mut atemps = Vec::new();
                            let av = self.lower_expr_borrowed_expected(&a.value, pty, &mut atemps)?;
                            if self.terminated {
                                self.temp_rc_scopes.pop();
                                return Ok("0".into());
                            }
                            self.temp_rc_scopes[tscope].extend(atemps);
                            aval_slots[idx] = Some(format!("i64 {}", av));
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
                                aval_slots[idx] = Some(format!("i64 {}", addr_i));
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
                                aval_slots[idx] = Some(format!("i64 {}", addr_i));
                                field_writebacks.push((uniq_obj, fidx, tmp_slot));
                            }
                            _ => {
                                self.temp_rc_scopes.pop();
                                return Err("inout arg must be variable or record field".into());
                            }
                        }
                    }
                    let avals: Vec<String> = aval_slots.into_iter().map(Option::unwrap).collect();
                    let temps = self.temp_rc_scopes.pop().unwrap();
                    let res = self.fresh_tmp();
                    self.code.push_str(&format!(
                        "  {} = call i64 @taut_fn_{}({})\n",
                        res,
                        sanitize(fname),
                        avals.join(", ")
                    ));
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
                    Ok(res)
                }
                _ => Err("unsupported call target in LLVM codegen".into()),
        }
    }
}
