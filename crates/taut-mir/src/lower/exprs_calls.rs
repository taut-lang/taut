use super::*;

impl<'a> FnLowerer<'a> {
    #[inline(never)]
    pub(crate) fn lower_call_expr(
        &mut self,
        expr: &Expr,
        callee: &Expr,
        args: &[CallArg],
        bind_name: Option<&str>,
    ) -> Option<MirVal> {
        // 0. Direct call to an immediately-invoked or local pure capture-by-value lambda
        if let ExprKind::Lambda { params, body, .. } = &callee.kind {
            if params.len() == args.len() {
                let mut arg_vals = Vec::with_capacity(args.len());
                for a in args {
                    arg_vals.push(self.lower_expr(&a.value, None)?);
                }
                let saved_vars = self.var_map.clone();
                for (p, av) in params.iter().zip(arg_vals.into_iter()) {
                    self.bind_local_from_val(&p.name, av);
                }
                let out = self.lower_expr(body, bind_name);
                self.var_map = saved_vars;
                return out;
            }
        }
        if let ExprKind::Ident(s) = &callee.kind {
            if let Some((lparams, lbody, captured)) = self.local_lambdas.get(s).cloned() {
                if lparams.len() == args.len() {
                    let mut arg_vals = Vec::with_capacity(args.len());
                    for a in args {
                        arg_vals.push(self.lower_expr(&a.value, None)?);
                    }
                    let saved_vars = self.var_map.clone();
                    for (cname, cval) in captured {
                        self.bind_local_from_val(&cname, cval);
                    }
                    for (pname, av) in lparams.into_iter().zip(arg_vals.into_iter()) {
                        self.bind_local_from_val(&pname, av);
                    }
                    let out = self.lower_expr(&lbody, bind_name);
                    self.var_map = saved_vars;
                    return out;
                }
            }
        }
        // 1. Direct payload enum constructor (`Ok(x)`, `Err(e)`, `Some(x)`, `Takeover(w)`)
        if let ExprKind::Ident(s) = &callee.kind {
            if !self.var_map.contains_key(s) && !self.fn_ret_types.contains_key(s) {
                if let Some((enum_name, arity)) = self.enum_variants.get(s) {
                    if *arity == args.len() {
                        let mut fvs = Vec::with_capacity(args.len());
                        for a in args {
                            fvs.push(self.lower_expr(&a.value, None)?);
                        }
                        let d = self.fresh_val(MirType::Any);
                        if s == "Err" && fvs.len() == 1 {
                            if let Some(ety) = self.val_ast_types.get(&fvs[0]).cloned() {
                                self.val_ast_types.insert(
                                    d,
                                    TypeExpr::Named {
                                        name: "Result".into(),
                                        version: None,
                                        args: vec![
                                            TypeExpr::Named {
                                                name: "Any".into(),
                                                version: None,
                                                args: Vec::new(),
                                                span: expr.span,
                                            },
                                            ety,
                                        ],
                                        span: expr.span,
                                    },
                                );
                            }
                        } else {
                            self.val_ast_types.insert(
                                d,
                                TypeExpr::Named {
                                    name: enum_name.clone(),
                                    version: None,
                                    args: Vec::new(),
                                    span: expr.span,
                                },
                            );
                        }
                        self.emit(MirInst::AllocEnum {
                            dst: d,
                            enum_name: enum_name.clone(),
                            variant: s.clone(),
                            fields: fvs,
                        });
                        return Some(d);
                    }
                }
            }
        }
        // 2. Qualified enum constructor OR static type method (`Map.new()`, `Map[K, V].new()`, `Set[Int].from_list(...)`, `LeaseEvent.Takeover(w)`)
        if let ExprKind::Field { target, field } = &callee.kind {
            let static_ty_name = match &target.kind {
                ExprKind::Ident(tn) if tn == "Self" && self.self_type_name.is_some() => {
                    self.self_type_name.clone()
                }
                ExprKind::Ident(tn)
                    if !self.var_map.contains_key(tn) && self.known_type_names.contains(tn) =>
                {
                    Some(tn.clone())
                }
                ExprKind::GenericInst { expr: inner, .. } => match &inner.kind {
                    ExprKind::Ident(tn) if tn == "Self" && self.self_type_name.is_some() => {
                        self.self_type_name.clone()
                    }
                    ExprKind::Ident(tn)
                        if !self.var_map.contains_key(tn) && self.known_type_names.contains(tn) =>
                    {
                        Some(tn.clone())
                    }
                    _ => None,
                },
                _ => None,
            };
            if let Some(tn) = static_ty_name {
                let qkey = format!("{}.{}", tn, field);
                if let Some((enum_name, arity)) = self.enum_variants.get(&qkey) {
                    if *arity == args.len() {
                        let mut fvs = Vec::with_capacity(args.len());
                        for a in args {
                            fvs.push(self.lower_expr(&a.value, None)?);
                        }
                        let d = self.fresh_val(MirType::Any);
                        self.val_ast_types.insert(
                            d,
                            TypeExpr::Named {
                                name: enum_name.clone(),
                                version: None,
                                args: Vec::new(),
                                span: expr.span,
                            },
                        );
                        self.emit(MirInst::AllocEnum {
                            dst: d,
                            enum_name: enum_name.clone(),
                            variant: field.clone(),
                            fields: fvs,
                        });
                        return Some(d);
                    }
                }
                let mut avs = Vec::with_capacity(args.len());
                for a in args {
                    avs.push(self.lower_expr(&a.value, None)?);
                }
                let mut eff_callee = qkey.clone();
                if field == "from" && avs.len() == 1 {
                    if let Some(src_name) = self.val_type_name(avs[0]) {
                        if let Some(ffn) = self.from_impls.get(&(tn.clone(), src_name)) {
                            eff_callee = ffn.clone();
                        }
                    }
                }
                let ret_ty = self
                    .fn_ret_types
                    .get(&eff_callee)
                    .copied()
                    .unwrap_or(MirType::Any);
                let d = self.fresh_val(ret_ty);
                if let Some(rn) = self.fn_ret_records.get(&eff_callee).cloned() {
                    self.val_records.insert(d, rn);
                }
                if let Some(at) = self.fn_ret_ast.get(&eff_callee).cloned() {
                    self.record_val_ast_type(d, at);
                } else {
                    self.record_builtin_call_meta(d, &eff_callee, expr.span);
                }
                let final_ty = self.val_ty(d);
                self.emit(MirInst::Call {
                    dst: d,
                    callee: eff_callee,
                    args: avs,
                    ty: final_ty,
                });
                return Some(d);
            }

            // 3. Receiver method call (`recv.method(args)` / `s.field.method(args)`)
            if let Some(comb_res) = self.try_lower_combinator_method(target, field, args, expr.span)
            {
                return comb_res;
            }
            // 3a. `.into()` via `From[Src] for Dst`
            if field == "into" && args.is_empty() {
                let recv = self.lower_expr(target, None)?;
                let recv_rec = self.val_records.get(&recv).cloned();
                let has_explicit_into = recv_rec
                    .as_ref()
                    .is_some_and(|rn| self.fn_ret_types.contains_key(&format!("{}.into", rn)));
                if !has_explicit_into {
                    if let Some(src_name) = self.val_type_name(recv) {
                        let from_fn_opt = self
                            .pending_expected_ast
                            .as_ref()
                            .and_then(|exp| {
                                let dname = exp.display_name();
                                self.from_impls.get(&(dname, src_name.clone())).cloned()
                            })
                            .or_else(|| {
                                let mut matches: Vec<String> = self
                                    .from_impls
                                    .iter()
                                    .filter(|((_, s), _)| s == &src_name)
                                    .map(|(_, f)| f.clone())
                                    .collect();
                                matches.sort();
                                matches.dedup();
                                if matches.len() == 1 {
                                    Some(matches.remove(0))
                                } else {
                                    None
                                }
                            });
                        if let Some(ffn) = from_fn_opt {
                            let ret_ty =
                                self.fn_ret_types.get(&ffn).copied().unwrap_or(MirType::Any);
                            let d = self.fresh_val(ret_ty);
                            if let Some(rn) = self.fn_ret_records.get(&ffn).cloned() {
                                self.val_records.insert(d, rn);
                            }
                            if let Some(at) = self.fn_ret_ast.get(&ffn).cloned() {
                                self.record_val_ast_type(d, at);
                            }
                            let final_ty = self.val_ty(d);
                            self.emit(MirInst::Call {
                                dst: d,
                                callee: ffn,
                                args: vec![recv],
                                ty: final_ty,
                            });
                            return Some(d);
                        }
                    }
                }
            }
            let is_inout = self.inout_self_methods.contains(field);
            let needs_nested_rmw = is_inout
                && !matches!(&target.kind, ExprKind::Ident(_))
                && !matches!(&target.kind, ExprKind::Field { target: obj, .. } if matches!(&obj.kind, ExprKind::Ident(_)));
            if needs_nested_rmw {
                self.has_try_or_closure_or_loop_break = true;
                let field_owned = field.clone();
                let args_clone: Vec<Expr> = args.iter().map(|a| a.value.clone()).collect();
                let ret_opt = self.lower_place_update_mir(
                    target,
                    Box::new(move |this, cur_recv| {
                        let mut avs = Vec::with_capacity(args_clone.len());
                        for ae in &args_clone {
                            avs.push(this.lower_expr(ae, None)?);
                        }
                        let tmp_slot = this.alloc_local_slot("__mir_rmw_recv", MirType::Any);
                        if let Some(at) = this.val_ast_types.get(&cur_recv).cloned() {
                            this.local_ast_types.insert(tmp_slot.clone(), at);
                        }
                        if let Some(rn) = this.resolve_val_record_name(cur_recv) {
                            this.local_records.insert(tmp_slot.clone(), rn);
                        }
                        this.emit(MirInst::StoreLocal {
                            name: tmp_slot.clone(),
                            val: cur_recv,
                        });
                        let recv_rec = this.resolve_val_record_name(cur_recv).or_else(|| {
                            this.val_ast_types.get(&cur_recv).map(|t| t.display_name())
                        });
                        let qualified = recv_rec.as_ref().map(|rn| format!("{}.{}", rn, field_owned));
                        let ret_ty = qualified
                            .as_ref()
                            .and_then(|q| this.fn_ret_types.get(q).copied())
                            .unwrap_or(MirType::Any);
                        let d = this.fresh_val(ret_ty);
                        if let Some(q) = &qualified {
                            if let Some(rn) = this.fn_ret_records.get(q).cloned() {
                                this.val_records.insert(d, rn);
                            }
                            if let Some(at) = this.fn_ret_ast.get(q).cloned() {
                                this.record_val_ast_type(d, at);
                            }
                        }
                        let final_ty = this.val_ty(d);
                        this.emit(MirInst::MethodCall {
                            dst: d,
                            receiver: cur_recv,
                            method: field_owned,
                            args: avs,
                            ty: final_ty,
                            inout_slot: Some(tmp_slot.clone()),
                            inout_field: None,
                        });
                        let updated = this.fresh_val(MirType::Any);
                        this.emit(MirInst::LoadLocal {
                            dst: updated,
                            name: tmp_slot,
                            ty: MirType::Any,
                            is_last_use_move: false,
                            node_id: NodeId::DUMMY,
                        });
                        Some((updated, Some(d)))
                    }),
                )?;
                return Some(ret_opt.unwrap_or_else(|| self.emit_unit()));
            }
            let recv = self.lower_expr(target, None)?;
            let mut avs = Vec::with_capacity(args.len());
            for a in args {
                avs.push(self.lower_expr(&a.value, None)?);
            }
            let mut inout_slot = None;
            let mut inout_field = None;
            if is_inout {
                self.has_try_or_closure_or_loop_break = true;
                match &target.kind {
                    ExprKind::Ident(vname) => {
                        let sl = self.resolve_slot(vname);
                        self.non_movable.insert(sl.clone());
                        inout_slot = Some(sl);
                    }
                    ExprKind::Field { target: obj, field: fname } => {
                        if let ExprKind::Ident(vname) = &obj.kind {
                            let sl = self.resolve_slot(vname);
                            self.non_movable.insert(sl.clone());
                            inout_field = Some((sl, fname.clone()));
                        }
                    }
                    _ => {}
                }
            }
            let recv_rec = self.resolve_val_record_name(recv).or_else(|| {
                self.val_ast_types.get(&recv).map(|t| t.display_name())
            });
            let qualified = recv_rec.as_ref().map(|rn| format!("{}.{}", rn, field));
            let is_poly_int_method = matches!(
                field.as_str(),
                "wrapping_add"
                    | "wrapping_sub"
                    | "wrapping_mul"
                    | "saturating_add"
                    | "saturating_sub"
                    | "saturating_mul"
                    | "rotl"
                    | "rotr"
            );
            let ret_ty = qualified
                .as_ref()
                .and_then(|q| self.fn_ret_types.get(q).copied())
                .unwrap_or_else(|| {
                    if is_poly_int_method && self.val_ty(recv).is_int_like() {
                        self.val_ty(recv)
                    } else {
                        MirType::Any
                    }
                });
            let d = self.fresh_val(ret_ty);
            if let Some(q) = &qualified {
                if let Some(rn) = self.fn_ret_records.get(q).cloned() {
                    self.val_records.insert(d, rn);
                }
                if let Some(at) = self.fn_ret_ast.get(q).cloned() {
                    self.record_val_ast_type(d, at);
                }
            } else if is_poly_int_method {
                if let Some(at) = self.val_ast_types.get(&recv).cloned() {
                    self.val_ast_types.insert(d, at);
                }
            }
            let final_ty = self.val_ty(d);
            self.emit(MirInst::MethodCall {
                dst: d,
                receiver: recv,
                method: field.clone(),
                args: avs,
                ty: final_ty,
                inout_slot,
                inout_field,
            });
            return Some(d);
        }

        // 4. Plain free function / builtin call
        if let ExprKind::Ident(fname) = &callee.kind {
            if let Some(v) = self.try_lower_typed_mem_builtin(fname, args)? {
                return Some(v);
            }
        }
        let mut avs = Vec::with_capacity(args.len() + 1);
        let mut arg_tys = Vec::with_capacity(args.len());
        let raw_ident = match &callee.kind {
            ExprKind::Ident(s) => Some(s.clone()),
            _ => {
                avs.push(self.lower_expr(callee, None)?);
                None
            }
        };
        for a in args {
            let v = self.lower_expr(&a.value, None)?;
            arg_tys.push(self.val_types.get(&v).copied().unwrap_or(MirType::Any));
            avs.push(v);
        }
        let cname = if let Some(ref s) = raw_ident {
            if let Some(ov_list) = self.fn_overloads.get(s) {
                // Prefer exact non-variadic matches, then compatible non-variadic, then variadic.
                ov_list
                    .iter()
                    .find(|(_, ptys, var_ty)| {
                        var_ty.is_none()
                            && ptys.len() == arg_tys.len()
                            && ptys.iter().zip(arg_tys.iter()).all(|(p, a)| {
                                *p == *a || *p == MirType::Any || *a == MirType::Any
                            })
                    })
                    .or_else(|| {
                        ov_list.iter().find(|(_, ptys, var_ty)| {
                            var_ty.is_none()
                                && ptys.len() == arg_tys.len()
                                && ptys
                                    .iter()
                                    .zip(arg_tys.iter())
                                    .all(|(p, a)| p.compatible_with(*a))
                        })
                    })
                    .or_else(|| {
                        ov_list.iter().find(|(_, ptys, var_ty)| {
                            if let Some(vt) = var_ty {
                                arg_tys.len() >= ptys.len()
                                    && ptys.iter().zip(arg_tys.iter()).all(|(p, a)| {
                                        *p == *a || *p == MirType::Any || *a == MirType::Any
                                    })
                                    && arg_tys[ptys.len()..].iter().all(|a| {
                                        *vt == *a || *vt == MirType::Any || *a == MirType::Any
                                    })
                            } else {
                                false
                            }
                        })
                    })
                    .or_else(|| {
                        ov_list.iter().find(|(_, ptys, var_ty)| {
                            if let Some(vt) = var_ty {
                                arg_tys.len() >= ptys.len()
                                    && ptys
                                        .iter()
                                        .zip(arg_tys.iter())
                                        .all(|(p, a)| p.compatible_with(*a))
                                    && arg_tys[ptys.len()..]
                                        .iter()
                                        .all(|a| vt.compatible_with(*a))
                            } else {
                                false
                            }
                        })
                    })
                    .or_else(|| {
                        ov_list
                            .iter()
                            .find(|(_, ptys, v)| v.is_none() && ptys.len() == arg_tys.len())
                    })
                    .or_else(|| {
                        ov_list
                            .iter()
                            .find(|(_, ptys, v)| v.is_some() && arg_tys.len() >= ptys.len())
                    })
                    .map(|(m, _, _)| m.clone())
                    .unwrap_or_else(|| s.clone())
            } else {
                s.clone()
            }
        } else {
            "<indirect>".into()
        };
        if raw_ident.is_some() {
            if let Some(&(fixed_n, _)) = self.fn_variadic.get(&cname) {
                if avs.len() >= fixed_n {
                    let tail = avs.split_off(fixed_n);
                    let pack_v = self.fresh_val(MirType::Any);
                    self.emit(MirInst::AllocList {
                        dst: pack_v,
                        elems: tail,
                    });
                    avs.push(pack_v);
                }
            }
        }
        let is_poly_int_bi = raw_ident.as_deref().is_some_and(|n| {
            matches!(
                n,
                "wrapping_add"
                    | "wrapping_sub"
                    | "wrapping_mul"
                    | "saturating_add"
                    | "saturating_sub"
                    | "saturating_mul"
                    | "rotl"
                    | "rotr"
            )
        });
        let ret_ty = if raw_ident.is_some() {
            if is_poly_int_bi {
                avs.first()
                    .map(|&a0| self.val_ty(a0))
                    .filter(|t| t.is_int_like())
                    .unwrap_or(MirType::Int)
            } else {
                self.fn_ret_types
                    .get(&cname)
                    .copied()
                    .unwrap_or(MirType::Any)
            }
        } else {
            MirType::Any
        };
        let d = self.fresh_val(ret_ty);
        if raw_ident.is_some() {
            if let Some(inout_idxs) = self.fn_inout_params.get(&cname) {
                let mut wbs = Vec::new();
                for &pidx in inout_idxs {
                    if let Some(arg) = args.get(pidx) {
                        if let ExprKind::Ident(vname) = &arg.value.kind {
                            let slot = self.resolve_slot(vname);
                            self.non_movable.insert(slot.clone());
                            wbs.push((pidx, slot));
                        }
                    }
                }
                if !wbs.is_empty() {
                    self.call_inout_writebacks.insert(d, wbs);
                }
            }
            if is_poly_int_bi {
                if let Some(&a0) = avs.first() {
                    if let Some(at) = self.val_ast_types.get(&a0).cloned() {
                        self.val_ast_types.insert(d, at);
                    }
                }
            }
            if let Some(rn) = self.fn_ret_records.get(&cname).cloned() {
                self.val_records.insert(d, rn);
            }
            if let Some(at) = self.fn_ret_ast.get(&cname).cloned() {
                self.record_val_ast_type(d, at);
            } else {
                self.record_builtin_call_meta(d, &cname, expr.span);
            }
        }
        let final_ty = self.val_ty(d);
        self.emit(MirInst::Call {
            dst: d,
            callee: cname,
            args: avs,
            ty: final_ty,
        });
        Some(d)
    }

    #[inline(never)]
    pub(crate) fn lower_cast_expr(&mut self, inner: &Expr, ty: &TypeExpr) -> Option<MirVal> {
        let v = self.lower_expr(inner, None)?;
        let src_ty = self.val_ty(v);
        let resolved_dst_ty = self.resolve_alias_ast(ty);
        let dst_name = resolved_dst_ty.display_name();
        if let TypeExpr::Named { name, .. } = &resolved_dst_ty
            && matches!(name.as_str(), "Ptr" | "MutPtr" | "CStr")
            && (src_ty.is_int_like() || src_ty == MirType::Any)
        {
            let d = self.fresh_val(MirType::Int);
            self.val_ast_types.insert(d, resolved_dst_ty);
            self.emit(MirInst::CastInt {
                dst: d,
                operand: v,
                bits: 64,
                signed: false,
            });
            return Some(d);
        }
        if src_ty.is_int_like() {
            if let Some((bits, signed)) =
                resolve_int_cast_spec(ty, self.aliases, self.refined_aliases)
            {
                let d = self.fresh_val(MirType::from_int_spec(bits, signed));
                self.val_ast_types.insert(d, resolved_dst_ty);
                self.emit(MirInst::CastInt {
                    dst: d,
                    operand: v,
                    bits,
                    signed,
                });
                return Some(d);
            }
            if dst_name == "Bool" {
                let zero = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: zero, val: 0 });
                let d = self.fresh_val(MirType::Bool);
                self.emit(MirInst::BinOp {
                    dst: d,
                    op: "Ne".into(),
                    lhs: v,
                    rhs: zero,
                    ty: MirType::Bool,
                    proved_no_overflow: true,
                });
                return Some(d);
            }
            if matches!(dst_name.as_str(), "Float" | "Float64" | "Float32") {
                let src_ast = self.val_ast_types.get(&v).map(|t| t.display_name());
                let is_u64 = src_ty.is_u64();
                let callee = match src_ast.as_deref() {
                    Some("Float16") => "__mir_f16_to_f64",
                    Some("BFloat16") => "__mir_bf16_to_f64",
                    _ if is_u64 && dst_name == "Float32" => "u64_to_f32",
                    _ if is_u64 => "u64_to_f64",
                    _ if dst_name == "Float32" => "int_to_f32",
                    _ => "int_to_float",
                };
                let dst_mty = if dst_name == "Float32" {
                    MirType::Float32
                } else {
                    MirType::Float
                };
                let d = self.fresh_val(dst_mty);
                self.val_ast_types.insert(d, resolved_dst_ty);
                self.emit(MirInst::Call {
                    dst: d,
                    callee: callee.into(),
                    args: vec![v],
                    ty: dst_mty,
                });
                return Some(d);
            }
        } else if src_ty == MirType::Bool {
            if dst_name == "Bool" {
                return Some(v);
            }
            if let Some((bits, signed)) =
                resolve_int_cast_spec(ty, self.aliases, self.refined_aliases)
            {
                let t_bb = self.new_block("b2i_true");
                let f_bb = self.new_block("b2i_false");
                let m_bb = self.new_block("b2i_merge");
                let m_val = self.add_block_param(m_bb, MirType::Int);
                self.set_term(MirTerminator::Branch {
                    cond: v,
                    then_bb: t_bb,
                    then_args: Vec::new(),
                    else_bb: f_bb,
                    else_args: Vec::new(),
                });
                self.switch_to(t_bb);
                let one = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: one, val: 1 });
                self.set_term(MirTerminator::Jump {
                    target: m_bb,
                    args: vec![one],
                });
                self.switch_to(f_bb);
                let zero = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: zero, val: 0 });
                self.set_term(MirTerminator::Jump {
                    target: m_bb,
                    args: vec![zero],
                });
                self.switch_to(m_bb);
                let d = self.fresh_val(MirType::from_int_spec(bits, signed));
                self.emit(MirInst::CastInt {
                    dst: d,
                    operand: m_val,
                    bits,
                    signed,
                });
                return Some(d);
            }
        } else if src_ty.is_float_like() {
            if matches!(dst_name.as_str(), "Float" | "Float64") {
                if self.is_val_f32(v) {
                    let d = self.fresh_val(MirType::Float);
                    self.val_ast_types.insert(d, ty.clone());
                    self.emit(MirInst::Call {
                        dst: d,
                        callee: "f32_to_f64".into(),
                        args: vec![v],
                        ty: MirType::Float,
                    });
                    return Some(d);
                }
                return Some(v);
            }
            if dst_name == "Float32" {
                let d = self.fresh_val(MirType::Float32);
                self.val_ast_types.insert(d, ty.clone());
                self.emit(MirInst::Call {
                    dst: d,
                    callee: "float_to_f32".into(),
                    args: vec![v],
                    ty: MirType::Float32,
                });
                return Some(d);
            }
            if let Some((bits, signed)) =
                resolve_int_cast_spec(ty, self.aliases, self.refined_aliases)
            {
                let tmp_ty = if bits == 64 && !signed {
                    MirType::UInt64
                } else {
                    MirType::Int
                };
                let tmp = self.fresh_val(tmp_ty);
                self.emit(MirInst::Call {
                    dst: tmp,
                    callee: if bits == 64 && !signed {
                        "float_to_uint".into()
                    } else {
                        "float_to_int".into()
                    },
                    args: vec![v],
                    ty: tmp_ty,
                });
                let d = self.fresh_val(MirType::from_int_spec(bits, signed));
                self.val_ast_types.insert(d, resolved_dst_ty);
                self.emit(MirInst::CastInt {
                    dst: d,
                    operand: tmp,
                    bits,
                    signed,
                });
                return Some(d);
            }
            if dst_name == "Bool" {
                let z = self.fresh_val(MirType::Float);
                self.emit(MirInst::ConstFloat { dst: z, val: 0.0 });
                let d = self.fresh_val(MirType::Bool);
                self.emit(MirInst::BinOp {
                    dst: d,
                    op: "Ne".into(),
                    lhs: v,
                    rhs: z,
                    ty: MirType::Bool,
                    proved_no_overflow: true,
                });
                return Some(d);
            }
        } else if src_ty == MirType::Any {
            if dst_name == "Bool" {
                let tmp = self.fresh_val(MirType::Int);
                self.emit(MirInst::Call {
                    dst: tmp,
                    callee: "__mir_to_int".into(),
                    args: vec![v],
                    ty: MirType::Int,
                });
                let z = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: z, val: 0 });
                let d = self.fresh_val(MirType::Bool);
                self.emit(MirInst::BinOp {
                    dst: d,
                    op: "Ne".into(),
                    lhs: tmp,
                    rhs: z,
                    ty: MirType::Bool,
                    proved_no_overflow: true,
                });
                return Some(d);
            }
            if let Some((bits, signed)) =
                resolve_int_cast_spec(ty, self.aliases, self.refined_aliases)
            {
                let tmp = self.fresh_val(MirType::Int);
                let callee = if bits == 64 && !signed && self.is_val_float_like(v) {
                    "float_to_uint"
                } else {
                    "__mir_to_int"
                };
                self.emit(MirInst::Call {
                    dst: tmp,
                    callee: callee.into(),
                    args: vec![v],
                    ty: MirType::Int,
                });
                let d = self.fresh_val(MirType::from_int_spec(bits, signed));
                self.val_ast_types.insert(d, resolved_dst_ty);
                self.emit(MirInst::CastInt {
                    dst: d,
                    operand: tmp,
                    bits,
                    signed,
                });
                return Some(d);
            }
            if matches!(dst_name.as_str(), "Float" | "Float64" | "Float32") {
                let is_u64 = self.val_ty(v).is_u64();
                let callee = if is_u64 && dst_name == "Float32" {
                    "u64_to_f32"
                } else if is_u64 {
                    "u64_to_f64"
                } else if dst_name == "Float32" {
                    "__mir_to_f32"
                } else {
                    "__mir_to_float"
                };
                let dst_mty = if dst_name == "Float32" {
                    MirType::Float32
                } else {
                    MirType::Float
                };
                let d = self.fresh_val(dst_mty);
                self.val_ast_types.insert(d, resolved_dst_ty);
                self.emit(MirInst::Call {
                    dst: d,
                    callee: callee.into(),
                    args: vec![v],
                    ty: dst_mty,
                });
                return Some(d);
            }
        }
        // Pointer-to-pointer / opaque C pointer casts (representation-identical in MIR/KIR)
        if matches!(dst_name.as_str(), "CPtr" | "CCharPtr" | "RawPtr")
            || dst_name.starts_with("Ptr[")
            || dst_name.starts_with("MutPtr[")
        {
            return Some(v);
        }
        // IEEE-754 Float16 / BFloat16 half-precision scalar casts
        if matches!(dst_name.as_str(), "Float16" | "BFloat16") {
            let d = self.fresh_val(MirType::Int);
            self.val_ast_types.insert(d, ty.clone());
            self.emit(MirInst::Call {
                dst: d,
                callee: if dst_name == "Float16" {
                    "__mir_to_f16".into()
                } else {
                    "__mir_to_bf16".into()
                },
                args: vec![v],
                ty: MirType::Int,
            });
            return Some(d);
        }
        // Statically-verified refined scalar alias casts (`x as Range2to6`); note `as?`
        // routes through `lower_try_cast_expr` which keeps refined aliases fail-closed.
        let no_refined = BTreeSet::new();
        if let Some((bits, signed)) = resolve_int_cast_spec(ty, self.aliases, &no_refined) {
            let op_v = if src_ty.is_int_like() {
                v
            } else {
                let tmp = self.fresh_val(MirType::Int);
                self.emit(MirInst::Call {
                    dst: tmp,
                    callee: if src_ty.is_float_like() || self.is_val_float_like(v) {
                        if bits == 64 && !signed {
                            "float_to_uint".into()
                        } else {
                            "float_to_int".into()
                        }
                    } else {
                        "__mir_to_int".into()
                    },
                    args: vec![v],
                    ty: MirType::Int,
                });
                tmp
            };
            let d = self.fresh_val(MirType::from_int_spec(bits, signed));
            self.emit(MirInst::CastInt {
                dst: d,
                operand: op_v,
                bits,
                signed,
            });
            return Some(d);
        }
        let d = self.fresh_val(MirType::Any);
        self.emit(MirInst::Unsupported {
            dst: d,
            reason: format!("cast to `{}` not modeled in MIR Milestone 3", dst_name),
        });
        Some(d)
    }

    pub(crate) fn resolve_alias_ast(&self, ty: &TypeExpr) -> TypeExpr {
        let mut cur = ty;
        let mut seen = BTreeSet::new();
        for _ in 0..16 {
            if let TypeExpr::Named { name, args, .. } = cur
                && args.is_empty()
                && seen.insert(name.clone())
                && let Some(base) = self.aliases.get(name)
            {
                cur = base;
                continue;
            }
            break;
        }
        cur.clone()
    }

    fn resolve_mem_scalar_spec(&self, ty: &TypeExpr) -> Option<(u8, bool, bool, bool, MirType)> {
        let resolved = self.resolve_alias_ast(ty);
        match resolved {
            TypeExpr::Named { name, args, .. } => match name.as_str() {
                "Int8" if args.is_empty() => Some((1, true, false, false, MirType::Int8)),
                "UInt8" | "Byte" if args.is_empty() => {
                    Some((1, false, false, false, MirType::UInt8))
                }
                "Bool" if args.is_empty() => Some((1, false, false, true, MirType::Bool)),
                "Int16" if args.is_empty() => Some((2, true, false, false, MirType::Int16)),
                "UInt16" if args.is_empty() => Some((2, false, false, false, MirType::UInt16)),
                "Int32" | "CInt" if args.is_empty() => {
                    Some((4, true, false, false, MirType::Int32))
                }
                "UInt32" | "CUInt" if args.is_empty() => {
                    Some((4, false, false, false, MirType::UInt32))
                }
                "Float32" if args.is_empty() => Some((4, false, true, false, MirType::Float32)),
                "Int" | "Int64" | "ISize" if args.is_empty() => {
                    Some((8, true, false, false, MirType::Int))
                }
                "UInt64" | "USize" | "CSize" if args.is_empty() => {
                    Some((8, false, false, false, MirType::UInt64))
                }
                "Float" | "Float64" if args.is_empty() => {
                    Some((8, false, true, false, MirType::Float))
                }
                "Ptr" | "MutPtr" | "CStr" => Some((8, false, false, false, MirType::Int)),
                _ => None,
            },
            _ => None,
        }
    }

    fn is_c_or_buf_ast(&self, ty: &TypeExpr) -> bool {
        let resolved = self.resolve_alias_ast(ty);
        match resolved {
            TypeExpr::Named { name, .. } => {
                matches!(name.as_str(), "Bytes" | "Text" | "String")
                    || self.c_value_records.contains(&name)
            }
            _ => false,
        }
    }

    fn extract_pointee_ty(&self, ty: &TypeExpr) -> Option<TypeExpr> {
        let resolved = self.resolve_alias_ast(ty);
        match resolved {
            TypeExpr::Named { name, args, .. }
                if (name == "Ptr" || name == "MutPtr") && args.len() == 1 =>
            {
                Some(args[0].clone())
            }
            _ => None,
        }
    }

    fn int_spec_to_ast(spec: (u8, bool)) -> TypeExpr {
        let name = match spec {
            (8, true) => "Int8",
            (8, false) => "UInt8",
            (16, true) => "Int16",
            (16, false) => "UInt16",
            (32, true) => "Int32",
            (32, false) => "UInt32",
            (64, false) => "UInt64",
            _ => "Int64",
        };
        TypeExpr::Named {
            name: name.into(),
            version: None,
            args: Vec::new(),
            span: Span::default(),
        }
    }

    fn mir_scalar_to_ast(ty: MirType) -> Option<TypeExpr> {
        if let Some(spec) = ty.int_spec() {
            return Some(Self::int_spec_to_ast(spec));
        }
        let name = match ty {
            MirType::Bool => "Bool",
            MirType::Float32 => "Float32",
            MirType::Float => "Float64",
            _ => return None,
        };
        Some(TypeExpr::Named {
            name: name.into(),
            version: None,
            args: Vec::new(),
            span: Span::default(),
        })
    }

    fn infer_scalar_slot_ast(&self, slot: &str) -> Option<TypeExpr> {
        if let Some(at) = self.local_ast_types.get(slot) {
            if self.is_c_or_buf_ast(at) {
                return None;
            }
            return Some(at.clone());
        }
        if self.local_records.contains_key(slot) {
            return None;
        }
        self.local_types
            .get(slot)
            .copied()
            .and_then(Self::mir_scalar_to_ast)
    }

    fn infer_scalar_val_ast(&self, v: MirVal) -> Option<TypeExpr> {
        if let Some(at) = self.val_ast_types.get(&v) {
            if self.is_c_or_buf_ast(at) {
                return None;
            }
            return Some(at.clone());
        }
        if self.val_records.contains_key(&v) {
            return None;
        }
        Self::mir_scalar_to_ast(self.val_ty(v))
    }

    /// D-37: Lowers typed raw pointer & memory primitives (`ptr_of`, `mut_ptr_of`,
    /// `ptr_read`, `volatile_read`, `ptr_write`, `volatile_write`, `ptr_is_null`,
    /// `__ptr_add`) into canonical width-typed MIR instructions.
    fn try_lower_typed_mem_builtin(
        &mut self,
        fname: &str,
        args: &[CallArg],
    ) -> Option<Option<MirVal>> {
        if fname == "ptr_is_null" && args.len() == 1 {
            let p = self.lower_expr(&args[0].value, None)?;
            let z = self.fresh_val(MirType::Int);
            self.emit(MirInst::ConstInt { dst: z, val: 0 });
            let d = self.fresh_val(MirType::Bool);
            self.emit(MirInst::BinOp {
                dst: d,
                op: "Eq".into(),
                lhs: p,
                rhs: z,
                ty: MirType::Bool,
                proved_no_overflow: true,
            });
            return Some(Some(d));
        }
        if fname == "__ptr_add" && args.len() == 3 {
            let p = self.lower_expr(&args[0].value, None)?;
            let n = self.lower_expr(&args[1].value, None)?;
            let sz = self.lower_expr(&args[2].value, None)?;
            let off = self.fresh_val(MirType::Int);
            self.emit(MirInst::Call {
                dst: off,
                callee: "wrapping_mul".into(),
                args: vec![n, sz],
                ty: MirType::Int,
            });
            let d = self.fresh_val(MirType::Int);
            if let Some(pat) = self.val_ast_types.get(&p).cloned() {
                self.val_ast_types.insert(d, pat);
            }
            self.emit(MirInst::Call {
                dst: d,
                callee: "wrapping_add".into(),
                args: vec![p, off],
                ty: MirType::Int,
            });
            return Some(Some(d));
        }
        if (fname == "ptr_of" || fname == "mut_ptr_of") && args.len() == 1 {
            let is_mut = fname == "mut_ptr_of";
            let arg = &args[0].value;
            if let ExprKind::Ident(vname) = &arg.kind
                && self.var_map.contains_key(vname)
            {
                let slot = self.resolve_slot(vname);
                if let Some(elem_ast) = self.infer_scalar_slot_ast(&slot)
                    && let Some((w, signed, is_float, _is_bool, _mty)) =
                        self.resolve_mem_scalar_spec(&elem_ast)
                {
                    self.non_movable.insert(slot.clone());
                    let d = self.fresh_val(MirType::Int);
                    self.val_ast_types.insert(
                        d,
                        TypeExpr::Named {
                            name: if is_mut { "MutPtr" } else { "Ptr" }.into(),
                            version: None,
                            args: vec![elem_ast],
                            span: Span::default(),
                        },
                    );
                    self.emit(MirInst::AddrOfLocal {
                        dst: d,
                        name: slot,
                        is_mut,
                        width_bytes: w,
                        signed,
                        is_float,
                    });
                    return Some(Some(d));
                }
                return Some(None);
            }
            let v = self.lower_expr(arg, None)?;
            if let Some(elem_ast) = self.infer_scalar_val_ast(v)
                && let Some((w, signed, is_float, _is_bool, mty)) =
                    self.resolve_mem_scalar_spec(&elem_ast)
            {
                let tmp = self.alloc_local_slot("__ptrof_tmp", mty);
                self.non_movable.insert(tmp.clone());
                self.local_ast_types.insert(tmp.clone(), elem_ast.clone());
                self.emit(MirInst::StoreLocal {
                    name: tmp.clone(),
                    val: v,
                });
                let d = self.fresh_val(MirType::Int);
                self.val_ast_types.insert(
                    d,
                    TypeExpr::Named {
                        name: if is_mut { "MutPtr" } else { "Ptr" }.into(),
                        version: None,
                        args: vec![elem_ast],
                        span: Span::default(),
                    },
                );
                self.emit(MirInst::AddrOfLocal {
                    dst: d,
                    name: tmp,
                    is_mut,
                    width_bytes: w,
                    signed,
                    is_float,
                });
                return Some(Some(d));
            }
            let d = self.fresh_val(MirType::Int);
            self.emit(MirInst::Call {
                dst: d,
                callee: fname.to_string(),
                args: vec![v],
                ty: MirType::Int,
            });
            return Some(Some(d));
        }
        if (fname == "ptr_read" || fname == "volatile_read") && args.len() == 1 {
            let pv = self.lower_expr(&args[0].value, None)?;
            if let Some(pat) = self.val_ast_types.get(&pv).cloned()
                && let Some(elem_ty) = self.extract_pointee_ty(&pat)
                && let Some((w, signed, is_float, is_bool, mty)) =
                    self.resolve_mem_scalar_spec(&elem_ty)
            {
                let d = self.fresh_val(mty);
                self.val_ast_types.insert(d, elem_ty);
                self.emit(MirInst::MemLoad {
                    dst: d,
                    ptr: pv,
                    width_bytes: w,
                    signed,
                    is_float,
                    is_bool,
                    volatile: fname == "volatile_read",
                });
                return Some(Some(d));
            }
            let d = self.fresh_val(MirType::Any);
            self.emit(MirInst::Call {
                dst: d,
                callee: fname.to_string(),
                args: vec![pv],
                ty: MirType::Any,
            });
            return Some(Some(d));
        }
        if (fname == "ptr_write" || fname == "volatile_write") && args.len() == 2 {
            let pv = self.lower_expr(&args[0].value, None)?;
            let vv = self.lower_expr(&args[1].value, None)?;
            let elem_ty = self
                .val_ast_types
                .get(&pv)
                .and_then(|pat| self.extract_pointee_ty(pat))
                .or_else(|| self.infer_scalar_val_ast(vv));
            if let Some(et) = elem_ty
                && let Some((w, _signed, is_float, _is_bool, _mty)) =
                    self.resolve_mem_scalar_spec(&et)
            {
                self.emit(MirInst::MemStore {
                    ptr: pv,
                    val: vv,
                    width_bytes: w,
                    is_float,
                    volatile: fname == "volatile_write",
                });
                return Some(Some(self.emit_unit()));
            }
            let d = self.fresh_val(MirType::Unit);
            self.emit(MirInst::Call {
                dst: d,
                callee: fname.to_string(),
                args: vec![pv, vv],
                ty: MirType::Unit,
            });
            return Some(Some(d));
        }
        Some(None)
    }
}
