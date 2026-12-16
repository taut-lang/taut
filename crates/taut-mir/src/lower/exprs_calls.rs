use super::*;

pub(crate) fn int_spec_bounds(bits: u8, signed: bool) -> (i128, i128) {
    match (bits, signed) {
        (8, true) => (i8::MIN as i128, i8::MAX as i128),
        (16, true) => (i16::MIN as i128, i16::MAX as i128),
        (32, true) => (i32::MIN as i128, i32::MAX as i128),
        (8, false) => (0, u8::MAX as i128),
        (16, false) => (0, u16::MAX as i128),
        (32, false) => (0, u32::MAX as i128),
        (64, false) => (0, u64::MAX as i128),
        _ => (i64::MIN as i128, i64::MAX as i128),
    }
}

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
            if s == "c_fn_ptr"
                && args.len() == 1
                && let ExprKind::Ident(target_fn) = &args[0].value.kind
            {
                let name_v = self.fresh_val(MirType::Text);
                self.emit(MirInst::ConstText {
                    dst: name_v,
                    val: target_fn.clone(),
                });
                let d = self.fresh_val(MirType::Int);
                self.emit(MirInst::Call {
                    dst: d,
                    callee: "__mir_c_fn_ptr".into(),
                    args: vec![name_v],
                    ty: MirType::Int,
                });
                return Some(d);
            }
            if s == "static_addr"
                && args.len() == 1
                && let ExprKind::Ident(gname) = &args[0].value.kind
                && self.static_globals.contains_key(gname)
            {
                let d = self.fresh_val(MirType::Int);
                if let Some(at) = self.static_global_ast_types.get(gname).cloned() {
                    self.record_val_ast_type(
                        d,
                        TypeExpr::Named {
                            name: "MutPtr".into(),
                            version: None,
                            args: vec![at],
                            span: expr.span,
                        },
                    );
                }
                self.emit(MirInst::Call {
                    dst: d,
                    callee: format!("__mir_static_addr::{}", gname),
                    args: Vec::new(),
                    ty: MirType::Int,
                });
                return Some(d);
            }
            if s == "len"
                && args.len() == 1
                && let ExprKind::Ident(cname) = &args[0].value.kind
                && !self.var_map.contains_key(cname)
                && let Some(spec) = self.rodata_arrays.get(cname)
            {
                let d = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt {
                    dst: d,
                    val: spec.len as i64,
                });
                return Some(d);
            }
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
                        } else if s == "Ok" && fvs.len() == 1 {
                            let ok_ast = self
                                .val_ast_types
                                .get(&fvs[0])
                                .cloned()
                                .or_else(|| Self::mir_scalar_to_ast(self.val_ty(fvs[0])));
                            if let Some(oty) = ok_ast {
                                self.val_ast_types.insert(
                                    d,
                                    TypeExpr::Named {
                                        name: "Result".into(),
                                        version: None,
                                        args: vec![
                                            oty,
                                            TypeExpr::Named {
                                                name: "Any".into(),
                                                version: None,
                                                args: Vec::new(),
                                                span: expr.span,
                                            },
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
                if (field == "from" || field == "new")
                    && args.len() == 1
                    && self.distinct_aliases.contains(&tn)
                    && !self.fn_ret_types.contains_key(&format!("{}.{}", tn, field))
                {
                    let raw_v = self.lower_expr(&args[0].value, None)?;
                    self.val_ast_types.insert(
                        raw_v,
                        TypeExpr::Named {
                            name: tn,
                            version: None,
                            args: Vec::new(),
                            span: expr.span,
                        },
                    );
                    return Some(raw_v);
                }
                if field == "from_raw" && args.len() == 1 {
                    if let Some(bfl) = self.bitfields.get(&tn).cloned() {
                        let raw_v = self.lower_expr(&args[0].value, None)?;
                        let back_ty = Self::bitfield_backing_mir_ty(bfl.backing);
                        let d = if let Some(spec) = back_ty.int_spec()
                            && spec.0 < 64
                        {
                            self.maybe_normalize_int(raw_v, spec)
                        } else {
                            let c = self.fresh_val(back_ty);
                            self.emit(MirInst::UnaryOp {
                                dst: c,
                                op: "Copy".into(),
                                operand: raw_v,
                                ty: back_ty,
                            });
                            c
                        };
                        self.val_types.insert(d, back_ty);
                        self.val_ast_types.insert(
                            d,
                            TypeExpr::Named {
                                name: tn.clone(),
                                version: None,
                                args: Vec::new(),
                                span: expr.span,
                            },
                        );
                        return Some(d);
                    }
                }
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
                let mut eff_callee = qkey.clone();
                if let Some(inout_idxs) = self.fn_inout_params.get(&eff_callee).cloned() {
                    return self.lower_direct_call_with_inout_mir(
                        eff_callee,
                        args,
                        &inout_idxs,
                        expr.span,
                    );
                }
                let mut avs = Vec::with_capacity(args.len());
                for a in args {
                    avs.push(self.lower_expr(&a.value, None)?);
                }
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
                } else if let Some(sk) = taut_syntax::layout::SimdKind::from_name(&tn)
                    && matches!(field.as_str(), "splat" | "new" | "zero" | "load" | "from_list" | "from_bytes")
                {
                    self.val_ast_types.insert(
                        d,
                        TypeExpr::Named {
                            name: sk.canonical_name().to_string(),
                            version: None,
                            args: Vec::new(),
                            span: expr.span,
                        },
                    );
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
            if let ExprKind::Ident(cname) = &target.kind
                && !self.var_map.contains_key(cname)
                && args.is_empty()
                && matches!(field.as_str(), "len" | "is_empty")
                && let Some(spec) = self.rodata_arrays.get(cname)
            {
                if field == "len" {
                    let d = self.fresh_val(MirType::Int);
                    self.emit(MirInst::ConstInt {
                        dst: d,
                        val: spec.len as i64,
                    });
                    return Some(d);
                } else {
                    let d = self.fresh_val(MirType::Bool);
                    self.emit(MirInst::ConstBool {
                        dst: d,
                        val: spec.len == 0,
                    });
                    return Some(d);
                }
            }
            if field == "raw" && args.is_empty() {
                if let Some(t) = self.peek_expr_ast_type(target)
                    && let TypeExpr::Named { ref name, .. } = t
                    && self.distinct_aliases.contains(name)
                    && !self.fn_ret_types.contains_key(&format!("{}.raw", name))
                {
                    let recv = self.lower_expr(target, None)?;
                    if let Some(base_ty) = self.aliases.get(name).cloned() {
                        self.val_ast_types.insert(recv, base_ty);
                    }
                    return Some(recv);
                }
                if let Some(t) = self.peek_expr_ast_type(target)
                    && let TypeExpr::Named { ref name, .. } = t
                    && let Some(bfl) = self.bitfields.get(name).cloned()
                {
                    let recv = self.lower_expr(target, None)?;
                    let back_ty = Self::bitfield_backing_mir_ty(bfl.backing);
                    let d = self.fresh_val(back_ty);
                    self.val_ast_types.insert(
                        d,
                        TypeExpr::Named {
                            name: bfl.backing.canonical_name().to_string(),
                            version: None,
                            args: Vec::new(),
                            span: expr.span,
                        },
                    );
                    self.emit(MirInst::UnaryOp {
                        dst: d,
                        op: "Copy".into(),
                        operand: recv,
                        ty: back_ty,
                    });
                    return Some(d);
                }
            }
            let is_inout = self.inout_self_methods.contains(field);
            let peek_qualified = self
                .peek_expr_ast_type(target)
                .and_then(|t| {
                    resolve_record_name_ty(&t, self.aliases, self.known_records)
                        .or_else(|| Some(t.display_name()))
                })
                .map(|rn| format!("{}.{}", rn, field));
            let extra_inout_idxs: Vec<usize> = peek_qualified
                .as_ref()
                .and_then(|q| self.fn_inout_params.get(q))
                .map(|idxs| idxs.iter().copied().filter(|&i| i >= 1).collect())
                .unwrap_or_default();
            let target_is_place = Self::is_mir_mutable_place(target);
            let target_is_nested = target_is_place
                && !matches!(&target.kind, ExprKind::Ident(_))
                && !matches!(&target.kind, ExprKind::Field { target: obj, .. } if matches!(&obj.kind, ExprKind::Ident(_)));
            let any_extra_nested = extra_inout_idxs.iter().any(|&pidx| {
                args.get(pidx - 1).is_some_and(|a| {
                    Self::is_mir_mutable_place(&a.value)
                        && !matches!(&a.value.kind, ExprKind::Ident(_))
                })
            });
            let needs_nested_rmw = (is_inout && target_is_nested)
                || (is_inout
                    && target_is_place
                    && !extra_inout_idxs.is_empty()
                    && !matches!(&target.kind, ExprKind::Ident(_)))
                || any_extra_nested;
            if needs_nested_rmw {
                self.has_try_or_closure_or_loop_break = true;
                let extra_set: BTreeSet<usize> = extra_inout_idxs.iter().copied().collect();
                // Step 1: Pre-evaluate indices on nested receiver (if `inout self`) and all
                // non-`inout` args + indices on nested `inout` args BEFORE any move-out load!
                let saved_recv = if is_inout
                    && target_is_place
                    && !matches!(&target.kind, ExprKind::Ident(_))
                {
                    self.pre_eval_mir_place(target)
                } else {
                    None
                };
                let direct_recv_non_inout = if !is_inout || !target_is_place {
                    Some(self.lower_expr(target, None)?)
                } else {
                    None
                };
                let mut pre_arg_vals: Vec<Option<MirVal>> = vec![None; args.len()];
                let mut saved_arg_places: Vec<(usize, SavedMirPlace)> = Vec::new();
                for (ai, a) in args.iter().enumerate() {
                    let pidx = ai + 1;
                    if extra_set.contains(&pidx) {
                        if let ExprKind::Ident(vn) = &a.value.kind {
                            let sl = self.resolve_slot(vn);
                            self.non_movable.insert(sl);
                        } else if let Some(sp) = self.pre_eval_mir_place(&a.value) {
                            saved_arg_places.push((ai, sp));
                        } else {
                            pre_arg_vals[ai] = Some(self.lower_expr(&a.value, None)?);
                        }
                    } else {
                        pre_arg_vals[ai] = Some(self.lower_expr(&a.value, None)?);
                    }
                }
                // Step 2: Load nested `inout` receiver and `inout` arg leaves (recording
                // `inout_move_out_loads` on each leaf `FieldLoad`/`LoadIndex`).
                let (cur_recv, recv_tmp_slot, recv_direct_slot) = if let Some(ref sr) = saved_recv {
                    let rv = self.load_saved_mir_place_for_inout(sr, true)?;
                    let tmp_slot = self.alloc_local_slot("__mir_rmw_recv", self.val_ty(rv));
                    if let Some(at) = self.val_ast_types.get(&rv).cloned() {
                        self.local_ast_types.insert(tmp_slot.clone(), at);
                    }
                    if let Some(rn) = self.resolve_val_record_name(rv) {
                        self.local_records.insert(tmp_slot.clone(), rn);
                    }
                    self.emit(MirInst::StoreLocal {
                        name: tmp_slot.clone(),
                        val: rv,
                    });
                    (rv, Some(tmp_slot), None)
                } else if is_inout && target_is_place {
                    if let ExprKind::Ident(vn) = &target.kind {
                        let sl = self.resolve_slot(vn);
                        self.non_movable.insert(sl.clone());
                        let rv = self.record_load(vn, target.id);
                        (rv, None, Some(sl))
                    } else {
                        let rv = self.lower_expr(target, None)?;
                        (rv, None, None)
                    }
                } else {
                    (direct_recv_non_inout.unwrap(), None, None)
                };
                let mut extra_wbs: Vec<(usize, String)> = Vec::new();
                let mut extra_nested_wbs: Vec<(SavedMirPlace, String, MirType, Option<TypeExpr>, Option<String>)> = Vec::new();
                for (ai, a) in args.iter().enumerate() {
                    let pidx = ai + 1;
                    if extra_set.contains(&pidx) && pre_arg_vals[ai].is_none() {
                        if let ExprKind::Ident(vn) = &a.value.kind {
                            let sl = self.resolve_slot(vn);
                            let v = self.record_load(vn, a.value.id);
                            pre_arg_vals[ai] = Some(v);
                            extra_wbs.push((pidx, sl));
                        }
                    }
                }
                for (ai, sp) in saved_arg_places {
                    let pidx = ai + 1;
                    let cur_v = self.load_saved_mir_place_for_inout(&sp, true)?;
                    let vty = self.val_ty(cur_v);
                    let vat = self.val_ast_types.get(&cur_v).cloned();
                    let vrn = self.resolve_val_record_name(cur_v);
                    let tmp_slot = self.alloc_local_slot("__mir_inout", vty);
                    if let Some(at) = vat.clone() {
                        self.local_ast_types.insert(tmp_slot.clone(), at);
                    }
                    if let Some(rn) = vrn.clone() {
                        self.local_records.insert(tmp_slot.clone(), rn);
                    }
                    self.emit(MirInst::StoreLocal {
                        name: tmp_slot.clone(),
                        val: cur_v,
                    });
                    pre_arg_vals[ai] = Some(cur_v);
                    extra_wbs.push((pidx, tmp_slot.clone()));
                    extra_nested_wbs.push((sp, tmp_slot, vty, vat, vrn));
                }
                let avs: Vec<MirVal> = pre_arg_vals.into_iter().map(|v| v.unwrap()).collect();
                // Step 3: Emit `MirInst::MethodCall`
                let recv_rec = self.resolve_val_record_name(cur_recv).or_else(|| {
                    self.val_ast_types.get(&cur_recv).map(|t| t.display_name())
                });
                let qualified = recv_rec.as_ref().map(|rn| format!("{}.{}", rn, field));
                let ret_ty = qualified
                    .as_ref()
                    .and_then(|q| self.fn_ret_types.get(q).copied())
                    .unwrap_or(MirType::Any);
                let d = self.fresh_val(ret_ty);
                if let Some(q) = &qualified {
                    if let Some(rn) = self.fn_ret_records.get(q).cloned() {
                        self.val_records.insert(d, rn);
                    }
                    if let Some(at) = self.fn_ret_ast.get(q).cloned() {
                        self.record_val_ast_type(d, at);
                    }
                }
                if !extra_wbs.is_empty() {
                    self.call_inout_writebacks.insert(d, extra_wbs);
                }
                let final_ty = self.val_ty(d);
                self.emit(MirInst::MethodCall {
                    dst: d,
                    receiver: cur_recv,
                    method: field.clone(),
                    args: avs,
                    ty: final_ty,
                    inout_slot: recv_tmp_slot.clone().or(recv_direct_slot),
                    inout_field: None,
                });
                // Step 4: Write back updated values onto the LIVE root paths (zero leaf load!)
                if let (Some(sr), Some(tmp_slot)) = (saved_recv, recv_tmp_slot) {
                    let rty = self.val_ty(cur_recv);
                    let updated = self.fresh_val(rty);
                    if let Some(at) = self.val_ast_types.get(&cur_recv).cloned() {
                        self.val_ast_types.insert(updated, at);
                    }
                    if let Some(rn) = self.resolve_val_record_name(cur_recv) {
                        self.val_records.insert(updated, rn);
                    }
                    self.emit(MirInst::LoadLocal {
                        dst: updated,
                        name: tmp_slot,
                        ty: rty,
                        is_last_use_move: false,
                        node_id: NodeId::DUMMY,
                    });
                    self.store_saved_mir_place(&sr, updated)?;
                }
                for (sp, tmp_slot, vty, vat, vrn) in extra_nested_wbs {
                    let updated = self.fresh_val(vty);
                    if let Some(at) = vat {
                        self.val_ast_types.insert(updated, at);
                    }
                    if let Some(rn) = vrn {
                        self.val_records.insert(updated, rn);
                    }
                    self.emit(MirInst::LoadLocal {
                        dst: updated,
                        name: tmp_slot,
                        ty: vty,
                        is_last_use_move: false,
                        node_id: NodeId::DUMMY,
                    });
                    self.store_saved_mir_place(&sp, updated)?;
                }
                return Some(d);
            }
            let extra_set: BTreeSet<usize> = extra_inout_idxs.iter().copied().collect();
            let (recv, avs) = if (is_inout && target_is_place) || !extra_set.is_empty() {
                // Phase 1 (DEF-18): Evaluate non-`inout` args BEFORE reading `inout` receiver/args
                // so nested calls mutating/CoW-cloning the receiver or field stay visible.
                let recv_non_io = if !(is_inout && target_is_place) {
                    Some(self.lower_expr(target, None)?)
                } else {
                    None
                };
                let mut pre_avs: Vec<Option<MirVal>> = vec![None; args.len()];
                for (ai, a) in args.iter().enumerate() {
                    if !extra_set.contains(&(ai + 1)) {
                        pre_avs[ai] = Some(self.lower_expr(&a.value, None)?);
                    }
                }
                let recv = match recv_non_io {
                    Some(v) => v,
                    None => self.lower_expr(target, None)?,
                };
                for (ai, a) in args.iter().enumerate() {
                    if pre_avs[ai].is_none() {
                        pre_avs[ai] = Some(self.lower_expr(&a.value, None)?);
                    }
                }
                (recv, pre_avs.into_iter().map(Option::unwrap).collect())
            } else {
                let recv = self.lower_expr(target, None)?;
                let mut avs = Vec::with_capacity(args.len());
                for a in args {
                    avs.push(self.lower_expr(&a.value, None)?);
                }
                (recv, avs)
            };
            let mut inout_slot = None;
            let mut inout_field = None;
            if field == "raw" && args.is_empty() && !is_inout
                && let Some(bfl) = self.resolve_val_bitfield(recv).cloned()
            {
                let back_ty = Self::bitfield_backing_mir_ty(bfl.backing);
                let d = self.fresh_val(back_ty);
                self.val_ast_types.insert(
                    d,
                    TypeExpr::Named {
                        name: bfl.backing.canonical_name().to_string(),
                        version: None,
                        args: Vec::new(),
                        span: expr.span,
                    },
                );
                self.emit(MirInst::UnaryOp {
                    dst: d,
                    op: "Copy".into(),
                    operand: recv,
                    ty: back_ty,
                });
                return Some(d);
            }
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
            } else if matches!(
                field.as_str(),
                "trunc_as_int" | "floor_as_int" | "ceil_as_int" | "round_as_int"
            ) && args.is_empty()
            {
                self.val_ast_types.insert(
                    d,
                    TypeExpr::Named {
                        name: "Option".into(),
                        version: None,
                        args: vec![TypeExpr::Named {
                            name: "Int".into(),
                            version: None,
                            args: Vec::new(),
                            span: expr.span,
                        }],
                        span: expr.span,
                    },
                );
            }
            let final_ty = self.val_ty(d);
            if !extra_inout_idxs.is_empty() {
                let mut wbs = Vec::new();
                for &pidx in &extra_inout_idxs {
                    if let Some(arg) = args.get(pidx - 1)
                        && let ExprKind::Ident(vname) = &arg.value.kind
                    {
                        let sl = self.resolve_slot(vname);
                        self.non_movable.insert(sl.clone());
                        wbs.push((pidx, sl));
                    }
                }
                if !wbs.is_empty() {
                    self.has_try_or_closure_or_loop_break = true;
                    self.call_inout_writebacks.insert(d, wbs);
                }
            }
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
            let direct_callee = if let Some(ov_list) = self.fn_overloads.get(fname) {
                let peek_tys: Vec<MirType> = args
                    .iter()
                    .map(|a| {
                        self.peek_expr_ast_type(&a.value)
                            .map(|t| resolve_mir_type(&t, self.aliases))
                            .unwrap_or(MirType::Any)
                    })
                    .collect();
                ov_list
                    .iter()
                    .find(|(_, ptys, var_ty)| {
                        var_ty.is_none()
                            && ptys.len() == peek_tys.len()
                            && ptys.iter().zip(peek_tys.iter()).all(|(p, a)| {
                                *p == *a || *p == MirType::Any || *a == MirType::Any
                            })
                    })
                    .map(|(m, _, _)| m.clone())
            } else {
                Some(fname.clone())
            };
            if let Some(target_fn) = direct_callee
                && let Some(inout_idxs) = self.fn_inout_params.get(&target_fn).cloned()
                && !inout_idxs.is_empty()
            {
                // DEF-18: Route ALL direct calls with `inout` parameters (plain `Ident` as well
                // as nested field/index places) through `lower_direct_call_with_inout_mir` so
                // non-`inout` value args ALWAYS evaluate BEFORE snapshotting `inout` places.
                return self.lower_direct_call_with_inout_mir(
                    target_fn,
                    args,
                    &inout_idxs,
                    expr.span,
                );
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
            } else if cname == "rc_freeze_immortal" {
                avs.first()
                    .map(|&a0| self.val_ty(a0))
                    .unwrap_or(MirType::Any)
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
            if let Some(inout_idxs) = self.fn_inout_params.get(&cname).cloned() {
                let mut wbs = Vec::new();
                for &pidx in &inout_idxs {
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
            if is_poly_int_bi || cname == "rc_freeze_immortal" {
                if let Some(&a0) = avs.first() {
                    if let Some(at) = self.val_ast_types.get(&a0).cloned() {
                        self.val_ast_types.insert(d, at);
                    }
                    if cname == "rc_freeze_immortal"
                        && let Some(rn) = self.resolve_val_record_name(a0)
                    {
                        self.val_records.insert(d, rn);
                    }
                }
            }
            if let Some(rn) = self.fn_ret_records.get(&cname).cloned() {
                self.val_records.insert(d, rn);
            }
            if is_poly_int_bi {
                if let Some(&a0) = avs.first()
                    && let Some(at) = self.val_ast_types.get(&a0).cloned()
                {
                    self.record_val_ast_type(d, at);
                }
            } else if let Some(at) = self.fn_ret_ast.get(&cname).cloned() {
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

    /// Pure side-effect-free lookup of a place expression's AST type (for peeking `fn_inout_params`
    /// on method calls BEFORE emitting Step 1 instructions).
    pub(crate) fn peek_expr_ast_type(&self, expr: &Expr) -> Option<TypeExpr> {
        match &expr.kind {
            ExprKind::Int(_) => Some(TypeExpr::Named {
                name: "Int".into(),
                version: None,
                args: Vec::new(),
                span: expr.span,
            }),
            ExprKind::Ident(n) => {
                let slot = self.resolve_slot(n);
                self.local_ast_types.get(&slot).cloned().or_else(|| {
                    self.local_records.get(&slot).map(|rn| TypeExpr::Named {
                        name: rn.clone(),
                        version: None,
                        args: Vec::new(),
                        span: expr.span,
                    })
                })
            }
            ExprKind::Field { target, field } => {
                let pt = self.peek_expr_ast_type(target)?;
                let rn = resolve_record_name_ty(&pt, self.aliases, self.known_records)?;
                self.record_field_ast_types
                    .get(&(rn, field.clone()))
                    .cloned()
            }
            ExprKind::TupleIndex { target, index } => {
                let pt = self.peek_expr_ast_type(target)?;
                match self.resolve_alias_ast(&pt) {
                    TypeExpr::Tuple(ts, _) => ts.get(*index).cloned(),
                    _ => None,
                }
            }
            ExprKind::Tuple(elems) => {
                let ts: Vec<TypeExpr> = elems
                    .iter()
                    .map(|e| {
                        self.peek_expr_ast_type(e).unwrap_or_else(|| TypeExpr::Named {
                            name: "Any".into(),
                            version: None,
                            args: Vec::new(),
                            span: e.span,
                        })
                    })
                    .collect();
                Some(TypeExpr::Tuple(ts, expr.span))
            }
            ExprKind::Cast { ty, .. } => Some(ty.clone()),
            ExprKind::Index { target, .. } => {
                let pt = self.peek_expr_ast_type(target)?;
                self.resolve_seq_elem_ast(&pt)
            }
            _ => None,
        }
    }

    /// Lowers a direct/static `MirInst::Call` that has one or more `inout` parameters using the
    /// 4-step live-root projection strategy:
    /// 1. Pre-evaluate all non-`inout` args and index subexpressions in `inout` paths left-to-right.
    /// 2. Load each nested `inout` leaf (annotating `inout_move_out_loads` for zero-CoW move-out)
    ///    into a fresh mutable slot `__mir_inout_*`.
    /// 3. Emit `MirInst::Call` with `call_inout_writebacks` pointing to each plain/temp slot.
    /// 4. Write back every nested `__mir_inout_*` slot onto the LIVE root path (zero leaf load!).
    fn lower_direct_call_with_inout_mir(
        &mut self,
        cname: String,
        args: &[CallArg],
        inout_idxs: &[usize],
        span: Span,
    ) -> Option<MirVal> {
        self.has_try_or_closure_or_loop_break = true;
        let inout_set: BTreeSet<usize> = inout_idxs.iter().copied().collect();
        let mut pre_arg_vals: Vec<Option<MirVal>> = vec![None; args.len()];
        let mut saved_places: Vec<(usize, SavedMirPlace)> = Vec::new();

        // Step 1: Evaluate all non-`inout` args & pre-evaluate all index exprs left-to-right.
        for (i, a) in args.iter().enumerate() {
            if inout_set.contains(&i) {
                if let ExprKind::Ident(vn) = &a.value.kind {
                    let slot = self.resolve_slot(vn);
                    self.non_movable.insert(slot);
                } else if let Some(sp) = self.pre_eval_mir_place(&a.value) {
                    saved_places.push((i, sp));
                } else {
                    pre_arg_vals[i] = Some(self.lower_expr(&a.value, None)?);
                }
            } else {
                pre_arg_vals[i] = Some(self.lower_expr(&a.value, None)?);
            }
        }

        // Step 2: Load plain and nested `inout` places (annotating `inout_move_out_loads`).
        let mut wbs: Vec<(usize, String)> = Vec::new();
        let mut nested_wbs: Vec<(SavedMirPlace, String, MirType, Option<TypeExpr>, Option<String>)> =
            Vec::new();
        for (i, a) in args.iter().enumerate() {
            if inout_set.contains(&i)
                && pre_arg_vals[i].is_none()
                && let ExprKind::Ident(vn) = &a.value.kind
            {
                let slot = self.resolve_slot(vn);
                let v = self.record_load(vn, a.value.id);
                pre_arg_vals[i] = Some(v);
                wbs.push((i, slot));
            }
        }
        for (i, sp) in saved_places {
            let cur_v = self.load_saved_mir_place_for_inout(&sp, true)?;
            let vty = self.val_ty(cur_v);
            let vat = self.val_ast_types.get(&cur_v).cloned();
            let vrn = self.resolve_val_record_name(cur_v);
            let tmp_slot = self.alloc_local_slot("__mir_inout", vty);
            if let Some(at) = vat.clone() {
                self.local_ast_types.insert(tmp_slot.clone(), at);
            }
            if let Some(rn) = vrn.clone() {
                self.local_records.insert(tmp_slot.clone(), rn);
            }
            self.emit(MirInst::StoreLocal {
                name: tmp_slot.clone(),
                val: cur_v,
            });
            pre_arg_vals[i] = Some(cur_v);
            wbs.push((i, tmp_slot.clone()));
            nested_wbs.push((sp, tmp_slot, vty, vat, vrn));
        }

        let mut avs: Vec<MirVal> = pre_arg_vals.into_iter().map(|v| v.unwrap()).collect();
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

        // Step 3: Emit `MirInst::Call`
        let ret_ty = self
            .fn_ret_types
            .get(&cname)
            .copied()
            .unwrap_or(MirType::Any);
        let d = self.fresh_val(ret_ty);
        if !wbs.is_empty() {
            self.call_inout_writebacks.insert(d, wbs);
        }
        if let Some(rn) = self.fn_ret_records.get(&cname).cloned() {
            self.val_records.insert(d, rn);
        }
        if let Some(at) = self.fn_ret_ast.get(&cname).cloned() {
            self.record_val_ast_type(d, at);
        } else {
            self.record_builtin_call_meta(d, &cname, span);
        }
        let final_ty = self.val_ty(d);
        self.emit(MirInst::Call {
            dst: d,
            callee: cname,
            args: avs,
            ty: final_ty,
        });

        // Step 4: Write back each nested `__mir_inout` temp onto the LIVE root path!
        for (sp, tmp_slot, vty, vat, vrn) in nested_wbs {
            let updated = self.fresh_val(vty);
            if let Some(at) = vat {
                self.val_ast_types.insert(updated, at);
            }
            if let Some(rn) = vrn {
                self.val_records.insert(updated, rn);
            }
            self.emit(MirInst::LoadLocal {
                dst: updated,
                name: tmp_slot,
                ty: vty,
                is_last_use_move: false,
                node_id: NodeId::DUMMY,
            });
            self.store_saved_mir_place(&sp, updated)?;
        }
        Some(d)
    }

    pub(crate) fn emit_int_range_check_cond(
        &mut self,
        v: MirVal,
        src_ty: MirType,
        slo: i128,
        shi: i128,
        dlo: i128,
        dhi: i128,
    ) -> MirVal {
        let is_unsigned_src = matches!(
            src_ty,
            MirType::UInt8 | MirType::UInt16 | MirType::UInt32 | MirType::UInt64
        );
        let const_ty = if src_ty == MirType::UInt64 {
            MirType::UInt64
        } else {
            MirType::Int
        };
        let mut cond: Option<MirVal> = None;
        if slo < dlo {
            let lo_v = self.fresh_val(const_ty);
            self.emit(MirInst::ConstInt {
                dst: lo_v,
                val: dlo as i64,
            });
            let ge_lo = self.fresh_val(MirType::Bool);
            self.emit(MirInst::BinOp {
                dst: ge_lo,
                op: if is_unsigned_src { "UGe" } else { "Ge" }.into(),
                lhs: v,
                rhs: lo_v,
                ty: MirType::Bool,
                proved_no_overflow: true,
                proved_nonzero_div: false,
            });
            cond = Some(ge_lo);
        }
        if shi > dhi {
            let hi_v = self.fresh_val(const_ty);
            self.emit(MirInst::ConstInt {
                dst: hi_v,
                val: dhi as i64,
            });
            let le_hi = self.fresh_val(MirType::Bool);
            self.emit(MirInst::BinOp {
                dst: le_hi,
                op: if is_unsigned_src { "ULe" } else { "Le" }.into(),
                lhs: v,
                rhs: hi_v,
                ty: MirType::Bool,
                proved_no_overflow: true,
                proved_nonzero_div: false,
            });
            cond = Some(match cond {
                None => le_hi,
                Some(prev) => {
                    let both = self.fresh_val(MirType::Bool);
                    self.emit(MirInst::BinOp {
                        dst: both,
                        op: "And".into(),
                        lhs: prev,
                        rhs: le_hi,
                        ty: MirType::Bool,
                        proved_no_overflow: true,
                        proved_nonzero_div: false,
                    });
                    both
                }
            });
        }
        cond.unwrap_or_else(|| {
            let t = self.fresh_val(MirType::Bool);
            self.emit(MirInst::ConstBool { dst: t, val: true });
            t
        })
    }

    fn const_int_expr_value(e: &Expr) -> Option<i128> {
        match &e.kind {
            ExprKind::Int(n) => Some(*n as i128),
            ExprKind::Unary {
                op: UnOp::Neg,
                expr: inner,
            } => match inner.kind {
                ExprKind::Int(n) if n == i64::MIN => Some(i64::MIN as i128),
                ExprKind::Int(n) => Some(-(n as i128)),
                _ => None,
            },
            _ => None,
        }
    }

    #[inline(never)]
    pub(crate) fn lower_cast_expr(&mut self, cast_id: NodeId, inner: &Expr, ty: &TypeExpr) -> Option<MirVal> {
        let v = self.lower_expr(inner, None)?;
        let src_ty = self.val_ty(v);
        let resolved_dst_ty = self.resolve_alias_ast(ty);
        let dst_name = resolved_dst_ty.display_name();
        let src_ast_resolved = self
            .val_ast_types
            .get(&v)
            .map(|t| self.resolve_alias_ast(t));
        let src_ast_name = src_ast_resolved.as_ref().map(|t| t.display_name());
        if cast_id.is_valid()
            && let Some(conv) = self.hints.cast_conversions.get(&cast_id).cloned()
        {
            if conv.trait_name == "From" {
                let target_fn = if !conv.resolved_sym.is_empty()
                    && self.fn_ret_types.contains_key(&conv.resolved_sym)
                {
                    Some(conv.resolved_sym)
                } else {
                    self.from_impls
                        .get(&(conv.dst_ty.display_name(), conv.src_ty.display_name()))
                        .cloned()
                };
                if let Some(ffn) = target_fn {
                    let ret_ty = self.fn_ret_types.get(&ffn).copied().unwrap_or(MirType::Any);
                    let d = self.fresh_val(ret_ty);
                    if let Some(rn) = self.fn_ret_records.get(&ffn).cloned() {
                        self.val_records.insert(d, rn);
                    }
                    if let Some(at) = self.fn_ret_ast.get(&ffn).cloned() {
                        self.record_val_ast_type(d, at);
                    } else {
                        self.record_val_ast_type(d, ty.clone());
                    }
                    let final_ty = self.val_ty(d);
                    self.emit(MirInst::Call {
                        dst: d,
                        callee: ffn,
                        args: vec![v],
                        ty: final_ty,
                    });
                    return Some(d);
                }
            } else if conv.trait_name == "Distinct" {
                let dst_mty = resolve_mir_type(&resolved_dst_ty, self.aliases);
                if src_ty == dst_mty {
                    self.val_ast_types.insert(v, ty.clone());
                    return Some(v);
                }
            }
        }
        let dst_raw_name = ty.display_name();
        let src_raw_name = self
            .val_ast_types
            .get(&v)
            .map(|t| t.display_name())
            .or_else(|| src_ast_name.clone());
        let src_is_prim = src_ast_name
            .as_deref()
            .is_some_and(|n| taut_syntax::layout::ScalarKind::from_name(n).is_some() || n == "Bool");
        let dst_is_prim = taut_syntax::layout::ScalarKind::from_name(&dst_name).is_some() || dst_name == "Bool";
        if !(src_is_prim && dst_is_prim)
            && let Some(ref srn) = src_raw_name
            && srn != &dst_raw_name
            && let Some(ffn) = self.from_impls.get(&(dst_raw_name.clone(), srn.clone())).cloned()
        {
            let ret_ty = self.fn_ret_types.get(&ffn).copied().unwrap_or(MirType::Any);
            let d = self.fresh_val(ret_ty);
            if let Some(rn) = self.fn_ret_records.get(&ffn).cloned() {
                self.val_records.insert(d, rn);
            }
            if let Some(at) = self.fn_ret_ast.get(&ffn).cloned() {
                self.record_val_ast_type(d, at);
            } else {
                self.record_val_ast_type(d, ty.clone());
            }
            let final_ty = self.val_ty(d);
            self.emit(MirInst::Call {
                dst: d,
                callee: ffn,
                args: vec![v],
                ty: final_ty,
            });
            return Some(d);
        }
        // IEEE-754 Float16 / BFloat16 widening casts to Float64 / Float32 must run regardless of
        // whether `resolve_mir_type(Float16)` mapped the MIR scalar slot to `Int`, `Float`, or `Any`.
        if matches!(src_ast_name.as_deref(), Some("Float16" | "BFloat16"))
            && matches!(dst_name.as_str(), "Float" | "Float64" | "Float32")
        {
            let callee = if src_ast_name.as_deref() == Some("Float16") {
                "__mir_f16_to_f64"
            } else {
                "__mir_bf16_to_f64"
            };
            let f64_v = self.fresh_val(MirType::Float);
            self.emit(MirInst::Call {
                dst: f64_v,
                callee: callee.into(),
                args: vec![v],
                ty: MirType::Float,
            });
            if dst_name == "Float32" {
                let d = self.fresh_val(MirType::Float32);
                self.val_ast_types.insert(d, resolved_dst_ty);
                self.emit(MirInst::Call {
                    dst: d,
                    callee: "float_to_f32".into(),
                    args: vec![f64_v],
                    ty: MirType::Float32,
                });
                return Some(d);
            }
            self.val_ast_types.insert(f64_v, resolved_dst_ty);
            return Some(f64_v);
        }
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
                // Unified D-08 checked narrowing / sign-changing integer casts:
                // elided when statically proved in-range (`infallible_casts`), wrapped inside
                // `wrapping { ... }`, otherwise runtime range check trapping deterministically.
                let src_is_non_int_ast = matches!(
                    src_ast_resolved.as_ref(),
                    Some(TypeExpr::Named { name, .. })
                        if taut_syntax::layout::ScalarKind::from_name(name)
                            .is_none_or(|k| !k.is_int())
                            && name != "Any"
                );
                if !src_is_non_int_ast && !self.hints.unchecked_overflow {
                    let (src_bits, src_signed) = src_ty.int_spec().unwrap_or((64, true));
                    let (slo, shi) = int_spec_bounds(src_bits, src_signed);
                    let (dlo, dhi) = int_spec_bounds(bits, signed);
                    let is_narrow_or_sign = slo < dlo || shi > dhi;
                    let is_wrapping =
                        self.in_wrapping || self.hints.wrapping_arith_nodes.contains(&cast_id);
                    let is_u64_high_lit = bits == 64
                        && !signed
                        && matches!(
                            inner.kind,
                            ExprKind::Int(n)
                                if n < 0
                                    && inner.span.start < inner.span.end
                                    && inner.span.end == ty.span().start
                        );
                    let is_proved_infallible = is_u64_high_lit
                        || self
                            .hints
                            .infallible_casts
                            .contains_for(cast_id, Some(&self.fn_name))
                        || Self::const_int_expr_value(inner)
                            .is_some_and(|c| c >= dlo && c <= dhi);
                    if is_narrow_or_sign && !is_wrapping && !is_proved_infallible {
                        let in_range =
                            self.emit_int_range_check_cond(v, src_ty, slo, shi, dlo, dhi);
                        let ok_bb = self.new_block("cast_ok");
                        let trap_bb = self.new_block("cast_trap");
                        self.set_term(MirTerminator::Branch {
                            cond: in_range,
                            then_bb: ok_bb,
                            then_args: Vec::new(),
                            else_bb: trap_bb,
                            else_args: Vec::new(),
                        });
                        self.switch_to(trap_bb);
                        self.emit(MirInst::Trap {
                            reason: format!(
                                "integer overflow: cast out of range for `{}`",
                                ty.display_name()
                            ),
                        });
                        self.set_term(MirTerminator::Unreachable);
                        self.switch_to(ok_bb);
                    }
                }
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
                    proved_nonzero_div: false,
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
                    proved_nonzero_div: false,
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
                    proved_nonzero_div: false,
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
        if matches!(dst_name.as_str(), "CPtr" | "CCharPtr" | "RawPtr" | "CStr")
            || dst_name.starts_with("Ptr[")
            || dst_name.starts_with("MutPtr[")
        {
            return Some(v);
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
                proved_nonzero_div: false,
            });
            return Some(d);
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
                    proved_nonzero_div: false,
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
            let pointee_ast = self
                .val_ast_types
                .get(&v)
                .cloned()
                .map(|t| match t {
                    TypeExpr::Array { elem, .. } => *elem,
                    other => other,
                });
            if let Some(elem_ast) = pointee_ast {
                self.record_val_ast_type(
                    d,
                    TypeExpr::Named {
                        name: if is_mut { "MutPtr" } else { "Ptr" }.into(),
                        version: None,
                        args: vec![elem_ast],
                        span: Span::default(),
                    },
                );
            }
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
            let pointee_ty = self
                .val_ast_types
                .get(&pv)
                .cloned()
                .and_then(|pat| self.extract_pointee_ty(&pat));
            if let Some(elem_ty) = pointee_ty.clone()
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
            if let Some(elem_ty) = pointee_ty {
                self.record_val_ast_type(d, elem_ty);
            }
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
