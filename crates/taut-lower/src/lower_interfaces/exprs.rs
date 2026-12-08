use super::*;

impl LowerCtx {
    pub(super) fn bool_or_int_to_backing(
        lv: Expr,
        is_bool: bool,
        bty: &TypeExpr,
        sp: Span,
    ) -> Expr {
        if is_bool {
            Expr {
                kind: ExprKind::If {
                    cond: Box::new(lv),
                    then_block: Block {
                        stmts: Vec::new(),
                        tail: Some(Box::new(Expr {
                            kind: ExprKind::Cast {
                                expr: Box::new(Expr {
                                    kind: ExprKind::Int(1),
                                    span: sp,
                                 id: Default::default() }),
                                ty: bty.clone(),
                            },
                            span: sp,
                         id: Default::default() })),
                        span: sp,
                    },
                    else_branch: Some(Box::new(Expr {
                        kind: ExprKind::Cast {
                            expr: Box::new(Expr {
                                kind: ExprKind::Int(0),
                                span: sp,
                             id: Default::default() }),
                            ty: bty.clone(),
                        },
                        span: sp,
                     id: Default::default() })),
                },
                span: sp,
             id: Default::default() }
        } else {
            Expr {
                kind: ExprKind::Cast {
                    expr: Box::new(lv),
                    ty: bty.clone(),
                },
                span: sp,
             id: Default::default() }
        }
    }

    pub(super) fn extract_bitfield_value(
        word_expr: Expr,
        bit_offset: u32,
        mask: u64,
        word_ty: &TypeExpr,
        is_bool: bool,
        field_ty: Option<&TypeExpr>,
        sp: Span,
    ) -> Expr {
        let shifted = if bit_offset == 0 {
            word_expr
        } else {
            Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Shr,
                    left: Box::new(word_expr),
                    right: Box::new(Expr {
                        kind: ExprKind::Int(bit_offset as i64),
                        span: sp,
                     id: Default::default() }),
                },
                span: sp,
             id: Default::default() }
        };
        let extracted = Expr {
            kind: ExprKind::Binary {
                op: BinOp::BitAnd,
                left: Box::new(shifted),
                right: Box::new(Expr {
                    kind: ExprKind::Cast {
                        expr: Box::new(Expr {
                            kind: ExprKind::Int(mask as i64),
                            span: sp,
                         id: Default::default() }),
                        ty: word_ty.clone(),
                    },
                    span: sp,
                 id: Default::default() }),
            },
            span: sp,
         id: Default::default() };
        if is_bool {
            Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Ne,
                    left: Box::new(extracted),
                    right: Box::new(Expr {
                        kind: ExprKind::Cast {
                            expr: Box::new(Expr {
                                kind: ExprKind::Int(0),
                                span: sp,
                             id: Default::default() }),
                            ty: word_ty.clone(),
                        },
                        span: sp,
                     id: Default::default() }),
                },
                span: sp,
             id: Default::default() }
        } else if let Some(fty) = field_ty {
            if fty.display_name() != word_ty.display_name() {
                Expr {
                    kind: ExprKind::Cast {
                        expr: Box::new(extracted),
                        ty: fty.clone(),
                    },
                    span: sp,
                 id: Default::default() }
            } else {
                extracted
            }
        } else {
            extracted
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn try_lower_bitfield_record_lit(
        &mut self,
        name: &str,
        version: &Option<String>,
        fields: &[(String, Expr)],
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        sp: Span,
    ) -> Option<Expr> {
        if let Some(bl) = self.bitfields.get(name).cloned() {
            let bf_decl = self.bitfield_decls.get(name).cloned();
            let bty = named_ty(bl.backing.canonical_name());
            let provided_map: BTreeMap<&str, &Expr> =
                fields.iter().map(|(k, v)| (k.as_str(), v)).collect();
            let mut acc = Expr {
                kind: ExprKind::Cast {
                    expr: Box::new(Expr {
                        kind: ExprKind::Int(0),
                        span: sp,
                     id: Default::default() }),
                    ty: bty.clone(),
                },
                span: sp,
             id: Default::default() };
            for fl in &bl.fields {
                let bfd = bf_decl
                    .as_ref()
                    .and_then(|d| d.fields.iter().find(|f| f.name == fl.name));
                let Some(fval) = provided_map
                    .get(fl.name.as_str())
                    .copied()
                    .or_else(|| bfd.and_then(|f| f.default.as_ref()))
                else {
                    continue;
                };
                let exp_ty = bfd.and_then(|f| f.ty.as_ref()).unwrap_or(&bty);
                let lv = self.lower_expr(fval, var_types, ret_ty, Some(exp_ty));
                let as_b = Self::bool_or_int_to_backing(lv, fl.is_bool, &bty, sp);
                let masked = Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::BitAnd,
                        left: Box::new(as_b),
                        right: Box::new(Expr {
                            kind: ExprKind::Cast {
                                expr: Box::new(Expr {
                                    kind: ExprKind::Int(fl.mask as i64),
                                    span: sp,
                                 id: Default::default() }),
                                ty: bty.clone(),
                            },
                            span: sp,
                         id: Default::default() }),
                    },
                    span: sp,
                 id: Default::default() };
                let shifted = if fl.bit_offset == 0 {
                    masked
                } else {
                    Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Shl,
                            left: Box::new(masked),
                            right: Box::new(Expr {
                                kind: ExprKind::Int(fl.bit_offset as i64),
                                span: sp,
                             id: Default::default() }),
                        },
                        span: sp,
                     id: Default::default() }
                };
                acc = Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::BitOr,
                        left: Box::new(acc),
                        right: Box::new(shifted),
                    },
                    span: sp,
                 id: Default::default() };
            }
            return Some(acc);
        }
        if let (Some(plan), Some(rec)) = (
            self.mixed_bitfields.get(name).cloned(),
            self.records.get(name).cloned(),
        ) {
            let provided_map: BTreeMap<&str, &Expr> =
                fields.iter().map(|(k, v)| (k.as_str(), v)).collect();
            let mut emitted_words = BTreeSet::new();
            let mut new_fields: Vec<(String, Expr)> = Vec::new();
            for f in &rec.fields {
                if f.is_ghost {
                    continue;
                }
                if f.bit_width.is_some() {
                    if let Some(first_slot) = plan.slots.iter().find(|s| s.field_name == f.name) {
                        if emitted_words.insert(first_slot.storage_field.clone()) {
                            let wty = named_ty(first_slot.storage_ty.canonical_name());
                            let mut acc = Expr {
                                kind: ExprKind::Cast {
                                    expr: Box::new(Expr {
                                        kind: ExprKind::Int(0),
                                        span: sp,
                                     id: Default::default() }),
                                    ty: wty.clone(),
                                },
                                span: sp,
                             id: Default::default() };
                            for slot in plan
                                .slots
                                .iter()
                                .filter(|s| s.storage_field == first_slot.storage_field)
                            {
                                let rf = rec.fields.iter().find(|rf| rf.name == slot.field_name);
                                let Some(fval) = provided_map
                                    .get(slot.field_name.as_str())
                                    .copied()
                                    .or_else(|| rf.and_then(|d| d.default.as_ref()))
                                else {
                                    continue;
                                };
                                let lv =
                                    self.lower_expr(fval, var_types, ret_ty, Some(&slot.field_ty));
                                let as_w =
                                    Self::bool_or_int_to_backing(lv, slot.is_bool, &wty, sp);
                                let masked = Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::BitAnd,
                                        left: Box::new(as_w),
                                        right: Box::new(Expr {
                                            kind: ExprKind::Cast {
                                                expr: Box::new(Expr {
                                                    kind: ExprKind::Int(slot.mask as i64),
                                                    span: sp,
                                                 id: Default::default() }),
                                                ty: wty.clone(),
                                            },
                                            span: sp,
                                         id: Default::default() }),
                                    },
                                    span: sp,
                                 id: Default::default() };
                                let shifted = if slot.bit_offset == 0 {
                                    masked
                                } else {
                                    Expr {
                                        kind: ExprKind::Binary {
                                            op: BinOp::Shl,
                                            left: Box::new(masked),
                                            right: Box::new(Expr {
                                                kind: ExprKind::Int(slot.bit_offset as i64),
                                                span: sp,
                                             id: Default::default() }),
                                        },
                                        span: sp,
                                     id: Default::default() }
                                };
                                acc = Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::BitOr,
                                        left: Box::new(acc),
                                        right: Box::new(shifted),
                                    },
                                    span: sp,
                                 id: Default::default() };
                            }
                            new_fields.push((first_slot.storage_field.clone(), acc));
                        }
                    }
                } else if let Some(fval) = provided_map
                    .get(f.name.as_str())
                    .copied()
                    .or(f.default.as_ref())
                {
                    let mut lv = self.lower_expr(fval, var_types, ret_ty, Some(&f.ty));
                    let aty = self.infer_expr_ty(&lv, var_types);
                    lv = self.maybe_box_dyn(lv, &f.ty, &aty);
                    new_fields.push((f.name.clone(), lv));
                }
            }
            return Some(Expr {
                kind: ExprKind::RecordLit {
                    name: name.to_string(),
                    version: version.clone(),
                    fields: new_fields,
                },
                span: sp,
             id: Default::default() });
        }
        None
    }

    pub(super) fn lower_expr(
        &mut self,
        expr: &Expr,
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        expected_ty: Option<&TypeExpr>,
    ) -> Expr {
        let sp = expr.span;
        let kind = match &expr.kind {
            ExprKind::Float(x) => {
                if let Some(exp) = expected_ty {
                    if matches!(self.resolve_alias(exp), TypeExpr::Named { ref name, .. } if name == "Float32") {
                        return Expr {
                            kind: ExprKind::Cast {
                                expr: Box::new(Expr {
                                    kind: ExprKind::Float(*x),
                                    span: sp,
                                 id: Default::default() }),
                                ty: named_ty("Float32"),
                            },
                            span: sp,
                         id: Default::default() };
                    }
                }
                ExprKind::Float(*x)
            }
            ExprKind::Ident(s) => {
                if self.boxed_cells.contains_key(s) {
                    return Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("__cell_get".into()),
                                span: sp,
                             id: Default::default() }),
                            args: vec![CallArg {
                                name: None,
                                value: Expr {
                                    kind: ExprKind::Ident(s.clone()),
                                    span: sp,
                                 id: Default::default() },
                            }],
                        },
                        span: sp,
                     id: Default::default() };
                }
                if !var_types.contains_key(s) {
                    if let Some((_, cval)) = self.consts.get(s).cloned() {
                        return self.lower_expr(&cval, var_types, ret_ty, expected_ty);
                    }
                }
                ExprKind::Ident(s.clone())
            }
            ExprKind::Unsafe(b) => {
                let mut lv = var_types.clone();
                ExprKind::Block(self.lower_block(b, &mut lv, expected_ty))
            }
            ExprKind::Cast { expr: inner, ty } => ExprKind::Cast {
                expr: Box::new(self.lower_expr(inner, var_types, ret_ty, None)),
                ty: ty.clone(),
            },
            ExprKind::TryCast { expr: inner, ty } => {
                let src_ty = self.infer_expr_ty(inner, var_types);
                let lv = self.lower_expr(inner, var_types, ret_ty, None);
                if self.is_refinement_cast_infallible(&src_ty, ty, expr.id) {
                    let cast_v = if self.resolve_alias(&src_ty).display_name()
                        != self.resolve_alias(ty).display_name()
                    {
                        Expr {
                            kind: ExprKind::Cast {
                                expr: Box::new(lv),
                                ty: ty.clone(),
                            },
                            span: sp,
                         id: Default::default() }
                    } else {
                        lv
                    };
                    return Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("Ok".into()),
                                span: sp,
                             id: Default::default() }),
                            args: vec![CallArg {
                                name: None,
                                value: cast_v,
                            }],
                        },
                        span: sp,
                     id: Default::default() };
                }
                return self.lower_fallible_refinement_check(
                    lv, &src_ty, ty, var_types, ret_ty, sp,
                );
            }
            ExprKind::ArrayRepeat { value, len } => {
                let exp_elem = match expected_ty.map(|t| self.resolve_alias(t)) {
                    Some(TypeExpr::Array { elem, .. }) => Some(*elem),
                    _ => None,
                };
                ExprKind::ArrayRepeat {
                    value: Box::new(self.lower_expr(value, var_types, ret_ty, exp_elem.as_ref())),
                    len: *len,
                }
            }
            ExprKind::Binary { op: BinOp::Concat, .. } => {
                fn collect_concat_parts<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
                    if let ExprKind::Binary { op: BinOp::Concat, left, right } = &e.kind {
                        collect_concat_parts(left, out);
                        collect_concat_parts(right, out);
                    } else {
                        out.push(e);
                    }
                }
                fn has_early_exit(e: &Expr) -> bool {
                    match &e.kind {
                        ExprKind::Try(_) => true,
                        ExprKind::Binary { left, right, .. } => has_early_exit(left) || has_early_exit(right),
                        ExprKind::Unary { expr, .. } | ExprKind::Cast { expr, .. } | ExprKind::TryCast { expr, .. } | ExprKind::Await(expr) => has_early_exit(expr),
                        ExprKind::Call { callee, args } => has_early_exit(callee) || args.iter().any(|a| has_early_exit(&a.value)),
                        ExprKind::Field { target, .. } | ExprKind::TupleIndex { target, .. } => has_early_exit(target),
                        ExprKind::Index { target, index } => has_early_exit(target) || has_early_exit(index),
                        ExprKind::If { cond, then_block, else_branch } => {
                            has_early_exit(cond)
                                || block_has_early_exit(then_block)
                                || else_branch.as_deref().is_some_and(has_early_exit)
                        }
                        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => block_has_early_exit(b),
                        ExprKind::Match { scrutinee, arms } => {
                            has_early_exit(scrutinee) || arms.iter().any(|a| has_early_exit(&a.body))
                        }
                        _ => false,
                    }
                }
                fn block_has_early_exit(b: &Block) -> bool {
                    b.stmts.iter().any(|s| match s {
                        Stmt::Return { .. } | Stmt::Break { .. } | Stmt::Continue { .. } => true,
                        Stmt::Let { value, .. } | Stmt::LetTuple { value, .. } | Stmt::Assign { value, .. } => has_early_exit(value),
                        Stmt::Expr { expr, .. } | Stmt::Assert { cond: expr, .. } => has_early_exit(expr),
                        Stmt::While { cond, body, .. } => has_early_exit(cond) || block_has_early_exit(body),
                        Stmt::For { iter, step, body, .. } => {
                            has_early_exit(iter)
                                || step.as_deref().is_some_and(has_early_exit)
                                || block_has_early_exit(body)
                        }
                        Stmt::Mutate { body, .. } | Stmt::Phase { body, .. } | Stmt::Defer { body, .. } => block_has_early_exit(body),
                        Stmt::Ghost { .. } => false,
                    }) || b.tail.as_deref().is_some_and(has_early_exit)
                }

                let mut raw_parts = Vec::new();
                collect_concat_parts(expr, &mut raw_parts);
                // Fuse 3+ part string concatenations (including `f"..."` / `f"""..."""`) into ONE `TautBuf`!
                if raw_parts.len() >= 3 && !raw_parts.iter().any(|p| has_early_exit(p)) {
                    return self.lower_concat_buf_fused(raw_parts, sp, var_types, ret_ty);
                }
                let ExprKind::Binary { op, left, right } = &expr.kind else { unreachable!() };
                let ll = self.lower_expr(left, var_types, ret_ty, None);
                let lr = self.lower_expr(right, var_types, ret_ty, None);
                ExprKind::Binary {
                    op: *op,
                    left: Box::new(ll),
                    right: Box::new(lr),
                }
            }
            ExprKind::Binary { op, left, right } => {
                let arith_exp = if matches!(
                    op,
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod
                ) {
                    expected_ty
                } else {
                    None
                };
                let ll0 = self.lower_expr(left, var_types, ret_ty, arith_exp);
                let l_inferred = self.infer_expr_ty(&ll0, var_types);
                let r_exp = if matches!(self.resolve_alias(&l_inferred), TypeExpr::Named { ref name, .. } if name == "Float32") {
                    Some(named_ty("Float32"))
                } else {
                    arith_exp.cloned()
                };
                let lr = self.lower_expr(right, var_types, ret_ty, r_exp.as_ref());
                let r_inferred = self.infer_expr_ty(&lr, var_types);
                let ll = if matches!(left.kind, ExprKind::Float(_))
                    && matches!(self.resolve_alias(&r_inferred), TypeExpr::Named { ref name, .. } if name == "Float32")
                    && !matches!(self.resolve_alias(&l_inferred), TypeExpr::Named { ref name, .. } if name == "Float32")
                {
                    self.lower_expr(left, var_types, ret_ty, Some(&named_ty("Float32")))
                } else {
                    ll0
                };
                // First-class SIMD arithmetic/bitwise operators (+, -, *, /, ^) lower directly to
                // simd_*_binop builtins so LLVM AOT fuses them in vector registers with zero boxing.
                let l_simd_ty = self.resolve_alias(&self.infer_expr_ty(&ll, var_types));
                if let Some(sk) = taut_syntax::layout::SimdKind::from_type_expr(&l_simd_ty) {
                    if let Some((builtin, code)) = sk.binop_builtin(*op) {
                        return Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr {
                                    kind: ExprKind::Ident(builtin.to_string()),
                                    span: sp,
                                 id: Default::default() }),
                                args: vec![
                                    CallArg { name: None, value: ll },
                                    CallArg { name: None, value: lr },
                                    CallArg {
                                        name: None,
                                        value: Expr { kind: ExprKind::Int(code), span: sp , id: Default::default() },
                                    },
                                ],
                            },
                            span: sp,
                         id: Default::default() };
                    }
                }
                if let Some(op_method) = match op {
                    BinOp::Add => Some("add"),
                    BinOp::Sub => Some("sub"),
                    BinOp::Mul => Some("mul"),
                    BinOp::Div => Some("div"),
                    BinOp::MatMul => Some("matmul"),
                    _ => None,
                } {
                    if let Some(call_expr) = self.lower_user_op(op_method, ll.clone(), Some(lr.clone()), var_types, sp) {
                        return call_expr;
                    }
                }
                if matches!(op, BinOp::Eq | BinOp::Ne) {
                    let lty = self.infer_expr_ty(&ll, var_types);
                    let lbase = self.resolve_alias(&lty);
                    if let TypeExpr::Named { name, args: rargs, .. } = &lbase {
                        let is_prim = ScalarKind::from_name(name).is_some()
                            || self.bitfields.contains_key(name)
                            || matches!(
                                name.as_str(),
                                "Bool" | "Text" | "Any" | "Ptr" | "MutPtr" | "CStr"
                            );
                        if !is_prim {
                            let lookup_name = if let TypeExpr::Named { name: orig, .. } = &lty {
                                if self.has_concrete_method(orig, "eq") {
                                    orig.clone()
                                } else {
                                    name.clone()
                                }
                            } else {
                                name.clone()
                            };
                            let eq_rhs = vec![CallArg { name: None, value: lr.clone() }];
                            if let Some(mname) = self.resolve_concrete_method(
                                &lookup_name,
                                "eq",
                                true,
                                &[],
                                &eq_rhs,
                                var_types,
                            ) {
                                let full_args = vec![
                                    CallArg { name: None, value: ll },
                                    CallArg { name: None, value: lr },
                                ];
                                let final_fn = if let Some(tmpl) = self.generic_templates.get(&mname).cloned() {
                                    let mut subst = BTreeMap::new();
                                    for (tp, ra) in tmpl.type_params.iter().zip(rargs.iter()) {
                                        if ra.display_name() != "Any" {
                                            subst.insert(tp.clone(), ra.clone());
                                        }
                                    }
                                    let inferred = self.infer_generic_subst(&tmpl, &[], &full_args, var_types);
                                    for (k, v) in inferred {
                                        subst.entry(k).or_insert(v);
                                    }
                                    self.ensure_monomorphized(&mname, &subst).unwrap_or(mname)
                                } else {
                                    mname
                                };
                                let call_expr = Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Ident(final_fn),
                                            span: sp,
                                         id: Default::default() }),
                                        args: full_args,
                                    },
                                    span: sp,
                                 id: Default::default() };
                                return if *op == BinOp::Ne {
                                    Expr {
                                        kind: ExprKind::Unary {
                                            op: UnOp::Not,
                                            expr: Box::new(call_expr),
                                        },
                                        span: sp,
                                     id: Default::default() }
                                } else {
                                    call_expr
                                };
                            }
                        }
                    }
                    if let Some(eq_expr) =
                        self.build_structural_eq(ll.clone(), lr.clone(), &lbase, var_types, sp)
                    {
                        return if *op == BinOp::Ne {
                            Expr {
                                kind: ExprKind::Unary {
                                    op: UnOp::Not,
                                    expr: Box::new(eq_expr),
                                },
                                span: sp,
                             id: Default::default() }
                        } else {
                            eq_expr
                        };
                    }
                }
                ExprKind::Binary {
                    op: *op,
                    left: Box::new(ll),
                    right: Box::new(lr),
                }
            }
            ExprKind::Unary { op, expr: inner } => {
                let inner_exp = if matches!(op, UnOp::Neg | UnOp::BitNot) {
                    expected_ty
                } else {
                    None
                };
                let li = self.lower_expr(inner, var_types, ret_ty, inner_exp);
                if matches!(op, UnOp::Neg) {
                    if let Some(call_expr) = self.lower_user_op("neg", li.clone(), None, var_types, sp) {
                        return call_expr;
                    }
                }
                ExprKind::Unary {
                    op: *op,
                    expr: Box::new(li),
                }
            }
            ExprKind::Field { target, field } => {
                let lt = self.lower_expr(target, var_types, ret_ty, None);
                let tty = self.resolve_alias(&self.infer_expr_ty(&lt, var_types));
                if let TypeExpr::Named { name: bname, .. } = &tty {
                    if let Some(bl) = self.bitfields.get(bname).cloned() {
                        if let Some(fl) = bl.fields.iter().find(|f| f.name == *field) {
                            let bty = named_ty(bl.backing.canonical_name());
                            let field_ty = self
                                .bitfield_decls
                                .get(bname)
                                .and_then(|d| d.fields.iter().find(|f| f.name == *field))
                                .and_then(|f| f.ty.clone());
                            return Self::extract_bitfield_value(
                                lt,
                                fl.bit_offset,
                                fl.mask,
                                &bty,
                                fl.is_bool,
                                field_ty.as_ref(),
                                sp,
                            );
                        }
                    }
                    if let Some(plan) = self.mixed_bitfields.get(bname).cloned() {
                        if let Some(slot) = plan.slots.iter().find(|s| s.field_name == *field) {
                            let wty = named_ty(slot.storage_ty.canonical_name());
                            let word_expr = Expr {
                                kind: ExprKind::Field {
                                    target: Box::new(lt),
                                    field: slot.storage_field.clone(),
                                },
                                span: sp,
                             id: Default::default() };
                            return Self::extract_bitfield_value(
                                word_expr,
                                slot.bit_offset,
                                slot.mask,
                                &wty,
                                slot.is_bool,
                                Some(&slot.field_ty),
                                sp,
                            );
                        }
                    }
                }
                ExprKind::Field {
                    target: Box::new(lt),
                    field: field.clone(),
                }
            }
            ExprKind::Index { target, index } => {
                return self.lower_index_or_slice_expr(target, index, var_types, ret_ty, sp, expr.id);
            }
            ExprKind::TupleIndex { target, index } => ExprKind::TupleIndex {
                target: Box::new(self.lower_expr(target, var_types, ret_ty, None)),
                index: *index,
            },
            ExprKind::Range { start, end } => ExprKind::Tuple(vec![
                self.lower_expr(start, var_types, ret_ty, None),
                self.lower_expr(end, var_types, ret_ty, None),
            ]),
            ExprKind::Try(inner) => {
                let li = self.lower_expr(inner, var_types, ret_ty, None);
                let ity = self.resolve_alias(&self.infer_expr_ty(&li, var_types));
                let is_opt = matches!(&ity, TypeExpr::Named { name, .. } if name == "Option")
                    || (!matches!(&ity, TypeExpr::Named { name, .. } if name == "Result")
                        && ret_ty
                            .map(|t| self.resolve_alias(t))
                            .is_some_and(|t| matches!(t, TypeExpr::Named { name, .. } if name == "Option")));
                let id = self.fresh_id();
                let vname = format!("__try_v_{}", id);
                if is_opt {
                    ExprKind::Match {
                        scrutinee: Box::new(li),
                        arms: vec![
                            MatchArm {
                                patterns: vec![Pattern::Variant {
                                    name: "Some".into(),
                                    binding: Some(vname.clone()),
                                    span: sp,
                                }],
                                guard: None,
                                body: Expr {
                                    kind: ExprKind::Ident(vname),
                                    span: sp,
                                 id: Default::default() },
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant {
                                    name: "None".into(),
                                    binding: None,
                                    span: sp,
                                }],
                                guard: None,
                                body: Expr {
                                    kind: ExprKind::Block(Block {
                                        stmts: vec![Stmt::Return {
                                            value: Some(Expr {
                                                kind: ExprKind::Ident("None".into()),
                                                span: sp,
                                             id: Default::default() }),
                                            span: sp,
                                        }],
                                        tail: None,
                                        span: sp,
                                    }),
                                    span: sp,
                                 id: Default::default() },
                                span: sp,
                            },
                        ],
                    }
                } else {
                    let ename = format!("__try_e_{}", id);
                    let src_err_ty = match &ity {
                        TypeExpr::Named { name, args, .. } if name == "Result" && args.len() >= 2 => {
                            Some(self.resolve_alias(&args[1]))
                        }
                        _ => None,
                    };
                    let dst_err_ty = ret_ty.and_then(|rt| match self.resolve_alias(rt) {
                        TypeExpr::Named { name, args, .. } if name == "Result" && args.len() >= 2 => {
                            Some(self.resolve_alias(&args[1]))
                        }
                        _ => None,
                    });
                    let err_val_expr = match (src_err_ty, dst_err_ty) {
                        (Some(se), Some(de)) if se.display_name() != de.display_name() => {
                            if let Some(from_fn) = self.lookup_from_impl_fn(&de, &se) {
                                Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Ident(from_fn),
                                            span: sp,
                                         id: Default::default() }),
                                        args: vec![CallArg {
                                            name: None,
                                            value: Expr {
                                                kind: ExprKind::Ident(ename.clone()),
                                                span: sp,
                                             id: Default::default() },
                                        }],
                                    },
                                    span: sp,
                                 id: Default::default() }
                            } else {
                                Expr {
                                    kind: ExprKind::Ident(ename.clone()),
                                    span: sp,
                                 id: Default::default() }
                            }
                        }
                        _ => Expr {
                            kind: ExprKind::Ident(ename.clone()),
                            span: sp,
                         id: Default::default() },
                    };
                    ExprKind::Match {
                        scrutinee: Box::new(li),
                        arms: vec![
                            MatchArm {
                                patterns: vec![Pattern::Variant {
                                    name: "Ok".into(),
                                    binding: Some(vname.clone()),
                                    span: sp,
                                }],
                                guard: None,
                                body: Expr {
                                    kind: ExprKind::Ident(vname),
                                    span: sp,
                                 id: Default::default() },
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant {
                                    name: "Err".into(),
                                    binding: Some(ename),
                                    span: sp,
                                }],
                                guard: None,
                                body: Expr {
                                    kind: ExprKind::Block(Block {
                                        stmts: vec![Stmt::Return {
                                            value: Some(Expr {
                                                kind: ExprKind::Call {
                                                    callee: Box::new(Expr {
                                                        kind: ExprKind::Ident("Err".into()),
                                                        span: sp,
                                                     id: Default::default() }),
                                                    args: vec![CallArg {
                                                        name: None,
                                                        value: err_val_expr,
                                                    }],
                                                },
                                                span: sp,
                                             id: Default::default() }),
                                            span: sp,
                                        }],
                                        tail: None,
                                        span: sp,
                                    }),
                                    span: sp,
                                 id: Default::default() },
                                span: sp,
                            },
                        ],
                    }
                }
            }
            ExprKind::Lambda {
                params,
                ret_ty: lam_ret,
                body,
            } => {
                return self.lower_lambda(params, lam_ret.as_ref(), body, var_types, expected_ty, sp);
            }
            ExprKind::RecordLit {
                name,
                version,
                fields,
            } => {
                // Pure or mixed bitfield literal (extracted `#[inline(never)]` to keep debug stack frames small).
                if let Some(bf_lit) =
                    self.try_lower_bitfield_record_lit(name, version, fields, var_types, ret_ty, sp)
                {
                    return bf_lit;
                }
                let rec_opt = self
                    .records
                    .get(name)
                    .or_else(|| self.generic_records.get(name))
                    .cloned();
                let mut rec_subst = BTreeMap::new();
                if let (Some(rec), Some(TypeExpr::Named { name: en, args: ea, .. })) =
                    (&rec_opt, expected_ty)
                {
                    if en == name && !rec.type_params.is_empty() {
                        for (tp, ta) in rec.type_params.iter().zip(ea.iter()) {
                            rec_subst.insert(tp.clone(), ta.clone());
                        }
                    }
                }
                let union_opt = self.unions.get(name).cloned();
                let new_fields = fields
                    .iter()
                    .filter(|(k, _)| {
                        !rec_opt
                            .as_ref()
                            .is_some_and(|rec| rec.fields.iter().any(|f| f.name == *k && f.is_ghost))
                    })
                    .map(|(k, v)| {
                        let f_expected = rec_opt
                            .as_ref()
                            .and_then(|rec| {
                                rec.fields.iter().find(|f| f.name == *k).map(|fd| {
                                    if rec_subst.is_empty() {
                                        fd.ty.clone()
                                    } else {
                                        subst_type(&fd.ty, &rec_subst)
                                    }
                                })
                            })
                            .or_else(|| {
                                union_opt.as_ref().and_then(|u| {
                                    u.fields.iter().find(|f| f.name == *k).map(|fd| fd.ty.clone())
                                })
                            });
                        let mut lv = self.lower_expr(v, var_types, ret_ty, f_expected.as_ref());
                        if let Some(fty) = &f_expected {
                            let aty = self.infer_expr_ty(&lv, var_types);
                            lv = self.maybe_box_dyn(lv, fty, &aty);
                        }
                        (k.clone(), lv)
                    })
                    .collect();
                ExprKind::RecordLit {
                    name: name.clone(),
                    version: version.clone(),
                    fields: new_fields,
                }
            }
            ExprKind::Tuple(es) => ExprKind::Tuple(
                es.iter()
                    .map(|e| self.lower_expr(e, var_types, ret_ty, None))
                    .collect(),
            ),
            ExprKind::List(es) => ExprKind::List(
                es.iter()
                    .map(|e| self.lower_expr(e, var_types, ret_ty, None))
                    .collect(),
            ),
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                let lc = self.lower_expr(cond, var_types, ret_ty, None);
                let mut tv = var_types.clone();
                let lt = self.lower_block(then_block, &mut tv, expected_ty);
                let le = else_branch
                    .as_ref()
                    .map(|eb| Box::new(self.lower_expr(eb, var_types, ret_ty, expected_ty)));
                ExprKind::If {
                    cond: Box::new(lc),
                    then_block: lt,
                    else_branch: le,
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                let ls = self.lower_expr(scrutinee, var_types, ret_ty, None);
                let st = self.infer_expr_ty(&ls, var_types);
                let mut new_arms = Vec::with_capacity(arms.len());
                for arm in arms {
                    let mut av = var_types.clone();
                    self.bind_arm_vars(&st, arm, &mut av);
                    let lg = arm
                        .guard
                        .as_ref()
                        .map(|g| self.lower_expr(g, &av, ret_ty, None));
                    let lb = self.lower_expr(&arm.body, &av, ret_ty, expected_ty);
                    new_arms.push(MatchArm {
                        patterns: arm.patterns.clone(),
                        guard: lg,
                        body: lb,
                        span: arm.span,
                    });
                }
                ExprKind::Match {
                    scrutinee: Box::new(ls),
                    arms: new_arms,
                }
            }
            ExprKind::Block(b) => {
                let mut lv = var_types.clone();
                ExprKind::Block(self.lower_block(b, &mut lv, expected_ty))
            }
            ExprKind::Loop { label, invariants, body } => {
                let mut lv = var_types.clone();
                ExprKind::Loop {
                    label: label.clone(),
                    invariants: invariants
                        .iter()
                        .map(|e| self.lower_expr(e, var_types, ret_ty, None))
                        .collect(),
                    body: Box::new(self.lower_block(body, &mut lv, ret_ty)),
                }
            }
            ExprKind::Await(inner) => {
                ExprKind::Await(Box::new(self.lower_expr(inner, var_types, ret_ty, None)))
            }
            ExprKind::Call { callee, args } => {
                return self.lower_expr_call(callee, args, var_types, ret_ty, expected_ty, sp, expr.id);
            }
            other => other.clone(),
        };
        Expr { kind, span: sp, id: expr.id }
    }

    #[inline(never)]
    #[allow(clippy::borrowed_box, clippy::ptr_arg)]
    pub(super) fn lower_expr_call(
        &mut self,
        callee: &Box<Expr>,
        args: &Vec<CallArg>,
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        expected_ty: Option<&TypeExpr>,
        sp: Span,
        expr_id: NodeId,
    ) -> Expr {
        let kind = match &callee.kind {
                    // 1. Explicit generic call `decode[Order](raw)` or layout/ptr/chan intrinsics
                    ExprKind::GenericInst { expr: inner, type_args } => {
                        if let ExprKind::Ident(fname) = &inner.kind {
                            if fname == "refine_cast" && type_args.len() == 1 && args.len() == 1 {
                                let dst_ty = &type_args[0];
                                let src_ty = self.infer_expr_ty(&args[0].value, var_types);
                                let lv = self.lower_expr(&args[0].value, var_types, ret_ty, None);
                                if self.is_refinement_cast_infallible(&src_ty, dst_ty, expr_id) {
                                    if self.resolve_alias(&src_ty).display_name()
                                        != self.resolve_alias(dst_ty).display_name()
                                    {
                                        return Expr {
                                            kind: ExprKind::Cast {
                                                expr: Box::new(lv),
                                                ty: dst_ty.clone(),
                                            },
                                            span: sp,
                                         id: Default::default() };
                                    }
                                    return lv;
                                }
                                return self.lower_fallible_refinement_check(
                                    lv, &src_ty, dst_ty, var_types, ret_ty, sp,
                                );
                            }
                            if fname == "size_of" && args.is_empty() {
                                let sz = type_args
                                    .first()
                                    .map(|t| self.layout.size_and_align(t).0 as i64)
                                    .unwrap_or(8);
                                return Expr {
                                    kind: ExprKind::Cast {
                                        expr: Box::new(Expr {
                                            kind: ExprKind::Int(sz),
                                            span: sp,
                                         id: Default::default() }),
                                        ty: named_ty("USize"),
                                    },
                                    span: sp,
                                 id: Default::default() };
                            }
                            if fname == "align_of" && args.is_empty() {
                                let al = type_args
                                    .first()
                                    .map(|t| self.layout.size_and_align(t).1 as i64)
                                    .unwrap_or(8);
                                return Expr {
                                    kind: ExprKind::Cast {
                                        expr: Box::new(Expr {
                                            kind: ExprKind::Int(al),
                                            span: sp,
                                         id: Default::default() }),
                                        ty: named_ty("USize"),
                                    },
                                    span: sp,
                                 id: Default::default() };
                            }
                            if fname == "null_ptr" && args.is_empty() {
                                let target_ty = generic_ty(
                                    "MutPtr",
                                    vec![type_args.first().cloned().unwrap_or_else(|| named_ty("CVoid"))],
                                );
                                return Expr {
                                    kind: ExprKind::Cast {
                                        expr: Box::new(Expr {
                                            kind: ExprKind::Int(0),
                                            span: sp,
                                         id: Default::default() }),
                                        ty: target_ty,
                                    },
                                    span: sp,
                                 id: Default::default() };
                            }
                            if fname == "chan_new" && args.is_empty() {
                                let is_rc = type_args
                                    .first()
                                    .is_some_and(|t| self.type_is_rc(t));
                                return Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Ident("chan_new".into()),
                                            span: callee.span,
                                         id: Default::default() }),
                                        args: vec![CallArg {
                                            name: None,
                                            value: Expr {
                                                kind: ExprKind::Int(if is_rc { 1 } else { 0 }),
                                                span: sp,
                                             id: Default::default() },
                                        }],
                                    },
                                    span: sp,
                                 id: Default::default() };
                            }
                            if fname == "chan_bounded" && args.len() == 1 {
                                let is_rc = type_args
                                    .first()
                                    .is_some_and(|t| self.type_is_rc(t));
                                let lcap = self.lower_expr(&args[0].value, var_types, ret_ty, None);
                                return Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Ident("chan_bounded".into()),
                                            span: callee.span,
                                         id: Default::default() }),
                                        args: vec![
                                            CallArg { name: None, value: lcap },
                                            CallArg {
                                                name: None,
                                                value: Expr {
                                                    kind: ExprKind::Int(if is_rc { 1 } else { 0 }),
                                                    span: sp,
                                                 id: Default::default() },
                                            },
                                        ],
                                    },
                                    span: sp,
                                 id: Default::default() };
                            }
                            let resolved_gen_fn = self
                                .resolve_fn_overload(fname, type_args, args, var_types, inner.span)
                                .unwrap_or_else(|| fname.clone());
                            if let Some(tmpl) = self.generic_templates.get(&resolved_gen_fn).cloned() {
                                let mut subst = BTreeMap::new();
                                for (tp, ta) in tmpl.type_params.iter().zip(type_args.iter()) {
                                    if ta.display_name() != "Any" {
                                        subst.insert(tp.clone(), ta.clone());
                                    }
                                }
                                let mut lowered_args = self.lower_args_for_params(
                                    &tmpl.params,
                                    args,
                                    &tmpl.type_params,
                                    &mut subst,
                                    var_types,
                                    ret_ty,
                                    sp,
                                );
                                if let Some(mono) = self.ensure_monomorphized(&resolved_gen_fn, &subst) {
                                    self.box_call_args(&mono, &mut lowered_args, var_types);
                                    return Expr {
                                        kind: ExprKind::Call {
                                            callee: Box::new(Expr {
                                                kind: ExprKind::Ident(mono),
                                                span: callee.span,
                                             id: Default::default() }),
                                            args: lowered_args,
                                        },
                                        span: sp,
                                     id: Default::default() };
                                }
                            } else if !var_types.contains_key(fname) && self.is_known_type(fname) {
                                if let Some(mname) = self.resolve_concrete_method(
                                    fname, "new", false, type_args, args, var_types,
                                ) {
                                    let (final_fn, mut lowered_args) =
                                        if let Some(tmpl) = self.generic_templates.get(&mname).cloned() {
                                            let mut subst = BTreeMap::new();
                                            for (tp, ta) in tmpl.type_params.iter().zip(type_args.iter()) {
                                                if ta.display_name() != "Any" {
                                                    subst.insert(tp.clone(), ta.clone());
                                                }
                                            }
                                            let largs = self.lower_args_for_params(
                                                &tmpl.params,
                                                args,
                                                &tmpl.type_params,
                                                &mut subst,
                                                var_types,
                                                ret_ty,
                                                sp,
                                            );
                                            if let (Some(rt), Some(exp)) = (&tmpl.ret_ty, expected_ty) {
                                                self.unify_type_params(rt, exp, &tmpl.type_params, &mut subst);
                                            }
                                            (self.ensure_monomorphized(&mname, &subst).unwrap_or(mname), largs)
                                        } else {
                                            let params: Vec<ParamDecl> = self
                                                .fn_sigs
                                                .get(&mname)
                                                .map(|s| s.params.clone())
                                                .unwrap_or_default();
                                            let mut es = BTreeMap::new();
                                            let largs = self.lower_args_for_params(&params, args, &[], &mut es, var_types, ret_ty, sp);
                                            (mname, largs)
                                        };
                                    self.box_call_args(&final_fn, &mut lowered_args, var_types);
                                    return Expr {
                                        kind: ExprKind::Call {
                                            callee: Box::new(Expr {
                                                kind: ExprKind::Ident(final_fn),
                                                span: callee.span,
                                             id: Default::default() }),
                                            args: lowered_args,
                                        },
                                        span: sp,
                                     id: Default::default() };
                                }
                            }
                        } else if let ExprKind::Field { target, field } = &inner.kind {
                            // 1a. Associated generic method `Type.method[T](args)`
                            if let ExprKind::Ident(tname) = &target.kind {
                                if !var_types.contains_key(tname) && self.is_known_type(tname) {
                                    if let Some(mname) = self.resolve_concrete_method(
                                        tname, field, false, type_args, args, var_types,
                                    ) {
                                        let (final_fn, mut lowered_args) =
                                            if let Some(tmpl) = self.generic_templates.get(&mname).cloned() {
                                                let mut subst = BTreeMap::new();
                                                for (tp, ta) in tmpl.type_params.iter().zip(type_args.iter()) {
                                                    if ta.display_name() != "Any" {
                                                        subst.insert(tp.clone(), ta.clone());
                                                    }
                                                }
                                                let largs = self.lower_args_for_params(
                                                    &tmpl.params,
                                                    args,
                                                    &tmpl.type_params,
                                                    &mut subst,
                                                    var_types,
                                                    ret_ty,
                                                    sp,
                                                );
                                                if let (Some(rt), Some(exp)) = (&tmpl.ret_ty, expected_ty) {
                                                    self.unify_type_params(rt, exp, &tmpl.type_params, &mut subst);
                                                }
                                                (self.ensure_monomorphized(&mname, &subst).unwrap_or(mname), largs)
                                            } else {
                                                let params: Vec<ParamDecl> = self
                                                    .fn_sigs
                                                    .get(&mname)
                                                    .map(|s| s.params.clone())
                                                    .unwrap_or_default();
                                                let mut es = BTreeMap::new();
                                                let largs = self.lower_args_for_params(&params, args, &[], &mut es, var_types, ret_ty, sp);
                                                (mname, largs)
                                            };
                                        self.box_call_args(&final_fn, &mut lowered_args, var_types);
                                        return Expr {
                                            kind: ExprKind::Call {
                                                callee: Box::new(Expr {
                                                    kind: ExprKind::Ident(final_fn),
                                                    span: callee.span,
                                                 id: Default::default() }),
                                                args: lowered_args,
                                            },
                                            span: sp,
                                         id: Default::default() };
                                    }
                                    if let Some(bi) = self.lower_builtin_assoc_method(
                                        tname, field, type_args, args, var_types, ret_ty, expected_ty, callee.span, sp,
                                    ) {
                                        return bi;
                                    }
                                }
                            }
                            // 1b. Receiver generic method `ctx.json_body[T](args)`
                            let lowered_target = self.lower_expr(target, var_types, ret_ty, None);
                            let recv_ty = self.infer_expr_ty(target, var_types);
                            let recv_base = self.resolve_alias(&recv_ty);
                            if let TypeExpr::Named { name, args: rargs, .. } = &recv_base {
                                let lookup_name = if let TypeExpr::Named { name: orig, .. } = &recv_ty {
                                    if self.has_concrete_method(orig, field) {
                                        orig.clone()
                                    } else {
                                        name.clone()
                                    }
                                } else {
                                    name.clone()
                                };
                                if let Some(mname) = self.resolve_concrete_method(
                                    &lookup_name,
                                    field,
                                    true,
                                    type_args,
                                    args,
                                    var_types,
                                ) {
                                    let (final_fn, lowered_args) =
                                        if let Some(tmpl) = self.generic_templates.get(&mname).cloned() {
                                            let mut subst = BTreeMap::new();
                                            for (tp, ra) in tmpl.type_params.iter().zip(rargs.iter()) {
                                                if ra.display_name() != "Any" {
                                                    subst.insert(tp.clone(), ra.clone());
                                                }
                                            }
                                            if let Some(self_p) = tmpl.params.first() {
                                                self.unify_type_params(&self_p.ty, &recv_base, &tmpl.type_params, &mut subst);
                                            }
                                            let unbound_tps: Vec<String> = tmpl
                                                .type_params
                                                .iter()
                                                .filter(|tp| !subst.contains_key(*tp))
                                                .cloned()
                                                .collect();
                                            for (tp, ta) in unbound_tps.iter().zip(type_args.iter()) {
                                                if ta.display_name() != "Any" {
                                                    subst.insert(tp.clone(), ta.clone());
                                                }
                                            }
                                            let explicit_params: Vec<ParamDecl> =
                                                tmpl.params.iter().skip(1).cloned().collect();
                                            let largs = self.lower_args_for_params(
                                                &explicit_params,
                                                args,
                                                &tmpl.type_params,
                                                &mut subst,
                                                var_types,
                                                ret_ty,
                                                sp,
                                            );
                                            if let (Some(rt), Some(exp)) = (&tmpl.ret_ty, expected_ty) {
                                                self.unify_type_params(rt, exp, &tmpl.type_params, &mut subst);
                                            }
                                            (self.ensure_monomorphized(&mname, &subst).unwrap_or(mname), largs)
                                        } else {
                                            let explicit_params: Vec<ParamDecl> = self
                                                .fn_sigs
                                                .get(&mname)
                                                .map(|s| s.params.iter().skip(1).cloned().collect())
                                                .unwrap_or_default();
                                            let mut es = BTreeMap::new();
                                            let largs = self.lower_args_for_params(
                                                &explicit_params,
                                                args,
                                                &[],
                                                &mut es,
                                                var_types,
                                                ret_ty,
                                                sp,
                                            );
                                            (mname, largs)
                                        };
                                    let is_inout_self = self
                                        .fn_sigs
                                        .get(&final_fn)
                                        .and_then(|s| s.params.first())
                                        .is_some_and(|p| p.is_inout);
                                    if is_inout_self && Self::place_needs_rmw_for_inout(target) {
                                        return self.lower_place_rmw_method_call(
                                            target,
                                            &final_fn,
                                            lowered_args,
                                            callee.span,
                                            sp,
                                            var_types,
                                            ret_ty,
                                        );
                                    }
                                    let mut full_args = Vec::with_capacity(lowered_args.len() + 1);
                                    full_args.push(CallArg {
                                        name: None,
                                        value: lowered_target,
                                    });
                                    full_args.extend(lowered_args);
                                    self.box_call_args(&final_fn, &mut full_args, var_types);
                                    return Expr {
                                        kind: ExprKind::Call {
                                            callee: Box::new(Expr {
                                                kind: ExprKind::Ident(final_fn),
                                                span: callee.span,
                                             id: Default::default() }),
                                            args: full_args,
                                        },
                                        span: sp,
                                     id: Default::default() };
                                }
                            }
                        }
                        let lowered_args: Vec<CallArg> = args
                            .iter()
                            .map(|a| CallArg {
                                name: a.name.clone(),
                                value: self.lower_expr(&a.value, var_types, ret_ty, None),
                            })
                            .collect();
                        ExprKind::Call {
                            callee: callee.clone(),
                            args: lowered_args,
                        }
                    }
                    // 2. Direct function call OR indirect closure variable call!
                    ExprKind::Ident(fname) => {
                        if fname == "c_fn_ptr" && args.len() == 1 {
                            if let ExprKind::Ident(target) = &args[0].value.kind {
                                self.c_callbacks.insert(target.clone());
                            }
                            return Expr {
                                kind: ExprKind::Call {
                                    callee: callee.clone(),
                                    args: args.clone(),
                                },
                                span: sp,
                             id: Default::default() };
                        }
                        if fname == "offset_of" && args.len() == 2 {
                            let off = if let (ExprKind::Ident(tname), ExprKind::Str(field_name)) =
                                (&args[0].value.kind, &args[1].value.kind)
                            {
                                self.layout.offset_of(tname, field_name).unwrap_or(0) as i64
                            } else {
                                0
                            };
                            return Expr {
                                kind: ExprKind::Cast {
                                    expr: Box::new(Expr {
                                        kind: ExprKind::Int(off),
                                        span: sp,
                                     id: Default::default() }),
                                    ty: named_ty("USize"),
                                },
                                span: sp,
                             id: Default::default() };
                        }
                        if fname == "mutex_new" && args.len() == 1 {
                            let lv = self.lower_expr(&args[0].value, var_types, ret_ty, None);
                            let vty = self.infer_expr_ty(&lv, var_types);
                            let is_rc = if self.type_is_rc(&vty) { 1 } else { 0 };
                            return Expr {
                                kind: ExprKind::Call {
                                    callee: callee.clone(),
                                    args: vec![
                                        CallArg { name: None, value: lv },
                                        CallArg {
                                            name: None,
                                            value: Expr {
                                                kind: ExprKind::Int(is_rc),
                                                span: sp,
                                             id: Default::default() },
                                        },
                                    ],
                                },
                                span: sp,
                             id: Default::default() };
                        }
                        if fname == "chan_new" && args.is_empty() {
                            let is_rc = match expected_ty.map(|t| self.resolve_alias(t)) {
                                Some(TypeExpr::Named { name, args: ca, .. })
                                    if name == "Channel" && !ca.is_empty() =>
                                {
                                    if self.type_is_rc(&ca[0]) { 1 } else { 0 }
                                }
                                _ => 0,
                            };
                            return Expr {
                                kind: ExprKind::Call {
                                    callee: callee.clone(),
                                    args: vec![CallArg {
                                        name: None,
                                        value: Expr {
                                            kind: ExprKind::Int(is_rc),
                                            span: sp,
                                         id: Default::default() },
                                    }],
                                },
                                span: sp,
                             id: Default::default() };
                        }
                        if fname == "chan_bounded" && args.len() == 1 {
                            let is_rc = match expected_ty.map(|t| self.resolve_alias(t)) {
                                Some(TypeExpr::Named { name, args: ca, .. })
                                    if name == "Channel" && !ca.is_empty() =>
                                {
                                    if self.type_is_rc(&ca[0]) { 1 } else { 0 }
                                }
                                _ => 0,
                            };
                            let lcap = self.lower_expr(&args[0].value, var_types, ret_ty, None);
                            return Expr {
                                kind: ExprKind::Call {
                                    callee: callee.clone(),
                                    args: vec![
                                        CallArg { name: None, value: lcap },
                                        CallArg {
                                            name: None,
                                            value: Expr {
                                                kind: ExprKind::Int(is_rc),
                                                span: sp,
                                             id: Default::default() },
                                        },
                                    ],
                                },
                                span: sp,
                             id: Default::default() };
                        }
                        if fname == "ptr_add" && args.len() == 2 {
                            let lp = self.lower_expr(&args[0].value, var_types, ret_ty, None);
                            let ln = self.lower_expr(&args[1].value, var_types, ret_ty, None);
                            let elem_sz = match self.resolve_alias(&self.infer_expr_ty(&lp, var_types)) {
                                TypeExpr::Named { name, args: pa, .. }
                                    if (name == "Ptr" || name == "MutPtr") && !pa.is_empty() =>
                                {
                                    self.layout.size_and_align(&pa[0]).0.max(1) as i64
                                }
                                _ => 1,
                            };
                            return Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr {
                                        kind: ExprKind::Ident("__ptr_add".into()),
                                        span: callee.span,
                                     id: Default::default() }),
                                    args: vec![
                                        CallArg { name: None, value: lp },
                                        CallArg { name: None, value: ln },
                                        CallArg {
                                            name: None,
                                            value: Expr {
                                                kind: ExprKind::Int(elem_sz),
                                                span: sp,
                                             id: Default::default() },
                                        },
                                    ],
                                },
                                span: sp,
                             id: Default::default() };
                        }
                        // 2a. Local variable / parameter of type `fn(...)` -> `__call_closure(fname, args...)`
                        //     OR callable object defining `call(self, ...)` -> `Type__call(fname, args...)`
                        if let Some(vty) = var_types.get(fname).cloned() {
                            if let TypeExpr::Fn { params: fparams, .. } = self.resolve_alias(&vty) {
                                let mut empty_subst = BTreeMap::new();
                                let lowered_args = self.lower_args_two_pass(
                                    args,
                                    &fparams,
                                    &[],
                                    &mut empty_subst,
                                    var_types,
                                    ret_ty,
                                );
                                let mut call_args = Vec::with_capacity(1 + lowered_args.len());
                                call_args.push(CallArg {
                                    name: None,
                                    value: (**callee).clone(),
                                });
                                call_args.extend(lowered_args);
                                return Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Ident("__call_closure".into()),
                                            span: callee.span,
                                         id: Default::default() }),
                                        args: call_args,
                                    },
                                    span: sp,
                                 id: Default::default() };
                            }
                            let lowered_recv = self.lower_expr(callee, var_types, ret_ty, None);
                            if let Some(call_expr) = self.lower_callable_object_call(
                                callee,
                                lowered_recv,
                                &vty,
                                args,
                                var_types,
                                ret_ty,
                                expected_ty,
                                callee.span,
                                sp,
                            ) {
                                return call_expr;
                            }
                        }
                        // 2a2. Built-in variadic polymorphic `print(x, ...)` (only when no visible user/imported `print` exists)
                        if fname == "print"
                            && !args.is_empty()
                            && !self.has_visible_fn_overload("print", callee.span)
                            && !self.extern_fns.contains_key("print")
                            && !var_types.contains_key("print")
                        {
                            let mut print_calls: Vec<Expr> = Vec::with_capacity(args.len());
                            for (ai, arg) in args.iter().enumerate() {
                                let is_last = ai + 1 == args.len();
                                let lowered_arg = self.lower_expr(&arg.value, var_types, ret_ty, None);
                                let mut raw_ty = self.infer_expr_ty(&lowered_arg, var_types);
                                if raw_ty.display_name() == "Any" {
                                    raw_ty = self.infer_expr_ty(&arg.value, var_types);
                                }
                                let base_ty = self.resolve_alias(&raw_ty);
                                let (helper_name, final_arg) = match &base_ty {
                                    TypeExpr::Named { name, .. } => match name.as_str() {
                                        "Bool" => (if is_last { "__print_bool" } else { "__print_bool_part" }, lowered_arg),
                                        "Text" => (if is_last { "__print_text" } else { "__print_text_part" }, lowered_arg),
                                        "Float" | "Float64" => (if is_last { "__print_float" } else { "__print_float_part" }, lowered_arg),
                                        "Float32" | "Float16" | "BFloat16" => (
                                            if is_last { "__print_float" } else { "__print_float_part" },
                                            Expr {
                                                kind: ExprKind::Cast {
                                                    expr: Box::new(lowered_arg),
                                                    ty: named_ty("Float"),
                                                },
                                                span: sp,
                                             id: Default::default() },
                                        ),
                                        "Int" | "Int64" | "ISize" => (if is_last { "__print_int" } else { "__print_int_part" }, lowered_arg),
                                        s if ScalarKind::from_name(s).is_some_and(|k| k.is_int()) => (
                                            if is_last { "__print_int" } else { "__print_int_part" },
                                            Expr {
                                                kind: ExprKind::Cast {
                                                    expr: Box::new(lowered_arg),
                                                    ty: named_ty("Int"),
                                                },
                                                span: sp,
                                             id: Default::default() },
                                        ),
                                        _ => (if is_last { "__print_int" } else { "__print_int_part" }, lowered_arg),
                                    },
                                    _ => (if is_last { "__print_int" } else { "__print_int_part" }, lowered_arg),
                                };
                                print_calls.push(Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Ident(helper_name.into()),
                                            span: callee.span,
                                         id: Default::default() }),
                                        args: vec![CallArg {
                                            name: None,
                                            value: final_arg,
                                        }],
                                    },
                                    span: sp,
                                 id: Default::default() });
                            }
                            if print_calls.len() == 1 {
                                return print_calls.pop().unwrap();
                            }
                            let tail = print_calls.pop().unwrap();
                            let stmts = print_calls
                                .into_iter()
                                .map(|e| Stmt::Expr {
                                    expr: e,
                                    is_discard: false,
                                    span: sp,
                                })
                                .collect();
                            return Expr {
                                kind: ExprKind::Block(Block {
                                    stmts,
                                    tail: Some(Box::new(tail)),
                                    span: sp,
                                }),
                                span: sp,
                             id: Default::default() };
                        }
                        let resolved_fn_name =
                            self.resolve_fn_overload(fname, &[], args, var_types, callee.span);
                        let target_fn_name = resolved_fn_name.as_deref().unwrap_or(fname.as_str());
                        // 2b. Generic function call `apply(x, |v| v + 1)`
                        if let Some(tmpl) = self.generic_templates.get(target_fn_name).cloned() {
                            let mut subst = BTreeMap::new();
                            let mut lowered_args = self.lower_args_for_params(
                                &tmpl.params,
                                args,
                                &tmpl.type_params,
                                &mut subst,
                                var_types,
                                ret_ty,
                                sp,
                            );
                            if let Some(mono) = self.ensure_monomorphized(target_fn_name, &subst) {
                                self.box_call_args(&mono, &mut lowered_args, var_types);
                                return Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Ident(mono),
                                            span: callee.span,
                                         id: Default::default() }),
                                        args: lowered_args,
                                    },
                                    span: sp,
                                 id: Default::default() };
                            }
                        }
                        // 2b2. Record constructor call `Type(args...)` -> `Type.new(args...)`
                        if !var_types.contains_key(fname)
                            && !self.fn_overloads.contains_key(fname)
                            && !self.fn_sigs.contains_key(fname)
                            && !self.extern_fns.contains_key(fname)
                            && !self.enum_variants.contains_key(fname)
                            && self.is_known_type(fname)
                        {
                            if let Some(mname) =
                                self.resolve_concrete_method(fname, "new", false, &[], args, var_types)
                            {
                                let (final_fn, mut lowered_args) =
                                    if let Some(tmpl) = self.generic_templates.get(&mname).cloned() {
                                        let mut subst = BTreeMap::new();
                                        let largs = self.lower_args_for_params(
                                            &tmpl.params,
                                            args,
                                            &tmpl.type_params,
                                            &mut subst,
                                            var_types,
                                            ret_ty,
                                            sp,
                                        );
                                        if let (Some(rt), Some(exp)) = (&tmpl.ret_ty, expected_ty) {
                                            self.unify_type_params(rt, exp, &tmpl.type_params, &mut subst);
                                        }
                                        (self.ensure_monomorphized(&mname, &subst).unwrap_or(mname), largs)
                                    } else {
                                        let params: Vec<ParamDecl> = self
                                            .fn_sigs
                                            .get(&mname)
                                            .map(|s| s.params.clone())
                                            .unwrap_or_default();
                                        let mut es = BTreeMap::new();
                                        let largs = self.lower_args_for_params(&params, args, &[], &mut es, var_types, ret_ty, sp);
                                        (mname, largs)
                                    };
                                self.box_call_args(&final_fn, &mut lowered_args, var_types);
                                return Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Ident(final_fn),
                                            span: callee.span,
                                         id: Default::default() }),
                                        args: lowered_args,
                                    },
                                    span: sp,
                                 id: Default::default() };
                            }
                        }
                        // 2c. Concrete function / extern fn / builtin / enum variant call
                        let mut lowered_args = if let Some(sig) = self.fn_sigs.get(target_fn_name).cloned() {
                            let mut empty_subst = BTreeMap::new();
                            self.lower_args_for_params(
                                &sig.params,
                                args,
                                &[],
                                &mut empty_subst,
                                var_types,
                                ret_ty,
                                sp,
                            )
                        } else {
                            let expected_ptys: Vec<TypeExpr> = if let Some(ef) = self.extern_fns.get(fname) {
                                ef.params.iter().map(|p| p.ty.clone()).collect()
                            } else if fname == "simd_f32x4_new" {
                                vec![named_ty("Float32"); 4]
                            } else if fname == "simd_f32x4_splat" || fname == "f32_to_text" {
                                vec![named_ty("Float32")]
                            } else {
                                Vec::new()
                            };
                            let mut empty_subst = BTreeMap::new();
                            self.lower_args_two_pass(
                                args,
                                &expected_ptys,
                                &[],
                                &mut empty_subst,
                                var_types,
                                ret_ty,
                            )
                        };
                        if fname == "push" && lowered_args.len() == 2 {
                            let lt = self.resolve_alias(&self.infer_expr_ty(&lowered_args[0].value, var_types));
                            if let TypeExpr::Named { name: ln, args: la, .. } = lt {
                                if ln == "List" && la.len() == 1 {
                                    let it = self.infer_expr_ty(&lowered_args[1].value, var_types);
                                    let val = lowered_args[1].value.clone();
                                    lowered_args[1].value = self.maybe_box_dyn(val, &la[0], &it);
                                }
                            }
                        }
                        self.box_call_args(target_fn_name, &mut lowered_args, var_types);
                        let final_callee = if target_fn_name != fname.as_str() {
                            Box::new(Expr {
                                kind: ExprKind::Ident(target_fn_name.to_string()),
                                span: callee.span,
                             id: Default::default() })
                        } else {
                            callee.clone()
                        };
                        ExprKind::Call {
                            callee: final_callee,
                            args: lowered_args,
                        }
                    }
                    // 3. Associated call `Type.method(args)` OR receiver method call `x.method(args)` OR callable field `x.cb(args)`!
                    ExprKind::Field { target, field } => {
                        // Preserve auto-derived `Record.parse(...)` (unless explicit `impl Record::parse` exists)
                        if field == "parse" {
                            if let ExprKind::Ident(rname) = &target.kind {
                                if self.records.contains_key(rname)
                                    && !self.has_concrete_method(rname, "parse")
                                {
                                    let lowered_args: Vec<CallArg> = args
                                        .iter()
                                        .map(|a| CallArg {
                                            name: a.name.clone(),
                                            value: self.lower_expr(&a.value, var_types, ret_ty, None),
                                        })
                                        .collect();
                                    return Expr {
                                        kind: ExprKind::Call {
                                            callee: callee.clone(),
                                            args: lowered_args,
                                        },
                                        span: sp,
                                     id: Default::default() };
                                }
                            }
                        }
                        if let ExprKind::GenericInst { expr: inner, type_args } = &target.kind {
                            if let ExprKind::Ident(tname) = &inner.kind {
                                if !var_types.contains_key(tname) && self.is_known_type(tname) {
                                    if let Some(mname) = self.resolve_concrete_method(
                                        tname, field, false, type_args, args, var_types,
                                    ) {
                                        let (final_fn, mut lowered_args) =
                                            if let Some(tmpl) = self.generic_templates.get(&mname).cloned() {
                                                let mut subst = BTreeMap::new();
                                                for (tp, ta) in tmpl.type_params.iter().zip(type_args.iter()) {
                                                    if ta.display_name() != "Any" {
                                                        subst.insert(tp.clone(), ta.clone());
                                                    }
                                                }
                                                let largs = self.lower_args_for_params(
                                                    &tmpl.params,
                                                    args,
                                                    &tmpl.type_params,
                                                    &mut subst,
                                                    var_types,
                                                    ret_ty,
                                                    sp,
                                                );
                                                if let (Some(rt), Some(exp)) = (&tmpl.ret_ty, expected_ty) {
                                                    self.unify_type_params(rt, exp, &tmpl.type_params, &mut subst);
                                                }
                                                (self.ensure_monomorphized(&mname, &subst).unwrap_or(mname), largs)
                                            } else {
                                                let params: Vec<ParamDecl> = self
                                                    .fn_sigs
                                                    .get(&mname)
                                                    .map(|s| s.params.clone())
                                                    .unwrap_or_default();
                                                let mut es = BTreeMap::new();
                                                let largs = self.lower_args_for_params(&params, args, &[], &mut es, var_types, ret_ty, sp);
                                                (mname, largs)
                                            };
                                        self.box_call_args(&final_fn, &mut lowered_args, var_types);
                                        return Expr {
                                            kind: ExprKind::Call {
                                                callee: Box::new(Expr {
                                                    kind: ExprKind::Ident(final_fn),
                                                    span: callee.span,
                                                 id: Default::default() }),
                                                args: lowered_args,
                                            },
                                            span: sp,
                                         id: Default::default() };
                                    }
                                    if let Some(bi) = self.lower_builtin_assoc_method(
                                        tname, field, type_args, args, var_types, ret_ty, expected_ty, callee.span, sp,
                                    ) {
                                        return bi;
                                    }
                                }
                            }
                        }
                        if let ExprKind::Ident(ename) = &target.kind {
                            if field == "from_raw" && args.len() == 1 {
                                if let Some(bl) = self.bitfields.get(ename).cloned() {
                                    let lv = self.lower_expr(&args[0].value, var_types, ret_ty, None);
                                    return Expr {
                                        kind: ExprKind::Cast {
                                            expr: Box::new(lv),
                                            ty: named_ty(bl.backing.canonical_name()),
                                        },
                                        span: sp,
                                     id: Default::default() };
                                }
                            }
                            if self.enum_variants.contains_key(&format!("{}.{}", ename, field)) {
                                let lowered_args: Vec<CallArg> = args
                                    .iter()
                                    .map(|a| CallArg {
                                        name: a.name.clone(),
                                        value: self.lower_expr(&a.value, var_types, ret_ty, None),
                                    })
                                    .collect();
                                return Expr {
                                    kind: ExprKind::Call {
                                        callee: callee.clone(),
                                        args: lowered_args,
                                    },
                                    span: sp,
                                 id: Default::default() };
                            }
                            if !var_types.contains_key(ename) && self.is_known_type(ename) {
                                if let Some(mname) = self.resolve_concrete_method(
                                    ename, field, false, &[], args, var_types,
                                ) {
                                    let (final_fn, mut lowered_args) =
                                        if let Some(tmpl) = self.generic_templates.get(&mname).cloned() {
                                            let mut subst = BTreeMap::new();
                                            let largs = self.lower_args_for_params(
                                                &tmpl.params,
                                                args,
                                                &tmpl.type_params,
                                                &mut subst,
                                                var_types,
                                                ret_ty,
                                                sp,
                                            );
                                            if let (Some(rt), Some(exp)) = (&tmpl.ret_ty, expected_ty) {
                                                self.unify_type_params(rt, exp, &tmpl.type_params, &mut subst);
                                            }
                                            (self.ensure_monomorphized(&mname, &subst).unwrap_or(mname), largs)
                                        } else {
                                            let params: Vec<ParamDecl> = self
                                                .fn_sigs
                                                .get(&mname)
                                                .map(|s| s.params.clone())
                                                .unwrap_or_default();
                                            let mut es = BTreeMap::new();
                                            let largs = self.lower_args_for_params(&params, args, &[], &mut es, var_types, ret_ty, sp);
                                            (mname, largs)
                                        };
                                    self.box_call_args(&final_fn, &mut lowered_args, var_types);
                                    return Expr {
                                        kind: ExprKind::Call {
                                            callee: Box::new(Expr {
                                                kind: ExprKind::Ident(final_fn),
                                                span: callee.span,
                                             id: Default::default() }),
                                            args: lowered_args,
                                        },
                                        span: sp,
                                     id: Default::default() };
                                }
                                if let Some(bi) = self.lower_builtin_assoc_method(
                                    ename, field, &[], args, var_types, ret_ty, expected_ty, callee.span, sp,
                                ) {
                                    return bi;
                                }
                            }
                        }

                        let lowered_target = self.lower_expr(target, var_types, ret_ty, None);
                        let recv_ty = self.infer_expr_ty(&lowered_target, var_types);
                        let recv_base = self.resolve_alias(&recv_ty);

                        match &recv_base {
                            TypeExpr::Dyn { interface, .. } => {
                                let param_tys = self
                                    .dyn_interfaces
                                    .get(interface)
                                    .and_then(|l| l.methods.iter().find(|m| m.name == *field))
                                    .map(|dm| dm.param_tys.clone())
                                    .unwrap_or_default();
                                let mut es = BTreeMap::new();
                                let mut lowered_args = self.lower_args_two_pass(
                                    args,
                                    &param_tys,
                                    &[],
                                    &mut es,
                                    var_types,
                                    ret_ty,
                                );
                                for (pty, a) in param_tys.iter().zip(lowered_args.iter_mut()) {
                                    let aty = self.infer_expr_ty(&a.value, var_types);
                                    let v = a.value.clone();
                                    a.value = self.maybe_box_dyn(v, pty, &aty);
                                }
                                ExprKind::Call {
                                    callee: Box::new(Expr {
                                        kind: ExprKind::Field {
                                            target: Box::new(lowered_target),
                                            field: field.clone(),
                                        },
                                        span: callee.span,
                                     id: Default::default() }),
                                    args: lowered_args,
                                }
                            }
                            TypeExpr::Named { name, args: rargs, .. } => {
                                if field == "raw" && args.is_empty() {
                                    if let Some(bl) = self.bitfields.get(name).cloned() {
                                        return Expr {
                                            kind: ExprKind::Cast {
                                                expr: Box::new(lowered_target),
                                                ty: named_ty(bl.backing.canonical_name()),
                                            },
                                            span: sp,
                                         id: Default::default() };
                                    }
                                }
                                let lookup_name = if let TypeExpr::Named { name: orig, .. } = &recv_ty {
                                    if self.has_concrete_method(orig, field) {
                                        orig.clone()
                                    } else {
                                        name.clone()
                                    }
                                } else {
                                    name.clone()
                                };
                                if let Some(mname) = self.resolve_concrete_method(
                                    &lookup_name,
                                    field,
                                    true,
                                    &[],
                                    args,
                                    var_types,
                                ) {
                                    let (final_fn, lowered_args) =
                                        if let Some(tmpl) = self.generic_templates.get(&mname).cloned() {
                                            let mut subst = BTreeMap::new();
                                            for (tp, ra) in tmpl.type_params.iter().zip(rargs.iter()) {
                                                if ra.display_name() != "Any" {
                                                    subst.insert(tp.clone(), ra.clone());
                                                }
                                            }
                                            if let Some(self_p) = tmpl.params.first() {
                                                self.unify_type_params(&self_p.ty, &recv_base, &tmpl.type_params, &mut subst);
                                            }
                                            let explicit_params: Vec<ParamDecl> =
                                                tmpl.params.iter().skip(1).cloned().collect();
                                            let largs = self.lower_args_for_params(
                                                &explicit_params,
                                                args,
                                                &tmpl.type_params,
                                                &mut subst,
                                                var_types,
                                                ret_ty,
                                                sp,
                                            );
                                            if let (Some(rt), Some(exp)) = (&tmpl.ret_ty, expected_ty) {
                                                self.unify_type_params(rt, exp, &tmpl.type_params, &mut subst);
                                            }
                                            (self.ensure_monomorphized(&mname, &subst).unwrap_or(mname), largs)
                                        } else {
                                            let explicit_params: Vec<ParamDecl> = self
                                                .fn_sigs
                                                .get(&mname)
                                                .map(|s| s.params.iter().skip(1).cloned().collect())
                                                .unwrap_or_default();
                                            let mut es = BTreeMap::new();
                                            let largs = self.lower_args_for_params(
                                                &explicit_params,
                                                args,
                                                &[],
                                                &mut es,
                                                var_types,
                                                ret_ty,
                                                sp,
                                            );
                                            (mname, largs)
                                        };
                                    let is_inout_self = self
                                        .fn_sigs
                                        .get(&final_fn)
                                        .and_then(|s| s.params.first())
                                        .is_some_and(|p| p.is_inout);
                                    if is_inout_self && Self::place_needs_rmw_for_inout(target) {
                                        return self.lower_place_rmw_method_call(
                                            target,
                                            &final_fn,
                                            lowered_args,
                                            callee.span,
                                            sp,
                                            var_types,
                                            ret_ty,
                                        );
                                    }
                                    let cell_target_var = match &target.kind {
                                        ExprKind::Ident(s) if self.boxed_cells.contains_key(s) => {
                                            if is_inout_self {
                                                Some((s.clone(), self.boxed_cells[s].clone()))
                                            } else {
                                                None
                                            }
                                        }
                                        _ => None,
                                    };
                                    if let Some((cell_var, inner_ty)) = cell_target_var {
                                        let cid = self.fresh_id();
                                        let ctmp = format!("__ctmp_{}", cid);
                                        let mut call_args = Vec::with_capacity(lowered_args.len() + 1);
                                        call_args.push(CallArg {
                                            name: None,
                                            value: Expr {
                                                kind: ExprKind::Ident(ctmp.clone()),
                                                span: sp,
                                             id: Default::default() },
                                        });
                                        call_args.extend(lowered_args);
                                        self.box_call_args(&final_fn, &mut call_args, var_types);
                                        let mcall = Expr {
                                            kind: ExprKind::Call {
                                                callee: Box::new(Expr {
                                                    kind: ExprKind::Ident(final_fn.clone()),
                                                    span: callee.span,
                                                 id: Default::default() }),
                                                args: call_args,
                                            },
                                            span: sp,
                                         id: Default::default() };
                                        let m_ret = self.fn_sigs.get(&final_fn).and_then(|s| s.ret_ty.clone());
                                        let set_stmt = Stmt::Expr {
                                            expr: Expr {
                                                kind: ExprKind::Call {
                                                    callee: Box::new(Expr {
                                                        kind: ExprKind::Ident("__cell_set".into()),
                                                        span: sp,
                                                     id: Default::default() }),
                                                    args: vec![
                                                        CallArg {
                                                            name: None,
                                                            value: Expr {
                                                                kind: ExprKind::Ident(cell_var),
                                                                span: sp,
                                                             id: Default::default() },
                                                        },
                                                        CallArg {
                                                            name: None,
                                                            value: Expr {
                                                                kind: ExprKind::Ident(ctmp.clone()),
                                                                span: sp,
                                                             id: Default::default() },
                                                        },
                                                    ],
                                                },
                                                span: sp,
                                             id: Default::default() },
                                            is_discard: false,
                                            span: sp,
                                        };
                                        let mut bstmts = vec![Stmt::Let {
                                            name: ctmp,
                                            ty: Some(inner_ty),
                                            value: lowered_target,
                                            is_mut: true,
                                            span: sp,
                                        }];
                                        let btail = if let Some(rt) = m_ret {
                                            let cres = format!("__cres_{}", cid);
                                            bstmts.push(Stmt::Let {
                                                name: cres.clone(),
                                                ty: Some(rt),
                                                value: mcall,
                                                is_mut: false,
                                                span: sp,
                                            });
                                            bstmts.push(set_stmt);
                                            Some(Box::new(Expr {
                                                kind: ExprKind::Ident(cres),
                                                span: sp,
                                             id: Default::default() }))
                                        } else {
                                            bstmts.push(Stmt::Expr {
                                                expr: mcall,
                                                is_discard: false,
                                                span: sp,
                                            });
                                            bstmts.push(set_stmt);
                                            None
                                        };
                                        ExprKind::Block(Block {
                                            stmts: bstmts,
                                            tail: btail,
                                            span: sp,
                                        })
                                    } else {
                                        let mut full_args = Vec::with_capacity(lowered_args.len() + 1);
                                        full_args.push(CallArg {
                                            name: None,
                                            value: lowered_target,
                                        });
                                        full_args.extend(lowered_args);
                                        self.box_call_args(&final_fn, &mut full_args, var_types);
                                        ExprKind::Call {
                                            callee: Box::new(Expr {
                                                kind: ExprKind::Ident(final_fn),
                                                span: callee.span,
                                             id: Default::default() }),
                                            args: full_args,
                                        }
                                    }
                                } else if let Some(bi_expr) = self.lower_builtin_container_method(
                                    &name,
                                    &rargs,
                                    field,
                                    target,
                                    lowered_target.clone(),
                                    args,
                                    var_types,
                                    ret_ty,
                                    expected_ty,
                                    callee.span,
                                    sp,
                                ) {
                                    return bi_expr;
                                } else if field == "display" && args.is_empty() {
                                    if let Some(disp) = self.build_structural_display(
                                        lowered_target.clone(),
                                        &recv_ty,
                                        var_types,
                                        sp,
                                    ) {
                                        return disp;
                                    }
                                    let field_expr = Expr {
                                        kind: ExprKind::Field {
                                            target: Box::new(lowered_target),
                                            field: field.clone(),
                                        },
                                        span: callee.span,
                                     id: Default::default() };
                                    ExprKind::Call {
                                        callee: Box::new(field_expr),
                                        args: Vec::new(),
                                    }
                                } else if field == "hash" && args.is_empty() {
                                    if let Some(h) = self.build_structural_hash(
                                        lowered_target.clone(),
                                        &recv_ty,
                                        var_types,
                                        sp,
                                    ) {
                                        return h;
                                    }
                                    let field_expr = Expr {
                                        kind: ExprKind::Field {
                                            target: Box::new(lowered_target),
                                            field: field.clone(),
                                        },
                                        span: callee.span,
                                     id: Default::default() };
                                    ExprKind::Call {
                                        callee: Box::new(field_expr),
                                        args: Vec::new(),
                                    }
                                } else if field == "eq" && args.len() == 1 {
                                    let arg0 = self.lower_expr(&args[0].value, var_types, ret_ty, None);
                                    return self.lower_elem_eq(lowered_target, arg0, &recv_ty, var_types, sp);
                                } else if field == "into" && args.is_empty() {
                                    let from_fn_opt = expected_ty
                                        .filter(|e| e.display_name() != "Any")
                                        .and_then(|exp| self.lookup_from_impl_fn(exp, &recv_ty))
                                        .or_else(|| {
                                            self.unique_from_impl_target(&recv_ty).map(|(_, f)| f)
                                        });
                                    if let Some(from_fn) = from_fn_opt {
                                        return Expr {
                                            kind: ExprKind::Call {
                                                callee: Box::new(Expr {
                                                    kind: ExprKind::Ident(from_fn),
                                                    span: callee.span,
                                                 id: Default::default() }),
                                                args: vec![CallArg {
                                                    name: None,
                                                    value: lowered_target,
                                                }],
                                            },
                                            span: sp,
                                         id: Default::default() };
                                    }
                                    return lowered_target;
                                } else {
                                    // Callable record field `obj.callback(args)` -> `__call_closure(obj.callback, args...)`
                                    // OR callable record-object field `self.head(args)` -> `LinearLayer__call(self.head, args...)`
                                    let field_expr = Expr {
                                        kind: ExprKind::Field {
                                            target: Box::new(lowered_target),
                                            field: field.clone(),
                                        },
                                        span: callee.span,
                                     id: Default::default() };
                                    let field_ty = self.infer_expr_ty(&field_expr, var_types);
                                    if let TypeExpr::Fn { params: fparams, .. } =
                                        self.resolve_alias(&field_ty)
                                    {
                                        let mut es = BTreeMap::new();
                                        let lowered_args = self.lower_args_two_pass(
                                            args,
                                            &fparams,
                                            &[],
                                            &mut es,
                                            var_types,
                                            ret_ty,
                                        );
                                        let mut call_args = Vec::with_capacity(1 + lowered_args.len());
                                        call_args.push(CallArg { name: None, value: field_expr });
                                        call_args.extend(lowered_args);
                                        ExprKind::Call {
                                            callee: Box::new(Expr {
                                                kind: ExprKind::Ident("__call_closure".into()),
                                                span: callee.span,
                                             id: Default::default() }),
                                            args: call_args,
                                        }
                                    } else if let Some(call_expr) = self.lower_callable_object_call(
                                        callee,
                                        field_expr.clone(),
                                        &field_ty,
                                        args,
                                        var_types,
                                        ret_ty,
                                        expected_ty,
                                        callee.span,
                                        sp,
                                    ) {
                                        return call_expr;
                                    } else {
                                        let lowered_args: Vec<CallArg> = args
                                            .iter()
                                            .map(|a| CallArg {
                                                name: a.name.clone(),
                                                value: self.lower_expr(&a.value, var_types, ret_ty, None),
                                            })
                                            .collect();
                                        ExprKind::Call {
                                            callee: Box::new(field_expr),
                                            args: lowered_args,
                                        }
                                    }
                                }
                            }
                            TypeExpr::Tuple(_, _) => {
                                if field == "display" && args.is_empty() {
                                    if let Some(disp) = self.build_structural_display(
                                        lowered_target.clone(),
                                        &recv_ty,
                                        var_types,
                                        sp,
                                    ) {
                                        return disp;
                                    }
                                } else if field == "hash" && args.is_empty() {
                                    if let Some(h) = self.build_structural_hash(
                                        lowered_target.clone(),
                                        &recv_ty,
                                        var_types,
                                        sp,
                                    ) {
                                        return h;
                                    }
                                } else if field == "eq" && args.len() == 1 {
                                    let arg0 = self.lower_expr(&args[0].value, var_types, ret_ty, None);
                                    if let Some(eq_e) = self.build_structural_eq(
                                        lowered_target.clone(),
                                        arg0,
                                        &recv_ty,
                                        var_types,
                                        sp,
                                    ) {
                                        return eq_e;
                                    }
                                }
                                let lowered_args: Vec<CallArg> = args
                                    .iter()
                                    .map(|a| CallArg {
                                        name: a.name.clone(),
                                        value: self.lower_expr(&a.value, var_types, ret_ty, None),
                                    })
                                    .collect();
                                ExprKind::Call {
                                    callee: Box::new(Expr {
                                        kind: ExprKind::Field {
                                            target: Box::new(lowered_target),
                                            field: field.clone(),
                                        },
                                        span: callee.span,
                                     id: Default::default() }),
                                    args: lowered_args,
                                }
                            }
                            _ => {
                                let lowered_args: Vec<CallArg> = args
                                    .iter()
                                    .map(|a| CallArg {
                                        name: a.name.clone(),
                                        value: self.lower_expr(&a.value, var_types, ret_ty, None),
                                    })
                                    .collect();
                                ExprKind::Call {
                                    callee: Box::new(Expr {
                                        kind: ExprKind::Field {
                                            target: Box::new(lowered_target),
                                            field: field.clone(),
                                        },
                                        span: callee.span,
                                     id: Default::default() }),
                                    args: lowered_args,
                                }
                            }
                        }
                    }
                    // 4. Arbitrary expression callee (e.g. `(make_adder(10))(5)` or `fns[0](5)` or `layers[0](x)`)
                    _ => {
                        let lc = self.lower_expr(callee, var_types, ret_ty, None);
                        let cty = self.infer_expr_ty(&lc, var_types);
                        if let TypeExpr::Fn { params: fparams, .. } = self.resolve_alias(&cty) {
                            let mut es = BTreeMap::new();
                            let lowered_args = self.lower_args_two_pass(
                                args,
                                &fparams,
                                &[],
                                &mut es,
                                var_types,
                                ret_ty,
                            );
                            let mut call_args = Vec::with_capacity(1 + lowered_args.len());
                            call_args.push(CallArg { name: None, value: lc });
                            call_args.extend(lowered_args);
                            ExprKind::Call {
                                callee: Box::new(Expr {
                                    kind: ExprKind::Ident("__call_closure".into()),
                                    span: callee.span,
                                 id: Default::default() }),
                                args: call_args,
                            }
                        } else if let Some(call_expr) = self.lower_callable_object_call(
                            callee,
                            lc.clone(),
                            &cty,
                            args,
                            var_types,
                            ret_ty,
                            expected_ty,
                            callee.span,
                            sp,
                        ) {
                            return call_expr;
                        } else {
                            let lowered_args: Vec<CallArg> = args
                                .iter()
                                .map(|a| CallArg {
                                    name: a.name.clone(),
                                    value: self.lower_expr(&a.value, var_types, ret_ty, None),
                                })
                                .collect();
                            ExprKind::Call {
                                callee: Box::new(lc),
                                args: lowered_args,
                            }
                        }
                    }
                };
        Expr { kind, span: sp , id: Default::default() }
    }


}
