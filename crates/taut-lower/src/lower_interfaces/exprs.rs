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
    fn try_lower_bitfield_record_lit(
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

    pub(super) fn ensure_enum_monomorphized(&mut self, base_name: &str, type_args: &[TypeExpr]) -> String {
        let resolved_args: Vec<TypeExpr> = type_args
            .iter()
            .map(|a| self.rewrite_generic_record_ty(a))
            .collect();
        let mono_name = mangle_ty(&generic_ty(base_name, resolved_args.clone()));
        if !self.enums.contains_key(&mono_name) {
            if let Some(tmpl) = self.generic_enums.get(base_name).cloned() {
                let mut subst = BTreeMap::new();
                for (tp, ta) in tmpl.type_params.iter().zip(resolved_args.iter()) {
                    subst.insert(tp.clone(), ta.clone());
                }
                self.expand_assoc_projections(&mut subst);
                // Insert placeholder FIRST so recursive enums like `Tree[T]` don't infinite-loop!
                let placeholder = EnumDecl {
                    attrs: tmpl.attrs.clone(),
                    is_pub: tmpl.is_pub,
                    is_pub_pkg: tmpl.is_pub_pkg,
                    name: mono_name.clone(),
                    type_params: Vec::new(),
                    type_param_bounds: BTreeMap::new(),
                    type_param_where: BTreeMap::new(),
                    type_param_defaults: BTreeMap::new(),
                    variants: Vec::new(),
                    span: tmpl.span,
                };
                self.enums.insert(mono_name.clone(), placeholder);
                self.enum_names.insert(mono_name.clone());

                let mut spec = tmpl;
                spec.name = mono_name.clone();
                spec.type_params.clear();
                spec.type_param_bounds.clear();
                spec.type_param_where.clear();
                for v in &mut spec.variants {
                    let mangled_vname = format!("{}__{}", mono_name, v.name);
                    v.name = mangled_vname.clone();
                    for f in &mut v.fields {
                        let st = subst_type(&f.ty, &subst);
                        f.ty = self.rewrite_generic_record_ty(&st);
                    }
                    let ptys: Vec<TypeExpr> = v.fields.iter().map(|f| f.ty.clone()).collect();
                    self.enum_variants.insert(mangled_vname.clone(), (mono_name.clone(), ptys.clone()));
                    self.enum_variants.insert(format!("{}.{}", mono_name, mangled_vname), (mono_name.clone(), ptys));
                }
                self.enums.insert(mono_name.clone(), spec.clone());
                self.mono_enums.push(spec);
                self.mono_type_origins.push((
                    base_name.to_string(),
                    resolved_args.clone(),
                    mono_name.clone(),
                ));
            }
        }
        mono_name
    }

    pub(super) fn ensure_record_monomorphized(&mut self, base_name: &str, type_args: &[TypeExpr]) -> String {
        let resolved_args: Vec<TypeExpr> = type_args
            .iter()
            .map(|a| self.rewrite_generic_record_ty(a))
            .collect();
        let mono_name = mangle_ty(&generic_ty(base_name, resolved_args.clone()));
        if !self.records.contains_key(&mono_name) {
            if let Some(tmpl) = self.generic_records.get(base_name).cloned() {
                let mut subst = BTreeMap::new();
                for (tp, ta) in tmpl.type_params.iter().zip(resolved_args.iter()) {
                    subst.insert(tp.clone(), ta.clone());
                }
                self.expand_assoc_projections(&mut subst);
                let placeholder = RecordDecl {
                    attrs: tmpl.attrs.clone(),
                    is_pub: tmpl.is_pub,
                    is_pub_pkg: tmpl.is_pub_pkg,
                    is_ghost: tmpl.is_ghost,
                    is_linear: tmpl.is_linear,
                    name: mono_name.clone(),
                    type_params: Vec::new(),
                    type_param_bounds: BTreeMap::new(),
                    type_param_where: BTreeMap::new(),
                    type_param_defaults: BTreeMap::new(),
                    fields: Vec::new(),
                    where_clauses: Vec::new(),
                    span: tmpl.span,
                };
                self.records.insert(mono_name.clone(), placeholder);
                let mut spec = tmpl;
                spec.name = mono_name.clone();
                spec.type_params.clear();
                spec.type_param_bounds.clear();
                spec.type_param_where.clear();
                for f in &mut spec.fields {
                    let st = subst_type(&f.ty, &subst);
                    f.ty = self.rewrite_generic_record_ty(&st);
                }
                self.records.insert(mono_name.clone(), spec.clone());
                self.mono_records.push(spec);
                self.mono_type_origins.push((
                    base_name.to_string(),
                    resolved_args.clone(),
                    mono_name.clone(),
                ));
            }
        }
        mono_name
    }

    pub(super) fn rewrite_generic_record_ty(&mut self, ty: &TypeExpr) -> TypeExpr {
        match ty {
            TypeExpr::Named {
                name,
                version,
                args,
                span,
            } => {
                if let Some(ta) = self.type_aliases.get(name).cloned() {
                    if !ta.type_params.is_empty() {
                        let inst = instantiate_alias_base(&ta, args);
                        return self.rewrite_generic_record_ty(&inst);
                    }
                }
                if let Some(bl) = self.bitfields.get(name) {
                    return TypeExpr::Named {
                        name: bl.backing.canonical_name().to_string(),
                        version: None,
                        args: Vec::new(),
                        span: *span,
                    };
                }
                if let Some(rec) = self.generic_records.get(name).cloned() {
                    if !args.is_empty() || !rec.type_param_defaults.is_empty() {
                        let (bindings, _) = resolve_type_args(
                            &rec.type_params,
                            &rec.type_param_defaults,
                            None,
                            args,
                        );
                        let filled: Vec<TypeExpr> = rec
                            .type_params
                            .iter()
                            .map(|tp| bindings.get(tp).cloned().unwrap_or_else(|| named_ty("Any")))
                            .collect();
                        let mono_name = self.ensure_record_monomorphized(name, &filled);
                        return TypeExpr::Named {
                            name: mono_name,
                            version: version.clone(),
                            args: Vec::new(),
                            span: *span,
                        };
                    }
                }
                if let Some(en) = self.generic_enums.get(name).cloned() {
                    if !args.is_empty() || !en.type_param_defaults.is_empty() {
                        let (bindings, _) = resolve_type_args(
                            &en.type_params,
                            &en.type_param_defaults,
                            None,
                            args,
                        );
                        let filled: Vec<TypeExpr> = en
                            .type_params
                            .iter()
                            .map(|tp| bindings.get(tp).cloned().unwrap_or_else(|| named_ty("Any")))
                            .collect();
                        let mono_name = self.ensure_enum_monomorphized(name, &filled);
                        return TypeExpr::Named {
                            name: mono_name,
                            version: version.clone(),
                            args: Vec::new(),
                            span: *span,
                        };
                    }
                }
                TypeExpr::Named {
                    name: name.clone(),
                    version: version.clone(),
                    args: args.iter().map(|a| self.rewrite_generic_record_ty(a)).collect(),
                    span: *span,
                }
            }
            TypeExpr::Array { elem, len, span } => TypeExpr::Array {
                elem: Box::new(self.rewrite_generic_record_ty(elem)),
                len: *len,
                span: *span,
            },
            TypeExpr::Dyn {
                interface,
                args,
                span,
            } => TypeExpr::Dyn {
                interface: interface.clone(),
                args: args.iter().map(|a| self.rewrite_generic_record_ty(a)).collect(),
                span: *span,
            },
            TypeExpr::Tuple(es, span) => TypeExpr::Tuple(
                es.iter().map(|e| self.rewrite_generic_record_ty(e)).collect(),
                *span,
            ),
            TypeExpr::Fn { params, ret, effects, span } => TypeExpr::Fn {
                params: params.iter().map(|p| self.rewrite_generic_record_ty(p)).collect(),
                ret: ret.as_ref().map(|r| Box::new(self.rewrite_generic_record_ty(r))),
                effects: effects.clone(),
                span: *span,
            },
        }
    }

    pub(super) fn rewrite_pattern_generic_enums(&mut self, pat: &mut Pattern, scrutinee_ty: &TypeExpr) {
        let base = self.resolve_alias(scrutinee_ty);
        match pat {
            Pattern::Tuple(pats, _) => {
                let elems = match &base {
                    TypeExpr::Tuple(es, _) => es.clone(),
                    _ => Vec::new(),
                };
                for (i, sp) in pats.iter_mut().enumerate() {
                    let ety = elems.get(i).cloned().unwrap_or_else(|| named_ty("Any"));
                    self.rewrite_pattern_generic_enums(sp, &ety);
                }
            }
            Pattern::Record { name, fields, .. } => {
                let (rec_key, rec_args) = match &base {
                    TypeExpr::Named { name: sn, args: sa, .. } => {
                        if self.generic_records.contains_key(sn) && !sa.is_empty() {
                            let mono = self.ensure_record_monomorphized(sn, sa);
                            *name = mono.clone();
                            (mono, Vec::new())
                        } else {
                            if self.records.contains_key(sn)
                                && sn.starts_with(&format!("{}__", name))
                            {
                                *name = sn.clone();
                            }
                            (sn.clone(), sa.clone())
                        }
                    }
                    _ => (name.clone(), Vec::new()),
                };
                if let Some(rd) = self.records.get(&rec_key).cloned() {
                    let mut tsubst = BTreeMap::new();
                    for (tp, ta) in rd.type_params.iter().zip(rec_args.iter()) {
                        tsubst.insert(tp.clone(), ta.clone());
                    }
                    for (fname, fpat) in fields.iter_mut() {
                        let fty = rd
                            .fields
                            .iter()
                            .find(|f| &f.name == fname)
                            .map(|fd| subst_type(&fd.ty, &tsubst))
                            .unwrap_or_else(|| named_ty("Any"));
                        self.rewrite_pattern_generic_enums(fpat, &fty);
                    }
                }
            }
            Pattern::Bind { pat, .. } => {
                self.rewrite_pattern_generic_enums(pat, scrutinee_ty);
            }
            Pattern::Variant { name, .. } => {
                let short = name.rsplit('.').next().unwrap_or(name).to_string();
                if let Some((ename, _)) = self.enum_variants.get(&short).cloned() {
                    if self.generic_enums.contains_key(&ename) {
                        if let TypeExpr::Named { name: sn, args: sa, .. } = &base {
                            let mono = if sn == &ename && !sa.is_empty() {
                                self.ensure_enum_monomorphized(&ename, sa)
                            } else if self.enums.contains_key(sn) && sn.starts_with(&format!("{}__", ename)) {
                                sn.clone()
                            } else {
                                return;
                            };
                            *name = format!("{}__{}", mono, short);
                        }
                    }
                }
            }
            Pattern::VariantMulti { name, patterns, .. } => {
                let short = name.rsplit('.').next().unwrap_or(name).to_string();
                let mut child_tys = self.resolve_variant_payload_tys(&base, name);
                if let Some((ename, _)) = self.enum_variants.get(&short).cloned() {
                    if self.generic_enums.contains_key(&ename) {
                        if let TypeExpr::Named { name: sn, args: sa, .. } = &base {
                            let mono_opt = if sn == &ename && !sa.is_empty() {
                                Some(self.ensure_enum_monomorphized(&ename, sa))
                            } else if self.enums.contains_key(sn) && sn.starts_with(&format!("{}__", ename)) {
                                Some(sn.clone())
                            } else {
                                None
                            };
                            if let Some(mono) = mono_opt {
                                let mangled_v = format!("{}__{}", mono, short);
                                *name = mangled_v.clone();
                                if let Some((_, ptys)) = self.enum_variants.get(&mangled_v) {
                                    child_tys = ptys.clone();
                                }
                            }
                        }
                    }
                }
                for (i, sp) in patterns.iter_mut().enumerate() {
                    let pty = child_tys.get(i).cloned().unwrap_or_else(|| named_ty("Any"));
                    self.rewrite_pattern_generic_enums(sp, &pty);
                }
            }
            _ => {}
        }
    }

    pub(super) fn rewrite_block_generic_records(
        &mut self,
        blk: &mut Block,
        var_types: &mut BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
    ) {
        let saved = var_types.clone();
        for stmt in &mut blk.stmts {
            match stmt {
                Stmt::Let { name, ty, value, .. } => {
                    self.rewrite_expr_generic_records(value, var_types, ty.as_ref());
                    let eff = ty
                        .clone()
                        .unwrap_or_else(|| self.infer_expr_ty(value, var_types));
                    var_types.insert(name.clone(), eff);
                    if let Some(t) = ty {
                        *t = self.rewrite_generic_record_ty(t);
                    }
                }
                Stmt::Assign { target, value, .. } => {
                    self.rewrite_expr_generic_records(target, var_types, None);
                    let tty = self.infer_expr_ty(target, var_types);
                    let exp = if tty.display_name() != "Any" { Some(&tty) } else { None };
                    self.rewrite_expr_generic_records(value, var_types, exp);
                }
                Stmt::Return { value: Some(v), .. } => {
                    self.rewrite_expr_generic_records(v, var_types, ret_ty);
                }
                Stmt::Assert { cond, .. } => {
                    self.rewrite_expr_generic_records(cond, var_types, None);
                }
                Stmt::Mutate { body, .. } | Stmt::Phase { body, .. } => {
                    self.rewrite_block_generic_records(body, var_types, ret_ty);
                }
                Stmt::While { cond, body, .. } => {
                    self.rewrite_expr_generic_records(cond, var_types, None);
                    self.rewrite_block_generic_records(body, var_types, ret_ty);
                }
                Stmt::Expr { expr, .. } => {
                    self.rewrite_expr_generic_records(expr, var_types, None);
                }
                _ => {}
            }
        }
        if let Some(t) = &mut blk.tail {
            self.rewrite_expr_generic_records(t, var_types, ret_ty);
        }
        *var_types = saved;
    }

    pub(super) fn rewrite_expr_generic_records(
        &mut self,
        expr: &mut Expr,
        var_types: &BTreeMap<String, TypeExpr>,
        expected_ty: Option<&TypeExpr>,
    ) {
        match &mut expr.kind {
            ExprKind::RecordLit { name, fields, .. } => {
                if let Some(tmpl) = self.generic_records.get(name.as_str()).cloned() {
                    let mut subst = BTreeMap::new();
                    if let Some(exp) = expected_ty {
                        let resolved_exp = self.resolve_alias(exp);
                        if let TypeExpr::Named { name: en, args: ea, .. } = &resolved_exp {
                            if en == name {
                                let (eb, _) = resolve_type_args(
                                    &tmpl.type_params,
                                    &tmpl.type_param_defaults,
                                    None,
                                    ea,
                                );
                                for (k, v) in eb {
                                    if v.display_name() != "Any" {
                                        subst.insert(k, v);
                                    }
                                }
                            }
                        }
                    }
                    for (fname, fval) in fields.iter() {
                        if let Some(fd) = tmpl.fields.iter().find(|f| f.name == *fname) {
                            let aty = self.infer_expr_ty(fval, var_types);
                            self.unify_type_params(&fd.ty, &aty, &tmpl.type_params, &mut subst);
                        }
                    }
                    let concrete_args: Vec<TypeExpr> = tmpl
                        .type_params
                        .iter()
                        .map(|tp| {
                            subst
                                .get(tp)
                                .cloned()
                                .or_else(|| tmpl.type_param_defaults.get(tp).cloned())
                                .unwrap_or_else(|| named_ty("Int"))
                        })
                        .collect();
                    for (fname, fval) in fields.iter_mut() {
                        let f_exp = tmpl
                            .fields
                            .iter()
                            .find(|f| f.name == *fname)
                            .map(|fd| subst_type(&fd.ty, &subst));
                        self.rewrite_expr_generic_records(fval, var_types, f_exp.as_ref());
                    }
                    *name = self.ensure_record_monomorphized(name, &concrete_args);
                } else {
                    let rec_opt = self.records.get(name.as_str()).cloned();
                    for (fname, fval) in fields.iter_mut() {
                        let f_exp = rec_opt
                            .as_ref()
                            .and_then(|r| r.fields.iter().find(|f| f.name == *fname))
                            .map(|fd| fd.ty.clone());
                        self.rewrite_expr_generic_records(fval, var_types, f_exp.as_ref());
                    }
                }
            }
            ExprKind::Binary { left, right, .. } => {
                self.rewrite_expr_generic_records(left, var_types, None);
                self.rewrite_expr_generic_records(right, var_types, None);
            }
            ExprKind::Unary { expr: inner, .. }
            | ExprKind::Await(inner)
            | ExprKind::Old(inner) => {
                self.rewrite_expr_generic_records(inner, var_types, None);
            }
            ExprKind::Ident(s) => {
                if let Some((ename, _)) = self.enum_variants.get(s.as_str()).cloned() {
                    if self.generic_enums.contains_key(&ename) {
                        if let Some(exp) = expected_ty {
                            let eb = self.resolve_alias(exp);
                            if let TypeExpr::Named { name: en, args: ea, .. } = &eb {
                                if en == &ename && !ea.is_empty() {
                                    let mono = self.ensure_enum_monomorphized(&ename, ea);
                                    *s = format!("{}__{}", mono, s);
                                } else if self.enums.contains_key(en) && en.starts_with(&format!("{}__", ename)) {
                                    *s = format!("{}__{}", en, s);
                                }
                            }
                        }
                    }
                }
            }
            ExprKind::Field { target, field } => {
                if let ExprKind::Ident(ename) = &target.kind {
                    if self.generic_enums.contains_key(ename)
                        && self.enum_variants.contains_key(&format!("{}.{}", ename, field))
                    {
                        if let Some(exp) = expected_ty {
                            let eb = self.resolve_alias(exp);
                            let mono_opt = match &eb {
                                TypeExpr::Named { name: en, args: ea, .. } if en == ename && !ea.is_empty() => {
                                    Some(self.ensure_enum_monomorphized(ename, ea))
                                }
                                TypeExpr::Named { name: en, .. }
                                    if self.enums.contains_key(en) && en.starts_with(&format!("{}__", ename)) =>
                                {
                                    Some(en.clone())
                                }
                                _ => None,
                            };
                            if let Some(mono) = mono_opt {
                                let vname = format!("{}__{}", mono, field);
                                expr.kind = ExprKind::Ident(vname);
                                return;
                            }
                        }
                    }
                }
                self.rewrite_expr_generic_records(target, var_types, None);
            }
            ExprKind::TupleIndex { target, .. } => {
                self.rewrite_expr_generic_records(target, var_types, None);
            }
            ExprKind::Index { target, index } => {
                self.rewrite_expr_generic_records(target, var_types, None);
                self.rewrite_expr_generic_records(index, var_types, None);
            }
            ExprKind::Call { callee, args } => {
                // Check if this is a generic enum constructor call (`Leaf(1)` or `Tree.Node(l, v, r)`)!
                let gen_enum_hit: Option<(String, String)> = match &callee.kind {
                    ExprKind::Ident(vname) => self
                        .enum_variants
                        .get(vname.as_str())
                        .and_then(|(en, _)| {
                            if self.generic_enums.contains_key(en) {
                                Some((en.clone(), vname.clone()))
                            } else {
                                None
                            }
                        }),
                    ExprKind::Field { target, field } => {
                        if let ExprKind::Ident(en) = &target.kind {
                            if self.generic_enums.contains_key(en)
                                && self.enum_variants.contains_key(&format!("{}.{}", en, field))
                            {
                                Some((en.clone(), field.clone()))
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                if let Some((ename, vname)) = gen_enum_hit {
                    if let Some(tmpl) = self.generic_enums.get(&ename).cloned() {
                        let vdecl = tmpl.variants.iter().find(|v| v.name == vname).cloned();
                        let mut subst = BTreeMap::new();
                        if let Some(exp) = expected_ty {
                            let eb = self.resolve_alias(exp);
                            if let TypeExpr::Named { name: en, args: ea, .. } = &eb {
                                if en == &ename {
                                    for (tp, ta) in tmpl.type_params.iter().zip(ea.iter()) {
                                        if ta.display_name() != "Any" {
                                            subst.insert(tp.clone(), ta.clone());
                                        }
                                    }
                                }
                            }
                        }
                        if let Some(vd) = &vdecl {
                            for (fd, a) in vd.fields.iter().zip(args.iter()) {
                                let aty = self.infer_expr_ty(&a.value, var_types);
                                self.unify_type_params(&fd.ty, &aty, &tmpl.type_params, &mut subst);
                            }
                        }
                        let concrete_args: Vec<TypeExpr> = tmpl
                            .type_params
                            .iter()
                            .map(|tp| subst.get(tp).cloned().unwrap_or_else(|| named_ty("Int")))
                            .collect();
                        let mono_ename = self.ensure_enum_monomorphized(&ename, &concrete_args);
                        if let Some(vd) = &vdecl {
                            for (fd, a) in vd.fields.iter().zip(args.iter_mut()) {
                                let f_exp = subst_type(&fd.ty, &subst);
                                self.rewrite_expr_generic_records(&mut a.value, var_types, Some(&f_exp));
                            }
                        } else {
                            for a in args.iter_mut() {
                                self.rewrite_expr_generic_records(&mut a.value, var_types, None);
                            }
                        }
                        callee.kind = ExprKind::Ident(format!("{}__{}", mono_ename, vname));
                        return;
                    }
                }
                self.rewrite_expr_generic_records(callee, var_types, None);
                let callee_ptys: Vec<TypeExpr> = match &callee.kind {
                    ExprKind::Ident(fname) => self
                        .fn_sigs
                        .get(fname)
                        .map(|s| s.params.iter().map(|p| p.ty.clone()).collect())
                        .unwrap_or_default(),
                    _ => Vec::new(),
                };
                for (i, a) in args.iter_mut().enumerate() {
                    let pexp = callee_ptys.get(i);
                    self.rewrite_expr_generic_records(&mut a.value, var_types, pexp);
                }
            }
            ExprKind::Tuple(es) | ExprKind::List(es) => {
                for e in es {
                    self.rewrite_expr_generic_records(e, var_types, None);
                }
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                self.rewrite_expr_generic_records(cond, var_types, None);
                let mut tv = var_types.clone();
                self.rewrite_block_generic_records(then_block, &mut tv, expected_ty);
                if let Some(eb) = else_branch {
                    self.rewrite_expr_generic_records(eb, var_types, expected_ty);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.rewrite_expr_generic_records(scrutinee, var_types, None);
                let st = self.infer_expr_ty(scrutinee, var_types);
                for arm in arms {
                    for p in &mut arm.patterns {
                        self.rewrite_pattern_generic_enums(p, &st);
                    }
                    let mut av = var_types.clone();
                    self.bind_arm_vars(&st, arm, &mut av);
                    if let Some(g) = &mut arm.guard {
                        self.rewrite_expr_generic_records(g, &av, None);
                    }
                    self.rewrite_expr_generic_records(&mut arm.body, &av, expected_ty);
                }
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) => {
                let mut bv = var_types.clone();
                self.rewrite_block_generic_records(b, &mut bv, expected_ty);
            }
            ExprKind::Cast { expr, ty } | ExprKind::TryCast { expr, ty } => {
                self.rewrite_expr_generic_records(expr, var_types, None);
                *ty = self.rewrite_generic_record_ty(ty);
            }
            ExprKind::ArrayRepeat { value, .. } => {
                self.rewrite_expr_generic_records(value, var_types, None);
            }
            _ => {}
        }
    }

    pub(super) fn box_call_args(
        &self,
        fname: &str,
        args: &mut [CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
    ) {
        let Some(sig) = self.fn_sigs.get(fname) else {
            return;
        };
        for (p, a) in sig.params.iter().zip(args.iter_mut()) {
            let aty = self.infer_expr_ty(&a.value, var_types);
            let v = a.value.clone();
            a.value = self.maybe_box_dyn(v, &p.ty, &aty);
        }
    }

    pub(super) fn is_ghost_call_expr(&self, expr: &Expr) -> bool {
        if let ExprKind::Call { callee, .. } = &expr.kind {
            match &callee.kind {
                ExprKind::Ident(fname) => {
                    return fname == "reveal" || self.ghost_fns.contains(fname);
                }
                ExprKind::GenericInst { expr: inner, .. } => {
                    if let ExprKind::Ident(fname) = &inner.kind {
                        return fname == "reveal" || self.ghost_fns.contains(fname);
                    }
                }
                ExprKind::Field { target, .. } => {
                    let tname = match &target.kind {
                        ExprKind::Ident(n) => Some(n.as_str()),
                        ExprKind::GenericInst { expr, .. } => match &expr.kind {
                            ExprKind::Ident(n) => Some(n.as_str()),
                            _ => None,
                        },
                        _ => None,
                    };
                    if let Some(tn) = tname {
                        if self.ghost_records.contains(tn) {
                            return true;
                        }
                    }
                }
                _ => {}
            }
        }
        false
    }

    pub(super) fn collect_type_predicates(&self, ty: &TypeExpr) -> Vec<Expr> {
        let mut preds = Vec::new();
        let mut cur = ty.clone();
        let mut guard = 0usize;
        while guard < 16 {
            guard += 1;
            match cur {
                TypeExpr::Named { ref name, ref args, .. } => {
                    if let Some(ta) = self.type_aliases.get(name) {
                        if let Some(p) = instantiate_alias_predicate(ta, args) {
                            preds.push(p);
                        }
                    }
                    if let Some(base) = self.alias_bases.get(name) {
                        cur = base.clone();
                    } else {
                        break;
                    }
                }
                _ => break,
            }
        }
        preds
    }

    pub(super) fn is_refinement_cast_infallible(
        &self,
        src_ty: &TypeExpr,
        dst_ty: &TypeExpr,
        expr_id: NodeId,
    ) -> bool {
        if self
            .infallible_casts
            .contains_for(expr_id, self.cur_fn_name.as_deref())
        {
            return true;
        }
        // Pure widening to an unrefined base type with identical representation (e.g.
        // `refine_cast[Int](x)` where `x: SmallPos`) is trivially infallible without SMT.
        self.collect_type_predicates(dst_ty).is_empty()
            && self.resolve_alias(src_ty).display_name() == self.resolve_alias(dst_ty).display_name()
    }

    pub(super) fn lower_fallible_refinement_check(
        &mut self,
        lowered_val: Expr,
        src_ty: &TypeExpr,
        dst_ty: &TypeExpr,
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        sp: Span,
    ) -> Expr {
        let dst_base = self.resolve_alias(dst_ty);
        let cast_val = if self.resolve_alias(src_ty).display_name() != dst_base.display_name() {
            Expr {
                kind: ExprKind::Cast {
                    expr: Box::new(lowered_val),
                    ty: dst_base.clone(),
                },
                span: sp,
             id: Default::default() }
        } else {
            lowered_val
        };
        let preds = self.collect_type_predicates(dst_ty);
        if preds.is_empty() {
            return Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Ident("Ok".into()),
                        span: sp,
                     id: Default::default() }),
                    args: vec![CallArg {
                        name: None,
                        value: cast_val,
                    }],
                },
                span: sp,
             id: Default::default() };
        }
        let tmp_name = format!("__rc_v_{}", self.fresh_id());
        let mut combined: Option<Expr> = None;
        for p in &preds {
            let substituted = subst_self_in_expr(p, &tmp_name);
            combined = Some(match combined {
                None => substituted,
                Some(acc) => Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::And,
                        left: Box::new(acc),
                        right: Box::new(substituted),
                    },
                    span: sp,
                 id: Default::default() },
            });
        }
        let mut local_vt = var_types.clone();
        local_vt.insert(tmp_name.clone(), dst_base.clone());
        let lowered_cond = self.lower_expr(&combined.unwrap(), &local_vt, ret_ty, None);
        Expr {
            kind: ExprKind::Block(Block {
                stmts: vec![Stmt::Let {
                    name: tmp_name.clone(),
                    ty: Some(dst_base),
                    value: cast_val,
                    is_mut: false,
                    span: sp,
                }],
                tail: Some(Box::new(Expr {
                    kind: ExprKind::If {
                        cond: Box::new(lowered_cond),
                        then_block: Block {
                            stmts: vec![],
                            tail: Some(Box::new(Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr {
                                        kind: ExprKind::Ident("Ok".into()),
                                        span: sp,
                                     id: Default::default() }),
                                    args: vec![CallArg {
                                        name: None,
                                        value: Expr {
                                            kind: ExprKind::Ident(tmp_name),
                                            span: sp,
                                         id: Default::default() },
                                    }],
                                },
                                span: sp,
                             id: Default::default() })),
                            span: sp,
                        },
                        else_branch: Some(Box::new(Expr {
                            kind: ExprKind::Block(Block {
                                stmts: vec![],
                                tail: Some(Box::new(Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Ident("Err".into()),
                                            span: sp,
                                         id: Default::default() }),
                                        args: vec![CallArg {
                                            name: None,
                                            value: Expr {
                                                kind: ExprKind::Str(format!(
                                                    "refinement check failed for `{}`",
                                                    dst_ty.display_name()
                                                )),
                                                span: sp,
                                             id: Default::default() },
                                        }],
                                    },
                                    span: sp,
                                 id: Default::default() })),
                                span: sp,
                            }),
                            span: sp,
                         id: Default::default() })),
                    },
                    span: sp,
                 id: Default::default() })),
                span: sp,
            }),
            span: sp,
         id: Default::default() }
    }

    fn resolve_concrete_monomorphized_method(
        &mut self,
        ty: &TypeExpr,
        method_name: &str,
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> Option<String> {
        let base = self.resolve_alias(ty);
        let TypeExpr::Named { name, args: rargs, .. } = &base else {
            return None;
        };
        let lookup_name = if let TypeExpr::Named { name: orig, .. } = ty {
            if self.has_concrete_method(orig, method_name) {
                orig.clone()
            } else {
                name.clone()
            }
        } else {
            name.clone()
        };
        let mname = self.resolve_concrete_method(
            &lookup_name,
            method_name,
            true,
            &[],
            &args[1..],
            var_types,
        )?;
        let final_fn = if let Some(tmpl) = self.generic_templates.get(&mname).cloned() {
            let mut subst = BTreeMap::new();
            for (tp, ra) in tmpl.type_params.iter().zip(rargs.iter()) {
                if ra.display_name() != "Any" {
                    subst.insert(tp.clone(), ra.clone());
                }
            }
            let inferred = self.infer_generic_subst(&tmpl, &[], args, var_types);
            for (k, v) in inferred {
                subst.entry(k).or_insert(v);
            }
            self.ensure_monomorphized(&mname, &subst).unwrap_or(mname)
        } else {
            mname
        };
        Some(final_fn)
    }

    #[inline(never)]
    fn lower_elem_eq(
        &mut self,
        lhs: Expr,
        rhs: Expr,
        ty: &TypeExpr,
        var_types: &BTreeMap<String, TypeExpr>,
        sp: Span,
    ) -> Expr {
        let base = self.resolve_alias(ty);
        if let TypeExpr::Named { name, .. } = &base {
            let is_prim = ScalarKind::from_name(name).is_some()
                || self.bitfields.contains_key(name)
                || matches!(name.as_str(), "Bool" | "Text" | "Any" | "Ptr" | "MutPtr" | "CStr");
            if !is_prim {
                let full_args = vec![
                    CallArg { name: None, value: lhs.clone() },
                    CallArg { name: None, value: rhs.clone() },
                ];
                if let Some(final_fn) = self.resolve_concrete_monomorphized_method(ty, "eq", &full_args, var_types) {
                    return Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr { kind: ExprKind::Ident(final_fn), span: sp , id: Default::default() }),
                            args: full_args,
                        },
                        span: sp,
                     id: Default::default() };
                }
            }
        }
        if let Some(s) = self.build_structural_eq(lhs.clone(), rhs.clone(), &base, var_types, sp) {
            return s;
        }
        Expr {
            kind: ExprKind::Binary {
                op: BinOp::Eq,
                left: Box::new(lhs),
                right: Box::new(rhs),
            },
            span: sp,
         id: Default::default() }
    }

    #[inline(never)]
    fn ensure_builtin_list_method(&mut self, method: &str, elem_ty: &TypeExpr, sp: Span) -> String {
        let fn_name = format!("__tn_bi_List_{}__{}", method, mangle_ty(elem_ty));
        if self.mono_emitted.insert(fn_name.clone()) {
            let self_ty = generic_ty("List", vec![elem_ty.clone()]);
            let mk_param = |name: &str, ty: TypeExpr, is_inout: bool| ParamDecl {
                is_inout,
                is_comptime: false,
                is_variadic: false,
                name: name.into(),
                ty,
                predicate: None,
                default: None,
                span: sp,
            };
            let self_ident = Expr {
                kind: ExprKind::Ident("self".into()),
                span: sp,
             id: Default::default() };
            let (params, ret_ty, body) = match method {
                "push" => (
                    vec![
                        mk_param("self", self_ty.clone(), true),
                        mk_param("item", elem_ty.clone(), false),
                    ],
                    None,
                    Block {
                        stmts: vec![Stmt::Assign {
                            target: self_ident.clone(),
                            op: AssignOp::Set,
                            value: Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr {
                                        kind: ExprKind::Ident("push".into()),
                                        span: sp,
                                     id: Default::default() }),
                                    args: vec![
                                        CallArg { name: None, value: self_ident },
                                        CallArg {
                                            name: None,
                                            value: Expr {
                                                kind: ExprKind::Ident("item".into()),
                                                span: sp,
                                             id: Default::default() },
                                        },
                                    ],
                                },
                                span: sp,
                             id: Default::default() },
                            span: sp,
                         id: Default::default() }],
                        tail: None,
                        span: sp,
                    },
                ),
                "pop" => (
                    vec![mk_param("self", self_ty.clone(), true)],
                    Some(generic_ty("Option", vec![elem_ty.clone()])),
                    Block {
                        stmts: vec![
                            Stmt::Let {
                                name: "__n".into(),
                                ty: Some(named_ty("Int")),
                                value: Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Ident("len".into()),
                                            span: sp,
                                         id: Default::default() }),
                                        args: vec![CallArg { name: None, value: self_ident.clone() }],
                                    },
                                    span: sp,
                                 id: Default::default() },
                                is_mut: false,
                                span: sp,
                            },
                            Stmt::Expr {
                                expr: Expr {
                                    kind: ExprKind::If {
                                        cond: Box::new(Expr {
                                            kind: ExprKind::Binary {
                                                op: BinOp::Eq,
                                                left: Box::new(Expr {
                                                    kind: ExprKind::Ident("__n".into()),
                                                    span: sp,
                                                 id: Default::default() }),
                                                right: Box::new(Expr {
                                                    kind: ExprKind::Int(0),
                                                    span: sp,
                                                 id: Default::default() }),
                                            },
                                            span: sp,
                                         id: Default::default() }),
                                        then_block: Block {
                                            stmts: vec![Stmt::Return {
                                                value: Some(Expr {
                                                    kind: ExprKind::Ident("None".into()),
                                                    span: sp,
                                                 id: Default::default() }),
                                                span: sp,
                                            }],
                                            tail: None,
                                            span: sp,
                                        },
                                        else_branch: None,
                                    },
                                    span: sp,
                                 id: Default::default() },
                                is_discard: false,
                                span: sp,
                            },
                            Stmt::Let {
                                name: "__item".into(),
                                ty: Some(elem_ty.clone()),
                                value: Expr {
                                    kind: ExprKind::Index {
                                        target: Box::new(self_ident.clone()),
                                        index: Box::new(Expr {
                                            kind: ExprKind::Binary {
                                                op: BinOp::Sub,
                                                left: Box::new(Expr {
                                                    kind: ExprKind::Ident("__n".into()),
                                                    span: sp,
                                                 id: Default::default() }),
                                                right: Box::new(Expr {
                                                    kind: ExprKind::Int(1),
                                                    span: sp,
                                                 id: Default::default() }),
                                            },
                                            span: sp,
                                         id: Default::default() }),
                                    },
                                    span: sp,
                                 id: Default::default() },
                                is_mut: false,
                                span: sp,
                            },
                            Stmt::Assign {
                                target: self_ident.clone(),
                                op: AssignOp::Set,
                                value: Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Ident("list_pop_shrink".into()),
                                            span: sp,
                                         id: Default::default() }),
                                        args: vec![CallArg { name: None, value: self_ident }],
                                    },
                                    span: sp,
                                 id: Default::default() },
                                span: sp,
                             id: Default::default() },
                        ],
                        tail: Some(Box::new(Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr {
                                    kind: ExprKind::Ident("Some".into()),
                                    span: sp,
                                 id: Default::default() }),
                                args: vec![CallArg {
                                    name: None,
                                    value: Expr {
                                        kind: ExprKind::Ident("__item".into()),
                                        span: sp,
                                     id: Default::default() },
                                }],
                            },
                            span: sp,
                         id: Default::default() })),
                        span: sp,
                    },
                ),
                "clear" => (
                    vec![mk_param("self", self_ty.clone(), true)],
                    None,
                    Block {
                        stmts: vec![Stmt::Assign {
                            target: self_ident.clone(),
                            op: AssignOp::Set,
                            value: Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr {
                                        kind: ExprKind::Ident("list_clear".into()),
                                        span: sp,
                                     id: Default::default() }),
                                    args: vec![CallArg { name: None, value: self_ident }],
                                },
                                span: sp,
                             id: Default::default() },
                            span: sp,
                         id: Default::default() }],
                        tail: None,
                        span: sp,
                    },
                ),
                "extend" => (
                    vec![
                        mk_param("self", self_ty.clone(), true),
                        mk_param("other", self_ty.clone(), false),
                    ],
                    None,
                    Block {
                        stmts: vec![Stmt::Assign {
                            target: self_ident.clone(),
                            op: AssignOp::Set,
                            value: Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr {
                                        kind: ExprKind::Ident("list_extend".into()),
                                        span: sp,
                                     id: Default::default() }),
                                    args: vec![
                                        CallArg { name: None, value: self_ident },
                                        CallArg {
                                            name: None,
                                            value: Expr {
                                                kind: ExprKind::Ident("other".into()),
                                                span: sp,
                                             id: Default::default() },
                                        },
                                    ],
                                },
                                span: sp,
                             id: Default::default() },
                            span: sp,
                         id: Default::default() }],
                        tail: None,
                        span: sp,
                    },
                ),
                _ => unreachable!(),
            };
            let fdecl = FnDecl {
                attrs: Vec::new(),
                is_pub: false,
                is_pub_pkg: false,
                is_pure: true,
                is_async: false,
                is_test: false,
                is_unsafe: false,
                is_comptime: false,
                is_ghost: false,
                name: fn_name.clone(),
                type_params: Vec::new(),
                type_param_bounds: BTreeMap::new(),
                type_param_where: BTreeMap::new(),
                params,
                ret_ty,
                effects: Vec::new(),
                requires: Vec::new(),
                ensures: Vec::new(),
                body,
                span: sp,
            };
            self.fn_sigs.insert(fn_name.clone(), fdecl.clone());
            self.mono_queue.push_back(fdecl);
        }
        fn_name
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn lower_builtin_container_method(
        &mut self,
        tname: &str,
        rargs: &[TypeExpr],
        field: &str,
        raw_target: &Expr,
        lowered_target: Expr,
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        expected_ty: Option<&TypeExpr>,
        callee_span: Span,
        sp: Span,
    ) -> Option<Expr> {
        match (tname, field, args.len()) {
            ("List", "len", 0) => Some(Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Ident("len".into()),
                        span: callee_span,
                     id: Default::default() }),
                    args: vec![CallArg { name: None, value: lowered_target }],
                },
                span: sp,
             id: Default::default() }),
            ("List", "as_ptr", 0) => Some(Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Ident("list_data_ptr".into()),
                        span: callee_span,
                     id: Default::default() }),
                    args: vec![CallArg { name: None, value: lowered_target }],
                },
                span: sp,
             id: Default::default() }),
            ("List", "is_empty", 0) => Some(Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Eq,
                    left: Box::new(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("len".into()),
                                span: callee_span,
                             id: Default::default() }),
                            args: vec![CallArg { name: None, value: lowered_target }],
                        },
                        span: sp,
                     id: Default::default() }),
                    right: Box::new(Expr {
                        kind: ExprKind::Int(0),
                        span: sp,
                     id: Default::default() }),
                },
                span: sp,
             id: Default::default() }),
            ("List", "push", 1) | ("List", "pop", 0) | ("List", "clear", 0) | ("List", "extend", 1) => {
                let mut elem_ty = rargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
                if elem_ty.display_name() == "Any" && field == "push" {
                    elem_ty = self.infer_expr_ty(&args[0].value, var_types);
                } else if elem_ty.display_name() == "Any" && field == "extend" {
                    if let TypeExpr::Named { name: on, args: oa, .. } =
                        self.resolve_alias(&self.infer_expr_ty(&args[0].value, var_types))
                    {
                        if on == "List" {
                            if let Some(et) = oa.first() {
                                elem_ty = et.clone();
                            }
                        }
                    }
                }
                let final_fn = self.ensure_builtin_list_method(field, &elem_ty, sp);
                let lowered_args: Vec<CallArg> = match field {
                    "push" => vec![CallArg {
                        name: None,
                        value: self.lower_expr(&args[0].value, var_types, ret_ty, Some(&elem_ty)),
                    }],
                    "extend" => {
                        let list_ty = generic_ty("List", vec![elem_ty.clone()]);
                        vec![CallArg {
                            name: None,
                            value: self.lower_expr(&args[0].value, var_types, ret_ty, Some(&list_ty)),
                        }]
                    }
                    _ => Vec::new(),
                };
                if Self::place_needs_rmw_for_inout(raw_target) {
                    return Some(self.lower_place_rmw_method_call(
                        raw_target,
                        &final_fn,
                        lowered_args,
                        callee_span,
                        sp,
                        var_types,
                        ret_ty,
                    ));
                }
                if let ExprKind::Ident(cell_var) = &raw_target.kind {
                    if let Some(inner_ty) = self.boxed_cells.get(cell_var).cloned() {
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
                        let mcall = Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr {
                                    kind: ExprKind::Ident(final_fn.clone()),
                                    span: callee_span,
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
                                                kind: ExprKind::Ident(cell_var.clone()),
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
                        return Some(Expr {
                            kind: ExprKind::Block(Block {
                                stmts: bstmts,
                                tail: btail,
                                span: sp,
                            }),
                            span: sp,
                         id: Default::default() });
                    }
                }
                let mut full_args = Vec::with_capacity(lowered_args.len() + 1);
                full_args.push(CallArg {
                    name: None,
                    value: lowered_target,
                });
                full_args.extend(lowered_args);
                Some(Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr {
                            kind: ExprKind::Ident(final_fn),
                            span: callee_span,
                         id: Default::default() }),
                        args: full_args,
                    },
                    span: sp,
                 id: Default::default() })
            }
            ("Option", "is_some", 0) | ("Option", "is_none", 0) => {
                let some_val = field == "is_some";
                Some(Expr {
                    kind: ExprKind::Match {
                        scrutinee: Box::new(lowered_target),
                        arms: vec![
                            MatchArm {
                                patterns: vec![Pattern::Variant {
                                    name: "Some".into(),
                                    binding: Some("_".into()),
                                    span: sp,
                                }],
                                guard: None,
                                body: Expr {
                                    kind: ExprKind::Bool(some_val),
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
                                    kind: ExprKind::Bool(!some_val),
                                    span: sp,
                                 id: Default::default() },
                                span: sp,
                            },
                        ],
                    },
                    span: sp,
                 id: Default::default() })
            }
            ("Option", "unwrap_or", 1) => {
                let inner_ty = rargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
                let exp_fb = (inner_ty.display_name() != "Any").then_some(&inner_ty);
                let fb = self.lower_expr(&args[0].value, var_types, ret_ty, exp_fb);
                let id = self.fresh_id();
                let fb_var = format!("__fb_{}", id);
                let u_var = format!("__u_{}", id);
                Some(Expr {
                    kind: ExprKind::Block(Block {
                        stmts: vec![Stmt::Let {
                            name: fb_var.clone(),
                            ty: exp_fb.cloned(),
                            value: fb,
                            is_mut: false,
                            span: sp,
                        }],
                        tail: Some(Box::new(Expr {
                            kind: ExprKind::Match {
                                scrutinee: Box::new(lowered_target),
                                arms: vec![
                                    MatchArm {
                                        patterns: vec![Pattern::Variant {
                                            name: "Some".into(),
                                            binding: Some(u_var.clone()),
                                            span: sp,
                                        }],
                                        guard: None,
                                        body: Expr {
                                            kind: ExprKind::Ident(u_var),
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
                                            kind: ExprKind::Ident(fb_var),
                                            span: sp,
                                         id: Default::default() },
                                        span: sp,
                                    },
                                ],
                            },
                            span: sp,
                         id: Default::default() })),
                        span: sp,
                    }),
                    span: sp,
                 id: Default::default() })
            }
            ("Option", "ok_or", 1) => {
                let ok_ty = rargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
                let err_val = self.lower_expr(&args[0].value, var_types, ret_ty, None);
                let err_ty = self.infer_expr_ty(&err_val, var_types);
                let res_ty = generic_ty("Result", vec![ok_ty, err_ty.clone()]);
                let id = self.fresh_id();
                let ev_var = format!("__okor_e_{}", id);
                let u_var = format!("__okor_v_{}", id);
                let out_var = format!("__okor_r_{}", id);
                let m_expr = Expr {
                    kind: ExprKind::Match {
                        scrutinee: Box::new(lowered_target),
                        arms: vec![
                            MatchArm {
                                patterns: vec![Pattern::Variant {
                                    name: "Some".into(),
                                    binding: Some(u_var.clone()),
                                    span: sp,
                                }],
                                guard: None,
                                body: Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Ident("Ok".into()),
                                            span: sp,
                                         id: Default::default() }),
                                        args: vec![CallArg {
                                            name: None,
                                            value: Expr {
                                                kind: ExprKind::Ident(u_var),
                                                span: sp,
                                             id: Default::default() },
                                        }],
                                    },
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
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Ident("Err".into()),
                                            span: sp,
                                         id: Default::default() }),
                                        args: vec![CallArg {
                                            name: None,
                                            value: Expr {
                                                kind: ExprKind::Ident(ev_var.clone()),
                                                span: sp,
                                             id: Default::default() },
                                        }],
                                    },
                                    span: sp,
                                 id: Default::default() },
                                span: sp,
                            },
                        ],
                    },
                    span: sp,
                 id: Default::default() };
                Some(Expr {
                    kind: ExprKind::Block(Block {
                        stmts: vec![
                            Stmt::Let {
                                name: ev_var,
                                ty: (err_ty.display_name() != "Any").then_some(err_ty),
                                value: err_val,
                                is_mut: false,
                                span: sp,
                            },
                            Stmt::Let {
                                name: out_var.clone(),
                                ty: Some(res_ty),
                                value: m_expr,
                                is_mut: false,
                                span: sp,
                            },
                        ],
                        tail: Some(Box::new(Expr {
                            kind: ExprKind::Ident(out_var),
                            span: sp,
                         id: Default::default() })),
                        span: sp,
                    }),
                    span: sp,
                 id: Default::default() })
            }
            ("Result", "is_ok", 0) | ("Result", "is_err", 0) => {
                let ok_val = field == "is_ok";
                Some(Expr {
                    kind: ExprKind::Match {
                        scrutinee: Box::new(lowered_target),
                        arms: vec![
                            MatchArm {
                                patterns: vec![Pattern::Variant {
                                    name: "Ok".into(),
                                    binding: Some("_".into()),
                                    span: sp,
                                }],
                                guard: None,
                                body: Expr {
                                    kind: ExprKind::Bool(ok_val),
                                    span: sp,
                                 id: Default::default() },
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant {
                                    name: "Err".into(),
                                    binding: Some("_".into()),
                                    span: sp,
                                }],
                                guard: None,
                                body: Expr {
                                    kind: ExprKind::Bool(!ok_val),
                                    span: sp,
                                 id: Default::default() },
                                span: sp,
                            },
                        ],
                    },
                    span: sp,
                 id: Default::default() })
            }
            ("Result", "unwrap_or", 1) => {
                let ok_ty = rargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
                let exp_fb = (ok_ty.display_name() != "Any").then_some(&ok_ty);
                let fb = self.lower_expr(&args[0].value, var_types, ret_ty, exp_fb);
                let id = self.fresh_id();
                let fb_var = format!("__fb_{}", id);
                let u_var = format!("__u_{}", id);
                Some(Expr {
                    kind: ExprKind::Block(Block {
                        stmts: vec![Stmt::Let {
                            name: fb_var.clone(),
                            ty: exp_fb.cloned(),
                            value: fb,
                            is_mut: false,
                            span: sp,
                        }],
                        tail: Some(Box::new(Expr {
                            kind: ExprKind::Match {
                                scrutinee: Box::new(lowered_target),
                                arms: vec![
                                    MatchArm {
                                        patterns: vec![Pattern::Variant {
                                            name: "Ok".into(),
                                            binding: Some(u_var.clone()),
                                            span: sp,
                                        }],
                                        guard: None,
                                        body: Expr {
                                            kind: ExprKind::Ident(u_var),
                                            span: sp,
                                         id: Default::default() },
                                        span: sp,
                                    },
                                    MatchArm {
                                        patterns: vec![Pattern::Variant {
                                            name: "Err".into(),
                                            binding: Some("_".into()),
                                            span: sp,
                                        }],
                                        guard: None,
                                        body: Expr {
                                            kind: ExprKind::Ident(fb_var),
                                            span: sp,
                                         id: Default::default() },
                                        span: sp,
                                    },
                                ],
                            },
                            span: sp,
                         id: Default::default() })),
                        span: sp,
                    }),
                    span: sp,
                 id: Default::default() })
            }
            ("Result", "ok", 0) | ("Result", "err", 0) => {
                let want_ok = field == "ok";
                let elem_ty = if want_ok {
                    rargs.first().cloned().unwrap_or_else(|| named_ty("Any"))
                } else {
                    rargs.get(1).cloned().unwrap_or_else(|| named_ty("Any"))
                };
                let opt_ty = generic_ty("Option", vec![elem_ty]);
                let id = self.fresh_id();
                let v_var = format!("__ro_{}", id);
                let out_var = format!("__ro_out_{}", id);
                let ok_arm = MatchArm {
                    patterns: vec![Pattern::Variant {
                        name: "Ok".into(),
                        binding: Some(if want_ok { v_var.clone() } else { "_".into() }),
                        span: sp,
                    }],
                    guard: None,
                    body: if want_ok {
                        Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr {
                                    kind: ExprKind::Ident("Some".into()),
                                    span: sp,
                                 id: Default::default() }),
                                args: vec![CallArg {
                                    name: None,
                                    value: Expr {
                                        kind: ExprKind::Ident(v_var.clone()),
                                        span: sp,
                                     id: Default::default() },
                                }],
                            },
                            span: sp,
                         id: Default::default() }
                    } else {
                        Expr {
                            kind: ExprKind::Ident("None".into()),
                            span: sp,
                         id: Default::default() }
                    },
                    span: sp,
                };
                let err_arm = MatchArm {
                    patterns: vec![Pattern::Variant {
                        name: "Err".into(),
                        binding: Some(if want_ok { "_".into() } else { v_var.clone() }),
                        span: sp,
                    }],
                    guard: None,
                    body: if want_ok {
                        Expr {
                            kind: ExprKind::Ident("None".into()),
                            span: sp,
                         id: Default::default() }
                    } else {
                        Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr {
                                    kind: ExprKind::Ident("Some".into()),
                                    span: sp,
                                 id: Default::default() }),
                                args: vec![CallArg {
                                    name: None,
                                    value: Expr {
                                        kind: ExprKind::Ident(v_var),
                                        span: sp,
                                     id: Default::default() },
                                }],
                            },
                            span: sp,
                         id: Default::default() }
                    },
                    span: sp,
                };
                let m_expr = Expr {
                    kind: ExprKind::Match {
                        scrutinee: Box::new(lowered_target),
                        arms: vec![ok_arm, err_arm],
                    },
                    span: sp,
                 id: Default::default() };
                Some(Expr {
                    kind: ExprKind::Block(Block {
                        stmts: vec![Stmt::Let {
                            name: out_var.clone(),
                            ty: Some(opt_ty),
                            value: m_expr,
                            is_mut: false,
                            span: sp,
                        }],
                        tail: Some(Box::new(Expr {
                            kind: ExprKind::Ident(out_var),
                            span: sp,
                         id: Default::default() })),
                        span: sp,
                    }),
                    span: sp,
                 id: Default::default() })
            }
            ("Bytes" | "Text", _, _) => self.lower_builtin_bytes_text_method(
                tname,
                field,
                raw_target,
                lowered_target,
                args,
                var_types,
                ret_ty,
                callee_span,
                sp,
            ),
            ("List" | "Option" | "Result", _, _) => self.lower_combinator_method(
                tname,
                rargs,
                field,
                lowered_target,
                args,
                var_types,
                ret_ty,
                expected_ty,
                sp,
            ),
            _ => self.lower_builtin_scalar_ptr_sync_method(
                tname,
                rargs,
                field,
                lowered_target,
                args,
                var_types,
                ret_ty,
                callee_span,
                sp,
            ),
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn apply_combinator_cb(
        &mut self,
        cb_expr: &Expr,
        arg_vals: Vec<(Expr, TypeExpr)>,
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        expected_out_ty: Option<&TypeExpr>,
        sp: Span,
    ) -> Expr {
        if let ExprKind::Lambda { params, body, .. } = &cb_expr.kind {
            if params.len() == arg_vals.len() && !expr_contains_return(body) {
                let mut inner_vars = var_types.clone();
                let mut bstmts = Vec::with_capacity(params.len());
                for (p, (aval, aty)) in params.iter().zip(arg_vals.into_iter()) {
                    let eff_ty = p
                        .ty
                        .as_ref()
                        .filter(|t| t.display_name() != "Any")
                        .cloned()
                        .unwrap_or(aty);
                    if p.name != "_" {
                        inner_vars.insert(p.name.clone(), eff_ty.clone());
                    }
                    bstmts.push(Stmt::Let {
                        name: p.name.clone(),
                        ty: (eff_ty.display_name() != "Any").then_some(eff_ty),
                        value: aval,
                        is_mut: false,
                        span: sp,
                    });
                }
                let lowered_body = self.lower_expr(body, &inner_vars, ret_ty, expected_out_ty);
                return Expr {
                    kind: ExprKind::Block(Block {
                        stmts: bstmts,
                        tail: Some(Box::new(lowered_body)),
                        span: sp,
                    }),
                    span: sp,
                 id: Default::default() };
            }
        }
        let mut inner_vars = var_types.clone();
        let mut call_args = Vec::with_capacity(arg_vals.len());
        let mut bstmts = Vec::new();
        for (aval, aty) in arg_vals {
            match &aval.kind {
                ExprKind::Ident(s) => {
                    if !inner_vars.contains_key(s) && aty.display_name() != "Any" {
                        inner_vars.insert(s.clone(), aty);
                    }
                    call_args.push(CallArg { name: None, value: aval });
                }
                _ => {
                    let aid = self.fresh_id();
                    let aname = format!("__cba_{}", aid);
                    if aty.display_name() != "Any" {
                        inner_vars.insert(aname.clone(), aty.clone());
                    }
                    bstmts.push(Stmt::Let {
                        name: aname.clone(),
                        ty: (aty.display_name() != "Any").then_some(aty),
                        value: aval,
                        is_mut: false,
                        span: sp,
                    });
                    call_args.push(CallArg {
                        name: None,
                        value: Expr { kind: ExprKind::Ident(aname), span: sp , id: Default::default() },
                    });
                }
            }
        }
        let call_ast = Expr {
            kind: ExprKind::Call {
                callee: Box::new(cb_expr.clone()),
                args: call_args,
            },
            span: sp,
         id: Default::default() };
        let lowered_call = self.lower_expr(&call_ast, &inner_vars, ret_ty, expected_out_ty);
        if bstmts.is_empty() {
            lowered_call
        } else {
            Expr {
                kind: ExprKind::Block(Block {
                    stmts: bstmts,
                    tail: Some(Box::new(lowered_call)),
                    span: sp,
                }),
                span: sp,
             id: Default::default() }
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn lower_combinator_method(
        &mut self,
        tname: &str,
        rargs: &[TypeExpr],
        field: &str,
        lowered_target: Expr,
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        expected_ty: Option<&TypeExpr>,
        sp: Span,
    ) -> Option<Expr> {
        let mk_id = |n: String| Expr { kind: ExprKind::Ident(n), span: sp , id: Default::default() };
        let mk_wrap = |ctor: &str, inner: Expr| Expr {
            kind: ExprKind::Call {
                callee: Box::new(Expr { kind: ExprKind::Ident(ctor.into()), span: sp , id: Default::default() }),
                args: vec![CallArg { name: None, value: inner }],
            },
            span: sp,
         id: Default::default() };
        match (tname, field, args.len()) {
            ("Option", "map" | "and_then" | "filter" | "unwrap_or_else" | "or_else", 1) => {
                let inner_ty = rargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
                let cb = &args[0].value;
                let id = self.fresh_id();
                let v_var = format!("__cv_{}", id);
                let out_var = format!("__cout_{}", id);
                let (some_body, none_body, out_ty) = match field {
                    "map" => {
                        let mut u_ty = self.infer_combinator_cb_ret_ty(cb, &[inner_ty.clone()], var_types);
                        if u_ty.display_name() == "Any" {
                            if let Some(TypeExpr::Named { name, args: ea, .. }) = expected_ty {
                                if name == "Option" {
                                    if let Some(t0) = ea.first() {
                                        u_ty = t0.clone();
                                    }
                                }
                            }
                        }
                        let exp_u = (u_ty.display_name() != "Any").then_some(&u_ty);
                        let mapped = self.apply_combinator_cb(
                            cb,
                            vec![(mk_id(v_var.clone()), inner_ty.clone())],
                            var_types,
                            ret_ty,
                            exp_u,
                            sp,
                        );
                        (
                            mk_wrap("Some", mapped),
                            mk_id("None".into()),
                            generic_ty("Option", vec![u_ty]),
                        )
                    }
                    "and_then" => {
                        let mut o_ty = self.infer_combinator_cb_ret_ty(cb, &[inner_ty.clone()], var_types);
                        if o_ty.display_name() == "Any" {
                            if let Some(exp) = expected_ty {
                                o_ty = exp.clone();
                            }
                        }
                        let exp_o = (o_ty.display_name() != "Any").then_some(&o_ty);
                        let res = self.apply_combinator_cb(
                            cb,
                            vec![(mk_id(v_var.clone()), inner_ty.clone())],
                            var_types,
                            ret_ty,
                            exp_o,
                            sp,
                        );
                        (res, mk_id("None".into()), o_ty)
                    }
                    "filter" => {
                        let cond = self.apply_combinator_cb(
                            cb,
                            vec![(mk_id(v_var.clone()), inner_ty.clone())],
                            var_types,
                            ret_ty,
                            Some(&named_ty("Bool")),
                            sp,
                        );
                        let if_expr = Expr {
                            kind: ExprKind::If {
                                cond: Box::new(cond),
                                then_block: Block {
                                    stmts: vec![],
                                    tail: Some(Box::new(mk_wrap("Some", mk_id(v_var.clone())))),
                                    span: sp,
                                },
                                else_branch: Some(Box::new(Expr {
                                    kind: ExprKind::Block(Block {
                                        stmts: vec![],
                                        tail: Some(Box::new(mk_id("None".into()))),
                                        span: sp,
                                    }),
                                    span: sp,
                                 id: Default::default() })),
                            },
                            span: sp,
                         id: Default::default() };
                        (if_expr, mk_id("None".into()), generic_ty("Option", vec![inner_ty.clone()]))
                    }
                    "unwrap_or_else" => {
                        let mut o_ty = inner_ty.clone();
                        if o_ty.display_name() == "Any" {
                            o_ty = self.infer_combinator_cb_ret_ty(cb, &[], var_types);
                        }
                        let exp_o = (o_ty.display_name() != "Any").then_some(&o_ty);
                        let fb = self.apply_combinator_cb(cb, vec![], var_types, ret_ty, exp_o, sp);
                        (mk_id(v_var.clone()), fb, o_ty)
                    }
                    "or_else" => {
                        let o_ty = if inner_ty.display_name() != "Any" {
                            generic_ty("Option", vec![inner_ty.clone()])
                        } else {
                            self.infer_combinator_cb_ret_ty(cb, &[], var_types)
                        };
                        let exp_o = (o_ty.display_name() != "Any").then_some(&o_ty);
                        let fb = self.apply_combinator_cb(cb, vec![], var_types, ret_ty, exp_o, sp);
                        (mk_wrap("Some", mk_id(v_var.clone())), fb, o_ty)
                    }
                    _ => return None,
                };
                let m_expr = Expr {
                    kind: ExprKind::Match {
                        scrutinee: Box::new(lowered_target),
                        arms: vec![
                            MatchArm {
                                patterns: vec![Pattern::Variant {
                                    name: "Some".into(),
                                    binding: Some(v_var),
                                    span: sp,
                                }],
                                guard: None,
                                body: some_body,
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant {
                                    name: "None".into(),
                                    binding: None,
                                    span: sp,
                                }],
                                guard: None,
                                body: none_body,
                                span: sp,
                            },
                        ],
                    },
                    span: sp,
                 id: Default::default() };
                Some(Expr {
                    kind: ExprKind::Block(Block {
                        stmts: vec![Stmt::Let {
                            name: out_var.clone(),
                            ty: (out_ty.display_name() != "Any").then_some(out_ty),
                            value: m_expr,
                            is_mut: false,
                            span: sp,
                        }],
                        tail: Some(Box::new(mk_id(out_var))),
                        span: sp,
                    }),
                    span: sp,
                 id: Default::default() })
            }
            ("Result", "map" | "map_err" | "and_then" | "unwrap_or_else" | "or_else", 1) => {
                let ok_ty = rargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
                let err_ty = rargs.get(1).cloned().unwrap_or_else(|| named_ty("Any"));
                let cb = &args[0].value;
                let id = self.fresh_id();
                let v_var = format!("__cv_{}", id);
                let e_var = format!("__ce_{}", id);
                let out_var = format!("__cout_{}", id);
                let (ok_body, err_body, out_ty) = match field {
                    "map" => {
                        let u_ty = self.infer_combinator_cb_ret_ty(cb, &[ok_ty.clone()], var_types);
                        let exp_u = (u_ty.display_name() != "Any").then_some(&u_ty);
                        let mapped = self.apply_combinator_cb(
                            cb,
                            vec![(mk_id(v_var.clone()), ok_ty.clone())],
                            var_types,
                            ret_ty,
                            exp_u,
                            sp,
                        );
                        (
                            mk_wrap("Ok", mapped),
                            mk_wrap("Err", mk_id(e_var.clone())),
                            generic_ty("Result", vec![u_ty, err_ty.clone()]),
                        )
                    }
                    "map_err" => {
                        let f_ty = self.infer_combinator_cb_ret_ty(cb, &[err_ty.clone()], var_types);
                        let exp_f = (f_ty.display_name() != "Any").then_some(&f_ty);
                        let mapped = self.apply_combinator_cb(
                            cb,
                            vec![(mk_id(e_var.clone()), err_ty.clone())],
                            var_types,
                            ret_ty,
                            exp_f,
                            sp,
                        );
                        (
                            mk_wrap("Ok", mk_id(v_var.clone())),
                            mk_wrap("Err", mapped),
                            generic_ty("Result", vec![ok_ty.clone(), f_ty]),
                        )
                    }
                    "and_then" => {
                        let mut o_ty = self.infer_combinator_cb_ret_ty(cb, &[ok_ty.clone()], var_types);
                        if o_ty.display_name() == "Any" {
                            if let Some(exp) = expected_ty {
                                o_ty = exp.clone();
                            }
                        }
                        let exp_o = (o_ty.display_name() != "Any").then_some(&o_ty);
                        let res = self.apply_combinator_cb(
                            cb,
                            vec![(mk_id(v_var.clone()), ok_ty.clone())],
                            var_types,
                            ret_ty,
                            exp_o,
                            sp,
                        );
                        (res, mk_wrap("Err", mk_id(e_var.clone())), o_ty)
                    }
                    "unwrap_or_else" => {
                        let mut o_ty = ok_ty.clone();
                        if o_ty.display_name() == "Any" {
                            o_ty = self.infer_combinator_cb_ret_ty(cb, &[err_ty.clone()], var_types);
                        }
                        let exp_o = (o_ty.display_name() != "Any").then_some(&o_ty);
                        let fb = self.apply_combinator_cb(
                            cb,
                            vec![(mk_id(e_var.clone()), err_ty.clone())],
                            var_types,
                            ret_ty,
                            exp_o,
                            sp,
                        );
                        (mk_id(v_var.clone()), fb, o_ty)
                    }
                    "or_else" => {
                        let mut o_ty = self.infer_combinator_cb_ret_ty(cb, &[err_ty.clone()], var_types);
                        if o_ty.display_name() == "Any" {
                            if let Some(exp) = expected_ty {
                                o_ty = exp.clone();
                            }
                        }
                        let exp_o = (o_ty.display_name() != "Any").then_some(&o_ty);
                        let fb = self.apply_combinator_cb(
                            cb,
                            vec![(mk_id(e_var.clone()), err_ty.clone())],
                            var_types,
                            ret_ty,
                            exp_o,
                            sp,
                        );
                        (mk_wrap("Ok", mk_id(v_var.clone())), fb, o_ty)
                    }
                    _ => return None,
                };
                let m_expr = Expr {
                    kind: ExprKind::Match {
                        scrutinee: Box::new(lowered_target),
                        arms: vec![
                            MatchArm {
                                patterns: vec![Pattern::Variant {
                                    name: "Ok".into(),
                                    binding: Some(v_var),
                                    span: sp,
                                }],
                                guard: None,
                                body: ok_body,
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant {
                                    name: "Err".into(),
                                    binding: Some(e_var),
                                    span: sp,
                                }],
                                guard: None,
                                body: err_body,
                                span: sp,
                            },
                        ],
                    },
                    span: sp,
                 id: Default::default() };
                Some(Expr {
                    kind: ExprKind::Block(Block {
                        stmts: vec![Stmt::Let {
                            name: out_var.clone(),
                            ty: (out_ty.display_name() != "Any").then_some(out_ty),
                            value: m_expr,
                            is_mut: false,
                            span: sp,
                        }],
                        tail: Some(Box::new(mk_id(out_var))),
                        span: sp,
                    }),
                    span: sp,
                 id: Default::default() })
            }
            ("List", "map" | "filter" | "any" | "all", 1) | ("List", "fold", 2) => {
                let elem_ty = rargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
                let id = self.fresh_id();
                let src_var = format!("__csrc_{}", id);
                let len_var = format!("__clen_{}", id);
                let idx_var = format!("__ci_{}", id);
                let el_var = format!("__cel_{}", id);
                let out_var = format!("__cout_{}", id);
                let src_list_ty = generic_ty("List", vec![elem_ty.clone()]);
                let mut loop_vars = var_types.clone();
                loop_vars.insert(src_var.clone(), src_list_ty.clone());
                loop_vars.insert(len_var.clone(), named_ty("Int"));
                loop_vars.insert(idx_var.clone(), named_ty("Int"));
                loop_vars.insert(el_var.clone(), elem_ty.clone());

                let cb_raw = if field == "fold" { &args[1].value } else { &args[0].value };
                let mut pre_stmts = vec![
                    Stmt::Let {
                        name: src_var.clone(),
                        ty: Some(src_list_ty),
                        value: lowered_target,
                        is_mut: false,
                        span: sp,
                    },
                    Stmt::Let {
                        name: len_var.clone(),
                        ty: Some(named_ty("Int")),
                        value: Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(mk_id("len".into())),
                                args: vec![CallArg { name: None, value: mk_id(src_var.clone()) }],
                            },
                            span: sp,
                         id: Default::default() },
                        is_mut: false,
                        span: sp,
                    },
                    Stmt::Let {
                        name: idx_var.clone(),
                        ty: Some(named_ty("Int")),
                        value: Expr { kind: ExprKind::Int(0), span: sp , id: Default::default() },
                        is_mut: true,
                        span: sp,
                    },
                ];
                let cb_eff = if matches!(cb_raw.kind, ExprKind::Lambda { .. } | ExprKind::Ident(_)) {
                    cb_raw.clone()
                } else {
                    let cb_var = format!("__ccb_{}", id);
                    let cb_ty = self.infer_expr_ty(cb_raw, var_types);
                    let lcb = self.lower_expr(cb_raw, var_types, ret_ty, None);
                    if cb_ty.display_name() != "Any" {
                        loop_vars.insert(cb_var.clone(), cb_ty.clone());
                    }
                    pre_stmts.push(Stmt::Let {
                        name: cb_var.clone(),
                        ty: (cb_ty.display_name() != "Any").then_some(cb_ty),
                        value: lcb,
                        is_mut: false,
                        span: sp,
                    });
                    mk_id(cb_var)
                };

                let el_stmt = Stmt::Let {
                    name: el_var.clone(),
                    ty: (elem_ty.display_name() != "Any").then_some(elem_ty.clone()),
                    value: Expr {
                        kind: ExprKind::Index {
                            target: Box::new(mk_id(src_var.clone())),
                            index: Box::new(mk_id(idx_var.clone())),
                        },
                        span: sp,
                     id: Default::default() },
                    is_mut: false,
                    span: sp,
                };
                let inc_stmt = Stmt::Assign {
                    target: mk_id(idx_var.clone()),
                    op: AssignOp::Set,
                    value: Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Add,
                            left: Box::new(mk_id(idx_var.clone())),
                            right: Box::new(Expr { kind: ExprKind::Int(1), span: sp , id: Default::default() }),
                        },
                        span: sp,
                     id: Default::default() },
                    span: sp,
                 id: Default::default() };

                let mut body_stmts = vec![el_stmt];
                match field {
                    "map" => {
                        let mut u_ty = self.infer_combinator_cb_ret_ty(&cb_eff, &[elem_ty.clone()], &loop_vars);
                        if u_ty.display_name() == "Any" {
                            if let Some(TypeExpr::Named { name, args: ea, .. }) = expected_ty {
                                if name == "List" {
                                    if let Some(t0) = ea.first() {
                                        u_ty = t0.clone();
                                    }
                                }
                            }
                        }
                        let out_list_ty = generic_ty("List", vec![u_ty.clone()]);
                        loop_vars.insert(out_var.clone(), out_list_ty.clone());
                        pre_stmts.push(Stmt::Let {
                            name: out_var.clone(),
                            ty: Some(out_list_ty),
                            value: Expr { kind: ExprKind::List(vec![]), span: sp , id: Default::default() },
                            is_mut: true,
                            span: sp,
                        });
                        let exp_u = (u_ty.display_name() != "Any").then_some(&u_ty);
                        let mapped = self.apply_combinator_cb(
                            &cb_eff,
                            vec![(mk_id(el_var), elem_ty)],
                            &loop_vars,
                            ret_ty,
                            exp_u,
                            sp,
                        );
                        body_stmts.push(Stmt::Assign {
                            target: mk_id(out_var.clone()),
                            op: AssignOp::Set,
                            value: Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(mk_id("push".into())),
                                    args: vec![
                                        CallArg { name: None, value: mk_id(out_var.clone()) },
                                        CallArg { name: None, value: mapped },
                                    ],
                                },
                                span: sp,
                             id: Default::default() },
                            span: sp,
                         id: Default::default() });
                    }
                    "filter" => {
                        let out_list_ty = generic_ty("List", vec![elem_ty.clone()]);
                        loop_vars.insert(out_var.clone(), out_list_ty.clone());
                        pre_stmts.push(Stmt::Let {
                            name: out_var.clone(),
                            ty: Some(out_list_ty),
                            value: Expr { kind: ExprKind::List(vec![]), span: sp , id: Default::default() },
                            is_mut: true,
                            span: sp,
                        });
                        let pred = self.apply_combinator_cb(
                            &cb_eff,
                            vec![(mk_id(el_var.clone()), elem_ty)],
                            &loop_vars,
                            ret_ty,
                            Some(&named_ty("Bool")),
                            sp,
                        );
                        body_stmts.push(Stmt::Expr {
                            expr: Expr {
                                kind: ExprKind::If {
                                    cond: Box::new(pred),
                                    then_block: Block {
                                        stmts: vec![Stmt::Assign {
                                            target: mk_id(out_var.clone()),
                                            op: AssignOp::Set,
                                            value: Expr {
                                                kind: ExprKind::Call {
                                                    callee: Box::new(mk_id("push".into())),
                                                    args: vec![
                                                        CallArg { name: None, value: mk_id(out_var.clone()) },
                                                        CallArg { name: None, value: mk_id(el_var) },
                                                    ],
                                                },
                                                span: sp,
                                             id: Default::default() },
                                            span: sp,
                                         id: Default::default() }],
                                        tail: None,
                                        span: sp,
                                    },
                                    else_branch: None,
                                },
                                span: sp,
                             id: Default::default() },
                            is_discard: false,
                            span: sp,
                        });
                    }
                    "fold" => {
                        let mut acc_ty = self.infer_expr_ty(&args[0].value, var_types);
                        if acc_ty.display_name() == "Any" {
                            if let Some(exp) = expected_ty {
                                acc_ty = exp.clone();
                            }
                        }
                        let exp_acc = (acc_ty.display_name() != "Any").then_some(&acc_ty);
                        let init_val = self.lower_expr(&args[0].value, var_types, ret_ty, exp_acc);
                        if acc_ty.display_name() != "Any" {
                            loop_vars.insert(out_var.clone(), acc_ty.clone());
                        }
                        pre_stmts.push(Stmt::Let {
                            name: out_var.clone(),
                            ty: (acc_ty.display_name() != "Any").then_some(acc_ty.clone()),
                            value: init_val,
                            is_mut: true,
                            span: sp,
                        });
                        let next_acc = self.apply_combinator_cb(
                            &cb_eff,
                            vec![(mk_id(out_var.clone()), acc_ty.clone()), (mk_id(el_var), elem_ty)],
                            &loop_vars,
                            ret_ty,
                            exp_acc,
                            sp,
                        );
                        body_stmts.push(Stmt::Assign {
                            target: mk_id(out_var.clone()),
                            op: AssignOp::Set,
                            value: next_acc,
                            span: sp,
                         id: Default::default() });
                    }
                    "any" | "all" => {
                        let is_any = field == "any";
                        loop_vars.insert(out_var.clone(), named_ty("Bool"));
                        pre_stmts.push(Stmt::Let {
                            name: out_var.clone(),
                            ty: Some(named_ty("Bool")),
                            value: Expr { kind: ExprKind::Bool(!is_any), span: sp , id: Default::default() },
                            is_mut: true,
                            span: sp,
                        });
                        let pred = self.apply_combinator_cb(
                            &cb_eff,
                            vec![(mk_id(el_var), elem_ty)],
                            &loop_vars,
                            ret_ty,
                            Some(&named_ty("Bool")),
                            sp,
                        );
                        let trigger = if is_any {
                            pred
                        } else {
                            Expr {
                                kind: ExprKind::Unary { op: UnOp::Not, expr: Box::new(pred) },
                                span: sp,
                             id: Default::default() }
                        };
                        body_stmts.push(Stmt::Expr {
                            expr: Expr {
                                kind: ExprKind::If {
                                    cond: Box::new(trigger),
                                    then_block: Block {
                                        stmts: vec![
                                            Stmt::Assign {
                                                target: mk_id(out_var.clone()),
                                                op: AssignOp::Set,
                                                value: Expr { kind: ExprKind::Bool(is_any), span: sp , id: Default::default() },
                                                span: sp,
                                             id: Default::default() },
                                            Stmt::Break { label: None, value: None, span: sp },
                                        ],
                                        tail: None,
                                        span: sp,
                                    },
                                    else_branch: None,
                                },
                                span: sp,
                             id: Default::default() },
                            is_discard: false,
                            span: sp,
                        });
                    }
                    _ => return None,
                }
                body_stmts.push(inc_stmt);
                pre_stmts.push(Stmt::While {
                    label: None,
                    cond: Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Lt,
                            left: Box::new(mk_id(idx_var)),
                            right: Box::new(mk_id(len_var)),
                        },
                        span: sp,
                     id: Default::default() },
                    invariants: vec![],
                    decreases: None,
                    body: Block { stmts: body_stmts, tail: None, span: sp },
                    span: sp,
                });
                Some(Expr {
                    kind: ExprKind::Block(Block {
                        stmts: pre_stmts,
                        tail: Some(Box::new(mk_id(out_var))),
                        span: sp,
                    }),
                    span: sp,
                 id: Default::default() })
            }
            _ => None,
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_index_or_slice_expr(
        &mut self,
        target: &Expr,
        index: &Expr,
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        sp: Span,
        expr_id: NodeId,
    ) -> Expr {
        let lt = self.lower_expr(target, var_types, ret_ty, None);
        // Authoritative Typed HIR dispatch (`taut-verify` is the single source of truth for
        // `Index` resolution; duplicate user-op type re-inference in `taut-lower` is eliminated).
        if let Some(resolved) = self.hir.index_ops.get(&expr_id).cloned() {
            match resolved.kind {
                IndexTargetKind::TextSlice => {
                    if let ExprKind::Range { start, end } = &index.kind {
                        let ls = self.lower_expr(start, var_types, ret_ty, Some(&named_ty("Int")));
                        let le = self.lower_expr(end, var_types, ret_ty, Some(&named_ty("Int")));
                        return Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr {
                                    kind: ExprKind::Ident("str_slice".into()),
                                    span: sp,
                                    id: NodeId::DUMMY,
                                }),
                                args: vec![
                                    CallArg { name: None, value: lt },
                                    CallArg { name: None, value: ls },
                                    CallArg { name: None, value: le },
                                ],
                            },
                            span: sp,
                            id: expr_id,
                        };
                    }
                }
                IndexTargetKind::BytesRangeSlice => {
                    if let ExprKind::Range { start, end } = &index.kind {
                        let ls = self.lower_expr(start, var_types, ret_ty, Some(&named_ty("Int")));
                        let le = self.lower_expr(end, var_types, ret_ty, Some(&named_ty("Int")));
                        let helper = self.ensure_builtin_bytes_slice_copy(sp);
                        return Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr {
                                    kind: ExprKind::Ident(helper),
                                    span: sp,
                                    id: NodeId::DUMMY,
                                }),
                                args: vec![
                                    CallArg { name: None, value: lt },
                                    CallArg { name: None, value: ls },
                                    CallArg { name: None, value: le },
                                ],
                            },
                            span: sp,
                            id: expr_id,
                        };
                    }
                }
                IndexTargetKind::ListRangeSlice { .. } => {
                    if let ExprKind::Range { start, end } = &index.kind {
                        let ls = self.lower_expr(start, var_types, ret_ty, Some(&named_ty("Int")));
                        let le = self.lower_expr(end, var_types, ret_ty, Some(&named_ty("Int")));
                        return Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr {
                                    kind: ExprKind::Ident("list_slice".into()),
                                    span: sp,
                                    id: NodeId::DUMMY,
                                }),
                                args: vec![
                                    CallArg { name: None, value: lt },
                                    CallArg { name: None, value: ls },
                                    CallArg { name: None, value: le },
                                ],
                            },
                            span: sp,
                            id: expr_id,
                        };
                    }
                }
                IndexTargetKind::Bytes => {
                    let li = self.lower_expr(index, var_types, ret_ty, None);
                    return Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("bytes_get".into()),
                                span: sp,
                                id: NodeId::DUMMY,
                            }),
                            args: vec![
                                CallArg { name: None, value: lt },
                                CallArg { name: None, value: li },
                            ],
                        },
                        span: sp,
                        id: expr_id,
                    };
                }
                IndexTargetKind::BytesSlice => {
                    let li = self.lower_expr(index, var_types, ret_ty, None);
                    return Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("slice_get".into()),
                                span: sp,
                                id: NodeId::DUMMY,
                            }),
                            args: vec![
                                CallArg { name: None, value: lt },
                                CallArg { name: None, value: li },
                            ],
                        },
                        span: sp,
                        id: expr_id,
                    };
                }
                IndexTargetKind::Array { .. } | IndexTargetKind::List { .. } => {
                    let li = self.lower_expr(index, var_types, ret_ty, None);
                    return Expr {
                        kind: ExprKind::Index {
                            target: Box::new(lt),
                            index: Box::new(li),
                        },
                        span: sp,
                        id: expr_id,
                    };
                }
                IndexTargetKind::UserImpl {
                    receiver_ty,
                    impl_owner,
                    method_name,
                    type_args,
                    ..
                } => {
                    let li = self.lower_expr(index, var_types, ret_ty, None);
                    if let Some(call_expr) = self.lower_hir_user_index_call(
                        &receiver_ty,
                        impl_owner.as_deref(),
                        &method_name,
                        &type_args,
                        lt.clone(),
                        vec![li.clone()],
                        var_types,
                        sp,
                    ) {
                        return call_expr;
                    }
                    return Expr {
                        kind: ExprKind::Index {
                            target: Box::new(lt),
                            index: Box::new(li),
                        },
                        span: sp,
                        id: expr_id,
                    };
                }
            }
        }
        // Synthetic lowering-internal `ExprKind::Index` (`NodeId::DUMMY`, built-in List/Array/Bytes only).
        let li = self.lower_expr(index, var_types, ret_ty, None);
        let tty = self.resolve_alias(&self.infer_expr_ty(&lt, var_types));
        if matches!(&tty, TypeExpr::Named { name, .. } if name == "Bytes") {
            return Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Ident("bytes_get".into()),
                        span: sp,
                        id: NodeId::DUMMY,
                    }),
                    args: vec![
                        CallArg { name: None, value: lt },
                        CallArg { name: None, value: li },
                    ],
                },
                span: sp,
                id: expr_id,
            };
        }
        if matches!(&tty, TypeExpr::Named { name, .. } if name == "BytesSlice") {
            return Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Ident("slice_get".into()),
                        span: sp,
                        id: NodeId::DUMMY,
                    }),
                    args: vec![
                        CallArg { name: None, value: lt },
                        CallArg { name: None, value: li },
                    ],
                },
                span: sp,
                id: expr_id,
            };
        }
        Expr {
            kind: ExprKind::Index {
                target: Box::new(lt),
                index: Box::new(li),
            },
            span: sp,
            id: expr_id,
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn lower_builtin_bytes_text_method(
        &mut self,
        type_name: &str,
        field: &str,
        raw_target: &Expr,
        lowered_target: Expr,
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        callee_span: Span,
        sp: Span,
    ) -> Option<Expr> {
        match (type_name, field, args.len()) {
            ("Bytes", "len", 0) => Some(Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Ident("bytes_len".into()),
                        span: callee_span,
                     id: Default::default() }),
                    args: vec![CallArg {
                        name: None,
                        value: lowered_target,
                    }],
                },
                span: sp,
             id: Default::default() }),
            ("Bytes", "is_empty", 0) => Some(Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Eq,
                    left: Box::new(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("bytes_len".into()),
                                span: callee_span,
                             id: Default::default() }),
                            args: vec![CallArg {
                                name: None,
                                value: lowered_target,
                            }],
                        },
                        span: sp,
                     id: Default::default() }),
                    right: Box::new(Expr {
                        kind: ExprKind::Int(0),
                        span: sp,
                     id: Default::default() }),
                },
                span: sp,
             id: Default::default() }),
            ("Bytes", "to_text", 0) => Some(Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Ident("bytes_to_text".into()),
                        span: callee_span,
                     id: Default::default() }),
                    args: vec![CallArg {
                        name: None,
                        value: lowered_target,
                    }],
                },
                span: sp,
             id: Default::default() }),
            ("Bytes", "as_ptr", 0) => Some(Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Ident("bytes_ptr".into()),
                        span: callee_span,
                     id: Default::default() }),
                    args: vec![CallArg { name: None, value: lowered_target }],
                },
                span: sp,
             id: Default::default() }),
            ("Bytes", "get", 1) => {
                let idx_arg = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Int")));
                Some(Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr {
                            kind: ExprKind::Ident("bytes_get".into()),
                            span: callee_span,
                         id: Default::default() }),
                        args: vec![
                            CallArg { name: None, value: lowered_target },
                            CallArg { name: None, value: idx_arg },
                        ],
                    },
                    span: sp,
                 id: Default::default() })
            }
            ("Bytes", "slice_to_text", 2) => {
                let a0 = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Int")));
                let a1 = self.lower_expr(&args[1].value, var_types, ret_ty, Some(&named_ty("Int")));
                Some(Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr {
                            kind: ExprKind::Ident("bytes_slice_to_text".into()),
                            span: callee_span,
                         id: Default::default() }),
                        args: vec![
                            CallArg { name: None, value: lowered_target },
                            CallArg { name: None, value: a0 },
                            CallArg { name: None, value: a1 },
                        ],
                    },
                    span: sp,
                 id: Default::default() })
            }
            ("Bytes", "eq_range", 4) => {
                let a0 = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Int")));
                let a1 = self.lower_expr(&args[1].value, var_types, ret_ty, Some(&named_ty("Bytes")));
                let a2 = self.lower_expr(&args[2].value, var_types, ret_ty, Some(&named_ty("Int")));
                let a3 = self.lower_expr(&args[3].value, var_types, ret_ty, Some(&named_ty("Int")));
                Some(Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr {
                            kind: ExprKind::Ident("bytes_eq_range".into()),
                            span: callee_span,
                         id: Default::default() }),
                        args: vec![
                            CallArg { name: None, value: lowered_target },
                            CallArg { name: None, value: a0 },
                            CallArg { name: None, value: a1 },
                            CallArg { name: None, value: a2 },
                            CallArg { name: None, value: a3 },
                        ],
                    },
                    span: sp,
                 id: Default::default() })
            }
            ("Bytes", "eq_text_range", 3) => {
                let a0 = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Int")));
                let a1 = self.lower_expr(&args[1].value, var_types, ret_ty, Some(&named_ty("Int")));
                let a2 = self.lower_expr(&args[2].value, var_types, ret_ty, Some(&named_ty("Text")));
                Some(Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr {
                            kind: ExprKind::Ident("bytes_eq_text_range".into()),
                            span: callee_span,
                         id: Default::default() }),
                        args: vec![
                            CallArg { name: None, value: lowered_target },
                            CallArg { name: None, value: a0 },
                            CallArg { name: None, value: a1 },
                            CallArg { name: None, value: a2 },
                        ],
                    },
                    span: sp,
                 id: Default::default() })
            }
            ("Bytes", "read_u16_le", 1)
            | ("Bytes", "read_u16_be", 1)
            | ("Bytes", "read_u32_le", 1)
            | ("Bytes", "read_u32_be", 1)
            | ("Bytes", "read_u64_le", 1)
            | ("Bytes", "read_u64_be", 1) => {
                let off_arg = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Int")));
                Some(Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr {
                            kind: ExprKind::Ident(format!("bytes_{}", field)),
                            span: callee_span,
                         id: Default::default() }),
                        args: vec![
                            CallArg { name: None, value: lowered_target },
                            CallArg { name: None, value: off_arg },
                        ],
                    },
                    span: sp,
                 id: Default::default() })
            }
            ("Bytes", "push", 1)
            | ("Bytes", "push_u16_le", 1)
            | ("Bytes", "push_u16_be", 1)
            | ("Bytes", "push_u32_le", 1)
            | ("Bytes", "push_u32_be", 1)
            | ("Bytes", "push_u64_le", 1)
            | ("Bytes", "push_u64_be", 1)
            | ("Bytes", "write_u16_le", 2)
            | ("Bytes", "write_u16_be", 2)
            | ("Bytes", "write_u32_le", 2)
            | ("Bytes", "write_u32_be", 2)
            | ("Bytes", "write_u64_le", 2)
            | ("Bytes", "write_u64_be", 2)
            | ("Bytes", "append", 1)
            | ("Bytes", "append_range", 3)
            | ("Bytes", "copy_range", 4)
            | ("Bytes", "push_text", 1)
            | ("Bytes", "append_text", 1)
            | ("Bytes", "clear", 0) => {
                let final_fn = self.ensure_builtin_bytes_method(field, sp);
                let lowered_args: Vec<CallArg> = match field {
                    "push"
                    | "push_u16_le"
                    | "push_u16_be"
                    | "push_u32_le"
                    | "push_u32_be"
                    | "push_u64_le"
                    | "push_u64_be" => vec![CallArg {
                        name: None,
                        value: self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Int"))),
                    }],
                    "write_u16_le"
                    | "write_u16_be"
                    | "write_u32_le"
                    | "write_u32_be"
                    | "write_u64_le"
                    | "write_u64_be" => vec![
                        CallArg {
                            name: None,
                            value: self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Int"))),
                        },
                        CallArg {
                            name: None,
                            value: self.lower_expr(&args[1].value, var_types, ret_ty, Some(&named_ty("Int"))),
                        },
                    ],
                    "append" => vec![CallArg {
                        name: None,
                        value: self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Bytes"))),
                    }],
                    "append_range" => vec![
                        CallArg {
                            name: None,
                            value: self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Bytes"))),
                        },
                        CallArg {
                            name: None,
                            value: self.lower_expr(&args[1].value, var_types, ret_ty, Some(&named_ty("Int"))),
                        },
                        CallArg {
                            name: None,
                            value: self.lower_expr(&args[2].value, var_types, ret_ty, Some(&named_ty("Int"))),
                        },
                    ],
                    "copy_range" => vec![
                        CallArg {
                            name: None,
                            value: self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Int"))),
                        },
                        CallArg {
                            name: None,
                            value: self.lower_expr(&args[1].value, var_types, ret_ty, Some(&named_ty("Bytes"))),
                        },
                        CallArg {
                            name: None,
                            value: self.lower_expr(&args[2].value, var_types, ret_ty, Some(&named_ty("Int"))),
                        },
                        CallArg {
                            name: None,
                            value: self.lower_expr(&args[3].value, var_types, ret_ty, Some(&named_ty("Int"))),
                        },
                    ],
                    "push_text" | "append_text" => vec![CallArg {
                        name: None,
                        value: self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Text"))),
                    }],
                    _ => Vec::new(),
                };
                if Self::place_needs_rmw_for_inout(raw_target) {
                    return Some(self.lower_place_rmw_method_call(
                        raw_target,
                        &final_fn,
                        lowered_args,
                        callee_span,
                        sp,
                        var_types,
                        ret_ty,
                    ));
                }
                if let ExprKind::Ident(cell_var) = &raw_target.kind {
                    if let Some(inner_ty) = self.boxed_cells.get(cell_var).cloned() {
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
                        let mcall = Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr {
                                    kind: ExprKind::Ident(final_fn),
                                    span: callee_span,
                                 id: Default::default() }),
                                args: call_args,
                            },
                            span: sp,
                         id: Default::default() };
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
                                                kind: ExprKind::Ident(cell_var.clone()),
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
                        return Some(Expr {
                            kind: ExprKind::Block(Block {
                                stmts: vec![
                                    Stmt::Let {
                                        name: ctmp,
                                        ty: Some(inner_ty),
                                        value: lowered_target,
                                        is_mut: true,
                                        span: sp,
                                    },
                                    Stmt::Expr {
                                        expr: mcall,
                                        is_discard: false,
                                        span: sp,
                                    },
                                    set_stmt,
                                ],
                                tail: None,
                                span: sp,
                            }),
                            span: sp,
                         id: Default::default() });
                    }
                }
                let mut full_args = Vec::with_capacity(lowered_args.len() + 1);
                full_args.push(CallArg {
                    name: None,
                    value: lowered_target,
                });
                full_args.extend(lowered_args);
                Some(Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr {
                            kind: ExprKind::Ident(final_fn),
                            span: callee_span,
                         id: Default::default() }),
                        args: full_args,
                    },
                    span: sp,
                 id: Default::default() })
            }
            ("Text", "len", 0) => Some(Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Ident("len".into()),
                        span: callee_span,
                     id: Default::default() }),
                    args: vec![CallArg {
                        name: None,
                        value: lowered_target,
                    }],
                },
                span: sp,
             id: Default::default() }),
            ("Text", "is_empty", 0) => Some(Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Eq,
                    left: Box::new(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("len".into()),
                                span: callee_span,
                             id: Default::default() }),
                            args: vec![CallArg {
                                name: None,
                                value: lowered_target,
                            }],
                        },
                        span: sp,
                     id: Default::default() }),
                    right: Box::new(Expr {
                        kind: ExprKind::Int(0),
                        span: sp,
                     id: Default::default() }),
                },
                span: sp,
             id: Default::default() }),
            ("Text", "byte_at", 1) => {
                let idx_arg = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Int")));
                Some(Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr {
                            kind: ExprKind::Ident("byte_at".into()),
                            span: callee_span,
                         id: Default::default() }),
                        args: vec![
                            CallArg { name: None, value: lowered_target },
                            CallArg { name: None, value: idx_arg },
                        ],
                    },
                    span: sp,
                 id: Default::default() })
            }
            ("Text", "to_bytes", 0) => Some(Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Ident("text_to_bytes".into()),
                        span: callee_span,
                     id: Default::default() }),
                    args: vec![CallArg {
                        name: None,
                        value: lowered_target,
                    }],
                },
                span: sp,
             id: Default::default() }),
            ("Text", "as_cstr_ptr", 0) => Some(Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Ident("text_cstr_ptr".into()),
                        span: callee_span,
                     id: Default::default() }),
                    args: vec![CallArg { name: None, value: lowered_target }],
                },
                span: sp,
             id: Default::default() }),
            _ => None,
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn lower_builtin_assoc_method(
        &mut self,
        tname: &str,
        field: &str,
        type_args: &[TypeExpr],
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        expected_ty: Option<&TypeExpr>,
        callee_span: Span,
        sp: Span,
    ) -> Option<Expr> {
        let mk_call = |fname: &str, call_args: Vec<Expr>| Expr {
            kind: ExprKind::Call {
                callee: Box::new(Expr {
                    kind: ExprKind::Ident(fname.into()),
                    span: callee_span,
                 id: Default::default() }),
                args: call_args
                    .into_iter()
                    .map(|value| CallArg { name: None, value })
                    .collect(),
            },
            span: sp,
         id: Default::default() };
        match (tname, field, args.len()) {
            ("List", "filled", 2) => {
                let ln = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Int")));
                let exp_elem = type_args
                    .first()
                    .filter(|t| t.display_name() != "Any")
                    .cloned()
                    .or_else(|| {
                        expected_ty.and_then(|t| match self.resolve_alias(t) {
                            TypeExpr::Named { name, args: ea, .. }
                                if name == "List" && ea.len() == 1 =>
                            {
                                Some(ea[0].clone())
                            }
                            _ => None,
                        })
                    });
                let lv = self.lower_expr(&args[1].value, var_types, ret_ty, exp_elem.as_ref());
                Some(mk_call("list_filled", vec![ln, lv]))
            }
            ("Bytes", "new", 0) => Some(mk_call("bytes_new", vec![Expr { kind: ExprKind::Int(0), span: sp , id: Default::default() }])),
            ("Bytes", "new", 1) => {
                let lc = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Int")));
                Some(mk_call("bytes_new", vec![lc]))
            }
            ("Bytes", "filled", 2) => {
                let ln = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Int")));
                let lb = self.lower_expr(&args[1].value, var_types, ret_ty, Some(&named_ty("Int")));
                Some(mk_call("bytes_filled", vec![ln, lb]))
            }
            ("Bytes", "from_text", 1) => {
                let ls = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Text")));
                Some(mk_call("text_to_bytes", vec![ls]))
            }
            ("Text", "from_int", 1) => {
                let ln = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Int")));
                Some(mk_call("int_to_text", vec![ln]))
            }
            ("Text", "from_float", 1) => {
                let lx = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Float")));
                Some(mk_call("float_to_text", vec![lx]))
            }
            ("Text", "from_f32", 1) => {
                let lx = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Float32")));
                Some(mk_call("f32_to_text", vec![lx]))
            }
            ("Text", "from_byte", 1) => {
                let lb = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Int")));
                Some(mk_call("byte_to_text", vec![lb]))
            }
            ("Text", "from_cstr", 1) => {
                let lp = self.lower_expr(&args[0].value, var_types, ret_ty, None);
                Some(mk_call("cstr_to_text", vec![lp]))
            }
            ("Float" | "Float64", "from_bits", 1) => {
                let lb = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Int")));
                Some(mk_call("f64_from_bits", vec![lb]))
            }
            ("Float" | "Float64", "parse_lossy", 1) => {
                let ls = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Text")));
                Some(mk_call("parse_float", vec![ls]))
            }
            ("Float32", "from_bits", 1) => {
                let lb = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Int")));
                Some(mk_call("f32_from_bits", vec![lb]))
            }
            ("Float32", "parse_lossy", 1) => {
                let ls = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Text")));
                Some(mk_call("parse_f32", vec![ls]))
            }
            ("Ptr" | "MutPtr", "null", 0) => {
                let inner = type_args
                    .first()
                    .filter(|t| t.display_name() != "Any")
                    .cloned()
                    .or_else(|| {
                        expected_ty.and_then(|t| match self.resolve_alias(t) {
                            TypeExpr::Named { name, args: ea, .. }
                                if (name == "Ptr" || name == "MutPtr") && ea.len() == 1 =>
                            {
                                Some(ea[0].clone())
                            }
                            _ => None,
                        })
                    })
                    .unwrap_or_else(|| named_ty("CVoid"));
                Some(Expr {
                    kind: ExprKind::Cast {
                        expr: Box::new(Expr { kind: ExprKind::Int(0), span: sp , id: Default::default() }),
                        ty: generic_ty(tname, vec![inner]),
                    },
                    span: sp,
                 id: Default::default() })
            }
            ("Ptr", "of", 1) => {
                let lv = self.lower_expr(&args[0].value, var_types, ret_ty, None);
                Some(mk_call("ptr_of", vec![lv]))
            }
            ("MutPtr", "of", 1) => {
                let lv = self.lower_expr(&args[0].value, var_types, ret_ty, None);
                Some(mk_call("mut_ptr_of", vec![lv]))
            }
            ("AtomicInt", "new", 1) => {
                let lv = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Int")));
                Some(mk_call("atomic_new", vec![lv]))
            }
            ("Mutex", "new", 1) => {
                let exp_inner = type_args.first().filter(|t| t.display_name() != "Any");
                let lv = self.lower_expr(&args[0].value, var_types, ret_ty, exp_inner);
                let vty = exp_inner.cloned().unwrap_or_else(|| self.infer_expr_ty(&lv, var_types));
                let is_rc = if self.type_is_rc(&vty) { 1 } else { 0 };
                Some(mk_call("mutex_new", vec![lv, Expr { kind: ExprKind::Int(is_rc), span: sp , id: Default::default() }]))
            }
            ("Channel", "new", 0) => {
                let elem_ty = type_args
                    .first()
                    .filter(|t| t.display_name() != "Any")
                    .cloned()
                    .or_else(|| {
                        expected_ty.and_then(|t| match self.resolve_alias(t) {
                            TypeExpr::Named { name, args: ca, .. }
                                if name == "Channel" && !ca.is_empty() =>
                            {
                                Some(ca[0].clone())
                            }
                            _ => None,
                        })
                    });
                let is_rc = if elem_ty.as_ref().is_some_and(|t| self.type_is_rc(t)) { 1 } else { 0 };
                Some(mk_call("chan_new", vec![Expr { kind: ExprKind::Int(is_rc), span: sp , id: Default::default() }]))
            }
            ("Channel", "bounded", 1) => {
                let elem_ty = type_args
                    .first()
                    .filter(|t| t.display_name() != "Any")
                    .cloned()
                    .or_else(|| {
                        expected_ty.and_then(|t| match self.resolve_alias(t) {
                            TypeExpr::Named { name, args: ca, .. }
                                if name == "Channel" && !ca.is_empty() =>
                            {
                                Some(ca[0].clone())
                            }
                            _ => None,
                        })
                    });
                let is_rc = if elem_ty.as_ref().is_some_and(|t| self.type_is_rc(t)) { 1 } else { 0 };
                let lcap = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Int")));
                Some(mk_call("chan_bounded", vec![lcap, Expr { kind: ExprKind::Int(is_rc), span: sp , id: Default::default() }]))
            }
            ("Weak", "new", 1) => {
                let lv = self.lower_expr(&args[0].value, var_types, ret_ty, None);
                Some(mk_call("weak_new", vec![lv]))
            }
            _ => None,
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn lower_builtin_scalar_ptr_sync_method(
        &mut self,
        tname: &str,
        rargs: &[TypeExpr],
        field: &str,
        lowered_target: Expr,
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        callee_span: Span,
        sp: Span,
    ) -> Option<Expr> {
        let mk_call = |fname: &str, call_args: Vec<Expr>| Expr {
            kind: ExprKind::Call {
                callee: Box::new(Expr {
                    kind: ExprKind::Ident(fname.into()),
                    span: callee_span,
                 id: Default::default() }),
                args: call_args
                    .into_iter()
                    .map(|value| CallArg { name: None, value })
                    .collect(),
            },
            span: sp,
         id: Default::default() };
        match (tname, field, args.len()) {
            ("Bool", "to_text", 0) => Some(Expr {
                kind: ExprKind::If {
                    cond: Box::new(lowered_target),
                    then_block: Block {
                        stmts: vec![],
                        tail: Some(Box::new(Expr { kind: ExprKind::Str("true".into()), span: sp , id: Default::default() })),
                        span: sp,
                    },
                    else_branch: Some(Box::new(Expr {
                        kind: ExprKind::Block(Block {
                            stmts: vec![],
                            tail: Some(Box::new(Expr { kind: ExprKind::Str("false".into()), span: sp , id: Default::default() })),
                            span: sp,
                        }),
                        span: sp,
                     id: Default::default() })),
                },
                span: sp,
             id: Default::default() }),
            (
                "Int" | "Int64" | "Int32" | "Int16" | "Int8" | "ISize"
                | "UInt64" | "UInt32" | "UInt16" | "UInt8" | "USize" | "Byte",
                "to_text",
                0,
            ) => Some(mk_call("int_to_text", vec![lowered_target])),
            (
                "Int" | "Int64" | "Int32" | "Int16" | "Int8" | "ISize"
                | "UInt64" | "UInt32" | "UInt16" | "UInt8" | "USize" | "Byte",
                "clz" | "ctz" | "popcnt",
                0,
            ) => Some(mk_call(field, vec![lowered_target])),
            ("UInt16" | "Int16", "bswap", 0) => Some(mk_call("bswap16", vec![lowered_target])),
            ("UInt32" | "Int32", "bswap", 0) => Some(mk_call("bswap32", vec![lowered_target])),
            (
                "Int" | "Int64" | "Int8" | "ISize" | "UInt64" | "UInt8" | "USize" | "Byte",
                "bswap",
                0,
            ) => Some(mk_call("bswap64", vec![lowered_target])),
            (
                "Int" | "Int64" | "Int32" | "Int16" | "Int8" | "ISize"
                | "UInt64" | "UInt32" | "UInt16" | "UInt8" | "USize" | "Byte",
                "rotl" | "rotr",
                1,
            ) => {
                let lk = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Int")));
                let bi = if field == "rotl" { "rotl64" } else { "rotr64" };
                Some(mk_call(bi, vec![lowered_target, lk]))
            }
            (
                "Int" | "Int64" | "Int32" | "Int16" | "Int8" | "ISize"
                | "UInt64" | "UInt32" | "UInt16" | "UInt8" | "USize" | "Byte",
                "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "saturating_add"
                | "saturating_sub",
                1,
            ) => {
                let lr = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty(tname)));
                Some(mk_call(field, vec![lowered_target, lr]))
            }
            ("Float" | "Float64", "to_text", 0) => Some(mk_call("float_to_text", vec![lowered_target])),
            ("Float" | "Float64", "to_bits", 0) => Some(mk_call("f64_to_bits", vec![lowered_target])),
            ("Float" | "Float64", "is_nan", 0) => Some(mk_call("float_is_nan", vec![lowered_target])),
            ("Float" | "Float64", "is_finite", 0) => Some(mk_call("is_finite", vec![lowered_target])),
            ("Float" | "Float64", "abs", 0) => {
                let v = format!("__abs_{}", self.fresh_id());
                let vid = || Expr { kind: ExprKind::Ident(v.clone()), span: sp , id: Default::default() };
                Some(Expr {
                    kind: ExprKind::Block(Block {
                        stmts: vec![Stmt::Let {
                            name: v.clone(),
                            ty: Some(named_ty("Float")),
                            value: lowered_target,
                            is_mut: false,
                            span: sp,
                        }],
                        tail: Some(Box::new(Expr {
                            kind: ExprKind::If {
                                cond: Box::new(Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::Lt,
                                        left: Box::new(vid()),
                                        right: Box::new(Expr { kind: ExprKind::Float(0.0), span: sp , id: Default::default() }),
                                    },
                                    span: sp,
                                 id: Default::default() }),
                                then_block: Block {
                                    stmts: vec![],
                                    tail: Some(Box::new(Expr {
                                        kind: ExprKind::Unary { op: UnOp::Neg, expr: Box::new(vid()) },
                                        span: sp,
                                     id: Default::default() })),
                                    span: sp,
                                },
                                else_branch: Some(Box::new(Expr {
                                    kind: ExprKind::Block(Block {
                                        stmts: vec![],
                                        tail: Some(Box::new(vid())),
                                        span: sp,
                                    }),
                                    span: sp,
                                 id: Default::default() })),
                            },
                            span: sp,
                         id: Default::default() })),
                        span: sp,
                    }),
                    span: sp,
                 id: Default::default() })
            }
            ("Float" | "Float64", "sqrt" | "exp" | "ln" | "sin" | "cos" | "tanh", 0) => {
                let bi = match field {
                    "sqrt" => "math_sqrt",
                    "exp" => "math_exp",
                    "ln" => "math_log",
                    "sin" => "math_sin",
                    "cos" => "math_cos",
                    _ => "math_tanh",
                };
                Some(mk_call(bi, vec![lowered_target]))
            }
            ("Float" | "Float64", "pow", 1) => {
                let ly = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Float")));
                Some(mk_call("math_pow", vec![lowered_target, ly]))
            }
            ("Float" | "Float64", "fma", 2) => {
                let lb = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Float")));
                let lc = self.lower_expr(&args[1].value, var_types, ret_ty, Some(&named_ty("Float")));
                Some(mk_call("math_fma", vec![lowered_target, lb, lc]))
            }
            ("Float32", "to_text", 0) => Some(mk_call("f32_to_text", vec![lowered_target])),
            ("Float32", "to_bits", 0) => Some(mk_call("f32_to_bits", vec![lowered_target])),
            ("Float32", "is_nan", 0) => {
                let cast = Expr {
                    kind: ExprKind::Cast { expr: Box::new(lowered_target), ty: named_ty("Float") },
                    span: sp,
                 id: Default::default() };
                Some(mk_call("float_is_nan", vec![cast]))
            }
            ("Float32", "is_finite", 0) => {
                let cast = Expr {
                    kind: ExprKind::Cast { expr: Box::new(lowered_target), ty: named_ty("Float") },
                    span: sp,
                 id: Default::default() };
                Some(mk_call("is_finite", vec![cast]))
            }
            ("Float32", "abs", 0) => {
                let v = format!("__abs32_{}", self.fresh_id());
                let vid = || Expr { kind: ExprKind::Ident(v.clone()), span: sp , id: Default::default() };
                Some(Expr {
                    kind: ExprKind::Block(Block {
                        stmts: vec![Stmt::Let {
                            name: v.clone(),
                            ty: Some(named_ty("Float32")),
                            value: lowered_target,
                            is_mut: false,
                            span: sp,
                        }],
                        tail: Some(Box::new(Expr {
                            kind: ExprKind::If {
                                cond: Box::new(Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::Lt,
                                        left: Box::new(vid()),
                                        right: Box::new(Expr {
                                            kind: ExprKind::Cast {
                                                expr: Box::new(Expr { kind: ExprKind::Float(0.0), span: sp , id: Default::default() }),
                                                ty: named_ty("Float32"),
                                            },
                                            span: sp,
                                         id: Default::default() }),
                                    },
                                    span: sp,
                                 id: Default::default() }),
                                then_block: Block {
                                    stmts: vec![],
                                    tail: Some(Box::new(Expr {
                                        kind: ExprKind::Unary { op: UnOp::Neg, expr: Box::new(vid()) },
                                        span: sp,
                                     id: Default::default() })),
                                    span: sp,
                                },
                                else_branch: Some(Box::new(Expr {
                                    kind: ExprKind::Block(Block {
                                        stmts: vec![],
                                        tail: Some(Box::new(vid())),
                                        span: sp,
                                    }),
                                    span: sp,
                                 id: Default::default() })),
                            },
                            span: sp,
                         id: Default::default() })),
                        span: sp,
                    }),
                    span: sp,
                 id: Default::default() })
            }
            ("Float32", "sqrt" | "rsqrt" | "exp" | "sin" | "cos" | "tanh", 0) => {
                let bi = match field {
                    "sqrt" => "gpu_sqrt",
                    "rsqrt" => "gpu_rsqrt",
                    "exp" => "gpu_exp",
                    "sin" => "gpu_sin",
                    "cos" => "gpu_cos",
                    _ => "gpu_tanh",
                };
                Some(mk_call(bi, vec![lowered_target]))
            }
            ("Float32", "ln", 0) => {
                let f64_x = Expr {
                    kind: ExprKind::Cast { expr: Box::new(lowered_target), ty: named_ty("Float") },
                    span: sp,
                 id: Default::default() };
                Some(Expr {
                    kind: ExprKind::Cast {
                        expr: Box::new(mk_call("math_log", vec![f64_x])),
                        ty: named_ty("Float32"),
                    },
                    span: sp,
                 id: Default::default() })
            }
            ("Float32", "pow", 1) => {
                let ly = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Float32")));
                Some(mk_call("gpu_pow", vec![lowered_target, ly]))
            }
            ("Float32", "fma", 2) => {
                let lb = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Float32")));
                let lc = self.lower_expr(&args[1].value, var_types, ret_ty, Some(&named_ty("Float32")));
                Some(mk_call("gpu_fma", vec![lowered_target, lb, lc]))
            }
            ("Ptr" | "MutPtr", "is_null", 0) => Some(mk_call("ptr_is_null", vec![lowered_target])),
            ("Ptr" | "MutPtr", "add", 1) => {
                let ln = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Int")));
                let elem_sz = rargs
                    .first()
                    .map(|t| self.layout.size_and_align(t).0.max(1) as i64)
                    .unwrap_or(1);
                Some(mk_call(
                    "__ptr_add",
                    vec![lowered_target, ln, Expr { kind: ExprKind::Int(elem_sz), span: sp , id: Default::default() }],
                ))
            }
            ("Ptr" | "MutPtr", "read", 0) => Some(mk_call("ptr_read", vec![lowered_target])),
            ("Ptr" | "MutPtr", "read_volatile", 0) => Some(mk_call("volatile_read", vec![lowered_target])),
            ("MutPtr", "write", 1) => {
                let lv = self.lower_expr(&args[0].value, var_types, ret_ty, rargs.first());
                Some(mk_call("ptr_write", vec![lowered_target, lv]))
            }
            ("MutPtr", "write_volatile", 1) => {
                let lv = self.lower_expr(&args[0].value, var_types, ret_ty, rargs.first());
                Some(mk_call("volatile_write", vec![lowered_target, lv]))
            }
            ("AtomicInt", "load", 1) => {
                let lo = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Int")));
                Some(mk_call("atomic_load", vec![lowered_target, lo]))
            }
            ("AtomicInt", "store" | "fetch_add" | "fetch_sub" | "swap", 2) => {
                let lv = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Int")));
                let lo = self.lower_expr(&args[1].value, var_types, ret_ty, Some(&named_ty("Int")));
                Some(mk_call(&format!("atomic_{}", field), vec![lowered_target, lv, lo]))
            }
            ("AtomicInt", "cas", 3) => {
                let le = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty("Int")));
                let ld = self.lower_expr(&args[1].value, var_types, ret_ty, Some(&named_ty("Int")));
                let lo = self.lower_expr(&args[2].value, var_types, ret_ty, Some(&named_ty("Int")));
                Some(mk_call("atomic_cas", vec![lowered_target, le, ld, lo]))
            }
            ("Mutex", "lock" | "unlock" | "get", 0) => {
                Some(mk_call(&format!("mutex_{}", field), vec![lowered_target]))
            }
            ("Mutex", "set", 1) => {
                let lv = self.lower_expr(&args[0].value, var_types, ret_ty, rargs.first());
                Some(mk_call("mutex_set", vec![lowered_target, lv]))
            }
            ("Channel", "send" | "try_send", 1) => {
                let lv = self.lower_expr(&args[0].value, var_types, ret_ty, rargs.first());
                Some(mk_call(&format!("chan_{}", field), vec![lowered_target, lv]))
            }
            ("Channel", "recv" | "try_recv" | "close", 0) => {
                Some(mk_call(&format!("chan_{}", field), vec![lowered_target]))
            }
            ("Weak", "upgrade", 0) => Some(mk_call("weak_upgrade", vec![lowered_target])),
            ("Weak", "is_alive", 0) => Some(mk_call("weak_is_alive", vec![lowered_target])),
            _ => None,
        }
    }

    #[inline(never)]
    fn ensure_builtin_bytes_slice_copy(&mut self, sp: Span) -> String {
        let fn_name = "__tn_bi_Bytes_slice_copy".to_string();
        if self.mono_emitted.insert(fn_name.clone()) {
            let mk_param = |name: &str, ty: TypeExpr| ParamDecl {
                is_inout: false,
                is_comptime: false,
                is_variadic: false,
                name: name.into(),
                ty,
                predicate: None,
                default: None,
                span: sp,
            };
            let id = |n: &str| Expr { kind: ExprKind::Ident(n.into()), span: sp , id: Default::default() };
            let params = vec![
                mk_param("src", named_ty("Bytes")),
                mk_param("start", named_ty("Int")),
                mk_param("end", named_ty("Int")),
            ];
            let s_val = Expr {
                kind: ExprKind::If {
                    cond: Box::new(Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Lt,
                            left: Box::new(id("start")),
                            right: Box::new(Expr { kind: ExprKind::Int(0), span: sp , id: Default::default() }),
                        },
                        span: sp,
                     id: Default::default() }),
                    then_block: Block {
                        stmts: Vec::new(),
                        tail: Some(Box::new(Expr { kind: ExprKind::Int(0), span: sp , id: Default::default() })),
                        span: sp,
                    },
                    else_branch: Some(Box::new(id("start"))),
                },
                span: sp,
             id: Default::default() };
            let n_val = Expr {
                kind: ExprKind::If {
                    cond: Box::new(Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Gt,
                            left: Box::new(id("end")),
                            right: Box::new(id("__s")),
                        },
                        span: sp,
                     id: Default::default() }),
                    then_block: Block {
                        stmts: Vec::new(),
                        tail: Some(Box::new(Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Sub,
                                left: Box::new(id("end")),
                                right: Box::new(id("__s")),
                            },
                            span: sp,
                         id: Default::default() })),
                        span: sp,
                    },
                    else_branch: Some(Box::new(Expr { kind: ExprKind::Int(0), span: sp , id: Default::default() })),
                },
                span: sp,
             id: Default::default() };
            let body = Block {
                stmts: vec![
                    Stmt::Let { name: "__s".into(), ty: Some(named_ty("Int")), value: s_val, is_mut: false, span: sp },
                    Stmt::Let { name: "__n".into(), ty: Some(named_ty("Int")), value: n_val, is_mut: false, span: sp },
                ],
                tail: Some(Box::new(Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(id("bytes_append_range")),
                        args: vec![
                            CallArg {
                                name: None,
                                value: Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(id("bytes_new")),
                                        args: vec![CallArg { name: None, value: id("__n") }],
                                    },
                                    span: sp,
                                 id: Default::default() },
                            },
                            CallArg { name: None, value: id("src") },
                            CallArg { name: None, value: id("__s") },
                            CallArg { name: None, value: id("__n") },
                        ],
                    },
                    span: sp,
                 id: Default::default() })),
                span: sp,
            };
            let fdecl = FnDecl {
                attrs: Vec::new(),
                is_pub: false,
                is_pub_pkg: false,
                is_pure: true,
                is_async: false,
                is_test: false,
                is_unsafe: false,
                is_comptime: false,
                is_ghost: false,
                name: fn_name.clone(),
                type_params: Vec::new(),
                type_param_bounds: BTreeMap::new(),
                type_param_where: BTreeMap::new(),
                params,
                ret_ty: Some(named_ty("Bytes")),
                effects: Vec::new(),
                requires: Vec::new(),
                ensures: Vec::new(),
                body,
                span: sp,
            };
            self.fn_sigs.insert(fn_name.clone(), fdecl.clone());
            self.mono_queue.push_back(fdecl);
        }
        fn_name
    }

    #[inline(never)]
    fn ensure_builtin_bytes_method(&mut self, method: &str, sp: Span) -> String {
        let canon = if method == "append_text" { "push_text" } else { method };
        let fn_name = format!("__tn_bi_Bytes_{}", canon);
        if self.mono_emitted.insert(fn_name.clone()) {
            let mk_param = |name: &str, ty: TypeExpr, is_inout: bool| ParamDecl {
                is_inout,
                is_comptime: false,
                is_variadic: false,
                name: name.into(),
                ty,
                predicate: None,
                default: None,
                span: sp,
            };
            let id = |n: &str| Expr { kind: ExprKind::Ident(n.into()), span: sp , id: Default::default() };
            let (params, call_name, extra_arg_names): (Vec<ParamDecl>, String, Vec<&str>) = match canon {
                "push"
                | "push_u16_le"
                | "push_u16_be"
                | "push_u32_le"
                | "push_u32_be"
                | "push_u64_le"
                | "push_u64_be" => (
                    vec![mk_param("self", named_ty("Bytes"), true), mk_param("val", named_ty("Int"), false)],
                    format!("bytes_{}", canon),
                    vec!["val"],
                ),
                "write_u16_le"
                | "write_u16_be"
                | "write_u32_le"
                | "write_u32_be"
                | "write_u64_le"
                | "write_u64_be" => (
                    vec![
                        mk_param("self", named_ty("Bytes"), true),
                        mk_param("off", named_ty("Int"), false),
                        mk_param("val", named_ty("Int"), false),
                    ],
                    format!("bytes_{}", canon),
                    vec!["off", "val"],
                ),
                "append" => (
                    vec![mk_param("self", named_ty("Bytes"), true), mk_param("other", named_ty("Bytes"), false)],
                    "bytes_append".into(),
                    vec!["other"],
                ),
                "append_range" => (
                    vec![
                        mk_param("self", named_ty("Bytes"), true),
                        mk_param("src", named_ty("Bytes"), false),
                        mk_param("start", named_ty("Int"), false),
                        mk_param("count", named_ty("Int"), false),
                    ],
                    "bytes_append_range".into(),
                    vec!["src", "start", "count"],
                ),
                "copy_range" => (
                    vec![
                        mk_param("self", named_ty("Bytes"), true),
                        mk_param("dst_off", named_ty("Int"), false),
                        mk_param("src", named_ty("Bytes"), false),
                        mk_param("src_off", named_ty("Int"), false),
                        mk_param("count", named_ty("Int"), false),
                    ],
                    "bytes_copy_range".into(),
                    vec!["dst_off", "src", "src_off", "count"],
                ),
                "push_text" => (
                    vec![mk_param("self", named_ty("Bytes"), true), mk_param("s", named_ty("Text"), false)],
                    "bytes_push_text".into(),
                    vec!["s"],
                ),
                _ => (
                    vec![mk_param("self", named_ty("Bytes"), true)],
                    "bytes_clear".into(),
                    vec![],
                ),
            };
            let mut call_args = vec![CallArg { name: None, value: id("self") }];
            for an in extra_arg_names {
                call_args.push(CallArg { name: None, value: id(an) });
            }
            let body = Block {
                stmts: vec![Stmt::Assign {
                    target: id("self"),
                    op: AssignOp::Set,
                    value: Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(id(&call_name)),
                            args: call_args,
                        },
                        span: sp,
                     id: Default::default() },
                    span: sp,
                 id: Default::default() }],
                tail: None,
                span: sp,
            };
            let fdecl = FnDecl {
                attrs: Vec::new(),
                is_pub: false,
                is_pub_pkg: false,
                is_pure: true,
                is_async: false,
                is_test: false,
                is_unsafe: false,
                is_comptime: false,
                is_ghost: false,
                name: fn_name.clone(),
                type_params: Vec::new(),
                type_param_bounds: BTreeMap::new(),
                type_param_where: BTreeMap::new(),
                params,
                ret_ty: None,
                effects: Vec::new(),
                requires: Vec::new(),
                ensures: Vec::new(),
                body,
                span: sp,
            };
            self.fn_sigs.insert(fn_name.clone(), fdecl.clone());
            self.mono_queue.push_back(fdecl);
        }
        fn_name
    }

    fn build_structural_eq(
        &mut self,
        lhs: Expr,
        rhs: Expr,
        ty: &TypeExpr,
        var_types: &BTreeMap<String, TypeExpr>,
        sp: Span,
    ) -> Option<Expr> {
        let base = self.resolve_alias(ty);
        let mk_ident = |n: &str| Expr { kind: ExprKind::Ident(n.to_string()), span: sp , id: Default::default() };
        let mk_call = |f: &str, args: Vec<Expr>| Expr {
            kind: ExprKind::Call {
                callee: Box::new(mk_ident(f)),
                args: args.into_iter().map(|v| CallArg { name: None, value: v }).collect(),
            },
            span: sp,
         id: Default::default() };
        match &base {
            TypeExpr::Tuple(elems, _) => {
                if elems.is_empty() {
                    return Some(Expr { kind: ExprKind::Bool(true), span: sp , id: Default::default() });
                }
                let id = self.fresh_id();
                let la = format!("__teqa_{}", id);
                let lb = format!("__teqb_{}", id);
                let mut inner_vt = var_types.clone();
                inner_vt.insert(la.clone(), base.clone());
                inner_vt.insert(lb.clone(), base.clone());
                let mut cond: Option<Expr> = None;
                for (i, ety) in elems.iter().enumerate() {
                    let ea = Expr {
                        kind: ExprKind::TupleIndex { target: Box::new(mk_ident(&la)), index: i },
                        span: sp,
                     id: Default::default() };
                    let eb = Expr {
                        kind: ExprKind::TupleIndex { target: Box::new(mk_ident(&lb)), index: i },
                        span: sp,
                     id: Default::default() };
                    let cmp = self.lower_elem_eq(ea, eb, ety, &inner_vt, sp);
                    cond = Some(match cond {
                        None => cmp,
                        Some(prev) => Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::And,
                                left: Box::new(prev),
                                right: Box::new(cmp),
                            },
                            span: sp,
                         id: Default::default() },
                    });
                }
                Some(Expr {
                    kind: ExprKind::Block(Block {
                        stmts: vec![
                            Stmt::Let { name: la, ty: Some(base.clone()), value: lhs, is_mut: false, span: sp },
                            Stmt::Let { name: lb, ty: Some(base.clone()), value: rhs, is_mut: false, span: sp },
                        ],
                        tail: cond.map(Box::new),
                        span: sp,
                    }),
                    span: sp,
                 id: Default::default() })
            }
            TypeExpr::Named { name, .. } if name == "Bytes" => {
                let id = self.fresh_id();
                let la = format!("__beqa_{}", id);
                let lb = format!("__beqb_{}", id);
                let len_a = mk_call("bytes_len", vec![mk_ident(&la)]);
                let len_b = mk_call("bytes_len", vec![mk_ident(&lb)]);
                let zero = Expr { kind: ExprKind::Int(0), span: sp , id: Default::default() };
                let tail = Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::And,
                        left: Box::new(Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Eq,
                                left: Box::new(len_a.clone()),
                                right: Box::new(len_b),
                            },
                            span: sp,
                         id: Default::default() }),
                        right: Box::new(mk_call(
                            "bytes_eq_range",
                            vec![mk_ident(&la), zero.clone(), mk_ident(&lb), zero, len_a],
                        )),
                    },
                    span: sp,
                 id: Default::default() };
                Some(Expr {
                    kind: ExprKind::Block(Block {
                        stmts: vec![
                            Stmt::Let { name: la, ty: Some(named_ty("Bytes")), value: lhs, is_mut: false, span: sp },
                            Stmt::Let { name: lb, ty: Some(named_ty("Bytes")), value: rhs, is_mut: false, span: sp },
                        ],
                        tail: Some(Box::new(tail)),
                        span: sp,
                    }),
                    span: sp,
                 id: Default::default() })
            }
            TypeExpr::Named { name, args, .. } if name == "Option" => {
                let ety = args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                let id = self.fresh_id();
                let oa = format!("__oeqa_{}", id);
                let ob = format!("__oeqb_{}", id);
                let pa = format!("__opa_{}", id);
                let pb = format!("__opb_{}", id);
                let mut inner_vt = var_types.clone();
                inner_vt.insert(oa.clone(), base.clone());
                inner_vt.insert(ob.clone(), base.clone());
                inner_vt.insert(pa.clone(), ety.clone());
                inner_vt.insert(pb.clone(), ety.clone());
                let elem_cmp = self.lower_elem_eq(mk_ident(&pa), mk_ident(&pb), &ety, &inner_vt, sp);
                let none_arm = MatchArm {
                    patterns: vec![Pattern::Variant { name: "None".into(), binding: None, span: sp }],
                    guard: None,
                    body: Expr {
                        kind: ExprKind::Match {
                            scrutinee: Box::new(mk_ident(&ob)),
                            arms: vec![
                                MatchArm {
                                    patterns: vec![Pattern::Variant { name: "None".into(), binding: None, span: sp }],
                                    guard: None,
                                    body: Expr { kind: ExprKind::Bool(true), span: sp , id: Default::default() },
                                    span: sp,
                                },
                                MatchArm {
                                    patterns: vec![Pattern::Wildcard(sp)],
                                    guard: None,
                                    body: Expr { kind: ExprKind::Bool(false), span: sp , id: Default::default() },
                                    span: sp,
                                },
                            ],
                        },
                        span: sp,
                     id: Default::default() },
                    span: sp,
                };
                let some_arm = MatchArm {
                    patterns: vec![Pattern::Variant { name: "Some".into(), binding: Some(pa), span: sp }],
                    guard: None,
                    body: Expr {
                        kind: ExprKind::Match {
                            scrutinee: Box::new(mk_ident(&ob)),
                            arms: vec![
                                MatchArm {
                                    patterns: vec![Pattern::Variant { name: "Some".into(), binding: Some(pb), span: sp }],
                                    guard: None,
                                    body: elem_cmp,
                                    span: sp,
                                },
                                MatchArm {
                                    patterns: vec![Pattern::Wildcard(sp)],
                                    guard: None,
                                    body: Expr { kind: ExprKind::Bool(false), span: sp , id: Default::default() },
                                    span: sp,
                                },
                            ],
                        },
                        span: sp,
                     id: Default::default() },
                    span: sp,
                };
                Some(Expr {
                    kind: ExprKind::Block(Block {
                        stmts: vec![
                            Stmt::Let { name: oa.clone(), ty: Some(base.clone()), value: lhs, is_mut: false, span: sp },
                            Stmt::Let { name: ob, ty: Some(base.clone()), value: rhs, is_mut: false, span: sp },
                        ],
                        tail: Some(Box::new(Expr {
                            kind: ExprKind::Match {
                                scrutinee: Box::new(mk_ident(&oa)),
                                arms: vec![none_arm, some_arm],
                            },
                            span: sp,
                         id: Default::default() })),
                        span: sp,
                    }),
                    span: sp,
                 id: Default::default() })
            }
            TypeExpr::Named { name, args, .. } if name == "Result" => {
                let ok_ty = args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                let err_ty = args.get(1).cloned().unwrap_or_else(|| named_ty("Any"));
                let id = self.fresh_id();
                let ra = format!("__reqa_{}", id);
                let rb = format!("__reqb_{}", id);
                let oka = format!("__roka_{}", id);
                let okb = format!("__rokb_{}", id);
                let ea = format!("__rera_{}", id);
                let eb = format!("__rerb_{}", id);
                let mut inner_vt = var_types.clone();
                inner_vt.insert(ra.clone(), base.clone());
                inner_vt.insert(rb.clone(), base.clone());
                inner_vt.insert(oka.clone(), ok_ty.clone());
                inner_vt.insert(okb.clone(), ok_ty.clone());
                inner_vt.insert(ea.clone(), err_ty.clone());
                inner_vt.insert(eb.clone(), err_ty.clone());
                let ok_cmp = self.lower_elem_eq(mk_ident(&oka), mk_ident(&okb), &ok_ty, &inner_vt, sp);
                let err_cmp = self.lower_elem_eq(mk_ident(&ea), mk_ident(&eb), &err_ty, &inner_vt, sp);
                let ok_arm = MatchArm {
                    patterns: vec![Pattern::Variant { name: "Ok".into(), binding: Some(oka), span: sp }],
                    guard: None,
                    body: Expr {
                        kind: ExprKind::Match {
                            scrutinee: Box::new(mk_ident(&rb)),
                            arms: vec![
                                MatchArm {
                                    patterns: vec![Pattern::Variant { name: "Ok".into(), binding: Some(okb), span: sp }],
                                    guard: None,
                                    body: ok_cmp,
                                    span: sp,
                                },
                                MatchArm {
                                    patterns: vec![Pattern::Wildcard(sp)],
                                    guard: None,
                                    body: Expr { kind: ExprKind::Bool(false), span: sp , id: Default::default() },
                                    span: sp,
                                },
                            ],
                        },
                        span: sp,
                     id: Default::default() },
                    span: sp,
                };
                let err_arm = MatchArm {
                    patterns: vec![Pattern::Variant { name: "Err".into(), binding: Some(ea), span: sp }],
                    guard: None,
                    body: Expr {
                        kind: ExprKind::Match {
                            scrutinee: Box::new(mk_ident(&rb)),
                            arms: vec![
                                MatchArm {
                                    patterns: vec![Pattern::Variant { name: "Err".into(), binding: Some(eb), span: sp }],
                                    guard: None,
                                    body: err_cmp,
                                    span: sp,
                                },
                                MatchArm {
                                    patterns: vec![Pattern::Wildcard(sp)],
                                    guard: None,
                                    body: Expr { kind: ExprKind::Bool(false), span: sp , id: Default::default() },
                                    span: sp,
                                },
                            ],
                        },
                        span: sp,
                     id: Default::default() },
                    span: sp,
                };
                Some(Expr {
                    kind: ExprKind::Block(Block {
                        stmts: vec![
                            Stmt::Let { name: ra.clone(), ty: Some(base.clone()), value: lhs, is_mut: false, span: sp },
                            Stmt::Let { name: rb, ty: Some(base.clone()), value: rhs, is_mut: false, span: sp },
                        ],
                        tail: Some(Box::new(Expr {
                            kind: ExprKind::Match {
                                scrutinee: Box::new(mk_ident(&ra)),
                                arms: vec![ok_arm, err_arm],
                            },
                            span: sp,
                         id: Default::default() })),
                        span: sp,
                    }),
                    span: sp,
                 id: Default::default() })
            }
            TypeExpr::Named { name, args, .. } if name == "List" => {
                let ety = args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                let id = self.fresh_id();
                let la = format!("__leqa_{}", id);
                let lb = format!("__leqb_{}", id);
                let okv = format!("__leq_ok_{}", id);
                let iv = format!("__leq_i_{}", id);
                let nv = format!("__leq_n_{}", id);
                let mut inner_vt = var_types.clone();
                inner_vt.insert(la.clone(), base.clone());
                inner_vt.insert(lb.clone(), base.clone());
                inner_vt.insert(iv.clone(), named_ty("Int"));
                inner_vt.insert(nv.clone(), named_ty("Int"));
                let ea = Expr {
                    kind: ExprKind::Index { target: Box::new(mk_ident(&la)), index: Box::new(mk_ident(&iv)) },
                    span: sp,
                 id: Default::default() };
                let eb = Expr {
                    kind: ExprKind::Index { target: Box::new(mk_ident(&lb)), index: Box::new(mk_ident(&iv)) },
                    span: sp,
                 id: Default::default() };
                let elem_cmp = self.lower_elem_eq(ea, eb, &ety, &inner_vt, sp);
                let while_stmt = Stmt::While {
                    label: None,
                    cond: Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::And,
                            left: Box::new(mk_ident(&okv)),
                            right: Box::new(Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Lt,
                                    left: Box::new(mk_ident(&iv)),
                                    right: Box::new(mk_ident(&nv)),
                                },
                                span: sp,
                             id: Default::default() }),
                        },
                        span: sp,
                     id: Default::default() },
                    invariants: Vec::new(),
                    decreases: None,
                    body: Block {
                        stmts: vec![
                            Stmt::Expr {
                                expr: Expr {
                                    kind: ExprKind::If {
                                        cond: Box::new(Expr {
                                            kind: ExprKind::Unary { op: UnOp::Not, expr: Box::new(elem_cmp) },
                                            span: sp,
                                         id: Default::default() }),
                                        then_block: Block {
                                            stmts: vec![Stmt::Assign {
                                                target: mk_ident(&okv),
                                                op: AssignOp::Set,
                                                value: Expr { kind: ExprKind::Bool(false), span: sp , id: Default::default() },
                                                span: sp,
                                             id: Default::default() }],
                                            tail: None,
                                            span: sp,
                                        },
                                        else_branch: None,
                                    },
                                    span: sp,
                                 id: Default::default() },
                                is_discard: false,
                                span: sp,
                            },
                            Stmt::Assign {
                                target: mk_ident(&iv),
                                op: AssignOp::AddSet,
                                value: Expr { kind: ExprKind::Int(1), span: sp , id: Default::default() },
                                span: sp,
                             id: Default::default() },
                        ],
                        tail: None,
                        span: sp,
                    },
                    span: sp,
                };
                Some(Expr {
                    kind: ExprKind::Block(Block {
                        stmts: vec![
                            Stmt::Let { name: la.clone(), ty: Some(base.clone()), value: lhs, is_mut: false, span: sp },
                            Stmt::Let { name: lb.clone(), ty: Some(base.clone()), value: rhs, is_mut: false, span: sp },
                            Stmt::Let { name: nv.clone(), ty: Some(named_ty("Int")), value: mk_call("len", vec![mk_ident(&la)]), is_mut: false, span: sp },
                            Stmt::Let {
                                name: okv.clone(),
                                ty: Some(named_ty("Bool")),
                                value: Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::Eq,
                                        left: Box::new(mk_ident(&nv)),
                                        right: Box::new(mk_call("len", vec![mk_ident(&lb)])),
                                    },
                                    span: sp,
                                 id: Default::default() },
                                is_mut: true,
                                span: sp,
                            },
                            Stmt::Let { name: iv, ty: Some(named_ty("Int")), value: Expr { kind: ExprKind::Int(0), span: sp , id: Default::default() }, is_mut: true, span: sp },
                            while_stmt,
                        ],
                        tail: Some(Box::new(mk_ident(&okv))),
                        span: sp,
                    }),
                    span: sp,
                 id: Default::default() })
            }
            _ => None,
        }
    }

    #[inline(never)]
    fn lower_elem_hash(
        &mut self,
        val: Expr,
        ty: &TypeExpr,
        var_types: &BTreeMap<String, TypeExpr>,
        sp: Span,
    ) -> Expr {
        let base = self.resolve_alias(ty);
        if let TypeExpr::Named { .. } = &base {
            let full_args = vec![CallArg { name: None, value: val.clone() }];
            if let Some(final_fn) = self.resolve_concrete_monomorphized_method(ty, "hash", &full_args, var_types) {
                return Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr { kind: ExprKind::Ident(final_fn), span: sp , id: Default::default() }),
                        args: full_args,
                    },
                    span: sp,
                 id: Default::default() };
            }
        }
        self.build_structural_hash(val, &base, var_types, sp)
            .unwrap_or(Expr { kind: ExprKind::Int(0), span: sp , id: Default::default() })
    }

    #[inline(never)]
    fn build_structural_hash(
        &mut self,
        val: Expr,
        ty: &TypeExpr,
        var_types: &BTreeMap<String, TypeExpr>,
        sp: Span,
    ) -> Option<Expr> {
        let base = self.resolve_alias(ty);
        let mk_ident = |n: &str| Expr { kind: ExprKind::Ident(n.to_string()), span: sp , id: Default::default() };
        let mk_call = |f: &str, args: Vec<Expr>| Expr {
            kind: ExprKind::Call {
                callee: Box::new(mk_ident(f)),
                args: args.into_iter().map(|v| CallArg { name: None, value: v }).collect(),
            },
            span: sp,
         id: Default::default() };
        let mask_expr = |e: Expr| Expr {
            kind: ExprKind::Binary {
                op: BinOp::BitAnd,
                left: Box::new(e),
                right: Box::new(Expr { kind: ExprKind::Int(9223372036854775807), span: sp , id: Default::default() }),
            },
            span: sp,
         id: Default::default() };
        let fnv_mix = |h: Expr, v: Expr| Expr {
            kind: ExprKind::Binary {
                op: BinOp::Mul,
                left: Box::new(Expr {
                    kind: ExprKind::Binary { op: BinOp::BitXor, left: Box::new(h), right: Box::new(v) },
                    span: sp,
                 id: Default::default() }),
                right: Box::new(Expr { kind: ExprKind::Int(16777619), span: sp , id: Default::default() }),
            },
            span: sp,
         id: Default::default() };
        match &base {
            TypeExpr::Named { name, .. } if matches!(name.as_str(), "Int" | "Int64" | "ISize") => {
                Some(mask_expr(fnv_mix(Expr { kind: ExprKind::Int(2166136261), span: sp , id: Default::default() }, val)))
            }
            TypeExpr::Named { name, .. }
                if matches!(
                    name.as_str(),
                    "Int8" | "Int16" | "Int32" | "UInt8" | "UInt16" | "UInt32" | "UInt64" | "USize" | "Byte"
                ) =>
            {
                let iv = Expr { kind: ExprKind::Cast { expr: Box::new(val), ty: named_ty("Int") }, span: sp , id: Default::default() };
                Some(mask_expr(fnv_mix(Expr { kind: ExprKind::Int(2166136261), span: sp , id: Default::default() }, iv)))
            }
            TypeExpr::Named { name, .. } if name == "Bool" => Some(Expr {
                kind: ExprKind::If {
                    cond: Box::new(val),
                    then_block: Block { stmts: Vec::new(), tail: Some(Box::new(Expr { kind: ExprKind::Int(1), span: sp , id: Default::default() })), span: sp },
                    else_branch: Some(Box::new(Expr { kind: ExprKind::Int(0), span: sp , id: Default::default() })),
                },
                span: sp,
             id: Default::default() }),
            TypeExpr::Named { name, .. } if matches!(name.as_str(), "Float" | "Float64") => {
                let bits = mk_call("float_bits", vec![val]);
                Some(mask_expr(fnv_mix(Expr { kind: ExprKind::Int(2166136261), span: sp , id: Default::default() }, bits)))
            }
            TypeExpr::Named { name, .. } if matches!(name.as_str(), "Float32" | "Float16" | "BFloat16") => {
                let f64v = Expr { kind: ExprKind::Cast { expr: Box::new(val), ty: named_ty("Float") }, span: sp , id: Default::default() };
                let bits = mk_call("float_bits", vec![f64v]);
                Some(mask_expr(fnv_mix(Expr { kind: ExprKind::Int(2166136261), span: sp , id: Default::default() }, bits)))
            }
            TypeExpr::Named { name, .. } if name == "Text" => {
                let id = self.fresh_id();
                let sv = format!("__ths_{}", id);
                let hv = format!("__thh_{}", id);
                let iv = format!("__thi_{}", id);
                let nv = format!("__thn_{}", id);
                Some(Expr {
                    kind: ExprKind::Block(Block {
                        stmts: vec![
                            Stmt::Let { name: sv.clone(), ty: Some(named_ty("Text")), value: val, is_mut: false, span: sp },
                            Stmt::Let { name: nv.clone(), ty: Some(named_ty("Int")), value: mk_call("len", vec![mk_ident(&sv)]), is_mut: false, span: sp },
                            Stmt::Let { name: hv.clone(), ty: Some(named_ty("Int")), value: Expr { kind: ExprKind::Int(2166136261), span: sp , id: Default::default() }, is_mut: true, span: sp },
                            Stmt::Let { name: iv.clone(), ty: Some(named_ty("Int")), value: Expr { kind: ExprKind::Int(0), span: sp , id: Default::default() }, is_mut: true, span: sp },
                            Stmt::While {
                                label: None,
                                cond: Expr {
                                    kind: ExprKind::Binary { op: BinOp::Lt, left: Box::new(mk_ident(&iv)), right: Box::new(mk_ident(&nv)) },
                                    span: sp,
                                 id: Default::default() },
                                invariants: Vec::new(),
                                decreases: None,
                                body: Block {
                                    stmts: vec![
                                        Stmt::Assign {
                                            target: mk_ident(&hv),
                                            op: AssignOp::Set,
                                            value: fnv_mix(mk_ident(&hv), mk_call("byte_at", vec![mk_ident(&sv), mk_ident(&iv)])),
                                            span: sp,
                                         id: Default::default() },
                                        Stmt::Assign { target: mk_ident(&iv), op: AssignOp::AddSet, value: Expr { kind: ExprKind::Int(1), span: sp , id: Default::default() }, span: sp , id: Default::default() },
                                    ],
                                    tail: None,
                                    span: sp,
                                },
                                span: sp,
                            },
                        ],
                        tail: Some(Box::new(mask_expr(mk_ident(&hv)))),
                        span: sp,
                    }),
                    span: sp,
                 id: Default::default() })
            }
            TypeExpr::Named { name, .. } if name == "Bytes" => {
                let id = self.fresh_id();
                let bv = format!("__bhb_{}", id);
                let hv = format!("__bhh_{}", id);
                let iv = format!("__bhi_{}", id);
                let nv = format!("__bhn_{}", id);
                let bget = Expr {
                    kind: ExprKind::Cast {
                        expr: Box::new(mk_call("bytes_get", vec![mk_ident(&bv), mk_ident(&iv)])),
                        ty: named_ty("Int"),
                    },
                    span: sp,
                 id: Default::default() };
                Some(Expr {
                    kind: ExprKind::Block(Block {
                        stmts: vec![
                            Stmt::Let { name: bv.clone(), ty: Some(named_ty("Bytes")), value: val, is_mut: false, span: sp },
                            Stmt::Let { name: nv.clone(), ty: Some(named_ty("Int")), value: mk_call("bytes_len", vec![mk_ident(&bv)]), is_mut: false, span: sp },
                            Stmt::Let { name: hv.clone(), ty: Some(named_ty("Int")), value: Expr { kind: ExprKind::Int(2166136261), span: sp , id: Default::default() }, is_mut: true, span: sp },
                            Stmt::Let { name: iv.clone(), ty: Some(named_ty("Int")), value: Expr { kind: ExprKind::Int(0), span: sp , id: Default::default() }, is_mut: true, span: sp },
                            Stmt::While {
                                label: None,
                                cond: Expr {
                                    kind: ExprKind::Binary { op: BinOp::Lt, left: Box::new(mk_ident(&iv)), right: Box::new(mk_ident(&nv)) },
                                    span: sp,
                                 id: Default::default() },
                                invariants: Vec::new(),
                                decreases: None,
                                body: Block {
                                    stmts: vec![
                                        Stmt::Assign { target: mk_ident(&hv), op: AssignOp::Set, value: fnv_mix(mk_ident(&hv), bget), span: sp , id: Default::default() },
                                        Stmt::Assign { target: mk_ident(&iv), op: AssignOp::AddSet, value: Expr { kind: ExprKind::Int(1), span: sp , id: Default::default() }, span: sp , id: Default::default() },
                                    ],
                                    tail: None,
                                    span: sp,
                                },
                                span: sp,
                            },
                        ],
                        tail: Some(Box::new(mask_expr(mk_ident(&hv)))),
                        span: sp,
                    }),
                    span: sp,
                 id: Default::default() })
            }
            TypeExpr::Tuple(elems, _) => {
                let id = self.fresh_id();
                let tv = format!("__tuh_{}", id);
                let hv = format!("__tuhh_{}", id);
                let mut inner_vt = var_types.clone();
                inner_vt.insert(tv.clone(), base.clone());
                let mut stmts = vec![
                    Stmt::Let { name: tv.clone(), ty: Some(base.clone()), value: val, is_mut: false, span: sp },
                    Stmt::Let { name: hv.clone(), ty: Some(named_ty("Int")), value: Expr { kind: ExprKind::Int(2166136261), span: sp , id: Default::default() }, is_mut: true, span: sp },
                ];
                for (i, ety) in elems.iter().enumerate() {
                    let elem = Expr { kind: ExprKind::TupleIndex { target: Box::new(mk_ident(&tv)), index: i }, span: sp , id: Default::default() };
                    let eh = self.lower_elem_hash(elem, ety, &inner_vt, sp);
                    stmts.push(Stmt::Assign {
                        target: mk_ident(&hv),
                        op: AssignOp::Set,
                        value: fnv_mix(mk_ident(&hv), eh),
                        span: sp,
                     id: Default::default() });
                }
                Some(Expr {
                    kind: ExprKind::Block(Block { stmts, tail: Some(Box::new(mask_expr(mk_ident(&hv)))), span: sp }),
                    span: sp,
                 id: Default::default() })
            }
            TypeExpr::Named { name, args, .. } if name == "Option" => {
                let ety = args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                let id = self.fresh_id();
                let pv = format!("__ohp_{}", id);
                let mut inner_vt = var_types.clone();
                inner_vt.insert(pv.clone(), ety.clone());
                let eh = self.lower_elem_hash(mk_ident(&pv), &ety, &inner_vt, sp);
                let some_h = mask_expr(fnv_mix(fnv_mix(Expr { kind: ExprKind::Int(2166136261), span: sp , id: Default::default() }, Expr { kind: ExprKind::Int(1), span: sp , id: Default::default() }), eh));
                Some(Expr {
                    kind: ExprKind::Match {
                        scrutinee: Box::new(val),
                        arms: vec![
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "None".into(), binding: None, span: sp }],
                                guard: None,
                                body: Expr { kind: ExprKind::Int(2166136261), span: sp , id: Default::default() },
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Some".into(), binding: Some(pv), span: sp }],
                                guard: None,
                                body: some_h,
                                span: sp,
                            },
                        ],
                    },
                    span: sp,
                 id: Default::default() })
            }
            TypeExpr::Named { name, args, .. } if name == "Result" => {
                let ok_ty = args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                let err_ty = args.get(1).cloned().unwrap_or_else(|| named_ty("Any"));
                let id = self.fresh_id();
                let okv = format!("__rhok_{}", id);
                let erv = format!("__rher_{}", id);
                let mut inner_vt = var_types.clone();
                inner_vt.insert(okv.clone(), ok_ty.clone());
                inner_vt.insert(erv.clone(), err_ty.clone());
                let okh = self.lower_elem_hash(mk_ident(&okv), &ok_ty, &inner_vt, sp);
                let erh = self.lower_elem_hash(mk_ident(&erv), &err_ty, &inner_vt, sp);
                Some(Expr {
                    kind: ExprKind::Match {
                        scrutinee: Box::new(val),
                        arms: vec![
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Ok".into(), binding: Some(okv), span: sp }],
                                guard: None,
                                body: mask_expr(fnv_mix(fnv_mix(Expr { kind: ExprKind::Int(2166136261), span: sp , id: Default::default() }, Expr { kind: ExprKind::Int(1), span: sp , id: Default::default() }), okh)),
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Err".into(), binding: Some(erv), span: sp }],
                                guard: None,
                                body: mask_expr(fnv_mix(fnv_mix(Expr { kind: ExprKind::Int(2166136261), span: sp , id: Default::default() }, Expr { kind: ExprKind::Int(2), span: sp , id: Default::default() }), erh)),
                                span: sp,
                            },
                        ],
                    },
                    span: sp,
                 id: Default::default() })
            }
            TypeExpr::Named { name, args, .. } if name == "List" => {
                let ety = args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                let id = self.fresh_id();
                let lv = format!("__lhl_{}", id);
                let hv = format!("__lhh_{}", id);
                let iv = format!("__lhi_{}", id);
                let nv = format!("__lhn_{}", id);
                let mut inner_vt = var_types.clone();
                inner_vt.insert(lv.clone(), base.clone());
                inner_vt.insert(iv.clone(), named_ty("Int"));
                let elem = Expr {
                    kind: ExprKind::Index { target: Box::new(mk_ident(&lv)), index: Box::new(mk_ident(&iv)) },
                    span: sp,
                 id: Default::default() };
                let eh = self.lower_elem_hash(elem, &ety, &inner_vt, sp);
                Some(Expr {
                    kind: ExprKind::Block(Block {
                        stmts: vec![
                            Stmt::Let { name: lv.clone(), ty: Some(base.clone()), value: val, is_mut: false, span: sp },
                            Stmt::Let { name: nv.clone(), ty: Some(named_ty("Int")), value: mk_call("len", vec![mk_ident(&lv)]), is_mut: false, span: sp },
                            Stmt::Let { name: hv.clone(), ty: Some(named_ty("Int")), value: Expr { kind: ExprKind::Int(2166136261), span: sp , id: Default::default() }, is_mut: true, span: sp },
                            Stmt::Let { name: iv.clone(), ty: Some(named_ty("Int")), value: Expr { kind: ExprKind::Int(0), span: sp , id: Default::default() }, is_mut: true, span: sp },
                            Stmt::While {
                                label: None,
                                cond: Expr {
                                    kind: ExprKind::Binary { op: BinOp::Lt, left: Box::new(mk_ident(&iv)), right: Box::new(mk_ident(&nv)) },
                                    span: sp,
                                 id: Default::default() },
                                invariants: Vec::new(),
                                decreases: None,
                                body: Block {
                                    stmts: vec![
                                        Stmt::Assign { target: mk_ident(&hv), op: AssignOp::Set, value: fnv_mix(mk_ident(&hv), eh), span: sp , id: Default::default() },
                                        Stmt::Assign { target: mk_ident(&iv), op: AssignOp::AddSet, value: Expr { kind: ExprKind::Int(1), span: sp , id: Default::default() }, span: sp , id: Default::default() },
                                    ],
                                    tail: None,
                                    span: sp,
                                },
                                span: sp,
                            },
                        ],
                        tail: Some(Box::new(mask_expr(mk_ident(&hv)))),
                        span: sp,
                    }),
                    span: sp,
                 id: Default::default() })
            }
            _ => None,
        }
    }

    #[inline(never)]
    fn lower_elem_display(
        &mut self,
        val: Expr,
        ty: &TypeExpr,
        var_types: &BTreeMap<String, TypeExpr>,
        sp: Span,
    ) -> Expr {
        let base = self.resolve_alias(ty);
        if let TypeExpr::Named { .. } = &base {
            let full_args = vec![CallArg { name: None, value: val.clone() }];
            if let Some(final_fn) = self.resolve_concrete_monomorphized_method(ty, "display", &full_args, var_types) {
                return Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr { kind: ExprKind::Ident(final_fn), span: sp , id: Default::default() }),
                        args: full_args,
                    },
                    span: sp,
                 id: Default::default() };
            }
        }
        self.build_structural_display(val, &base, var_types, sp)
            .unwrap_or(Expr { kind: ExprKind::Str("".into()), span: sp , id: Default::default() })
    }

    #[inline(never)]
    fn build_structural_display(
        &mut self,
        val: Expr,
        ty: &TypeExpr,
        var_types: &BTreeMap<String, TypeExpr>,
        sp: Span,
    ) -> Option<Expr> {
        let base = self.resolve_alias(ty);
        let mk_ident = |n: &str| Expr { kind: ExprKind::Ident(n.to_string()), span: sp , id: Default::default() };
        let mk_call = |f: &str, args: Vec<Expr>| Expr {
            kind: ExprKind::Call {
                callee: Box::new(mk_ident(f)),
                args: args.into_iter().map(|v| CallArg { name: None, value: v }).collect(),
            },
            span: sp,
         id: Default::default() };
        let mk_concat = |a: Expr, b: Expr| Expr {
            kind: ExprKind::Binary { op: BinOp::Concat, left: Box::new(a), right: Box::new(b) },
            span: sp,
         id: Default::default() };
        match &base {
            TypeExpr::Named { name, .. } if name == "Text" => Some(val),
            TypeExpr::Named { name, .. } if matches!(name.as_str(), "Int" | "Int64" | "ISize") => {
                Some(mk_call("int_to_text", vec![val]))
            }
            TypeExpr::Named { name, .. }
                if matches!(
                    name.as_str(),
                    "Int8" | "Int16" | "Int32" | "UInt8" | "UInt16" | "UInt32" | "UInt64" | "USize" | "Byte"
                ) =>
            {
                Some(mk_call("int_to_text", vec![Expr { kind: ExprKind::Cast { expr: Box::new(val), ty: named_ty("Int") }, span: sp , id: Default::default() }]))
            }
            TypeExpr::Named { name, .. } if matches!(name.as_str(), "Float" | "Float64") => {
                Some(mk_call("float_to_text", vec![val]))
            }
            TypeExpr::Named { name, .. } if matches!(name.as_str(), "Float32" | "Float16" | "BFloat16") => {
                Some(mk_call("float_to_text", vec![Expr { kind: ExprKind::Cast { expr: Box::new(val), ty: named_ty("Float") }, span: sp , id: Default::default() }]))
            }
            TypeExpr::Named { name, .. } if name == "Bool" => Some(Expr {
                kind: ExprKind::If {
                    cond: Box::new(val),
                    then_block: Block { stmts: Vec::new(), tail: Some(Box::new(Expr { kind: ExprKind::Str("true".into()), span: sp , id: Default::default() })), span: sp },
                    else_branch: Some(Box::new(Expr { kind: ExprKind::Str("false".into()), span: sp , id: Default::default() })),
                },
                span: sp,
             id: Default::default() }),
            TypeExpr::Named { name, .. } if name == "Bytes" => Some(mk_concat(
                mk_concat(
                    Expr { kind: ExprKind::Str("Bytes(".into()), span: sp , id: Default::default() },
                    mk_call("int_to_text", vec![mk_call("bytes_len", vec![val])]),
                ),
                Expr { kind: ExprKind::Str(")".into()), span: sp , id: Default::default() },
            )),
            TypeExpr::Tuple(elems, _) => {
                let id = self.fresh_id();
                let tv = format!("__tdv_{}", id);
                let bv = format!("__tdb_{}", id);
                let mut inner_vt = var_types.clone();
                inner_vt.insert(tv.clone(), base.clone());
                let mut stmts = vec![
                    Stmt::Let { name: tv.clone(), ty: Some(base.clone()), value: val, is_mut: false, span: sp },
                    Stmt::Let { name: bv.clone(), ty: Some(named_ty("Int")), value: mk_call("buf_new", vec![]), is_mut: false, span: sp },
                    Stmt::Expr { expr: mk_call("buf_push_str", vec![mk_ident(&bv), Expr { kind: ExprKind::Str("(".into()), span: sp , id: Default::default() }]), is_discard: false, span: sp },
                ];
                for (i, ety) in elems.iter().enumerate() {
                    if i > 0 {
                        stmts.push(Stmt::Expr {
                            expr: mk_call("buf_push_str", vec![mk_ident(&bv), Expr { kind: ExprKind::Str(", ".into()), span: sp , id: Default::default() }]),
                            is_discard: false,
                            span: sp,
                        });
                    }
                    let elem = Expr { kind: ExprKind::TupleIndex { target: Box::new(mk_ident(&tv)), index: i }, span: sp , id: Default::default() };
                    let ed = self.lower_elem_display(elem, ety, &inner_vt, sp);
                    stmts.push(Stmt::Expr {
                        expr: mk_call("buf_push_str", vec![mk_ident(&bv), ed]),
                        is_discard: false,
                        span: sp,
                    });
                }
                stmts.push(Stmt::Expr {
                    expr: mk_call("buf_push_str", vec![mk_ident(&bv), Expr { kind: ExprKind::Str(")".into()), span: sp , id: Default::default() }]),
                    is_discard: false,
                    span: sp,
                });
                Some(Expr {
                    kind: ExprKind::Block(Block {
                        stmts,
                        tail: Some(Box::new(mk_call("buf_finish", vec![mk_ident(&bv)]))),
                        span: sp,
                    }),
                    span: sp,
                 id: Default::default() })
            }
            TypeExpr::Named { name, args, .. } if name == "Option" => {
                let ety = args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                let id = self.fresh_id();
                let pv = format!("__odp_{}", id);
                let mut inner_vt = var_types.clone();
                inner_vt.insert(pv.clone(), ety.clone());
                let ed = self.lower_elem_display(mk_ident(&pv), &ety, &inner_vt, sp);
                Some(Expr {
                    kind: ExprKind::Match {
                        scrutinee: Box::new(val),
                        arms: vec![
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "None".into(), binding: None, span: sp }],
                                guard: None,
                                body: Expr { kind: ExprKind::Str("None".into()), span: sp , id: Default::default() },
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Some".into(), binding: Some(pv), span: sp }],
                                guard: None,
                                body: mk_concat(mk_concat(Expr { kind: ExprKind::Str("Some(".into()), span: sp , id: Default::default() }, ed), Expr { kind: ExprKind::Str(")".into()), span: sp , id: Default::default() }),
                                span: sp,
                            },
                        ],
                    },
                    span: sp,
                 id: Default::default() })
            }
            TypeExpr::Named { name, args, .. } if name == "Result" => {
                let ok_ty = args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                let err_ty = args.get(1).cloned().unwrap_or_else(|| named_ty("Any"));
                let id = self.fresh_id();
                let okv = format!("__rdok_{}", id);
                let erv = format!("__rder_{}", id);
                let mut inner_vt = var_types.clone();
                inner_vt.insert(okv.clone(), ok_ty.clone());
                inner_vt.insert(erv.clone(), err_ty.clone());
                let okd = self.lower_elem_display(mk_ident(&okv), &ok_ty, &inner_vt, sp);
                let erd = self.lower_elem_display(mk_ident(&erv), &err_ty, &inner_vt, sp);
                Some(Expr {
                    kind: ExprKind::Match {
                        scrutinee: Box::new(val),
                        arms: vec![
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Ok".into(), binding: Some(okv), span: sp }],
                                guard: None,
                                body: mk_concat(mk_concat(Expr { kind: ExprKind::Str("Ok(".into()), span: sp , id: Default::default() }, okd), Expr { kind: ExprKind::Str(")".into()), span: sp , id: Default::default() }),
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Err".into(), binding: Some(erv), span: sp }],
                                guard: None,
                                body: mk_concat(mk_concat(Expr { kind: ExprKind::Str("Err(".into()), span: sp , id: Default::default() }, erd), Expr { kind: ExprKind::Str(")".into()), span: sp , id: Default::default() }),
                                span: sp,
                            },
                        ],
                    },
                    span: sp,
                 id: Default::default() })
            }
            TypeExpr::Named { name, args, .. } if name == "List" => {
                let ety = args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                let id = self.fresh_id();
                let lv = format!("__ldl_{}", id);
                let bv = format!("__ldb_{}", id);
                let iv = format!("__ldi_{}", id);
                let nv = format!("__ldn_{}", id);
                let mut inner_vt = var_types.clone();
                inner_vt.insert(lv.clone(), base.clone());
                inner_vt.insert(iv.clone(), named_ty("Int"));
                let elem = Expr {
                    kind: ExprKind::Index { target: Box::new(mk_ident(&lv)), index: Box::new(mk_ident(&iv)) },
                    span: sp,
                 id: Default::default() };
                let ed = self.lower_elem_display(elem, &ety, &inner_vt, sp);
                Some(Expr {
                    kind: ExprKind::Block(Block {
                        stmts: vec![
                            Stmt::Let { name: lv.clone(), ty: Some(base.clone()), value: val, is_mut: false, span: sp },
                            Stmt::Let { name: nv.clone(), ty: Some(named_ty("Int")), value: mk_call("len", vec![mk_ident(&lv)]), is_mut: false, span: sp },
                            Stmt::Let { name: bv.clone(), ty: Some(named_ty("Int")), value: mk_call("buf_new", vec![]), is_mut: false, span: sp },
                            Stmt::Expr { expr: mk_call("buf_push_str", vec![mk_ident(&bv), Expr { kind: ExprKind::Str("[".into()), span: sp , id: Default::default() }]), is_discard: false, span: sp },
                            Stmt::Let { name: iv.clone(), ty: Some(named_ty("Int")), value: Expr { kind: ExprKind::Int(0), span: sp , id: Default::default() }, is_mut: true, span: sp },
                            Stmt::While {
                                label: None,
                                cond: Expr {
                                    kind: ExprKind::Binary { op: BinOp::Lt, left: Box::new(mk_ident(&iv)), right: Box::new(mk_ident(&nv)) },
                                    span: sp,
                                 id: Default::default() },
                                invariants: Vec::new(),
                                decreases: None,
                                body: Block {
                                    stmts: vec![
                                        Stmt::Expr {
                                            expr: Expr {
                                                kind: ExprKind::If {
                                                    cond: Box::new(Expr {
                                                        kind: ExprKind::Binary { op: BinOp::Gt, left: Box::new(mk_ident(&iv)), right: Box::new(Expr { kind: ExprKind::Int(0), span: sp , id: Default::default() }) },
                                                        span: sp,
                                                     id: Default::default() }),
                                                    then_block: Block {
                                                        stmts: vec![Stmt::Expr {
                                                            expr: mk_call("buf_push_str", vec![mk_ident(&bv), Expr { kind: ExprKind::Str(", ".into()), span: sp , id: Default::default() }]),
                                                            is_discard: false,
                                                            span: sp,
                                                        }],
                                                        tail: None,
                                                        span: sp,
                                                    },
                                                    else_branch: None,
                                                },
                                                span: sp,
                                             id: Default::default() },
                                            is_discard: false,
                                            span: sp,
                                        },
                                        Stmt::Expr { expr: mk_call("buf_push_str", vec![mk_ident(&bv), ed]), is_discard: false, span: sp },
                                        Stmt::Assign { target: mk_ident(&iv), op: AssignOp::AddSet, value: Expr { kind: ExprKind::Int(1), span: sp , id: Default::default() }, span: sp , id: Default::default() },
                                    ],
                                    tail: None,
                                    span: sp,
                                },
                                span: sp,
                            },
                            Stmt::Expr { expr: mk_call("buf_push_str", vec![mk_ident(&bv), Expr { kind: ExprKind::Str("]".into()), span: sp , id: Default::default() }]), is_discard: false, span: sp },
                        ],
                        tail: Some(Box::new(mk_call("buf_finish", vec![mk_ident(&bv)]))),
                        span: sp,
                    }),
                    span: sp,
                 id: Default::default() })
            }
            _ => None,
        }
    }

    #[inline(never)]
    fn lower_concat_buf_fused(
        &mut self,
        raw_parts: Vec<&Expr>,
        sp: Span,
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
    ) -> Expr {
        let sid = self.fresh_id();
        let sb = format!("__sb_{}", sid);
        let mk_push = |callee_name: &str, arg_expr: Expr, psp: Span| Stmt::Let {
            name: "_".into(),
            ty: None,
            value: Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Ident(callee_name.into()),
                        span: psp,
                        id: Default::default(),
                    }),
                    args: vec![
                        CallArg {
                            name: None,
                            value: Expr {
                                kind: ExprKind::Ident(sb.clone()),
                                span: psp,
                                id: Default::default(),
                            },
                        },
                        CallArg {
                            name: None,
                            value: arg_expr,
                        },
                    ],
                },
                span: psp,
                id: Default::default(),
            },
            is_mut: false,
            span: psp,
        };
        let mut bstmts = Vec::with_capacity(raw_parts.len() + 1);
        bstmts.push(Stmt::Let {
            name: sb.clone(),
            ty: Some(named_ty("Int")),
            value: Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Ident("buf_new".into()),
                        span: sp,
                        id: Default::default(),
                    }),
                    args: Vec::new(),
                },
                span: sp,
                id: Default::default(),
            },
            is_mut: false,
            span: sp,
        });
        for p in raw_parts {
            if matches!(&p.kind, ExprKind::Str(s) if s.is_empty()) {
                continue;
            }
            let mut pushed_fast = false;
            if let ExprKind::Call { callee, args } = &p.kind {
                if args.is_empty() {
                    if let ExprKind::Field { target, field } = &callee.kind {
                        if field == "display" || field == "to_text" {
                            let lt = self.lower_expr(target, var_types, ret_ty, None);
                            let mut ty = self.resolve_alias(&self.infer_expr_ty(&lt, var_types));
                            if matches!(ty, TypeExpr::Named { ref name, .. } if name == "Any") {
                                ty = self.resolve_alias(&self.infer_expr_ty(target, var_types));
                            }
                            if matches!(&ty, TypeExpr::Named { name, args, .. } if name == "Text" && args.is_empty()) {
                                bstmts.push(mk_push("buf_push_str", lt, p.span));
                                pushed_fast = true;
                            } else if matches!(&ty, TypeExpr::Named { name, args, .. } if (name == "Int" || name == "Int64") && args.is_empty()) {
                                bstmts.push(mk_push("buf_push_int", lt, p.span));
                                pushed_fast = true;
                            }
                        }
                    }
                } else if args.len() == 1 {
                    if let ExprKind::Ident(fname) = &callee.kind {
                        if fname == "int_to_text" {
                            let la = self.lower_expr(&args[0].value, var_types, ret_ty, None);
                            bstmts.push(mk_push("buf_push_int", la, p.span));
                            pushed_fast = true;
                        }
                    }
                }
            }
            if !pushed_fast {
                let lp = self.lower_expr(p, var_types, ret_ty, None);
                bstmts.push(mk_push("buf_push_str", lp, p.span));
            }
        }
        Expr {
            kind: ExprKind::Block(Block {
                stmts: bstmts,
                tail: Some(Box::new(Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr {
                            kind: ExprKind::Ident("buf_finish".into()),
                            span: sp,
                            id: Default::default(),
                        }),
                        args: vec![CallArg {
                            name: None,
                            value: Expr {
                                kind: ExprKind::Ident(sb),
                                span: sp,
                                id: Default::default(),
                            },
                        }],
                    },
                    span: sp,
                    id: Default::default(),
                })),
                span: sp,
            }),
            span: sp,
            id: Default::default(),
        }
    }
}

fn subst_self_in_expr(expr: &Expr, var: &str) -> Expr {
    let kind = match &expr.kind {
        ExprKind::Ident(s) if s == "self" => ExprKind::Ident(var.to_string()),
        ExprKind::Binary { op, left, right } => ExprKind::Binary {
            op: *op,
            left: Box::new(subst_self_in_expr(left, var)),
            right: Box::new(subst_self_in_expr(right, var)),
        },
        ExprKind::Unary { op, expr: inner } => ExprKind::Unary {
            op: *op,
            expr: Box::new(subst_self_in_expr(inner, var)),
        },
        ExprKind::Call { callee, args } => ExprKind::Call {
            callee: Box::new(subst_self_in_expr(callee, var)),
            args: args
                .iter()
                .map(|a| CallArg {
                    name: a.name.clone(),
                    value: subst_self_in_expr(&a.value, var),
                })
                .collect(),
        },
        ExprKind::Field { target, field } => ExprKind::Field {
            target: Box::new(subst_self_in_expr(target, var)),
            field: field.clone(),
        },
        ExprKind::Index { target, index } => ExprKind::Index {
            target: Box::new(subst_self_in_expr(target, var)),
            index: Box::new(subst_self_in_expr(index, var)),
        },
        ExprKind::Cast { expr: inner, ty } => ExprKind::Cast {
            expr: Box::new(subst_self_in_expr(inner, var)),
            ty: ty.clone(),
        },
        other => other.clone(),
    };
    Expr {
        kind,
        span: expr.span,
     id: Default::default() }
}

fn collect_pattern_names(pat: &Pattern, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::Ident(s, _) if s != "_" => {
            out.insert(s.clone());
        }
        Pattern::Variant { binding: Some(b), .. } if b != "_" => {
            out.insert(b.clone());
        }
        Pattern::VariantMulti { patterns, .. } | Pattern::Tuple(patterns, _) => {
            for p in patterns {
                collect_pattern_names(p, out);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_pattern_names(p, out);
            }
        }
        Pattern::Bind { name, pat, .. } => {
            if name != "_" {
                out.insert(name.clone());
            }
            collect_pattern_names(pat, out);
        }
        _ => {}
    }
}

fn expr_contains_return(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Block(b) | ExprKind::Unsafe(b) => block_contains_return(b),
        ExprKind::If { cond, then_block, else_branch } => {
            expr_contains_return(cond)
                || block_contains_return(then_block)
                || else_branch.as_deref().is_some_and(expr_contains_return)
        }
        ExprKind::Match { scrutinee, arms } => {
            expr_contains_return(scrutinee)
                || arms.iter().any(|a| {
                    a.guard.as_ref().is_some_and(expr_contains_return)
                        || expr_contains_return(&a.body)
                })
        }
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index { target: left, index: right }
        | ExprKind::Range { start: left, end: right } => {
            expr_contains_return(left) || expr_contains_return(right)
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Field { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::Await(inner)
        | ExprKind::Try(inner)
        | ExprKind::ArrayRepeat { value: inner, .. } => expr_contains_return(inner),
        ExprKind::Call { callee, args } => {
            expr_contains_return(callee) || args.iter().any(|a| expr_contains_return(&a.value))
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => es.iter().any(expr_contains_return),
        ExprKind::RecordLit { fields, .. } => fields.iter().any(|(_, v)| expr_contains_return(v)),
        ExprKind::RecordUpdate { base, fields, .. } => {
            expr_contains_return(base) || fields.iter().any(|(_, v)| expr_contains_return(v))
        }
        ExprKind::Lambda { .. } => false,
        _ => false,
    }
}

fn block_contains_return(blk: &Block) -> bool {
    blk.stmts.iter().any(|s| match s {
        Stmt::Return { .. } => true,
        Stmt::Let { value, .. } | Stmt::LetTuple { value, .. } | Stmt::Assign { value, .. } => {
            expr_contains_return(value)
        }
        Stmt::Expr { expr, .. } => expr_contains_return(expr),
        Stmt::While { cond, body, .. } => expr_contains_return(cond) || block_contains_return(body),
        Stmt::For { iter, body, .. } => expr_contains_return(iter) || block_contains_return(body),
        Stmt::Mutate { body, .. } | Stmt::Phase { body, .. } | Stmt::Defer { body, .. } => {
            block_contains_return(body)
        }
        _ => false,
    }) || blk.tail.as_deref().is_some_and(expr_contains_return)
}

pub(super) fn find_mutably_captured_vars_in_block(blk: &Block) -> BTreeSet<String> {
    let mut local_muts = BTreeSet::new();
    for s in &blk.stmts {
        if let Stmt::Let { name, is_mut: true, .. } = s {
            local_muts.insert(name.clone());
        }
    }
    if local_muts.is_empty() {
        return BTreeSet::new();
    }
    let mut lambda_captured = BTreeSet::new();
    collect_lambda_free_vars_block(blk, &mut lambda_captured);
    let mut out = BTreeSet::new();
    for v in local_muts {
        if lambda_captured.contains(&v) {
            out.insert(v);
        }
    }
    out
}

fn collect_lambda_free_vars_block(blk: &Block, out: &mut BTreeSet<String>) {
    for s in &blk.stmts {
        match s {
            Stmt::Let { value, .. } | Stmt::LetTuple { value, .. } => {
                collect_lambda_free_vars_expr(value, out);
            }
            Stmt::Assign { target, value, .. } => {
                collect_lambda_free_vars_expr(target, out);
                collect_lambda_free_vars_expr(value, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_lambda_free_vars_expr(cond, out);
                collect_lambda_free_vars_block(body, out);
            }
            Stmt::For { iter, body, .. } => {
                collect_lambda_free_vars_expr(iter, out);
                collect_lambda_free_vars_block(body, out);
            }
            Stmt::Mutate { body, .. }
            | Stmt::Phase { body, .. }
            | Stmt::Defer { body, .. }
            | Stmt::Ghost { body, .. } => {
                collect_lambda_free_vars_block(body, out);
            }
            Stmt::Return { value: Some(e), .. }
            | Stmt::Assert { cond: e, .. }
            | Stmt::Expr { expr: e, .. } => collect_lambda_free_vars_expr(e, out),
            _ => {}
        }
    }
    if let Some(t) = &blk.tail {
        collect_lambda_free_vars_expr(t, out);
    }
}

fn collect_lambda_free_vars_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match &expr.kind {
        ExprKind::Lambda { params, body, .. } => {
            let bound: BTreeSet<String> = params
                .iter()
                .filter(|p| p.name != "_")
                .map(|p| p.name.clone())
                .collect();
            collect_free_vars_expr(body, &bound, out);
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
            collect_lambda_free_vars_block(b, out);
        }
        ExprKind::If { cond, then_block, else_branch } => {
            collect_lambda_free_vars_expr(cond, out);
            collect_lambda_free_vars_block(then_block, out);
            if let Some(eb) = else_branch {
                collect_lambda_free_vars_expr(eb, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_lambda_free_vars_expr(scrutinee, out);
            for a in arms {
                if let Some(g) = &a.guard {
                    collect_lambda_free_vars_expr(g, out);
                }
                collect_lambda_free_vars_expr(&a.body, out);
            }
        }
        ExprKind::Binary { left, right, .. } | ExprKind::Range { start: left, end: right } => {
            collect_lambda_free_vars_expr(left, out);
            collect_lambda_free_vars_expr(right, out);
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Await(e)
        | ExprKind::Old(e)
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::GenericInst { expr: e, .. }
        | ExprKind::ArrayRepeat { value: e, .. } => collect_lambda_free_vars_expr(e, out),
        ExprKind::Index { target, index } => {
            collect_lambda_free_vars_expr(target, out);
            collect_lambda_free_vars_expr(index, out);
        }
        ExprKind::Call { callee, args } => {
            collect_lambda_free_vars_expr(callee, out);
            for a in args {
                collect_lambda_free_vars_expr(&a.value, out);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                collect_lambda_free_vars_expr(v, out);
            }
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => {
            for e in es {
                collect_lambda_free_vars_expr(e, out);
            }
        }
        _ => {}
    }
}

fn collect_free_vars_block(blk: &Block, bound: &BTreeSet<String>, free: &mut BTreeSet<String>) {
    let mut local_bound = bound.clone();
    for s in &blk.stmts {
        match s {
            Stmt::Let { name, value, .. } => {
                collect_free_vars_expr(value, &local_bound, free);
                if name != "_" {
                    local_bound.insert(name.clone());
                }
            }
            Stmt::LetTuple { names, value, .. } => {
                collect_free_vars_expr(value, &local_bound, free);
                for n in names {
                    if n != "_" {
                        local_bound.insert(n.clone());
                    }
                }
            }
            Stmt::Assign { target, value, .. } => {
                collect_free_vars_expr(target, &local_bound, free);
                collect_free_vars_expr(value, &local_bound, free);
            }
            Stmt::Return { value: Some(e), .. } | Stmt::Expr { expr: e, .. } => {
                collect_free_vars_expr(e, &local_bound, free);
            }
            Stmt::Assert { cond, .. } => {
                collect_free_vars_expr(cond, &local_bound, free);
            }
            Stmt::Mutate { target, body, .. } | Stmt::Phase { target, body, .. } => {
                if !local_bound.contains(target) {
                    free.insert(target.clone());
                }
                collect_free_vars_block(body, &local_bound, free);
            }
            Stmt::While { cond, body, .. } => {
                collect_free_vars_expr(cond, &local_bound, free);
                collect_free_vars_block(body, &local_bound, free);
            }
            Stmt::Defer { body, .. } => {
                collect_free_vars_block(body, &local_bound, free);
            }
            Stmt::For { binding, iter, body, .. } => {
                collect_free_vars_expr(iter, &local_bound, free);
                let mut fbound = local_bound.clone();
                match binding {
                    ForBinding::Ident(v) if v != "_" => {
                        fbound.insert(v.clone());
                    }
                    ForBinding::Tuple(ns) => {
                        for n in ns {
                            if n != "_" {
                                fbound.insert(n.clone());
                            }
                        }
                    }
                    _ => {}
                }
                collect_free_vars_block(body, &fbound, free);
            }
            _ => {}
        }
    }
    if let Some(t) = &blk.tail {
        collect_free_vars_expr(t, &local_bound, free);
    }
}

pub(super) fn collect_free_vars_expr(expr: &Expr, bound: &BTreeSet<String>, free: &mut BTreeSet<String>) {
    match &expr.kind {
        ExprKind::Ident(s) => {
            if !bound.contains(s) {
                free.insert(s.clone());
            }
        }
        ExprKind::Binary { left, right, .. } | ExprKind::Range { start: left, end: right } => {
            collect_free_vars_expr(left, bound, free);
            collect_free_vars_expr(right, bound, free);
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Field { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::Try(inner)
        | ExprKind::Await(inner)
        | ExprKind::Old(inner)
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::ArrayRepeat { value: inner, .. }
        | ExprKind::GenericInst { expr: inner, .. } => {
            collect_free_vars_expr(inner, bound, free);
        }
        ExprKind::Index { target, index } => {
            collect_free_vars_expr(target, bound, free);
            collect_free_vars_expr(index, bound, free);
        }
        ExprKind::Call { callee, args } => {
            collect_free_vars_expr(callee, bound, free);
            for a in args {
                collect_free_vars_expr(&a.value, bound, free);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                collect_free_vars_expr(v, bound, free);
            }
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => {
            for e in es {
                collect_free_vars_expr(e, bound, free);
            }
        }
        ExprKind::If { cond, then_block, else_branch } => {
            collect_free_vars_expr(cond, bound, free);
            collect_free_vars_block(then_block, bound, free);
            if let Some(eb) = else_branch {
                collect_free_vars_expr(eb, bound, free);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_free_vars_expr(scrutinee, bound, free);
            for arm in arms {
                let mut abound = bound.clone();
                for p in &arm.patterns {
                    collect_pattern_names(p, &mut abound);
                }
                if let Some(g) = &arm.guard {
                    collect_free_vars_expr(g, &abound, free);
                }
                collect_free_vars_expr(&arm.body, &abound, free);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) => collect_free_vars_block(b, bound, free),
        ExprKind::Lambda { params, body, .. } => {
            let mut lbound = bound.clone();
            for p in params {
                if p.name != "_" {
                    lbound.insert(p.name.clone());
                }
            }
            collect_free_vars_expr(body, &lbound, free);
        }
        _ => {}
    }
}
