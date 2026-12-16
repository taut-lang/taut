use super::*;

impl LowerCtx {
    /// Wraps a compiler-synthesized `Cast` in `ExprKind::Wrapping` while strictly evaluating
    /// any non-trivial user operand `val` into a fresh `let` temp OUTSIDE the wrapping scope,
    /// so user-written checked arithmetic/casts inside `val` are never masked by `in_wrapping`.
    pub(super) fn wrap_synth_cast(&mut self, val: Expr, dst_ty: TypeExpr, sp: Span) -> Expr {
        if matches!(val.kind, ExprKind::Int(_) | ExprKind::Ident(_)) {
            return Expr {
                kind: ExprKind::Wrapping(Block {
                    stmts: Vec::new(),
                    tail: Some(Box::new(Expr {
                        kind: ExprKind::Cast {
                            expr: Box::new(val),
                            ty: dst_ty,
                            mode: taut_syntax::CastMode::Proved,
                        },
                        span: sp,
                        id: Default::default(),
                    })),
                    span: sp,
                }),
                span: sp,
                id: Default::default(),
            };
        }
        let tmp = format!("__wcast_{}", self.fresh_id());
        Expr {
            kind: ExprKind::Block(Block {
                stmts: vec![Stmt::Let {
                    name: tmp.clone(),
                    ty: None,
                    value: val,
                    is_mut: false,
                    span: sp,
                }],
                tail: Some(Box::new(Expr {
                    kind: ExprKind::Wrapping(Block {
                        stmts: Vec::new(),
                        tail: Some(Box::new(Expr {
                            kind: ExprKind::Cast {
                                expr: Box::new(Expr {
                                    kind: ExprKind::Ident(tmp),
                                    span: sp,
                                    id: Default::default(),
                                }),
                                ty: dst_ty,
                                mode: taut_syntax::CastMode::Proved,
                            },
                            span: sp,
                            id: Default::default(),
                        })),
                        span: sp,
                    }),
                    span: sp,
                    id: Default::default(),
                })),
                span: sp,
            }),
            span: sp,
            id: Default::default(),
        }
    }

    pub(super) fn bool_or_int_to_backing(
        &mut self,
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
                                mode: taut_syntax::CastMode::Proved,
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
                            mode: taut_syntax::CastMode::Proved,
                        },
                        span: sp,
                     id: Default::default() })),
                },
                span: sp,
             id: Default::default() }
        } else {
            self.wrap_synth_cast(lv, bty.clone(), sp)
        }
    }

    pub(super) fn extract_bitfield_value(
        &mut self,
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
        let mask_cast = self.wrap_synth_cast(
            Expr {
                kind: ExprKind::Int(mask as i64),
                span: sp,
                id: Default::default(),
            },
            word_ty.clone(),
            sp,
        );
        let extracted = Expr {
            kind: ExprKind::Binary {
                op: BinOp::BitAnd,
                left: Box::new(shifted),
                right: Box::new(mask_cast),
            },
            span: sp,
            id: Default::default(),
        };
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
                            mode: taut_syntax::CastMode::Proved,
                        },
                        span: sp,
                     id: Default::default() }),
                },
                span: sp,
             id: Default::default() }
        } else if let Some(fty) = field_ty {
            if fty.display_name() != word_ty.display_name() {
                self.wrap_synth_cast(extracted, fty.clone(), sp)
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
                    mode: taut_syntax::CastMode::Proved,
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
                let as_b = self.bool_or_int_to_backing(lv, fl.is_bool, &bty, sp);
                let masked = Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::BitAnd,
                        left: Box::new(as_b),
                        right: Box::new(Expr {
                            kind: ExprKind::Wrapping(Block {
                                stmts: Vec::new(),
                                tail: Some(Box::new(Expr {
                                    kind: ExprKind::Cast {
                                        expr: Box::new(Expr {
                                            kind: ExprKind::Int(fl.mask as i64),
                                            span: sp,
                                            id: Default::default(),
                                        }),
                                        ty: bty.clone(),
                                        mode: taut_syntax::CastMode::Proved,
                                    },
                                    span: sp,
                                    id: Default::default(),
                                })),
                                span: sp,
                            }),
                            span: sp,
                            id: Default::default(),
                        }),
                    },
                    span: sp,
                    id: Default::default(),
                };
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
                                    mode: taut_syntax::CastMode::Proved,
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
                                    self.bool_or_int_to_backing(lv, slot.is_bool, &wty, sp);
                                let masked = Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::BitAnd,
                                        left: Box::new(as_w),
                                        right: Box::new(Expr {
                                            kind: ExprKind::Wrapping(Block {
                                                stmts: Vec::new(),
                                                tail: Some(Box::new(Expr {
                                                    kind: ExprKind::Cast {
                                                        expr: Box::new(Expr {
                                                            kind: ExprKind::Int(slot.mask as i64),
                                                            span: sp,
                                                            id: Default::default(),
                                                        }),
                                                        ty: wty.clone(),
                                                        mode: taut_syntax::CastMode::Proved,
                                                    },
                                                    span: sp,
                                                    id: Default::default(),
                                                })),
                                                span: sp,
                                            }),
                                            span: sp,
                                            id: Default::default(),
                                        }),
                                    },
                                    span: sp,
                                    id: Default::default(),
                                };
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

    #[inline(never)]
    pub(super) fn try_fold_comptime_type_expr(
        &self,
        expr: &Expr,
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> Option<Expr> {
        let sp = expr.span;
        if expr.id.is_valid()
            && let Some(val) = self.hir.comptime_type_props.get(&expr.id)
        {
            return Some(match val {
                taut_syntax::ComptimeTypePropVal::Int(n) => Expr::new(ExprKind::Int(*n), sp),
                taut_syntax::ComptimeTypePropVal::Text(s) => Expr::new(ExprKind::Str(s.clone()), sp),
            });
        }
        let resolve_operand = |operand: &Expr| -> TypeExpr {
            let is_local = matches!(&operand.kind, ExprKind::Ident(n) if var_types.contains_key(n));
            if !is_local
                && let Some(ty) = taut_syntax::comptime::expr_as_type_expr(operand)
            {
                return ty;
            }
            self.infer_expr_ty(operand, var_types)
        };
        match &expr.kind {
            ExprKind::Field { target, field } => {
                let ExprKind::Field { target: operand, field: tf } = &target.kind else {
                    return None;
                };
                if tf != "type" {
                    return None;
                }
                let ty = resolve_operand(operand);
                match field.as_str() {
                    "size" | "size_bytes" => {
                        Some(Expr::new(ExprKind::Int(self.layout.size_and_align(&ty).0 as i64), sp))
                    }
                    "align" | "align_bytes" => {
                        Some(Expr::new(ExprKind::Int(self.layout.size_and_align(&ty).1 as i64), sp))
                    }
                    "name" => Some(Expr::new(ExprKind::Str(ty.display_name()), sp)),
                    _ => None,
                }
            }
            ExprKind::Call { callee, args } if args.len() == 1 => {
                let ExprKind::Field { target, field } = &callee.kind else {
                    return None;
                };
                if field != "offset_of" {
                    return None;
                }
                let ExprKind::Field { target: operand, field: tf } = &target.kind else {
                    return None;
                };
                if tf != "type" {
                    return None;
                }
                let ty = resolve_operand(operand);
                let fname = match &args[0].value.kind {
                    ExprKind::Ident(s) | ExprKind::Str(s) => s.as_str(),
                    _ => return None,
                };
                let resolved = self.resolve_alias(&ty);
                let TypeExpr::Named { name, .. } = resolved else {
                    return None;
                };
                self.layout
                    .offset_of(&name, fname)
                    .map(|off| Expr::new(ExprKind::Int(off as i64), sp))
            }
            ExprKind::Binary {
                op: op @ (BinOp::Eq | BinOp::Ne),
                left,
                right,
            } => {
                let l_is_type = matches!(&left.kind, ExprKind::Field { field, .. } if field == "type");
                let r_is_type = matches!(&right.kind, ExprKind::Field { field, .. } if field == "type");
                if !l_is_type && !r_is_type {
                    return None;
                }
                let extract_ty = |e: &Expr| -> Option<TypeExpr> {
                    if let ExprKind::Field { target, field } = &e.kind
                        && field == "type"
                    {
                        return Some(resolve_operand(target));
                    }
                    taut_syntax::comptime::expr_as_type_expr(e)
                };
                let lt = extract_ty(left)?;
                let rt = extract_ty(right)?;
                let canon = |t: &TypeExpr| -> String {
                    let r = self.resolve_alias(t);
                    match &r {
                        TypeExpr::Named { name, args, .. } if args.is_empty() => {
                            match name.as_str() {
                                "Int" | "Int64" | "ISize" => "Int".into(),
                                "UInt64" | "USize" => "UInt64".into(),
                                "Float" | "Float64" => "Float".into(),
                                _ => r.display_name(),
                            }
                        }
                        _ => r.display_name(),
                    }
                };
                let eq = canon(&lt) == canon(&rt);
                Some(Expr::new(
                    ExprKind::Bool(if *op == BinOp::Eq { eq } else { !eq }),
                    sp,
                ))
            }
            _ => None,
        }
    }

    pub(super) fn lower_expr(
        &mut self,
        expr: &Expr,
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        expected_ty: Option<&TypeExpr>,
    ) -> Expr {
        if let Some(folded) = self.try_fold_comptime_type_expr(expr, var_types) {
            return folded;
        }
        let sp = expr.span;
        let kind = match &expr.kind {
            ExprKind::ByteStr(bytes) => self.lower_bytestr_expr(bytes, sp),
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
                                mode: taut_syntax::CastMode::Proved,
                            },
                            span: sp,
                         id: Default::default() };
                    }
                }
                ExprKind::Float(*x)
            }
            ExprKind::Ident(s) => {
                if s.starts_with('.') {
                    return self.lower_dot_variant_ident(expr.id, s, expected_ty, sp);
                }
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
                    if let Some((cty, cval)) = self.consts.get(s).cloned() {
                        return self.lower_expr(&cval, var_types, ret_ty, expected_ty.or(Some(&cty)));
                    }
                }
                ExprKind::Ident(s.clone())
            }
            ExprKind::Unsafe(b) => {
                let mut lv = var_types.clone();
                ExprKind::Block(self.lower_block(b, &mut lv, expected_ty))
            }
            ExprKind::Wrapping(b) => {
                ExprKind::Wrapping(self.lower_wrapping_block(b, var_types, expected_ty))
            }
            ExprKind::MatchPred { scrutinee, patterns } => {
                return self.lower_match_pred_expr(scrutinee, patterns, var_types, ret_ty, expected_ty, sp, expr.id);
            }
            ExprKind::Cast { expr: inner, ty, mode } => {
                return self.lower_cast_expr(inner, ty, *mode, var_types, ret_ty, sp, expr.id);
            }
            ExprKind::TryCast { expr: inner, ty, returns_option } => {
                let src_ty = self.infer_expr_ty(inner, var_types);
                let lv = self.lower_expr(inner, var_types, ret_ty, None);
                if expr.id.is_valid()
                    && let Some(conv) = self.hir.cast_conversions.get(&expr.id).cloned()
                {
                    if conv.trait_name == "TryFrom"
                        && !conv.resolved_sym.is_empty()
                        && self.has_lowered_fn_sym(&conv.resolved_sym)
                    {
                        return Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr {
                                    kind: ExprKind::Ident(conv.resolved_sym),
                                    span: sp,
                                    id: NodeId::DUMMY,
                                }),
                                args: vec![CallArg {
                                    name: None,
                                    value: lv,
                                }],
                            },
                            span: sp,
                            id: expr.id,
                        };
                    }
                    if conv.trait_name == "Distinct" {
                        if !conv.resolved_sym.is_empty() && self.has_lowered_fn_sym(&conv.resolved_sym)
                        {
                            return Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr {
                                        kind: ExprKind::Ident(conv.resolved_sym),
                                        span: sp,
                                        id: NodeId::DUMMY,
                                    }),
                                    args: vec![CallArg {
                                        name: None,
                                        value: lv,
                                    }],
                                },
                                span: sp,
                                id: expr.id,
                            };
                        }
                        if conv.resolved_sym.is_empty()
                            || self.is_refinement_cast_infallible(&src_ty, ty, expr.id)
                        {
                            let cast_v = if self.resolve_alias(&src_ty).display_name()
                                != self.resolve_alias(ty).display_name()
                            {
                                self.wrap_synth_cast(lv, self.resolve_alias(ty), sp)
                            } else {
                                lv
                            };
                            return Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr {
                                        kind: ExprKind::Ident("Some".into()),
                                        span: sp,
                                        id: NodeId::DUMMY,
                                    }),
                                    args: vec![CallArg {
                                        name: None,
                                        value: cast_v,
                                    }],
                                },
                                span: sp,
                                id: expr.id,
                            };
                        }
                        return self.lower_fallible_refinement_check(
                            lv, &src_ty, ty, true, var_types, ret_ty, sp,
                        );
                    }
                }
                if let Some(tf_fn) = self.lookup_try_from_impl_fn(ty, &src_ty) {
                    return Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident(tf_fn),
                                span: sp,
                                id: NodeId::DUMMY,
                            }),
                            args: vec![CallArg {
                                name: None,
                                value: lv,
                            }],
                        },
                        span: sp,
                        id: expr.id,
                    };
                }
                if let TypeExpr::Named { name: tname, .. } = ty
                    && self.type_aliases.get(tname).is_some_and(|ta| ta.is_distinct)
                {
                    if let Some(sym) = self
                        .inherent_methods
                        .get(&(tname.clone(), "try_from".into()))
                        .and_then(|v| v.first())
                        .cloned()
                    {
                        return Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr {
                                    kind: ExprKind::Ident(sym),
                                    span: sp,
                                    id: NodeId::DUMMY,
                                }),
                                args: vec![CallArg {
                                    name: None,
                                    value: lv,
                                }],
                            },
                            span: sp,
                            id: expr.id,
                        };
                    }
                    if self.is_refinement_cast_infallible(&src_ty, ty, expr.id) {
                        let cast_v = if self.resolve_alias(&src_ty).display_name()
                            != self.resolve_alias(ty).display_name()
                        {
                            self.wrap_synth_cast(lv, self.resolve_alias(ty), sp)
                        } else {
                            lv
                        };
                        return Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr {
                                    kind: ExprKind::Ident("Some".into()),
                                    span: sp,
                                    id: NodeId::DUMMY,
                                }),
                                args: vec![CallArg {
                                    name: None,
                                    value: cast_v,
                                }],
                            },
                            span: sp,
                            id: expr.id,
                        };
                    }
                    return self.lower_fallible_refinement_check(
                        lv, &src_ty, ty, true, var_types, ret_ty, sp,
                    );
                }
                if self.is_refinement_cast_infallible(&src_ty, ty, expr.id) {
                    let cast_v = if self.resolve_alias(&src_ty).display_name()
                        != self.resolve_alias(ty).display_name()
                    {
                        self.wrap_synth_cast(lv, ty.clone(), sp)
                    } else {
                        lv
                    };
                    let ok_ctor = if *returns_option { "Some" } else { "Ok" };
                    return Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident(ok_ctor.into()),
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
                    lv, &src_ty, ty, *returns_option, var_types, ret_ty, sp,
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
                        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => block_has_early_exit(b),
                        ExprKind::Match { scrutinee, arms } => {
                            has_early_exit(scrutinee) || arms.iter().any(|a| has_early_exit(&a.body))
                        }
                        _ => false,
                    }
                }
                fn block_has_early_exit(b: &Block) -> bool {
                    b.stmts.iter().any(|s| match s {
                        Stmt::Return { .. } | Stmt::Break { .. } | Stmt::Continue { .. } => true,
                        Stmt::Let { value, .. }
                        | Stmt::LetTuple { value, .. }
                        | Stmt::LetRecord { value, .. }
                        | Stmt::Assign { value, .. } => has_early_exit(value),
                        Stmt::Expr { expr, .. } | Stmt::Assert { cond: expr, .. } => has_early_exit(expr),
                        Stmt::While { cond, body, .. } => has_early_exit(cond) || block_has_early_exit(body),
                        Stmt::For { iter, step, body, .. } => {
                            has_early_exit(iter)
                                || step.as_deref().is_some_and(has_early_exit)
                                || block_has_early_exit(body)
                        }
                        Stmt::Phase { body, .. } | Stmt::Defer { body, .. } => block_has_early_exit(body),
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
                if self.in_wrapping
                    && matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul)
                    && let Some(wrapped) =
                        self.try_lower_wrapping_binop(*op, &ll, &lr, var_types, sp, expr.id)
                {
                    return wrapped;
                }
                ExprKind::Binary {
                    op: *op,
                    left: Box::new(ll),
                    right: Box::new(lr),
                }
            }
            ExprKind::Binary { op, left, right } => {
                return self.lower_binary_expr(*op, left, right, var_types, ret_ty, expected_ty, sp, expr.id);
            }
            ExprKind::Unary { op, expr: inner } => {
                let pre_ity = self.infer_expr_ty(inner, var_types);
                let inner_exp = if matches!(op, UnOp::Neg | UnOp::BitNot) {
                    expected_ty
                } else {
                    None
                };
                let li = self.lower_expr(inner, var_types, ret_ty, inner_exp);
                if matches!(op, UnOp::Neg) {
                    if let Some(call_expr) = self.lower_user_op_with_hint(
                        expr.id,
                        "neg",
                        li.clone(),
                        None,
                        Some(&pre_ity),
                        var_types,
                        sp,
                    ) {
                        return call_expr;
                    }
                    if self.in_wrapping {
                        let ity = self.resolve_alias(&self.infer_expr_ty(&li, var_types));
                        if let TypeExpr::Named { ref name, .. } = ity
                            && ScalarKind::from_name(name).is_some_and(|s| s.is_int())
                        {
                            let zero_expr = if name == "Int" || name == "Int64" {
                                Expr {
                                    kind: ExprKind::Int(0),
                                    span: sp,
                                    id: NodeId::DUMMY,
                                }
                            } else {
                                Expr {
                                    kind: ExprKind::Cast {
                                        expr: Box::new(Expr {
                                            kind: ExprKind::Int(0),
                                            span: sp,
                                            id: NodeId::DUMMY,
                                        }),
                                        ty: ity.clone(),
                                        mode: taut_syntax::CastMode::Proved,
                                    },
                                    span: sp,
                                    id: NodeId::DUMMY,
                                }
                            };
                            return Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr {
                                        kind: ExprKind::Ident("wrapping_sub".into()),
                                        span: sp,
                                        id: NodeId::DUMMY,
                                    }),
                                    args: vec![
                                        CallArg { name: None, value: zero_expr },
                                        CallArg { name: None, value: li },
                                    ],
                                },
                                span: sp,
                                id: expr.id,
                            };
                        }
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
                            return self.extract_bitfield_value(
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
                            return self.extract_bitfield_value(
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
                    let hir_from_fn = if expr.id.is_valid() {
                        self.hir
                            .try_error_conversions
                            .get(&expr.id)
                            .filter(|c| !c.resolved_sym.is_empty() && self.has_lowered_fn_sym(&c.resolved_sym))
                            .map(|c| c.resolved_sym.clone())
                    } else {
                        None
                    };
                    let err_val_expr = if let Some(from_fn) = hir_from_fn {
                        Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr {
                                    kind: ExprKind::Ident(from_fn),
                                    span: sp,
                                    id: Default::default(),
                                }),
                                args: vec![CallArg {
                                    name: None,
                                    value: Expr {
                                        kind: ExprKind::Ident(ename.clone()),
                                        span: sp,
                                        id: Default::default(),
                                    },
                                }],
                            },
                            span: sp,
                            id: Default::default(),
                        }
                    } else {
                        match (src_err_ty, dst_err_ty) {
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
                        }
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
                if let Some((ed, vd)) = self.resolve_enum_variant_lit_decl(expr.id, name, expected_ty) {
                    return self.lower_enum_variant_record_lit(
                        expr.id,
                        &ed,
                        &vd,
                        fields,
                        var_types,
                        ret_ty,
                        expected_ty,
                        sp,
                    );
                }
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
                let mut new_fields: Vec<(String, Expr)> = fields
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
                if let Some(rec) = &rec_opt {
                    let provided: BTreeSet<String> =
                        new_fields.iter().map(|(k, _)| k.clone()).collect();
                    let empty_vars = BTreeMap::new();
                    for fd in &rec.fields {
                        if fd.is_ghost || provided.contains(&fd.name) {
                            continue;
                        }
                        if let Some(def_expr) = &fd.default {
                            let f_expected = if rec_subst.is_empty() {
                                fd.ty.clone()
                            } else {
                                subst_type(&fd.ty, &rec_subst)
                            };
                            let def_sub = if rec_subst.is_empty() {
                                def_expr.clone()
                            } else {
                                subst_expr_types(def_expr, &rec_subst)
                            };
                            let mut lv =
                                self.lower_expr(&def_sub, &empty_vars, None, Some(&f_expected));
                            let aty = self.infer_expr_ty(&lv, &empty_vars);
                            lv = self.maybe_box_dyn(lv, &f_expected, &aty);
                            new_fields.push((fd.name.clone(), lv));
                        }
                    }
                }
                ExprKind::RecordLit {
                    name: name.clone(),
                    version: version.clone(),
                    fields: new_fields,
                }
            }
            ExprKind::Tuple(es) => {
                let elem_exps: Vec<TypeExpr> = match expected_ty.map(|t| self.resolve_alias(t)) {
                    Some(TypeExpr::Tuple(ts, _)) => ts,
                    _ => Vec::new(),
                };
                ExprKind::Tuple(
                    es.iter()
                        .enumerate()
                        .map(|(i, e)| self.lower_expr(e, var_types, ret_ty, elem_exps.get(i)))
                        .collect(),
                )
            }
            ExprKind::List(es) => {
                let elem_exp = match expected_ty.map(|t| self.resolve_alias(t)) {
                    Some(TypeExpr::Named { name, args, .. })
                        if name == "List" && !args.is_empty() =>
                    {
                        Some(args[0].clone())
                    }
                    Some(TypeExpr::Array { elem, .. }) => Some(*elem),
                    _ => None,
                };
                ExprKind::List(
                    es.iter()
                        .map(|e| self.lower_expr(e, var_types, ret_ty, elem_exp.as_ref()))
                        .collect(),
                )
            }
            ExprKind::ComptimeIf {
                cond,
                then_block,
                else_branch,
            } => {
                return self.lower_comptime_if_expr(
                    cond,
                    then_block,
                    else_branch.as_deref(),
                    var_types,
                    ret_ty,
                    expected_ty,
                    sp,
                    expr.id,
                );
            }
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
                let mut sibling_arm_ty: Option<TypeExpr> = None;
                if expected_ty.is_none() {
                    for arm in arms {
                        if !Self::is_dot_variant_expr(&arm.body) {
                            let mut av = var_types.clone();
                            self.bind_arm_vars(&st, arm, &mut av);
                            let t = self.infer_expr_ty(&arm.body, &av);
                            if t.display_name() != "Any" {
                                sibling_arm_ty = Some(t);
                                break;
                            }
                        }
                    }
                }
                let arm_exp = expected_ty.or(sibling_arm_ty.as_ref());
                let mut new_arms = Vec::with_capacity(arms.len());
                for arm in arms {
                    let mut av = var_types.clone();
                    self.bind_arm_vars(&st, arm, &mut av);
                    let lowered_pats: Vec<Pattern> = arm
                        .patterns
                        .iter()
                        .map(|p| self.lower_enum_pattern(&st, p))
                        .collect();
                    let lg = arm
                        .guard
                        .as_ref()
                        .map(|g| self.lower_expr(g, &av, ret_ty, None));
                    let lb = self.lower_expr(&arm.body, &av, ret_ty, arm_exp);
                    new_arms.push(MatchArm {
                        patterns: lowered_pats,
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
    fn lower_bytestr_expr(&self, bytes: &[u8], sp: Span) -> ExprKind {
        let mut rodata = bytes.to_vec();
        rodata.push(0); // trailing NUL guard byte in `.rodata` while `len` stays exact
        ExprKind::RecordLit {
            name: "Span".into(),
            version: None,
            fields: vec![
                (
                    "ptr".into(),
                    Expr {
                        kind: ExprKind::CStr(rodata),
                        span: sp,
                        id: Default::default(),
                    },
                ),
                (
                    "len".into(),
                    Expr {
                        kind: ExprKind::Int(bytes.len() as i64),
                        span: sp,
                        id: Default::default(),
                    },
                ),
            ],
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn lower_binary_expr(
        &mut self,
        op: BinOp,
        left: &Expr,
        right: &Expr,
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        expected_ty: Option<&TypeExpr>,
        sp: Span,
        expr_id: NodeId,
    ) -> Expr {
        let pre_lty = self.infer_expr_ty(left, var_types);
        let arith_exp = if matches!(
            op,
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod
        ) {
            expected_ty
        } else {
            None
        };
        let (ll, lr) = if matches!(op, BinOp::Eq | BinOp::Ne)
            && Self::is_dot_variant_expr(left)
            && !Self::is_dot_variant_expr(right)
        {
            let lr0 = self.lower_expr(right, var_types, ret_ty, None);
            let r_inferred = self.infer_expr_ty(&lr0, var_types);
            let l_exp = if r_inferred.display_name() != "Any" {
                Some(&r_inferred)
            } else {
                None
            };
            let ll0 = self.lower_expr(left, var_types, ret_ty, l_exp);
            (ll0, lr0)
        } else {
            let ll0 = self.lower_expr(left, var_types, ret_ty, arith_exp);
            let l_inferred = self.infer_expr_ty(&ll0, var_types);
            let r_exp = if matches!(op, BinOp::Eq | BinOp::Ne)
                && Self::is_dot_variant_expr(right)
                && l_inferred.display_name() != "Any"
            {
                Some(l_inferred.clone())
            } else if matches!(self.resolve_alias(&l_inferred), TypeExpr::Named { ref name, .. } if name == "Float32") {
                Some(named_ty("Float32"))
            } else {
                arith_exp.cloned()
            };
            let lr0 = self.lower_expr(right, var_types, ret_ty, r_exp.as_ref());
            let r_inferred = self.infer_expr_ty(&lr0, var_types);
            let ll1 = if matches!(left.kind, ExprKind::Float(_))
                && matches!(self.resolve_alias(&r_inferred), TypeExpr::Named { ref name, .. } if name == "Float32")
                && !matches!(self.resolve_alias(&l_inferred), TypeExpr::Named { ref name, .. } if name == "Float32")
            {
                self.lower_expr(left, var_types, ret_ty, Some(&named_ty("Float32")))
            } else {
                ll0
            };
            (ll1, lr0)
        };
        let l_simd_ty = self.resolve_alias(&self.infer_expr_ty(&ll, var_types));
        if let Some(sk) = taut_syntax::layout::SimdKind::from_type_expr(&l_simd_ty) {
            if let Some((builtin, code)) = sk.binop_builtin(op) {
                return Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr {
                            kind: ExprKind::Ident(builtin.to_string()),
                            span: sp,
                            id: Default::default(),
                        }),
                        args: vec![
                            CallArg { name: None, value: ll },
                            CallArg { name: None, value: lr },
                            CallArg {
                                name: None,
                                value: Expr { kind: ExprKind::Int(code), span: sp, id: Default::default() },
                            },
                        ],
                    },
                    span: sp,
                    id: Default::default(),
                };
            }
        }
        if let Some(op_method) = match op {
            BinOp::Add => Some("add"),
            BinOp::Sub => Some("sub"),
            BinOp::Mul => Some("mul"),
            BinOp::Div => Some("div"),
            BinOp::Mod => Some("rem"),
            BinOp::MatMul => Some("matmul"),
            _ => None,
        } {
            if let Some(call_expr) = self.lower_user_op_with_hint(
                expr_id,
                op_method,
                ll.clone(),
                Some(lr.clone()),
                Some(&pre_lty),
                var_types,
                sp,
            ) {
                return call_expr;
            }
        }
        if matches!(op, BinOp::Eq | BinOp::Ne) {
            if let Some((mname, rargs, lbase)) = self.resolve_hir_op_target(expr_id, "eq") {
                let call_expr = self.finish_lower_op_method_call(
                    mname,
                    &rargs,
                    &lbase,
                    ll,
                    Some(lr),
                    var_types,
                    sp,
                );
                return if op == BinOp::Ne {
                    Expr {
                        kind: ExprKind::Unary {
                            op: UnOp::Not,
                            expr: Box::new(call_expr),
                        },
                        span: sp,
                        id: Default::default(),
                    }
                } else {
                    call_expr
                };
            }
            let post_lty = self.infer_expr_ty(&ll, var_types);
            let lty = if self.distinct_type_name(&pre_lty).is_some()
                || (pre_lty.display_name() != "Any"
                    && (post_lty.display_name() == "Any"
                        || self.distinct_type_name(&post_lty).is_some()))
            {
                pre_lty.clone()
            } else {
                post_lty
            };
            let lbase = self.resolve_alias(&lty);
            let is_prim = matches!(
                &lbase,
                TypeExpr::Named { name, .. }
                    if ScalarKind::from_name(name).is_some()
                        || self.bitfields.contains_key(name)
                        || matches!(
                            name.as_str(),
                            "Bool" | "Text" | "Any" | "Ptr" | "MutPtr" | "CStr"
                        )
            );
            let distinct_eq_owner = self
                .distinct_type_name(&lty)
                .filter(|orig| self.has_trait_impl_method(orig, "eq"));
            if !is_prim || distinct_eq_owner.is_some() {
                if let TypeExpr::Named { name, args: rargs, .. } = &lbase {
                    let eq_rhs = vec![CallArg { name: None, value: lr.clone() }];
                    let mname_opt = if let Some(ref orig) = distinct_eq_owner {
                        self.resolve_trait_impl_method(orig, "eq", true, &[], &eq_rhs, var_types)
                    } else {
                        let lookup_name = self.resolve_method_lookup_name(&lty, name, "eq");
                        self.resolve_concrete_method(
                            &lookup_name,
                            "eq",
                            true,
                            &[],
                            &eq_rhs,
                            var_types,
                        )
                    };
                    if let Some(mname) = mname_opt {
                        let call_expr = self.finish_lower_op_method_call(
                            mname,
                            rargs,
                            &lbase,
                            ll,
                            Some(lr),
                            var_types,
                            sp,
                        );
                        return if op == BinOp::Ne {
                            Expr {
                                kind: ExprKind::Unary {
                                    op: UnOp::Not,
                                    expr: Box::new(call_expr),
                                },
                                span: sp,
                                id: Default::default(),
                            }
                        } else {
                            call_expr
                        };
                    }
                }
                if let Some(eq_expr) =
                    self.build_structural_eq(ll.clone(), lr.clone(), &lbase, var_types, sp)
                {
                    return if op == BinOp::Ne {
                        Expr {
                            kind: ExprKind::Unary {
                                op: UnOp::Not,
                                expr: Box::new(eq_expr),
                            },
                            span: sp,
                            id: Default::default(),
                        }
                    } else {
                        eq_expr
                    };
                }
            }
        }
        if self.in_wrapping
            && matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul)
            && let Some(wrapped) =
                self.try_lower_wrapping_binop(op, &ll, &lr, var_types, sp, expr_id)
        {
            return wrapped;
        }
        Expr {
            kind: ExprKind::Binary {
                op,
                left: Box::new(ll),
                right: Box::new(lr),
            },
            span: sp,
            id: expr_id,
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn lower_match_pred_expr(
        &mut self,
        scrutinee: &Expr,
        patterns: &[Pattern],
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        expected_ty: Option<&TypeExpr>,
        sp: Span,
        expr_id: NodeId,
    ) -> Expr {
        let desugared = taut_syntax::desugar_match_pred(scrutinee, patterns, sp, expr_id);
        self.lower_expr(&desugared, var_types, ret_ty, expected_ty)
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn lower_cast_expr(
        &mut self,
        inner: &Expr,
        ty: &TypeExpr,
        mode: taut_syntax::CastMode,
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        sp: Span,
        expr_id: NodeId,
    ) -> Expr {
        let src_ty = self.infer_expr_ty(inner, var_types);
        let lv = self.lower_expr(inner, var_types, ret_ty, None);
        if matches!(ty, TypeExpr::Dyn { .. }) {
            return self.maybe_box_dyn(lv, ty, &src_ty);
        }
        let wrap_option_unwrap_or_trap = |call_expr: Expr, dst: &TypeExpr, id_num: usize| -> Expr {
            let bind_name = format!("__chk_cast_v_{}", id_num);
            Expr::new(
                ExprKind::Match {
                    scrutinee: Box::new(call_expr),
                    arms: vec![
                        MatchArm {
                            patterns: vec![Pattern::Variant {
                                name: "Some".into(),
                                binding: Some(bind_name.clone()),
                                span: sp,
                            }],
                            guard: None,
                            body: Expr::new(ExprKind::Ident(bind_name), sp),
                            span: sp,
                        },
                        MatchArm {
                            patterns: vec![Pattern::Variant {
                                name: "None".into(),
                                binding: None,
                                span: sp,
                            }],
                            guard: None,
                            body: Expr::new(
                                ExprKind::Call {
                                    callee: Box::new(Expr::new(
                                        ExprKind::Ident("panic".into()),
                                        sp,
                                    )),
                                    args: vec![CallArg {
                                        name: None,
                                        value: Expr::new(
                                            ExprKind::Str(format!(
                                                "checked cast `.as!({})` failed",
                                                dst.display_name()
                                            )),
                                            sp,
                                        ),
                                    }],
                                },
                                sp,
                            ),
                            span: sp,
                        },
                    ],
                },
                sp,
            )
        };
        if mode != taut_syntax::CastMode::Wrapping {
            if expr_id.is_valid()
                && let Some(conv) = self.hir.cast_conversions.get(&expr_id).cloned()
            {
                if conv.trait_name == "From"
                    && !conv.resolved_sym.is_empty()
                    && self.has_lowered_fn_sym(&conv.resolved_sym)
                {
                    return Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident(conv.resolved_sym),
                                span: sp,
                                id: NodeId::DUMMY,
                            }),
                            args: vec![CallArg {
                                name: None,
                                value: lv,
                            }],
                        },
                        span: sp,
                        id: expr_id,
                    };
                }
                if conv.trait_name == "TryFrom"
                    && mode == taut_syntax::CastMode::CheckedTrap
                    && !conv.resolved_sym.is_empty()
                    && self.has_lowered_fn_sym(&conv.resolved_sym)
                {
                    let call = Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident(conv.resolved_sym),
                                span: sp,
                                id: NodeId::DUMMY,
                            }),
                            args: vec![CallArg {
                                name: None,
                                value: lv,
                            }],
                        },
                        span: sp,
                        id: expr_id,
                    };
                    let fid = self.fresh_id();
                    return wrap_option_unwrap_or_trap(call, ty, fid);
                }
                if conv.trait_name == "Distinct" {
                    if mode == taut_syntax::CastMode::CheckedTrap
                        && !conv.resolved_sym.is_empty()
                        && self.has_lowered_fn_sym(&conv.resolved_sym)
                    {
                        let call = Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr {
                                    kind: ExprKind::Ident(conv.resolved_sym),
                                    span: sp,
                                    id: NodeId::DUMMY,
                                }),
                                args: vec![CallArg {
                                    name: None,
                                    value: lv,
                                }],
                            },
                            span: sp,
                            id: expr_id,
                        };
                        let fid = self.fresh_id();
                        return wrap_option_unwrap_or_trap(call, ty, fid);
                    }
                    if mode != taut_syntax::CastMode::CheckedTrap
                        || self.is_refinement_cast_infallible(&src_ty, ty, expr_id)
                        || self.collect_type_predicates(ty).is_empty()
                    {
                        let src_base = self.resolve_alias(&src_ty);
                        let dst_base = self.resolve_alias(ty);
                        if src_base.display_name() == dst_base.display_name() {
                            return lv;
                        }
                        return Expr {
                            kind: ExprKind::Cast {
                                expr: Box::new(lv),
                                ty: dst_base,
                                mode,
                            },
                            span: sp,
                            id: expr_id,
                        };
                    }
                }
            }
            let src_base = self.resolve_alias(&src_ty);
            let dst_base = self.resolve_alias(ty);
            let src_is_prim = matches!(
                &src_base,
                TypeExpr::Named { name, args, .. }
                    if args.is_empty() && (ScalarKind::from_name(name).is_some() || name == "Bool")
            );
            let dst_is_prim = matches!(
                &dst_base,
                TypeExpr::Named { name, args, .. }
                    if args.is_empty() && (ScalarKind::from_name(name).is_some() || name == "Bool")
            );
            if !(src_is_prim && dst_is_prim) && src_ty.display_name() != ty.display_name() {
                if let Some(from_fn) = self.lookup_from_impl_fn(ty, &src_ty) {
                    return Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident(from_fn),
                                span: sp,
                                id: NodeId::DUMMY,
                            }),
                            args: vec![CallArg {
                                name: None,
                                value: lv,
                            }],
                        },
                        span: sp,
                        id: expr_id,
                    };
                }
                if mode == taut_syntax::CastMode::CheckedTrap
                    && let Some(tf_fn) = self.lookup_try_from_impl_fn(ty, &src_ty)
                {
                    let call = Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident(tf_fn),
                                span: sp,
                                id: NodeId::DUMMY,
                            }),
                            args: vec![CallArg {
                                name: None,
                                value: lv,
                            }],
                        },
                        span: sp,
                        id: expr_id,
                    };
                    let fid = self.fresh_id();
                    return wrap_option_unwrap_or_trap(call, ty, fid);
                }
            }
        }
        if mode == taut_syntax::CastMode::CheckedTrap
            && !self.collect_type_predicates(ty).is_empty()
            && !self.is_refinement_cast_infallible(&src_ty, ty, expr_id)
        {
            let dst_base = self.resolve_alias(ty);
            let src_base = self.resolve_alias(&src_ty);
            let cast_val = if src_base.display_name() != dst_base.display_name() {
                Expr {
                    kind: ExprKind::Cast {
                        expr: Box::new(lv),
                        ty: dst_base.clone(),
                        mode: taut_syntax::CastMode::CheckedTrap,
                    },
                    span: sp,
                    id: expr_id,
                }
            } else {
                lv
            };
            let tmp = format!("__chk_cast_{}", self.fresh_id());
            let preds = self.collect_type_predicates(ty);
            let mut combined: Option<Expr> = None;
            for p in &preds {
                let sub = subst_self_in_expr(p, &tmp);
                combined = Some(match combined {
                    None => sub,
                    Some(acc) => Expr::new(
                        ExprKind::Binary {
                            op: BinOp::And,
                            left: Box::new(acc),
                            right: Box::new(sub),
                        },
                        sp,
                    ),
                });
            }
            let mut local_vt = var_types.clone();
            local_vt.insert(tmp.clone(), dst_base.clone());
            let cond = self.lower_expr(&combined.unwrap(), &local_vt, ret_ty, None);
            return Expr::new(
                ExprKind::Block(Block {
                    stmts: vec![Stmt::Let {
                        name: tmp.clone(),
                        ty: Some(dst_base),
                        value: cast_val,
                        is_mut: false,
                        span: sp,
                    }],
                    tail: Some(Box::new(Expr::new(
                        ExprKind::If {
                            cond: Box::new(cond),
                            then_block: Block {
                                stmts: vec![],
                                tail: Some(Box::new(Expr::new(ExprKind::Ident(tmp), sp))),
                                span: sp,
                            },
                            else_branch: Some(Box::new(Expr::new(
                                ExprKind::Call {
                                    callee: Box::new(Expr::new(
                                        ExprKind::Ident("panic".into()),
                                        sp,
                                    )),
                                    args: vec![CallArg {
                                        name: None,
                                        value: Expr::new(
                                            ExprKind::Str(format!(
                                                "checked cast `.as!({})` failed",
                                                ty.display_name()
                                            )),
                                            sp,
                                        ),
                                    }],
                                },
                                sp,
                            ))),
                        },
                        sp,
                    ))),
                    span: sp,
                }),
                sp,
            );
        }
        Expr {
            kind: ExprKind::Cast {
                expr: Box::new(lv),
                ty: ty.clone(),
                mode,
            },
            span: sp,
            id: expr_id,
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn lower_comptime_if_expr(
        &mut self,
        cond: &Expr,
        then_block: &Block,
        else_branch: Option<&Expr>,
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        expected_ty: Option<&TypeExpr>,
        sp: Span,
        expr_id: NodeId,
    ) -> Expr {
        fn eval_ct_bool(e: &Expr) -> Option<bool> {
            match &e.kind {
                ExprKind::Bool(b) => Some(*b),
                ExprKind::Unary { op: taut_syntax::UnOp::Not, expr } => eval_ct_bool(expr).map(|b| !b),
                ExprKind::Binary { op: BinOp::And, left, right } => {
                    Some(eval_ct_bool(left)? && eval_ct_bool(right)?)
                }
                ExprKind::Binary { op: BinOp::Or, left, right } => {
                    Some(eval_ct_bool(left)? || eval_ct_bool(right)?)
                }
                _ => None,
            }
        }
        let lc = self.lower_expr(cond, var_types, ret_ty, None);
        match eval_ct_bool(&lc) {
            Some(true) => {
                let mut tv = var_types.clone();
                Expr {
                    kind: ExprKind::Block(self.lower_block(then_block, &mut tv, expected_ty)),
                    span: sp,
                    id: expr_id,
                }
            }
            Some(false) => {
                if let Some(eb) = else_branch {
                    return self.lower_expr(eb, var_types, ret_ty, expected_ty);
                }
                Expr {
                    kind: ExprKind::Block(Block {
                        stmts: Vec::new(),
                        tail: None,
                        span: sp,
                    }),
                    span: sp,
                    id: expr_id,
                }
            }
            None => {
                let mut tv = var_types.clone();
                let lt = self.lower_block(then_block, &mut tv, expected_ty);
                let le = else_branch
                    .map(|eb| Box::new(self.lower_expr(eb, var_types, ret_ty, expected_ty)));
                Expr {
                    kind: ExprKind::If {
                        cond: Box::new(lc),
                        then_block: lt,
                        else_branch: le,
                    },
                    span: sp,
                    id: expr_id,
                }
            }
        }
    }

    #[inline(never)]
    fn lower_wrapping_block(
        &mut self,
        b: &Block,
        var_types: &BTreeMap<String, TypeExpr>,
        expected_ty: Option<&TypeExpr>,
    ) -> Block {
        let mut lv = var_types.clone();
        let prev = self.in_wrapping;
        self.in_wrapping = true;
        let lowered = self.lower_block(b, &mut lv, expected_ty);
        self.in_wrapping = prev;
        lowered
    }

    #[inline(never)]
    fn try_lower_wrapping_binop(
        &self,
        op: BinOp,
        ll: &Expr,
        lr: &Expr,
        var_types: &BTreeMap<String, TypeExpr>,
        sp: Span,
        expr_id: NodeId,
    ) -> Option<Expr> {
        let lty = self.resolve_alias(&self.infer_expr_ty(ll, var_types));
        let rty = self.resolve_alias(&self.infer_expr_ty(lr, var_types));
        let is_int_scalar = |t: &TypeExpr| {
            matches!(
                t,
                TypeExpr::Named { name, .. }
                    if ScalarKind::from_name(name).is_some_and(|s| s.is_int())
            )
        };
        if !is_int_scalar(&lty) && !is_int_scalar(&rty) {
            return None;
        }
        let wfn = match op {
            BinOp::Add => "wrapping_add",
            BinOp::Sub => "wrapping_sub",
            _ => "wrapping_mul",
        };
        Some(Expr {
            kind: ExprKind::Call {
                callee: Box::new(Expr {
                    kind: ExprKind::Ident(wfn.into()),
                    span: sp,
                    id: NodeId::DUMMY,
                }),
                args: vec![
                    CallArg {
                        name: None,
                        value: ll.clone(),
                    },
                    CallArg {
                        name: None,
                        value: lr.clone(),
                    },
                ],
            },
            span: sp,
            id: expr_id,
        })
    }
}
