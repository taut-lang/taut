use super::*;

impl LowerCtx {
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_bytes_index_assign(
        &mut self,
        bytes_target: &Expr,
        index: &Expr,
        op: AssignOp,
        value: &Expr,
        span: Span,
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        stmts: &mut Vec<Stmt>,
    ) {
        let lb = self.lower_expr(bytes_target, var_types, ret_ty, None);
        let li = self.lower_expr(index, var_types, ret_ty, Some(&named_ty("Int")));
        let lv = self.lower_expr(value, var_types, ret_ty, Some(&named_ty("Int")));
        let cop = match op {
            AssignOp::Set => None,
            AssignOp::AddSet => Some(BinOp::Add),
            AssignOp::SubSet => Some(BinOp::Sub),
            AssignOp::MulSet => Some(BinOp::Mul),
            AssignOp::DivSet => Some(BinOp::Div),
            AssignOp::BitAndSet => Some(BinOp::BitAnd),
            AssignOp::BitOrSet => Some(BinOp::BitOr),
            AssignOp::BitXorSet => Some(BinOp::BitXor),
            AssignOp::ShlSet => Some(BinOp::Shl),
            AssignOp::ShrSet => Some(BinOp::Shr),
        };
        let (idx_expr, val_expr) = if let Some(bop) = cop {
            let bid = self.fresh_id();
            let bi_name = format!("__bi_{}", bid);
            stmts.push(Stmt::Let {
                name: bi_name.clone(),
                ty: Some(named_ty("Int")),
                value: li,
                is_mut: false,
                span,
            });
            let bi_ident = Expr { kind: ExprKind::Ident(bi_name), span , id: Default::default() };
            let cur_byte = Expr {
                kind: ExprKind::Cast {
                    expr: Box::new(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr { kind: ExprKind::Ident("bytes_get".into()), span , id: Default::default() }),
                            args: vec![
                                CallArg { name: None, value: lb.clone() },
                                CallArg { name: None, value: bi_ident.clone() },
                            ],
                        },
                        span,
                     id: Default::default() }),
                    ty: named_ty("Int"),
                    mode: taut_syntax::CastMode::Proved,
                },
                span,
             id: Default::default() };
            let rhs_int = Expr {
                kind: ExprKind::Cast {
                    expr: Box::new(lv),
                    ty: named_ty("Int"),
                    mode: taut_syntax::CastMode::Proved,
                },
                span,
             id: Default::default() };
            (
                bi_ident,
                Expr {
                    kind: ExprKind::Binary {
                        op: bop,
                        left: Box::new(cur_byte),
                        right: Box::new(rhs_int),
                    },
                    span,
                 id: Default::default() },
            )
        } else {
            (li, lv)
        };
        let set_call = Expr {
            kind: ExprKind::Call {
                callee: Box::new(Expr { kind: ExprKind::Ident("bytes_set".into()), span , id: Default::default() }),
                args: vec![
                    CallArg { name: None, value: lb.clone() },
                    CallArg { name: None, value: idx_expr },
                    CallArg { name: None, value: val_expr },
                ],
            },
            span,
         id: Default::default() };
        if let ExprKind::Ident(cell_var) = &bytes_target.kind {
            if self.boxed_cells.contains_key(cell_var) {
                stmts.push(Stmt::Expr {
                    expr: Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr { kind: ExprKind::Ident("__cell_set".into()), span , id: Default::default() }),
                            args: vec![
                                CallArg {
                                    name: None,
                                    value: Expr { kind: ExprKind::Ident(cell_var.clone()), span , id: Default::default() },
                                },
                                CallArg { name: None, value: set_call },
                            ],
                        },
                        span,
                     id: Default::default() },
                    is_discard: false,
                    span,
                });
                return;
            }
        }
        stmts.push(Stmt::Assign {
            target: lb,
            op: AssignOp::Set,
            value: set_call,
            span,
         id: Default::default() });
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn try_lower_bitfield_assign(
        &mut self,
        bf_tgt: &Expr,
        field: &str,
        value: &Expr,
        span: Span,
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        stmts: &mut Vec<Stmt>,
    ) -> bool {
        let bty = self.resolve_alias(&self.infer_expr_ty(bf_tgt, var_types));
        let TypeExpr::Named { name: bname, .. } = &bty else {
            return false;
        };
        let (target_expr, word_ty, exp_ty, is_bool, bit_offset, mask) =
            if let Some(bl) = self.bitfields.get(bname).cloned() {
                let Some(fl) = bl.fields.iter().find(|f| f.name == field) else {
                    return false;
                };
                let lbf = self.lower_expr(bf_tgt, var_types, ret_ty, None);
                let bty_expr = named_ty(bl.backing.canonical_name());
                let exp_ty = self
                    .bitfield_decls
                    .get(bname)
                    .and_then(|d| d.fields.iter().find(|f| f.name == field))
                    .and_then(|f| f.ty.clone())
                    .unwrap_or_else(|| bty_expr.clone());
                (lbf, bty_expr, exp_ty, fl.is_bool, fl.bit_offset, fl.mask)
            } else if let Some(plan) = self.mixed_bitfields.get(bname).cloned() {
                let Some(slot) = plan.slots.iter().find(|s| s.field_name == field) else {
                    return false;
                };
                let lrec = self.lower_expr(bf_tgt, var_types, ret_ty, None);
                let wty_expr = named_ty(slot.storage_ty.canonical_name());
                let word_target = Expr {
                    kind: ExprKind::Field {
                        target: Box::new(lrec),
                        field: slot.storage_field.clone(),
                    },
                    span,
                 id: Default::default() };
                (
                    word_target,
                    wty_expr,
                    slot.field_ty.clone(),
                    slot.is_bool,
                    slot.bit_offset,
                    slot.mask,
                )
            } else {
                return false;
            };
        let lv = self.lower_expr(value, var_types, ret_ty, Some(&exp_ty));
        let as_w = self.bool_or_int_to_backing(lv, is_bool, &word_ty, span);
        let clear_mask = !(mask << bit_offset) as i64;
        let wrap_cast = |val_expr: Expr, dst_ty: TypeExpr| Expr {
            kind: ExprKind::Wrapping(Block {
                stmts: Vec::new(),
                tail: Some(Box::new(Expr {
                    kind: ExprKind::Cast {
                        expr: Box::new(val_expr),
                        ty: dst_ty,
                        mode: taut_syntax::CastMode::Proved,
                    },
                    span,
                    id: Default::default(),
                })),
                span,
            }),
            span,
            id: Default::default(),
        };
        let cleared = Expr {
            kind: ExprKind::Binary {
                op: BinOp::BitAnd,
                left: Box::new(target_expr.clone()),
                right: Box::new(wrap_cast(
                    Expr {
                        kind: ExprKind::Int(clear_mask),
                        span,
                        id: Default::default(),
                    },
                    word_ty.clone(),
                )),
            },
            span,
            id: Default::default(),
        };
        let masked_v = Expr {
            kind: ExprKind::Binary {
                op: BinOp::BitAnd,
                left: Box::new(as_w),
                right: Box::new(wrap_cast(
                    Expr {
                        kind: ExprKind::Int(mask as i64),
                        span,
                        id: Default::default(),
                    },
                    word_ty,
                )),
            },
            span,
            id: Default::default(),
        };
        let shifted_v = if bit_offset == 0 {
            masked_v
        } else {
            Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Shl,
                    left: Box::new(masked_v),
                    right: Box::new(Expr {
                        kind: ExprKind::Int(bit_offset as i64),
                        span,
                     id: Default::default() }),
                },
                span,
             id: Default::default() }
        };
        let updated = Expr {
            kind: ExprKind::Binary {
                op: BinOp::BitOr,
                left: Box::new(cleared),
                right: Box::new(shifted_v),
            },
            span,
         id: Default::default() };
        stmts.push(Stmt::Assign {
            target: target_expr,
            op: AssignOp::Set,
            value: updated,
            span,
         id: Default::default() });
        true
    }

    pub(super) fn place_needs_rmw_for_inout(place: &Expr) -> bool {
        match &place.kind {
            ExprKind::Ident(_) => false,
            ExprKind::Field { target, .. } => !matches!(target.kind, ExprKind::Ident(_)),
            ExprKind::Index { .. } => true,
            _ => false,
        }
    }

    fn place_indices_are_pure(e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Ident(_)
            | ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::CStr(_)
            | ExprKind::ByteStr(_) => true,
            ExprKind::Field { target, .. } | ExprKind::TupleIndex { target, .. } => {
                Self::place_indices_are_pure(target)
            }
            ExprKind::Index { target, index } => {
                Self::place_indices_are_pure(target) && Self::place_indices_are_pure(index)
            }
            ExprKind::Binary { left, right, .. } => {
                Self::place_indices_are_pure(left) && Self::place_indices_are_pure(right)
            }
            ExprKind::Unary { expr, .. } | ExprKind::Cast { expr, .. } => {
                Self::place_indices_are_pure(expr)
            }
            _ => false,
        }
    }

    fn is_trivial_value_arg(e: &Expr) -> bool {
        matches!(
            &e.kind,
            ExprKind::Ident(_)
                | ExprKind::Int(_)
                | ExprKind::Float(_)
                | ExprKind::Bool(_)
                | ExprKind::Str(_)
                | ExprKind::CStr(_)
                | ExprKind::ByteStr(_)
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn hoist_rmw_expr_if_needed(
        &mut self,
        prefix: &str,
        expr: &Expr,
        exp_ty: Option<&TypeExpr>,
        span: Span,
        var_types: &mut BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        stmts: &mut Vec<Stmt>,
    ) -> Expr {
        if Self::is_trivial_value_arg(expr) {
            return expr.clone();
        }
        let lowered = self.lower_expr(expr, var_types, ret_ty, exp_ty);
        if Self::is_trivial_value_arg(&lowered) {
            return lowered;
        }
        let mut ty = self.infer_expr_ty(&lowered, var_types);
        if ty.display_name() == "Any"
            && let Some(et) = exp_ty
        {
            ty = et.clone();
        }
        let id = self.fresh_id();
        let name = format!("{}_{}", prefix, id);
        stmts.push(Stmt::Let {
            name: name.clone(),
            ty: if ty.display_name() != "Any" {
                Some(ty.clone())
            } else {
                None
            },
            value: lowered,
            is_mut: false,
            span,
        });
        var_types.insert(name.clone(), ty);
        Expr {
            kind: ExprKind::Ident(name),
            span: expr.span,
            id: NodeId::DUMMY,
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_place_rmw_method_call(
        &mut self,
        raw_target: &Expr,
        final_fn: &str,
        mut lowered_args: Vec<CallArg>,
        callee_span: Span,
        sp: Span,
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
    ) -> Expr {
        let mut local_vt = var_types.clone();
        let mut bstmts: Vec<Stmt> = Vec::new();
        // Hoist non-trivial non-`inout` value arguments BEFORE reading the nested RMW place
        // (`matrix[r].push(parse_item(i)?)`, `a.b.c.push(f()?)`) whenever the place's index
        // expressions are pure. Keeps `?` branches strictly outside the read-modify-write span
        // so move-out stays `RC == 1` (0 CoW clones) and `Err` early returns never touch the place!
        if !lowered_args.is_empty() && Self::place_indices_are_pure(raw_target) {
            let inout_arg_flags: Vec<bool> = (0..lowered_args.len())
                .map(|ai| {
                    self.fn_sigs
                        .get(final_fn)
                        .and_then(|s| s.params.get(1 + ai))
                        .is_some_and(|p| p.is_inout)
                })
                .collect();
            let any_non_trivial = lowered_args
                .iter()
                .enumerate()
                .any(|(ai, a)| !inout_arg_flags[ai] && !Self::is_trivial_value_arg(&a.value));
            if any_non_trivial {
                for (ai, arg) in lowered_args.iter_mut().enumerate() {
                    if inout_arg_flags[ai] || Self::is_trivial_value_arg(&arg.value) {
                        continue;
                    }
                    let arg_ty = self.infer_expr_ty(&arg.value, &local_vt);
                    let aid = self.fresh_id();
                    let aname = format!("__rmw_arg_{}", aid);
                    let orig_val = std::mem::replace(
                        &mut arg.value,
                        Expr {
                            kind: ExprKind::Ident(aname.clone()),
                            span: sp,
                            id: Default::default(),
                        },
                    );
                    bstmts.push(Stmt::Let {
                        name: aname.clone(),
                        ty: if arg_ty.display_name() != "Any" {
                            Some(arg_ty.clone())
                        } else {
                            None
                        },
                        value: orig_val,
                        is_mut: false,
                        span: sp,
                    });
                    local_vt.insert(aname, arg_ty);
                }
            }
        }
        let final_fn_owned = final_fn.to_string();
        let res_opt = self.lower_place_rmw_stmts(
            raw_target,
            sp,
            &mut local_vt,
            ret_ty,
            &mut bstmts,
            Box::new(move |ctx, tmp_expr, _tmp_ty, vt, out| {
                let mut call_args = Vec::with_capacity(lowered_args.len() + 1);
                call_args.push(CallArg {
                    name: None,
                    value: tmp_expr,
                });
                call_args.extend(lowered_args);
                ctx.box_call_args(&final_fn_owned, &mut call_args, vt);
                let mcall = Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr {
                            kind: ExprKind::Ident(final_fn_owned.clone()),
                            span: callee_span,
                         id: Default::default() }),
                        args: call_args,
                    },
                    span: sp,
                 id: Default::default() };
                let m_ret = ctx.fn_sigs.get(&final_fn_owned).and_then(|s| s.ret_ty.clone());
                if m_ret.is_some() {
                    Some(mcall)
                } else {
                    out.push(Stmt::Expr {
                        expr: mcall,
                        is_discard: false,
                        span: sp,
                    });
                    None
                }
            }),
        );
        Expr {
            kind: ExprKind::Block(Block {
                stmts: bstmts,
                tail: res_opt.map(Box::new),
                span: sp,
            }),
            span: sp,
         id: Default::default() }
    }

    /// Returns `true` iff a single `inout` argument expression must be lowered through
    /// 4-step live-root RMW (`var __io_val_k = <read>; call(...); <writeback>`).
    fn inout_arg_needs_rmw(
        &self,
        raw_arg: &Expr,
        inout_count: usize,
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> bool {
        match &raw_arg.kind {
            ExprKind::Ident(v) => self.boxed_cells.contains_key(v),
            ExprKind::Field { target, .. } => {
                if inout_count > 1 {
                    return true;
                }
                match &target.kind {
                    ExprKind::Ident(v) if !self.boxed_cells.contains_key(v) => {
                        let oty = self.resolve_alias(&self.infer_expr_ty(target, var_types));
                        let oname = type_head_name(&oty);
                        self.bitfields.contains_key(&oname)
                            || self.mixed_bitfields.contains_key(&oname)
                    }
                    _ => true,
                }
            }
            ExprKind::Index { .. } => true,
            _ => false,
        }
    }

    /// Hoists every index subexpression inside an `inout` place (`xs[i].data`, `a[i][j]`)
    /// left-to-right into immutable temporaries while preserving `NodeId` on `ExprKind::Index`
    /// so HIR `index_ops` lookup succeeds during both Step 2 load and Step 4 writeback.
    #[allow(clippy::too_many_arguments)]
    fn hoist_inout_place_indices(
        &mut self,
        raw_place: &Expr,
        span: Span,
        var_types: &mut BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        stmts: &mut Vec<Stmt>,
    ) -> Expr {
        match &raw_place.kind {
            ExprKind::Field { target, field } => {
                let nt = self.hoist_inout_place_indices(target, span, var_types, ret_ty, stmts);
                Expr {
                    kind: ExprKind::Field {
                        target: Box::new(nt),
                        field: field.clone(),
                    },
                    span: raw_place.span,
                    id: raw_place.id,
                }
            }
            ExprKind::Index { target, index } => {
                let nt = self.hoist_inout_place_indices(target, span, var_types, ret_ty, stmts);
                let li = self.lower_expr(index, var_types, ret_ty, None);
                let idx_ty = self
                    .hir
                    .index_ops
                    .get(&raw_place.id)
                    .map(|op| self.instantiate_hir_ty(&op.key_ty))
                    .unwrap_or_else(|| self.infer_expr_ty(&li, var_types));
                let id = self.fresh_id();
                let iname = format!("__io_idx_{}", id);
                stmts.push(Stmt::Let {
                    name: iname.clone(),
                    ty: if idx_ty.display_name() != "Any" {
                        Some(idx_ty.clone())
                    } else {
                        None
                    },
                    value: li,
                    is_mut: false,
                    span,
                });
                var_types.insert(iname.clone(), idx_ty);
                Expr {
                    kind: ExprKind::Index {
                        target: Box::new(nt),
                        index: Box::new(Expr {
                            kind: ExprKind::Ident(iname),
                            span: index.span,
                            id: NodeId::DUMMY,
                        }),
                    },
                    span: raw_place.span,
                    id: raw_place.id,
                }
            }
            _ => raw_place.clone(),
        }
    }

    /// Unified call emitter handling arbitrary nested field/index `inout` projections and
    /// multiple disjoint `inout` arguments (e.g. `mem.swap(pair.left, pair.right)`,
    /// `mem.take(inst.memories[0].data, Bytes.new(0))`, `inst.memories[0].data.write_u32_le(...)`)
    /// using the 4-step live-root strategy (zero lost writes even when the root container is shared).
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn finish_lowered_fn_call(
        &mut self,
        final_fn: String,
        raw_args: &[Expr],
        mut lowered_args: Vec<CallArg>,
        callee_span: Span,
        sp: Span,
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
    ) -> Expr {
        if self.derived_eq_unit_enum_eq_syms.contains(&final_fn) && lowered_args.len() == 2 {
            let mut it = lowered_args.into_iter();
            let lhs = it.next().unwrap().value;
            let rhs = it.next().unwrap().value;
            return Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Eq,
                    left: Box::new(lhs),
                    right: Box::new(rhs),
                },
                span: sp,
                id: NodeId::DUMMY,
            };
        }
        let sig_opt = self.fn_sigs.get(&final_fn).cloned();
        let needs_projection = sig_opt.as_ref().is_some_and(|sig| {
            let inout_count = sig
                .params
                .iter()
                .enumerate()
                .filter(|(i, p)| p.is_inout && *i < raw_args.len())
                .count();
            if inout_count == 0 {
                return false;
            }
            sig.params.iter().enumerate().any(|(i, p)| {
                p.is_inout
                    && i < raw_args.len()
                    && self.inout_arg_needs_rmw(&raw_args[i], inout_count, var_types)
            })
        });
        if !needs_projection {
            self.box_call_args(&final_fn, &mut lowered_args, var_types);
            return Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Ident(final_fn),
                        span: callee_span,
                        id: Default::default(),
                    }),
                    args: lowered_args,
                },
                span: sp,
                id: Default::default(),
            };
        }

        let sig = sig_opt.unwrap();
        let inout_count = sig
            .params
            .iter()
            .enumerate()
            .filter(|(i, p)| p.is_inout && *i < raw_args.len())
            .count();
        let mut local_vt = var_types.clone();
        let mut bstmts: Vec<Stmt> = Vec::new();
        let mut call_args: Vec<Option<CallArg>> = vec![None; lowered_args.len()];
        let mut rmw_places: Vec<(usize, Expr, TypeExpr)> = Vec::new();

        // Step 1: Evaluate all non-`inout` args and all index subexpressions in `inout` paths
        //         left-to-right into immutable temporaries BEFORE loading any `inout` path.
        for (i, larg) in lowered_args.into_iter().enumerate() {
            let is_io = sig.params.get(i).is_some_and(|p| p.is_inout);
            if is_io && i < raw_args.len() && self.inout_arg_needs_rmw(&raw_args[i], inout_count, &local_vt) {
                let saved_place = self.hoist_inout_place_indices(
                    &raw_args[i],
                    sp,
                    &mut local_vt,
                    ret_ty,
                    &mut bstmts,
                );
                let pty = sig.params[i].ty.clone();
                rmw_places.push((i, saved_place, pty));
            } else if is_io {
                call_args[i] = Some(larg);
            } else if matches!(
                larg.value.kind,
                ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Str(_)
            ) {
                call_args[i] = Some(larg);
            } else {
                let id = self.fresh_id();
                let aname = format!("__io_arg_{}", id);
                let mut aty = self.infer_expr_ty(&larg.value, &local_vt);
                if aty.display_name() == "Any"
                    && let Some(p) = sig.params.get(i)
                {
                    aty = p.effective_type();
                }
                bstmts.push(Stmt::Let {
                    name: aname.clone(),
                    ty: if aty.display_name() != "Any" {
                        Some(aty.clone())
                    } else {
                        None
                    },
                    value: larg.value,
                    is_mut: false,
                    span: sp,
                });
                local_vt.insert(aname.clone(), aty);
                call_args[i] = Some(CallArg {
                    name: None,
                    value: Expr {
                        kind: ExprKind::Ident(aname),
                        span: sp,
                        id: NodeId::DUMMY,
                    },
                });
            }
        }

        // Step 2: Load each nested/boxed `inout` path into a fresh mutable `var __io_val_k`.
        let mut writebacks: Vec<(Expr, Expr)> = Vec::with_capacity(rmw_places.len());
        for (i, saved_place, pty) in rmw_places {
            let read_expr = self.lower_expr(&saved_place, &local_vt, ret_ty, None);
            let inferred = self.infer_expr_ty(&read_expr, &local_vt);
            let val_ty = if inferred.display_name() != "Any" {
                inferred
            } else {
                pty
            };
            let id = self.fresh_id();
            let vname = format!("__io_val_{}", id);
            bstmts.push(Stmt::Let {
                name: vname.clone(),
                ty: if val_ty.display_name() != "Any" {
                    Some(val_ty.clone())
                } else {
                    None
                },
                value: read_expr,
                is_mut: true,
                span: sp,
            });
            local_vt.insert(vname.clone(), val_ty);
            let val_ident = Expr {
                kind: ExprKind::Ident(vname),
                span: sp,
                id: NodeId::DUMMY,
            };
            call_args[i] = Some(CallArg {
                name: None,
                value: val_ident.clone(),
            });
            writebacks.push((saved_place, val_ident));
        }

        // Step 3: Invoke callee with `__io_val_k` (nested paths) and direct `Ident` (plain vars).
        let mut final_call_args: Vec<CallArg> = call_args.into_iter().map(|a| a.unwrap()).collect();
        self.box_call_args(&final_fn, &mut final_call_args, &local_vt);
        let call_expr = Expr {
            kind: ExprKind::Call {
                callee: Box::new(Expr {
                    kind: ExprKind::Ident(final_fn.clone()),
                    span: callee_span,
                    id: Default::default(),
                }),
                args: final_call_args,
            },
            span: sp,
            id: Default::default(),
        };
        let res_ident = if let Some(rt) = sig.ret_ty.clone() {
            let id = self.fresh_id();
            let rname = format!("__io_res_{}", id);
            bstmts.push(Stmt::Let {
                name: rname.clone(),
                ty: if rt.display_name() != "Any" {
                    Some(rt.clone())
                } else {
                    None
                },
                value: call_expr,
                is_mut: false,
                span: sp,
            });
            local_vt.insert(rname.clone(), rt);
            Some(Box::new(Expr {
                kind: ExprKind::Ident(rname),
                span: sp,
                id: NodeId::DUMMY,
            }))
        } else {
            bstmts.push(Stmt::Expr {
                expr: call_expr,
                is_discard: false,
                span: sp,
            });
            None
        };

        // Step 4: Write back every `__io_val_k` onto the LIVE root path using saved indices.
        for (saved_place, val_ident) in writebacks {
            self.lower_assign_stmt(
                &saved_place,
                AssignOp::Set,
                &val_ident,
                sp,
                &mut local_vt,
                ret_ty,
                &mut bstmts,
                NodeId::DUMMY,
            );
        }

        Expr {
            kind: ExprKind::Block(Block {
                stmts: bstmts,
                tail: res_ident,
                span: sp,
            }),
            span: sp,
            id: Default::default(),
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_place_rmw_stmts<'a>(
        &mut self,
        raw_place: &Expr,
        span: Span,
        var_types: &mut BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        stmts: &mut Vec<Stmt>,
        inner_fn: Box<
            dyn FnOnce(&mut Self, Expr, &TypeExpr, &mut BTreeMap<String, TypeExpr>, &mut Vec<Stmt>) -> Option<Expr>
                + 'a,
        >,
    ) -> Option<Expr> {
        match &raw_place.kind {
            ExprKind::Ident(vname) => {
                if let Some(inner_ty) = self.boxed_cells.get(vname).cloned() {
                    let id = self.fresh_id();
                    let tname = format!("__rmw_cell_{}", id);
                    let cell_read = Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("__cell_get".into()),
                                span,
                             id: Default::default() }),
                            args: vec![CallArg {
                                name: None,
                                value: Expr {
                                    kind: ExprKind::Ident(vname.clone()),
                                    span,
                                 id: Default::default() },
                            }],
                        },
                        span,
                     id: Default::default() };
                    stmts.push(Stmt::Let {
                        name: tname.clone(),
                        ty: Some(inner_ty.clone()),
                        value: cell_read,
                        is_mut: true,
                        span,
                    });
                    var_types.insert(tname.clone(), inner_ty.clone());
                    let tmp_ident = Expr {
                        kind: ExprKind::Ident(tname.clone()),
                        span,
                     id: Default::default() };
                    let res_opt = inner_fn(self, tmp_ident.clone(), &inner_ty, var_types, stmts);
                    let res_ident = self.bind_rmw_result_opt(res_opt, span, var_types, stmts);
                    stmts.push(Stmt::Expr {
                        expr: Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr {
                                    kind: ExprKind::Ident("__cell_set".into()),
                                    span,
                                 id: Default::default() }),
                                args: vec![
                                    CallArg {
                                        name: None,
                                        value: Expr {
                                            kind: ExprKind::Ident(vname.clone()),
                                            span,
                                         id: Default::default() },
                                    },
                                    CallArg {
                                        name: None,
                                        value: tmp_ident,
                                    },
                                ],
                            },
                            span,
                         id: Default::default() },
                        is_discard: false,
                        span,
                    });
                    return res_ident;
                }
                let ty = self.infer_expr_ty(raw_place, var_types);
                inner_fn(self, raw_place.clone(), &ty, var_types, stmts)
            }
            ExprKind::Field { target: parent, field } => {
                let direct_parent = matches!(&parent.kind, ExprKind::Ident(v) if !self.boxed_cells.contains_key(v));
                if direct_parent {
                    let read_expr = self.lower_expr(raw_place, var_types, ret_ty, None);
                    let val_ty = self.infer_expr_ty(&read_expr, var_types);
                    let id = self.fresh_id();
                    let vname = format!("__rmw_val_{}", id);
                    stmts.push(Stmt::Let {
                        name: vname.clone(),
                        ty: if val_ty.display_name() != "Any" {
                            Some(val_ty.clone())
                        } else {
                            None
                        },
                        value: read_expr,
                        is_mut: true,
                        span,
                    });
                    var_types.insert(vname.clone(), val_ty.clone());
                    let val_ident = Expr {
                        kind: ExprKind::Ident(vname),
                        span,
                     id: Default::default() };
                    let res_opt = inner_fn(self, val_ident.clone(), &val_ty, var_types, stmts);
                    let res_ident = self.bind_rmw_result_opt(res_opt, span, var_types, stmts);
                    self.lower_assign_stmt(raw_place, AssignOp::Set, &val_ident, span, var_types, ret_ty, stmts, NodeId::DUMMY);
                    res_ident
                } else {
                    let field_owned = field.clone();
                    let ret_ty_owned = ret_ty.cloned();
                    self.lower_place_rmw_stmts(
                        parent,
                        span,
                        var_types,
                        ret_ty,
                        stmts,
                        Box::new(move |ctx, par_ident, _par_ty, vt, out| {
                            let sub_place = Expr {
                                kind: ExprKind::Field {
                                    target: Box::new(par_ident),
                                    field: field_owned,
                                },
                                span,
                             id: Default::default() };
                            ctx.lower_place_rmw_stmts(
                                &sub_place,
                                span,
                                vt,
                                ret_ty_owned.as_ref(),
                                out,
                                inner_fn,
                            )
                        }),
                    )
                }
            }
            ExprKind::Index { target: parent, index } => {
                let raw_place_id = raw_place.id;
                let parent_direct = match &parent.kind {
                    ExprKind::Ident(v) => !self.boxed_cells.contains_key(v),
                    ExprKind::Field { target: gp, .. }
                        if matches!(&gp.kind, ExprKind::Ident(v) if !self.boxed_cells.contains_key(v)) =>
                    {
                        if let Some(op) = self.hir.index_ops.get(&raw_place_id) {
                            matches!(op.kind, IndexTargetKind::Array { .. } | IndexTargetKind::List { .. })
                        } else {
                            let pty = self.resolve_alias(&self.infer_expr_ty(parent, var_types));
                            matches!(&pty, TypeExpr::Array { .. })
                                || matches!(&pty, TypeExpr::Named { name, .. } if name == "List")
                        }
                    }
                    _ => false,
                };
                if parent_direct {
                    let li = self.lower_expr(index, var_types, ret_ty, None);
                    let idx_ty = self
                        .hir
                        .index_ops
                        .get(&raw_place_id)
                        .map(|op| self.instantiate_hir_ty(&op.key_ty))
                        .unwrap_or_else(|| self.infer_expr_ty(&li, var_types));
                    let id = self.fresh_id();
                    let iname = format!("__rmw_idx_{}", id);
                    stmts.push(Stmt::Let {
                        name: iname.clone(),
                        ty: if idx_ty.display_name() != "Any" {
                            Some(idx_ty.clone())
                        } else {
                            None
                        },
                        value: li,
                        is_mut: false,
                        span,
                    });
                    var_types.insert(iname.clone(), idx_ty);
                    let idx_ident = Expr {
                        kind: ExprKind::Ident(iname),
                        span,
                        id: NodeId::DUMMY,
                    };
                    let read_expr = self.lower_index_or_slice_expr(
                        parent,
                        &idx_ident,
                        var_types,
                        ret_ty,
                        span,
                        raw_place_id,
                    );
                    let val_ty = self
                        .hir
                        .index_ops
                        .get(&raw_place_id)
                        .map(|op| self.instantiate_hir_ty(&op.output_ty))
                        .unwrap_or_else(|| self.infer_expr_ty(&read_expr, var_types));
                    let vname = format!("__rmw_val_{}", id);
                    stmts.push(Stmt::Let {
                        name: vname.clone(),
                        ty: if val_ty.display_name() != "Any" {
                            Some(val_ty.clone())
                        } else {
                            None
                        },
                        value: read_expr,
                        is_mut: true,
                        span,
                    });
                    var_types.insert(vname.clone(), val_ty.clone());
                    let val_ident = Expr {
                        kind: ExprKind::Ident(vname),
                        span,
                        id: NodeId::DUMMY,
                    };
                    let res_opt = inner_fn(self, val_ident.clone(), &val_ty, var_types, stmts);
                    let res_ident = self.bind_rmw_result_opt(res_opt, span, var_types, stmts);
                    let wb_target = Expr {
                        kind: ExprKind::Index {
                            target: Box::new((**parent).clone()),
                            index: Box::new(idx_ident),
                        },
                        span,
                        id: raw_place_id,
                    };
                    self.lower_assign_stmt(&wb_target, AssignOp::Set, &val_ident, span, var_types, ret_ty, stmts, NodeId::DUMMY);
                    res_ident
                } else {
                    let idx_clone = (**index).clone();
                    let ret_ty_owned = ret_ty.cloned();
                    self.lower_place_rmw_stmts(
                        parent,
                        span,
                        var_types,
                        ret_ty,
                        stmts,
                        Box::new(move |ctx, par_ident, _par_ty, vt, out| {
                            let sub_place = Expr {
                                kind: ExprKind::Index {
                                    target: Box::new(par_ident),
                                    index: Box::new(idx_clone),
                                },
                                span,
                                id: raw_place_id,
                            };
                            ctx.lower_place_rmw_stmts(
                                &sub_place,
                                span,
                                vt,
                                ret_ty_owned.as_ref(),
                                out,
                                inner_fn,
                            )
                        }),
                    )
                }
            }
            _ => {
                let lowered = self.lower_expr(raw_place, var_types, ret_ty, None);
                let ty = self.infer_expr_ty(&lowered, var_types);
                inner_fn(self, lowered, &ty, var_types, stmts)
            }
        }
    }

    pub(super) fn bind_rmw_result_opt(
        &mut self,
        res_opt: Option<Expr>,
        span: Span,
        var_types: &mut BTreeMap<String, TypeExpr>,
        stmts: &mut Vec<Stmt>,
    ) -> Option<Expr> {
        res_opt.map(|re| {
            if matches!(re.kind, ExprKind::Ident(_)) {
                re
            } else {
                let rid = self.fresh_id();
                let rname = format!("__rmw_res_{}", rid);
                let rty = self.infer_expr_ty(&re, var_types);
                stmts.push(Stmt::Let {
                    name: rname.clone(),
                    ty: if rty.display_name() != "Any" {
                        Some(rty.clone())
                    } else {
                        None
                    },
                    value: re,
                    is_mut: false,
                    span,
                });
                var_types.insert(rname.clone(), rty);
                Expr {
                    kind: ExprKind::Ident(rname),
                    span,
                 id: Default::default() }
            }
        })
    }

    /// Rewrites statement-position OOP `xs.push(v)` (and `obj.xs.push(v)`) on `List[T]` directly
    /// into canonical `xs = push(xs, v)` (`Stmt::Assign`) so LLVM AOT hits its zero-allocation
    /// direct SSA fast path (including flat POD `RecordLit` pushes and loop-hoisted `len`/`cap`
    /// register caching) instead of materializing a heap temporary for `__tn_bi_List_push__T`.
    pub(super) fn try_lower_direct_list_push_stmt(
        &mut self,
        expr: &Expr,
        span: Span,
        var_types: &mut BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        stmts: &mut Vec<Stmt>,
    ) -> bool {
        let ExprKind::Call { callee, args } = &expr.kind else {
            return false;
        };
        if args.len() != 1 || args[0].name.is_some() {
            return false;
        }
        let ExprKind::Field { target, field } = &callee.kind else {
            return false;
        };
        if field != "push" {
            return false;
        }
        let target_ok = match &target.kind {
            ExprKind::Ident(vname) => {
                var_types.contains_key(vname)
                    && !self.boxed_cells.contains_key(vname)
                    && !self.erased_ghost_locals.contains(vname)
            }
            ExprKind::Field {
                target: owner,
                field: fld,
            } => {
                if let ExprKind::Ident(vname) = &owner.kind {
                    var_types.contains_key(vname)
                        && !self.boxed_cells.contains_key(vname)
                        && !self.erased_ghost_locals.contains(vname)
                        && !self.is_ghost_field_target(owner, fld, var_types)
                        && {
                            let oty = self.resolve_alias(&self.infer_expr_ty(owner, var_types));
                            let oname = type_head_name(&oty);
                            !self.bitfields.contains_key(&oname)
                                && !self.mixed_bitfields.contains_key(&oname)
                        }
                } else {
                    false
                }
            }
            _ => false,
        };
        if !target_ok {
            return false;
        }
        let rty = self.resolve_alias(&self.infer_expr_ty(target, var_types));
        let TypeExpr::Named {
            name: rname,
            args: rargs,
            ..
        } = rty
        else {
            return false;
        };
        if rname != "List" {
            return false;
        }
        let mut elem_ty = rargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
        if elem_ty.display_name() == "Any" {
            elem_ty = self.infer_expr_ty(&args[0].value, var_types);
        }
        let lowered_target = self.lower_expr(target, var_types, ret_ty, None);
        let lowered_arg = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&elem_ty));
        let arg_ty = self.infer_expr_ty(&lowered_arg, var_types);
        let boxed_arg = self.maybe_box_dyn(lowered_arg, &elem_ty, &arg_ty);
        stmts.push(Stmt::Assign {
            id: Default::default(),
            target: lowered_target.clone(),
            op: AssignOp::Set,
            value: Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Ident("push".into()),
                        span: callee.span,
                        id: Default::default(),
                    }),
                    args: vec![
                        CallArg {
                            name: None,
                            value: lowered_target,
                        },
                        CallArg {
                            name: None,
                            value: boxed_arg,
                        },
                    ],
                },
                span: expr.span,
                id: expr.id,
            },
            span,
        });
        true
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_assign_stmt(
        &mut self,
        target: &Expr,
        op: AssignOp,
        value: &Expr,
        span: Span,
        var_types: &mut BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        stmts: &mut Vec<Stmt>,
        stmt_id: NodeId,
    ) {
        // Erase runtime writes to `ghost` record fields or ghost-only locals.
        if let ExprKind::Field { target: obj, field } = &target.kind {
            if self.is_ghost_field_target(obj, field, var_types) {
                return;
            }
        }
        if let ExprKind::Ident(vname) = &target.kind {
            if self.erased_ghost_locals.contains(vname) {
                return;
            }
        }
        // Shared mutable cell assignment for mutably captured closure `var`s!
        if let ExprKind::Ident(vname) = &target.kind {
            if let Some(inner_ty) = self.boxed_cells.get(vname).cloned() {
                let lv = self.lower_expr(value, var_types, ret_ty, Some(&inner_ty));
                let cell_read = Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr {
                            kind: ExprKind::Ident("__cell_get".into()),
                            span,
                         id: Default::default() }),
                        args: vec![CallArg {
                            name: None,
                            value: Expr {
                                kind: ExprKind::Ident(vname.clone()),
                                span,
                             id: Default::default() },
                        }],
                    },
                    span,
                 id: Default::default() };
                let rhs = match op {
                    AssignOp::Set => lv,
                    AssignOp::AddSet => self
                        .lower_user_op("add", cell_read.clone(), Some(lv.clone()), var_types, span)
                        .unwrap_or_else(|| Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Add,
                                left: Box::new(cell_read),
                                right: Box::new(lv),
                            },
                            span,
                         id: Default::default() }),
                    AssignOp::SubSet => self
                        .lower_user_op("sub", cell_read.clone(), Some(lv.clone()), var_types, span)
                        .unwrap_or_else(|| Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Sub,
                                left: Box::new(cell_read),
                                right: Box::new(lv),
                            },
                            span,
                         id: Default::default() }),
                    AssignOp::MulSet => self
                        .lower_user_op("mul", cell_read.clone(), Some(lv.clone()), var_types, span)
                        .unwrap_or_else(|| Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Mul,
                                left: Box::new(cell_read),
                                right: Box::new(lv),
                            },
                            span,
                         id: Default::default() }),
                    AssignOp::DivSet => self
                        .lower_user_op("div", cell_read.clone(), Some(lv.clone()), var_types, span)
                        .unwrap_or_else(|| Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Div,
                                left: Box::new(cell_read),
                                right: Box::new(lv),
                            },
                            span,
                         id: Default::default() }),
                    AssignOp::BitAndSet => Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::BitAnd,
                            left: Box::new(cell_read),
                            right: Box::new(lv),
                        },
                        span,
                     id: Default::default() },
                    AssignOp::BitOrSet => Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::BitOr,
                            left: Box::new(cell_read),
                            right: Box::new(lv),
                        },
                        span,
                     id: Default::default() },
                    AssignOp::BitXorSet => Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::BitXor,
                            left: Box::new(cell_read),
                            right: Box::new(lv),
                        },
                        span,
                     id: Default::default() },
                    AssignOp::ShlSet => Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Shl,
                            left: Box::new(cell_read),
                            right: Box::new(lv),
                        },
                        span,
                     id: Default::default() },
                    AssignOp::ShrSet => Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Shr,
                            left: Box::new(cell_read),
                            right: Box::new(lv),
                        },
                        span,
                     id: Default::default() },
                };
                let rhs_ty = self.infer_expr_ty(&rhs, var_types);
                let rhs_boxed = self.maybe_box_dyn(rhs, &inner_ty, &rhs_ty);
                stmts.push(Stmt::Expr {
                    expr: Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("__cell_set".into()),
                                span,
                             id: Default::default() }),
                            args: vec![
                                CallArg {
                                    name: None,
                                    value: Expr {
                                        kind: ExprKind::Ident(vname.clone()),
                                        span,
                                     id: Default::default() },
                                },
                                CallArg {
                                    name: None,
                                    value: rhs_boxed,
                                },
                            ],
                        },
                        span,
                     id: Default::default() },
                    is_discard: false,
                    span,
                });
                return;
            }
        }
        // Nested field assignment (`xs[i].field = v`, `a.b.c.d = v`, `cell.field = v`): peel via RMW!
        if let ExprKind::Field { target: obj, field } = &target.kind {
            let direct_obj = match &obj.kind {
                ExprKind::Ident(v) => !self.boxed_cells.contains_key(v),
                ExprKind::Field { target: gp, .. } => {
                    matches!(&gp.kind, ExprKind::Ident(v) if !self.boxed_cells.contains_key(v))
                        && {
                            let oty = self.resolve_alias(&self.infer_expr_ty(obj, var_types));
                            let oname = type_head_name(&oty);
                            !self.bitfields.contains_key(&oname)
                                && !self.mixed_bitfields.contains_key(&oname)
                        }
                }
                _ => false,
            };
            if !direct_obj {
                let field_owned = field.clone();
                let val_clone = if Self::place_indices_are_pure(obj) {
                    let target_exp = if op == AssignOp::Set {
                        let t = self.infer_expr_ty(target, var_types);
                        (t.display_name() != "Any").then_some(t)
                    } else {
                        None
                    };
                    self.hoist_rmw_expr_if_needed(
                        "__rmw_rhs",
                        value,
                        target_exp.as_ref(),
                        span,
                        var_types,
                        ret_ty,
                        stmts,
                    )
                } else {
                    value.clone()
                };
                let ret_ty_owned = ret_ty.cloned();
                let _ = self.lower_place_rmw_stmts(
                    obj,
                    span,
                    var_types,
                    ret_ty,
                    stmts,
                    Box::new(move |ctx, tmp_expr, _tmp_ty, vt, out| {
                        let sub_target = Expr {
                            kind: ExprKind::Field {
                                target: Box::new(tmp_expr),
                                field: field_owned,
                            },
                            span,
                            id: NodeId::DUMMY,
                        };
                        ctx.lower_assign_stmt(&sub_target, op, &val_clone, span, vt, ret_ty_owned.as_ref(), out, stmt_id);
                        None
                    }),
                );
                return;
            }
            // Bitfield field assignment (pure or mixed): extracted `#[inline(never)]` to keep debug stack frames small.
            if op == AssignOp::Set {
                if self.try_lower_bitfield_assign(obj, field, value, span, var_types, ret_ty, stmts)
                {
                    return;
                }
            }
        }
        // Index assignment (`b[i] = v`, `grid[k] = v`, `a[i][j] = v`):
        // Authoritative Typed HIR dispatch (eliminates duplicate `IndexMut` type re-inference).
        if let ExprKind::Index {
            target: list_expr,
            index,
        } = &target.kind
        {
            let hir_assign = self.hir.index_assigns.get(&stmt_id).cloned();
            let hir_from_place = if hir_assign.is_none() {
                self.hir.index_ops.get(&target.id).cloned()
            } else {
                None
            };
            let is_bytes = hir_assign
                .as_ref()
                .is_some_and(|a| matches!(a.kind, IndexAssignKind::Bytes))
                || hir_from_place
                    .as_ref()
                    .is_some_and(|o| matches!(o.kind, IndexTargetKind::Bytes))
                || (hir_assign.is_none()
                    && hir_from_place.is_none()
                    && matches!(self.resolve_alias(&self.infer_expr_ty(list_expr, var_types)), TypeExpr::Named { ref name, .. } if name == "Bytes"));
            let user_impl_info: Option<(TypeExpr, Option<String>, String, Option<String>, Vec<TypeExpr>, TypeExpr, TypeExpr)> =
                match (&hir_assign, &hir_from_place) {
                    (
                        Some(ResolvedIndexAssignOp {
                            kind:
                                IndexAssignKind::UserImpl {
                                    receiver_ty,
                                    impl_owner,
                                    set_method_name,
                                    get_method_name,
                                    type_args,
                                    key_ty,
                                    value_ty,
                                    ..
                                },
                            ..
                        }),
                        _,
                    ) => Some((
                        receiver_ty.clone(),
                        impl_owner.clone(),
                        set_method_name.clone(),
                        get_method_name.clone(),
                        type_args.clone(),
                        key_ty.clone(),
                        value_ty.clone(),
                    )),
                    (
                        None,
                        Some(ResolvedIndexOp {
                            kind:
                                IndexTargetKind::UserImpl {
                                    receiver_ty,
                                    impl_owner,
                                    method_name,
                                    type_args,
                                    key_ty,
                                    output_ty,
                                    ..
                                },
                            ..
                        }),
                    ) => Some((
                        receiver_ty.clone(),
                        impl_owner.clone(),
                        "index_set".into(),
                        Some(method_name.clone()),
                        type_args.clone(),
                        key_ty.clone(),
                        output_ty.clone(),
                    )),
                    _ => None,
                };
            let needs_rmw = Self::place_needs_rmw_for_inout(list_expr)
                || matches!(&list_expr.kind, ExprKind::Ident(v) if self.boxed_cells.contains_key(v));
            let target_id = target.id;

            // 1. `Bytes` index assign
            if is_bytes {
                if needs_rmw {
                    let (idx_clone, val_clone) = if Self::place_indices_are_pure(list_expr) {
                        let idx_h = self.hoist_rmw_expr_if_needed(
                            "__rmw_i",
                            index,
                            Some(&named_ty("Int")),
                            span,
                            var_types,
                            ret_ty,
                            stmts,
                        );
                        let val_h = self.hoist_rmw_expr_if_needed(
                            "__rmw_rhs",
                            value,
                            None,
                            span,
                            var_types,
                            ret_ty,
                            stmts,
                        );
                        (idx_h, val_h)
                    } else {
                        ((**index).clone(), value.clone())
                    };
                    let ret_ty_owned = ret_ty.cloned();
                    let _ = self.lower_place_rmw_stmts(
                        list_expr,
                        span,
                        var_types,
                        ret_ty,
                        stmts,
                        Box::new(move |ctx, tmp_expr, _tmp_ty, vt, out| {
                            let sub_target = Expr {
                                kind: ExprKind::Index {
                                    target: Box::new(tmp_expr),
                                    index: Box::new(idx_clone),
                                },
                                span,
                                id: target_id,
                            };
                            ctx.lower_assign_stmt(&sub_target, op, &val_clone, span, vt, ret_ty_owned.as_ref(), out, stmt_id);
                            None
                        }),
                    );
                    return;
                }
                self.lower_bytes_index_assign(
                    list_expr, index, op, value, span, var_types, ret_ty, stmts,
                );
                return;
            }
            // 2. User `IndexMut` (`t[k] = v` / `t[k] += v` -> `t.index_set(k, v)`) resolved directly from HIR!
            if let Some((recv_ty, impl_owner, set_method, get_method, hir_type_args, hir_key_ty, hir_val_ty)) =
                user_impl_info
            {
                if needs_rmw {
                    let (idx_clone, val_clone) = if Self::place_indices_are_pure(list_expr) {
                        let kty = self.instantiate_hir_ty(&hir_key_ty);
                        let k_exp = (kty.display_name() != "Any").then_some(kty);
                        let v_exp = if op == AssignOp::Set {
                            let vt = self.instantiate_hir_ty(&hir_val_ty);
                            (vt.display_name() != "Any").then_some(vt)
                        } else {
                            None
                        };
                        let idx_h = self.hoist_rmw_expr_if_needed(
                            "__rmw_i",
                            index,
                            k_exp.as_ref(),
                            span,
                            var_types,
                            ret_ty,
                            stmts,
                        );
                        let val_h = self.hoist_rmw_expr_if_needed(
                            "__rmw_rhs",
                            value,
                            v_exp.as_ref(),
                            span,
                            var_types,
                            ret_ty,
                            stmts,
                        );
                        (idx_h, val_h)
                    } else {
                        ((**index).clone(), value.clone())
                    };
                    let ret_ty_owned = ret_ty.cloned();
                    let _ = self.lower_place_rmw_stmts(
                        list_expr,
                        span,
                        var_types,
                        ret_ty,
                        stmts,
                        Box::new(move |ctx, tmp_expr, _tmp_ty, vt, out| {
                            let sub_target = Expr {
                                kind: ExprKind::Index {
                                    target: Box::new(tmp_expr),
                                    index: Box::new(idx_clone),
                                },
                                span,
                                id: target_id,
                            };
                            ctx.lower_assign_stmt(&sub_target, op, &val_clone, span, vt, ret_ty_owned.as_ref(), out, stmt_id);
                            None
                        }),
                    );
                    return;
                }
                if op == AssignOp::Set {
                    let set_call = Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Field {
                                    target: Box::new((**list_expr).clone()),
                                    field: set_method,
                                },
                                span,
                                id: NodeId::DUMMY,
                            }),
                            args: vec![
                                CallArg {
                                    name: None,
                                    value: (**index).clone(),
                                },
                                CallArg {
                                    name: None,
                                    value: value.clone(),
                                },
                            ],
                        },
                        span,
                        id: NodeId::DUMMY,
                    };
                    let lowered_call = self.lower_expr(&set_call, var_types, ret_ty, None);
                    stmts.push(Stmt::Expr {
                        expr: lowered_call,
                        is_discard: false,
                        span,
                    });
                    return;
                }
                let bop = match op {
                    AssignOp::Set => unreachable!(),
                    AssignOp::AddSet => BinOp::Add,
                    AssignOp::SubSet => BinOp::Sub,
                    AssignOp::MulSet => BinOp::Mul,
                    AssignOp::DivSet => BinOp::Div,
                    AssignOp::BitAndSet => BinOp::BitAnd,
                    AssignOp::BitOrSet => BinOp::BitOr,
                    AssignOp::BitXorSet => BinOp::BitXor,
                    AssignOp::ShlSet => BinOp::Shl,
                    AssignOp::ShrSet => BinOp::Shr,
                };
                let id = self.fresh_id();
                let iname = format!("__rmw_idx_{}", id);
                let li = self.lower_expr(index, var_types, ret_ty, None);
                let idx_ty = {
                    let t = self.instantiate_hir_ty(&hir_key_ty);
                    if t.display_name() != "Any" {
                        t
                    } else {
                        self.infer_expr_ty(&li, var_types)
                    }
                };
                stmts.push(Stmt::Let {
                    name: iname.clone(),
                    ty: if idx_ty.display_name() != "Any" {
                        Some(idx_ty.clone())
                    } else {
                        None
                    },
                    value: li,
                    is_mut: false,
                    span,
                });
                var_types.insert(iname.clone(), idx_ty);
                let idx_ident = Expr {
                    kind: ExprKind::Ident(iname),
                    span,
                    id: NodeId::DUMMY,
                };
                let lt_read = self.lower_expr(list_expr, var_types, ret_ty, None);
                let cur_expr = self
                    .lower_hir_user_index_call(
                        &recv_ty,
                        impl_owner.as_deref(),
                        get_method.as_deref().unwrap_or("index"),
                        &hir_type_args,
                        lt_read,
                        vec![idx_ident.clone()],
                        var_types,
                        span,
                    )
                    .unwrap_or_else(|| {
                        self.lower_index_or_slice_expr(list_expr, &idx_ident, var_types, ret_ty, span, target_id)
                    });
                let cur_ty = {
                    let t = self.instantiate_hir_ty(&hir_val_ty);
                    if t.display_name() != "Any" {
                        t
                    } else {
                        self.infer_expr_ty(&cur_expr, var_types)
                    }
                };
                let cname = format!("__rmw_cur_{}", id);
                stmts.push(Stmt::Let {
                    name: cname.clone(),
                    ty: if cur_ty.display_name() != "Any" {
                        Some(cur_ty.clone())
                    } else {
                        None
                    },
                    value: cur_expr,
                    is_mut: false,
                    span,
                });
                var_types.insert(cname.clone(), cur_ty);
                let combined = Expr {
                    kind: ExprKind::Binary {
                        op: bop,
                        left: Box::new(Expr {
                            kind: ExprKind::Ident(cname),
                            span,
                            id: NodeId::DUMMY,
                        }),
                        right: Box::new(value.clone()),
                    },
                    span,
                    id: stmt_id,
                };
                let set_call = Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr {
                            kind: ExprKind::Field {
                                target: Box::new((**list_expr).clone()),
                                field: set_method,
                            },
                            span,
                            id: NodeId::DUMMY,
                        }),
                        args: vec![
                            CallArg {
                                name: None,
                                value: idx_ident,
                            },
                            CallArg {
                                name: None,
                                value: combined,
                            },
                        ],
                    },
                    span,
                    id: NodeId::DUMMY,
                };
                let lowered_call = self.lower_expr(&set_call, var_types, ret_ty, None);
                stmts.push(Stmt::Expr {
                    expr: lowered_call,
                    is_discard: false,
                    span,
                });
                return;
            }
            // 3. Nested `List`/`Array` index assign (`a[i][j] = v`, `xs[i].items[j] = v`, `cell[i] = v`):
            let direct_list = match &list_expr.kind {
                ExprKind::Ident(v) => !self.boxed_cells.contains_key(v),
                ExprKind::Field { target: gp, .. } => {
                    matches!(&gp.kind, ExprKind::Ident(v) if !self.boxed_cells.contains_key(v))
                }
                _ => false,
            };
            if !direct_list {
                let (idx_clone, val_clone) = if Self::place_indices_are_pure(list_expr) {
                    let v_exp = if op == AssignOp::Set {
                        let t = self.infer_expr_ty(target, var_types);
                        (t.display_name() != "Any").then_some(t)
                    } else {
                        None
                    };
                    let idx_h = self.hoist_rmw_expr_if_needed(
                        "__rmw_i",
                        index,
                        Some(&named_ty("Int")),
                        span,
                        var_types,
                        ret_ty,
                        stmts,
                    );
                    let val_h = self.hoist_rmw_expr_if_needed(
                        "__rmw_rhs",
                        value,
                        v_exp.as_ref(),
                        span,
                        var_types,
                        ret_ty,
                        stmts,
                    );
                    (idx_h, val_h)
                } else {
                    ((**index).clone(), value.clone())
                };
                let ret_ty_owned = ret_ty.cloned();
                let _ = self.lower_place_rmw_stmts(
                    list_expr,
                    span,
                    var_types,
                    ret_ty,
                    stmts,
                    Box::new(move |ctx, tmp_expr, _tmp_ty, vt, out| {
                        let sub_target = Expr {
                            kind: ExprKind::Index {
                                target: Box::new(tmp_expr),
                                index: Box::new(idx_clone),
                            },
                            span,
                            id: target_id,
                        };
                        ctx.lower_assign_stmt(&sub_target, op, &val_clone, span, vt, ret_ty_owned.as_ref(), out, stmt_id);
                        None
                    }),
                );
                return;
            }
        }
        let lt = self.lower_expr(target, var_types, ret_ty, None);
        let target_exp = self.infer_expr_ty(&lt, var_types);
        let exp_opt = if target_exp.display_name() != "Any" {
            Some(&target_exp)
        } else {
            None
        };
        let mut lv = self.lower_expr(value, var_types, ret_ty, exp_opt);
        match &lt.kind {
            ExprKind::Ident(vname) => {
                if let Some(tty) = var_types.get(vname).cloned() {
                    let aty = self.infer_expr_ty(&lv, var_types);
                    lv = self.maybe_box_dyn(lv, &tty, &aty);
                }
            }
            ExprKind::Index { target: list_expr, .. } => {
                let lty = self.resolve_alias(&self.infer_expr_ty(list_expr, var_types));
                if let TypeExpr::Named { name: ln, args: la, .. } = lty {
                    if ln == "List" && la.len() == 1 {
                        let aty = self.infer_expr_ty(&lv, var_types);
                        lv = self.maybe_box_dyn(lv, &la[0], &aty);
                    }
                }
            }
            _ => {}
        }
        if self.in_wrapping
            && matches!(op, AssignOp::AddSet | AssignOp::SubSet | AssignOp::MulSet)
            && self.try_lower_wrapping_assign(
                stmt_id,
                &lt,
                op,
                &lv,
                &target_exp,
                var_types,
                span,
                stmts,
            )
        {
            return;
        }
        stmts.push(Stmt::Assign {
            id: stmt_id,
            target: lt,
            op,
            value: lv,
            span,
        });
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn try_lower_wrapping_assign(
        &mut self,
        stmt_id: NodeId,
        lt: &Expr,
        op: AssignOp,
        lv: &Expr,
        target_exp: &TypeExpr,
        var_types: &BTreeMap<String, TypeExpr>,
        span: Span,
        stmts: &mut Vec<Stmt>,
    ) -> bool {
        let tbase = self.resolve_alias(target_exp);
        let is_int_scalar = matches!(
            &tbase,
            TypeExpr::Named { name, .. }
                if ScalarKind::from_name(name).is_some_and(|s| s.is_int())
        );
        if !is_int_scalar {
            return false;
        }
        let wfn = match op {
            AssignOp::AddSet => "wrapping_add",
            AssignOp::SubSet => "wrapping_sub",
            _ => "wrapping_mul",
        };
        match &lt.kind {
            ExprKind::Ident(_) | ExprKind::Field { .. } => {
                let wrapped = Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr {
                            kind: ExprKind::Ident(wfn.into()),
                            span,
                            id: NodeId::DUMMY,
                        }),
                        args: vec![
                            CallArg {
                                name: None,
                                value: lt.clone(),
                            },
                            CallArg {
                                name: None,
                                value: lv.clone(),
                            },
                        ],
                    },
                    span,
                    id: NodeId::DUMMY,
                };
                stmts.push(Stmt::Assign {
                    id: stmt_id,
                    target: lt.clone(),
                    op: AssignOp::Set,
                    value: wrapped,
                    span,
                });
                true
            }
            ExprKind::Index {
                target: arr_e,
                index: idx_e,
            } => {
                let iname = format!("__wrap_idx_{}", self.fresh_id());
                let idx_ty = self.infer_expr_ty(idx_e, var_types);
                stmts.push(Stmt::Let {
                    name: iname.clone(),
                    ty: if idx_ty.display_name() != "Any" {
                        Some(idx_ty)
                    } else {
                        None
                    },
                    value: (**idx_e).clone(),
                    is_mut: false,
                    span,
                });
                let idx_id = Expr {
                    kind: ExprKind::Ident(iname),
                    span,
                    id: NodeId::DUMMY,
                };
                let place = Expr {
                    kind: ExprKind::Index {
                        target: arr_e.clone(),
                        index: Box::new(idx_id),
                    },
                    span: lt.span,
                    id: lt.id,
                };
                let wrapped = Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr {
                            kind: ExprKind::Ident(wfn.into()),
                            span,
                            id: NodeId::DUMMY,
                        }),
                        args: vec![
                            CallArg {
                                name: None,
                                value: place.clone(),
                            },
                            CallArg {
                                name: None,
                                value: lv.clone(),
                            },
                        ],
                    },
                    span,
                    id: NodeId::DUMMY,
                };
                stmts.push(Stmt::Assign {
                    id: stmt_id,
                    target: place,
                    op: AssignOp::Set,
                    value: wrapped,
                    span,
                });
                true
            }
            _ => false,
        }
    }
}
