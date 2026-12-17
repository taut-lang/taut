//! Lowering for `ExprKind::Cast`, `ExprKind::TryCast`, and `ExprKind::Try` (`#[inline(never)]`
//! out-of-line helpers to keep `LowerCtx::lower_expr`'s stack frame small on deep ASTs).

use super::*;

impl LowerCtx {
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_cast_expr(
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
    pub(super) fn lower_try_cast_expr(
        &mut self,
        inner: &Expr,
        ty: &TypeExpr,
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        sp: Span,
        expr_id: NodeId,
    ) -> Expr {
                let src_ty = self.infer_expr_ty(inner, var_types);
                let lv = self.lower_expr(inner, var_types, ret_ty, None);
                if expr_id.is_valid()
                    && let Some(conv) = self.hir.cast_conversions.get(&expr_id).cloned()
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
                            id: expr_id,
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
                                id: expr_id,
                            };
                        }
                        if conv.resolved_sym.is_empty()
                            || self.is_refinement_cast_infallible(&src_ty, ty, expr_id)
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
                                id: expr_id,
                            };
                        }
                        let res = self.lower_fallible_refinement_check(
                            lv, &src_ty, ty, true, var_types, ret_ty, sp,
                        );
                        if self.layout.niche_spec_for_type(ty).is_some() {
                            let tmp = format!("__niche_tc_{}", self.fresh_id());
                            return Expr {
                                kind: ExprKind::Block(Block {
                                    stmts: vec![Stmt::Let {
                                        name: tmp.clone(),
                                        ty: Some(generic_ty("Option", vec![ty.clone()])),
                                        value: res,
                                        is_mut: false,
                                        span: sp,
                                    }],
                                    tail: Some(Box::new(Expr {
                                        kind: ExprKind::Ident(tmp),
                                        span: sp,
                                        id: Default::default(),
                                    })),
                                    span: sp,
                                }),
                                span: sp,
                                id: expr_id,
                            };
                        }
                        return res;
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
                        id: expr_id,
                    };
                }
                if let TypeExpr::Named { name: tname, .. } = ty
                    && self
                        .type_aliases
                        .get(tname)
                        .is_some_and(|ta| ta.is_distinct)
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
                            id: expr_id,
                        };
                    }
                    if self.is_refinement_cast_infallible(&src_ty, ty, expr_id) {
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
                            id: expr_id,
                        };
                    }
                    let res = self.lower_fallible_refinement_check(
                        lv, &src_ty, ty, true, var_types, ret_ty, sp,
                    );
                    if self.layout.niche_spec_for_type(ty).is_some() {
                        let tmp = format!("__niche_tc_{}", self.fresh_id());
                        return Expr {
                            kind: ExprKind::Block(Block {
                                stmts: vec![Stmt::Let {
                                    name: tmp.clone(),
                                    ty: Some(generic_ty("Option", vec![ty.clone()])),
                                    value: res,
                                    is_mut: false,
                                    span: sp,
                                }],
                                tail: Some(Box::new(Expr {
                                    kind: ExprKind::Ident(tmp),
                                    span: sp,
                                    id: Default::default(),
                                })),
                                span: sp,
                            }),
                            span: sp,
                            id: expr_id,
                        };
                    }
                    return res;
                }
                if self.is_refinement_cast_infallible(&src_ty, ty, expr_id) {
                    let cast_v = if self.resolve_alias(&src_ty).display_name()
                        != self.resolve_alias(ty).display_name()
                    {
                        self.wrap_synth_cast(lv, ty.clone(), sp)
                    } else {
                        lv
                    };
                    return Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("Some".into()),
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
                    lv, &src_ty, ty, true, var_types, ret_ty, sp,
                );
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_try_expr(
        &mut self,
        inner: &Expr,
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        sp: Span,
        expr_id: NodeId,
    ) -> Expr {
        let kind = {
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
                    let hir_from_fn = if expr_id.is_valid() {
                        self.hir
                            .try_error_conversions
                            .get(&expr_id)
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
        };
        Expr { kind, span: sp, id: expr_id }
    }
}
