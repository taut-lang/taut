use super::*;

impl LowerCtx {
    pub(super) fn lower_block(
        &mut self,
        blk: &Block,
        var_types: &mut BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
    ) -> Block {
        let saved = var_types.clone();
        let saved_cells = self.boxed_cells.clone();
        let saved_ghost_locals = self.erased_ghost_locals.clone();
        let mut_cap_here = find_mutably_captured_vars_in_block(blk);
        self.defer_stack.push(Vec::new());
        let mut stmts = Vec::with_capacity(blk.stmts.len());
        for s in &blk.stmts {
            match s {
                Stmt::Defer { body, .. } => {
                    let mut dv = var_types.clone();
                    let lowered_defer = self.lower_block(body, &mut dv, None);
                    if let Some(top) = self.defer_stack.last_mut() {
                        top.push(lowered_defer);
                    }
                }
                Stmt::Ghost { .. } => {
                    // Ghost proof blocks are statically verified and erased at codegen (zero runtime overhead).
                }
                Stmt::Let {
                    name,
                    ty,
                    value,
                    is_mut,
                    span,
                } => {
                    if self.expr_uses_ghost_data(value, var_types) {
                        self.erased_ghost_locals.insert(name.clone());
                        continue;
                    }
                    self.erased_ghost_locals.remove(name);
                    let pre_ty = match &value.kind {
                        ExprKind::Range { .. } => {
                            Some(generic_ty("Range", vec![named_ty("Int")]))
                        }
                        ExprKind::RecordLit { name: rname, .. }
                        | ExprKind::RecordUpdate { name: rname, .. }
                            if self.bitfields.contains_key(rname) =>
                        {
                            Some(named_ty(rname))
                        }
                        ExprKind::Block(b) => match b.tail.as_deref().map(|e| &e.kind) {
                            Some(
                                ExprKind::RecordLit { name: rname, .. }
                                | ExprKind::RecordUpdate { name: rname, .. },
                            ) if self.bitfields.contains_key(rname) => Some(named_ty(rname)),
                            _ => None,
                        },
                        ExprKind::Call { callee, .. } => match &callee.kind {
                            ExprKind::GenericInst { expr: inner, type_args }
                                if type_args.len() == 1
                                    && matches!(
                                        &inner.kind,
                                        ExprKind::Ident(n) if n == "chan_new" || n == "chan_bounded"
                                    ) =>
                            {
                                Some(generic_ty("Channel", vec![type_args[0].clone()]))
                            }
                            ExprKind::Field { target, field }
                                if field == "from_raw" =>
                            {
                                match &target.kind {
                                    ExprKind::Ident(bname)
                                        if self.bitfields.contains_key(bname) =>
                                    {
                                        Some(named_ty(bname))
                                    }
                                    _ => None,
                                }
                            }
                            _ => None,
                        },
                        _ => None,
                    };
                    let is_bf_pre = matches!(
                        &pre_ty,
                        Some(TypeExpr::Named { name: bn, .. }) if self.bitfields.contains_key(bn)
                    );
                    let mut lv = self.lower_expr(value, var_types, ret_ty, ty.as_ref());
                    let inferred = pre_ty.unwrap_or_else(|| self.infer_expr_ty(&lv, var_types));
                    let eff_ty = if let Some(t) = ty {
                        lv = self.maybe_box_dyn(lv, t, &inferred);
                        t.clone()
                    } else {
                        inferred
                    };
                    if *is_mut && mut_cap_here.contains(name) {
                        let is_rc = if self.type_is_rc(&eff_ty) { 1i64 } else { 0i64 };
                        let cell_ty = generic_ty("Cell", vec![eff_ty.clone()]);
                        let cell_val = Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr {
                                    kind: ExprKind::Ident("__cell_new".into()),
                                    span: *span,
                                }),
                                args: vec![
                                    CallArg { name: None, value: lv },
                                    CallArg {
                                        name: None,
                                        value: Expr { kind: ExprKind::Int(is_rc), span: *span },
                                    },
                                ],
                            },
                            span: *span,
                        };
                        var_types.insert(name.clone(), cell_ty.clone());
                        self.boxed_cells.insert(name.clone(), eff_ty);
                        stmts.push(Stmt::Let {
                            name: name.clone(),
                            ty: Some(cell_ty),
                            value: cell_val,
                            is_mut: false,
                            span: *span,
                        });
                    } else {
                        self.boxed_cells.remove(name);
                        let emitted_ty = if ty.is_none() && is_bf_pre {
                            Some(eff_ty.clone())
                        } else {
                            ty.clone()
                        };
                        var_types.insert(name.clone(), eff_ty);
                        stmts.push(Stmt::Let {
                            name: name.clone(),
                            ty: emitted_ty,
                            value: lv,
                            is_mut: *is_mut,
                            span: *span,
                        });
                    }
                }
                Stmt::Assign {
                    target,
                    op,
                    value,
                    span,
                } => {
                    self.lower_assign_stmt(target, *op, value, *span, var_types, ret_ty, &mut stmts);
                }
                Stmt::Return { value, span } => {
                    let lv = value.as_ref().map(|e| {
                        let le = self.lower_expr(e, var_types, ret_ty, ret_ty);
                        if let Some(rt) = ret_ty {
                            let aty = self.infer_expr_ty(&le, var_types);
                            self.maybe_box_dyn(le, rt, &aty)
                        } else {
                            le
                        }
                    });
                    let has_defers = self.defer_stack.iter().any(|scope| !scope.is_empty());
                    if has_defers {
                        let final_val = if let Some(val_expr) = lv {
                            let tid = self.fresh_id();
                            let tname = format!("__defer_ret_{}", tid);
                            let vty = ret_ty
                                .cloned()
                                .unwrap_or_else(|| self.infer_expr_ty(&val_expr, var_types));
                            stmts.push(Stmt::Let {
                                name: tname.clone(),
                                ty: Some(vty),
                                value: val_expr,
                                is_mut: false,
                                span: *span,
                            });
                            Some(Expr {
                                kind: ExprKind::Ident(tname),
                                span: *span,
                            })
                        } else {
                            None
                        };
                        for scope in self.defer_stack.iter().rev() {
                            for db in scope.iter().rev() {
                                stmts.push(Stmt::Expr {
                                    expr: Expr {
                                        kind: ExprKind::Block(db.clone()),
                                        span: db.span,
                                    },
                                    is_discard: false,
                                    span: db.span,
                                });
                            }
                        }
                        stmts.push(Stmt::Return {
                            value: final_val,
                            span: *span,
                        });
                    } else {
                        stmts.push(Stmt::Return {
                            value: lv,
                            span: *span,
                        });
                    }
                }
                Stmt::Assert { cond, span } => stmts.push(Stmt::Assert {
                    cond: self.lower_expr(cond, var_types, ret_ty, None),
                    span: *span,
                }),
                Stmt::Mutate { target, body, span } => {
                    let lb = self.lower_block(body, var_types, ret_ty);
                    if !lb.stmts.is_empty() || lb.tail.is_some() {
                        stmts.push(Stmt::Mutate {
                            target: target.clone(),
                            body: lb,
                            span: *span,
                        });
                    }
                }
                Stmt::Phase { target, body, span } => {
                    let lb = self.lower_block(body, var_types, ret_ty);
                    if !lb.stmts.is_empty() || lb.tail.is_some() {
                        stmts.push(Stmt::Phase {
                            target: target.clone(),
                            body: lb,
                            span: *span,
                        });
                    }
                }
                Stmt::While {
                    label,
                    cond,
                    invariants,
                    decreases,
                    body,
                    span,
                } => stmts.push(Stmt::While {
                    label: label.clone(),
                    cond: self.lower_expr(cond, var_types, ret_ty, None),
                    invariants: invariants.clone(),
                    decreases: decreases.clone(),
                    body: self.lower_block(body, var_types, ret_ty),
                    span: *span,
                }),
                Stmt::LetTuple {
                    names,
                    ty,
                    value,
                    is_mut,
                    span,
                } => {
                    let lv = self.lower_expr(value, var_types, ret_ty, ty.as_ref());
                    let inferred = self.infer_expr_ty(&lv, var_types);
                    let eff_ty = ty.clone().unwrap_or(inferred);
                    let tmp_id = self.fresh_id();
                    let tmp_name = format!("__tup_{}", tmp_id);
                    var_types.insert(tmp_name.clone(), eff_ty.clone());
                    stmts.push(Stmt::Let {
                        name: tmp_name.clone(),
                        ty: Some(eff_ty.clone()),
                        value: lv,
                        is_mut: false,
                        span: *span,
                    });
                    let elems = match self.resolve_alias(&eff_ty) {
                        TypeExpr::Tuple(es, _) => es,
                        _ => Vec::new(),
                    };
                    for (idx, n) in names.iter().enumerate() {
                        if n == "_" {
                            continue;
                        }
                        let ety = elems.get(idx).cloned().unwrap_or_else(|| named_ty("Any"));
                        var_types.insert(n.clone(), ety.clone());
                        stmts.push(Stmt::Let {
                            name: n.clone(),
                            ty: Some(ety),
                            value: Expr {
                                kind: ExprKind::TupleIndex {
                                    target: Box::new(Expr {
                                        kind: ExprKind::Ident(tmp_name.clone()),
                                        span: *span,
                                    }),
                                    index: idx,
                                },
                                span: *span,
                            },
                            is_mut: *is_mut,
                            span: *span,
                        });
                    }
                }
                Stmt::For {
                    label,
                    binding,
                    iter,
                    step,
                    body,
                    span,
                    ..
                } => {
                    let id = self.fresh_id();
                    let sp = *span;
                    let idx_name = format!("__for_i_{}", id);
                    let end_name = format!("__for_end_{}", id);
                    let mut body_vars = var_types.clone();

                    // Case 1: Range literal `for i in start..end [step k] { body }`
                    if let ExprKind::Range { start, end } = &iter.kind {
                        let ls = self.lower_expr(start, var_types, ret_ty, None);
                        let le = self.lower_expr(end, var_types, ret_ty, None);
                        let step_name = if let Some(se) = step {
                            let lst = self.lower_expr(se, var_types, ret_ty, None);
                            let sn = format!("__for_step_{}", id);
                            stmts.push(Stmt::Let {
                                name: sn.clone(),
                                ty: Some(named_ty("Int")),
                                value: lst,
                                is_mut: false,
                                span: sp,
                            });
                            Some(sn)
                        } else {
                            None
                        };
                        stmts.push(Stmt::Let {
                            name: idx_name.clone(),
                            ty: Some(named_ty("Int")),
                            value: ls,
                            is_mut: true,
                            span: sp,
                        });
                        stmts.push(Stmt::Let {
                            name: end_name.clone(),
                            ty: Some(named_ty("Int")),
                            value: le,
                            is_mut: false,
                            span: sp,
                        });
                        let mut loop_stmts = Vec::new();
                        if let ForBinding::Ident(v) = binding {
                            if v != "_" {
                                body_vars.insert(v.clone(), named_ty("Int"));
                                loop_stmts.push(Stmt::Let {
                                    name: v.clone(),
                                    ty: Some(named_ty("Int")),
                                    value: Expr {
                                        kind: ExprKind::Ident(idx_name.clone()),
                                        span: sp,
                                    },
                                    is_mut: false,
                                    span: sp,
                                });
                            }
                        }
                        let step_val_expr = if let Some(sn) = step_name {
                            Expr {
                                kind: ExprKind::Ident(sn),
                                span: sp,
                            }
                        } else {
                            Expr {
                                kind: ExprKind::Int(1),
                                span: sp,
                            }
                        };
                        loop_stmts.push(Stmt::Assign {
                            target: Expr {
                                kind: ExprKind::Ident(idx_name.clone()),
                                span: sp,
                            },
                            op: AssignOp::AddSet,
                            value: step_val_expr,
                            span: sp,
                        });
                        let lb = self.lower_block(body, &mut body_vars, ret_ty);
                        loop_stmts.extend(lb.stmts);
                        if let Some(t) = lb.tail {
                            loop_stmts.push(Stmt::Expr {
                                expr: *t,
                                is_discard: false,
                                span: sp,
                            });
                        }
                        stmts.push(Stmt::While {
                            label: label.clone(),
                            cond: Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Lt,
                                    left: Box::new(Expr {
                                        kind: ExprKind::Ident(idx_name),
                                        span: sp,
                                    }),
                                    right: Box::new(Expr {
                                        kind: ExprKind::Ident(end_name),
                                        span: sp,
                                    }),
                                },
                                span: sp,
                            },
                            invariants: vec![],
                            decreases: None,
                            body: Block {
                                stmts: loop_stmts,
                                tail: None,
                                span: body.span,
                            },
                            span: sp,
                        });
                    } else {
                        let li = self.lower_expr(iter, var_types, ret_ty, None);
                        let iter_ty = self.resolve_alias(&self.infer_expr_ty(&li, var_types));
                        match &iter_ty {
                            // Case 2: Runtime `Range[Int]` value (represented as 2-tuple `(start, end)`)
                            TypeExpr::Named { name, .. } if name == "Range" => {
                                let src_name = format!("__for_rng_{}", id);
                                stmts.push(Stmt::Let {
                                    name: src_name.clone(),
                                    ty: Some(TypeExpr::Tuple(vec![named_ty("Int"), named_ty("Int")], sp)),
                                    value: li,
                                    is_mut: false,
                                    span: sp,
                                });
                                stmts.push(Stmt::Let {
                                    name: end_name.clone(),
                                    ty: Some(named_ty("Int")),
                                    value: Expr {
                                        kind: ExprKind::TupleIndex {
                                            target: Box::new(Expr {
                                                kind: ExprKind::Ident(src_name.clone()),
                                                span: sp,
                                            }),
                                            index: 1,
                                        },
                                        span: sp,
                                    },
                                    is_mut: false,
                                    span: sp,
                                });
                                stmts.push(Stmt::Let {
                                    name: idx_name.clone(),
                                    ty: Some(named_ty("Int")),
                                    value: Expr {
                                        kind: ExprKind::TupleIndex {
                                            target: Box::new(Expr {
                                                kind: ExprKind::Ident(src_name),
                                                span: sp,
                                            }),
                                            index: 0,
                                        },
                                        span: sp,
                                    },
                                    is_mut: true,
                                    span: sp,
                                });
                                let mut loop_stmts = Vec::new();
                                if let ForBinding::Ident(v) = binding {
                                    if v != "_" {
                                        body_vars.insert(v.clone(), named_ty("Int"));
                                        loop_stmts.push(Stmt::Let {
                                            name: v.clone(),
                                            ty: Some(named_ty("Int")),
                                            value: Expr {
                                                kind: ExprKind::Ident(idx_name.clone()),
                                                span: sp,
                                            },
                                            is_mut: false,
                                            span: sp,
                                        });
                                    }
                                }
                                loop_stmts.push(Stmt::Assign {
                                    target: Expr {
                                        kind: ExprKind::Ident(idx_name.clone()),
                                        span: sp,
                                    },
                                    op: AssignOp::AddSet,
                                    value: Expr {
                                        kind: ExprKind::Int(1),
                                        span: sp,
                                    },
                                    span: sp,
                                });
                                let lb = self.lower_block(body, &mut body_vars, ret_ty);
                                loop_stmts.extend(lb.stmts);
                                if let Some(t) = lb.tail {
                                    loop_stmts.push(Stmt::Expr {
                                        expr: *t,
                                        is_discard: false,
                                        span: sp,
                                    });
                                }
                                stmts.push(Stmt::While {
                                    label: label.clone(),
                                    cond: Expr {
                                        kind: ExprKind::Binary {
                                            op: BinOp::Lt,
                                            left: Box::new(Expr {
                                                kind: ExprKind::Ident(idx_name),
                                                span: sp,
                                            }),
                                            right: Box::new(Expr {
                                                kind: ExprKind::Ident(end_name),
                                                span: sp,
                                            }),
                                        },
                                        span: sp,
                                    },
                                    invariants: vec![],
                                    decreases: None,
                                    body: Block {
                                        stmts: loop_stmts,
                                        tail: None,
                                        span: body.span,
                                    },
                                    span: sp,
                                });
                            }
                            // Case 3: `Map[K, V]` (dense SoA `keys` & `vals` lists!)
                            TypeExpr::Named { name, args, .. } if name == "Map" => {
                                let k_ty = args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                                let v_ty = args.get(1).cloned().unwrap_or_else(|| named_ty("Any"));
                                let map_name = format!("__for_map_{}", id);
                                let keys_name = format!("__for_keys_{}", id);
                                let vals_name = format!("__for_vals_{}", id);
                                stmts.push(Stmt::Let {
                                    name: map_name.clone(),
                                    ty: Some(iter_ty.clone()),
                                    value: li,
                                    is_mut: false,
                                    span: sp,
                                });
                                stmts.push(Stmt::Let {
                                    name: keys_name.clone(),
                                    ty: Some(generic_ty("List", vec![k_ty.clone()])),
                                    value: Expr {
                                        kind: ExprKind::Field {
                                            target: Box::new(Expr {
                                                kind: ExprKind::Ident(map_name.clone()),
                                                span: sp,
                                            }),
                                            field: "keys".into(),
                                        },
                                        span: sp,
                                    },
                                    is_mut: false,
                                    span: sp,
                                });
                                let need_vals = matches!(binding, ForBinding::Tuple(ns) if ns.get(1).is_some_and(|v| v != "_"));
                                if need_vals {
                                    stmts.push(Stmt::Let {
                                        name: vals_name.clone(),
                                        ty: Some(generic_ty("List", vec![v_ty.clone()])),
                                        value: Expr {
                                            kind: ExprKind::Field {
                                                target: Box::new(Expr {
                                                    kind: ExprKind::Ident(map_name),
                                                    span: sp,
                                                }),
                                                field: "vals".into(),
                                            },
                                            span: sp,
                                        },
                                        is_mut: false,
                                        span: sp,
                                    });
                                }
                                stmts.push(Stmt::Let {
                                    name: end_name.clone(),
                                    ty: Some(named_ty("Int")),
                                    value: Expr {
                                        kind: ExprKind::Call {
                                            callee: Box::new(Expr {
                                                kind: ExprKind::Ident("len".into()),
                                                span: sp,
                                            }),
                                            args: vec![CallArg {
                                                name: None,
                                                value: Expr {
                                                    kind: ExprKind::Ident(keys_name.clone()),
                                                    span: sp,
                                                },
                                            }],
                                        },
                                        span: sp,
                                    },
                                    is_mut: false,
                                    span: sp,
                                });
                                stmts.push(Stmt::Let {
                                    name: idx_name.clone(),
                                    ty: Some(named_ty("Int")),
                                    value: Expr {
                                        kind: ExprKind::Int(0),
                                        span: sp,
                                    },
                                    is_mut: true,
                                    span: sp,
                                });
                                let mut loop_stmts = Vec::new();
                                match binding {
                                    ForBinding::Ident(k) => {
                                        if k != "_" {
                                            body_vars.insert(k.clone(), k_ty.clone());
                                            loop_stmts.push(Stmt::Let {
                                                name: k.clone(),
                                                ty: Some(k_ty),
                                                value: Expr {
                                                    kind: ExprKind::Index {
                                                        target: Box::new(Expr {
                                                            kind: ExprKind::Ident(keys_name),
                                                            span: sp,
                                                        }),
                                                        index: Box::new(Expr {
                                                            kind: ExprKind::Ident(idx_name.clone()),
                                                            span: sp,
                                                        }),
                                                    },
                                                    span: sp,
                                                },
                                                is_mut: false,
                                                span: sp,
                                            });
                                        }
                                    }
                                    ForBinding::Tuple(ns) => {
                                        if let Some(k) = ns.first() {
                                            if k != "_" {
                                                body_vars.insert(k.clone(), k_ty.clone());
                                                loop_stmts.push(Stmt::Let {
                                                    name: k.clone(),
                                                    ty: Some(k_ty),
                                                    value: Expr {
                                                        kind: ExprKind::Index {
                                                            target: Box::new(Expr {
                                                                kind: ExprKind::Ident(keys_name),
                                                                span: sp,
                                                            }),
                                                            index: Box::new(Expr {
                                                                kind: ExprKind::Ident(idx_name.clone()),
                                                                span: sp,
                                                            }),
                                                        },
                                                        span: sp,
                                                    },
                                                    is_mut: false,
                                                    span: sp,
                                                });
                                            }
                                        }
                                        if let Some(v) = ns.get(1) {
                                            if v != "_" {
                                                body_vars.insert(v.clone(), v_ty.clone());
                                                loop_stmts.push(Stmt::Let {
                                                    name: v.clone(),
                                                    ty: Some(v_ty),
                                                    value: Expr {
                                                        kind: ExprKind::Index {
                                                            target: Box::new(Expr {
                                                                kind: ExprKind::Ident(vals_name),
                                                                span: sp,
                                                            }),
                                                            index: Box::new(Expr {
                                                                kind: ExprKind::Ident(idx_name.clone()),
                                                                span: sp,
                                                            }),
                                                        },
                                                        span: sp,
                                                    },
                                                    is_mut: false,
                                                    span: sp,
                                                });
                                            }
                                        }
                                    }
                                }
                                loop_stmts.push(Stmt::Assign {
                                    target: Expr {
                                        kind: ExprKind::Ident(idx_name.clone()),
                                        span: sp,
                                    },
                                    op: AssignOp::AddSet,
                                    value: Expr {
                                        kind: ExprKind::Int(1),
                                        span: sp,
                                    },
                                    span: sp,
                                });
                                let lb = self.lower_block(body, &mut body_vars, ret_ty);
                                loop_stmts.extend(lb.stmts);
                                if let Some(t) = lb.tail {
                                    loop_stmts.push(Stmt::Expr {
                                        expr: *t,
                                        is_discard: false,
                                        span: sp,
                                    });
                                }
                                stmts.push(Stmt::While {
                                    label: label.clone(),
                                    cond: Expr {
                                        kind: ExprKind::Binary {
                                            op: BinOp::Lt,
                                            left: Box::new(Expr {
                                                kind: ExprKind::Ident(idx_name),
                                                span: sp,
                                            }),
                                            right: Box::new(Expr {
                                                kind: ExprKind::Ident(end_name),
                                                span: sp,
                                            }),
                                        },
                                        span: sp,
                                    },
                                    invariants: vec![],
                                    decreases: None,
                                    body: Block {
                                        stmts: loop_stmts,
                                        tail: None,
                                        span: body.span,
                                    },
                                    span: sp,
                                });
                            }
                            // Case 3.5: General `Iterator` protocol (`.next(inout self) -> Option[Item]`)
                            other if self.resolve_for_iterator_elem_ty(other).is_some() => {
                                let elem_ty = self
                                    .resolve_for_iterator_elem_ty(other)
                                    .unwrap_or_else(|| named_ty("Any"));
                                let it_name = format!("__for_it_{}", id);
                                let opt_name = format!("__for_opt_{}", id);
                                let item_name = format!("__for_item_{}", id);
                                stmts.push(Stmt::Let {
                                    name: it_name.clone(),
                                    ty: Some(iter_ty.clone()),
                                    value: li,
                                    is_mut: true,
                                    span: sp,
                                });
                                let mut loop_vars = var_types.clone();
                                loop_vars.insert(it_name.clone(), iter_ty.clone());
                                let next_call_ast = Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Field {
                                                target: Box::new(Expr {
                                                    kind: ExprKind::Ident(it_name),
                                                    span: sp,
                                                }),
                                                field: "next".into(),
                                            },
                                            span: sp,
                                        }),
                                        args: Vec::new(),
                                    },
                                    span: sp,
                                };
                                let lowered_next =
                                    self.lower_expr(&next_call_ast, &loop_vars, ret_ty, None);
                                let opt_ty = generic_ty("Option", vec![elem_ty.clone()]);
                                let mut some_stmts = Vec::new();
                                match binding {
                                    ForBinding::Ident(v) => {
                                        if v != "_" {
                                            body_vars.insert(v.clone(), elem_ty.clone());
                                            some_stmts.push(Stmt::Let {
                                                name: v.clone(),
                                                ty: Some(elem_ty.clone()),
                                                value: Expr {
                                                    kind: ExprKind::Ident(item_name.clone()),
                                                    span: sp,
                                                },
                                                is_mut: false,
                                                span: sp,
                                            });
                                        }
                                    }
                                    ForBinding::Tuple(names) => {
                                        let elems = match self.resolve_alias(&elem_ty) {
                                            TypeExpr::Tuple(es, _) => es,
                                            _ => vec![named_ty("Any"); names.len()],
                                        };
                                        for (k, n) in names.iter().enumerate() {
                                            if n != "_" {
                                                let et = elems
                                                    .get(k)
                                                    .cloned()
                                                    .unwrap_or_else(|| named_ty("Any"));
                                                body_vars.insert(n.clone(), et.clone());
                                                some_stmts.push(Stmt::Let {
                                                    name: n.clone(),
                                                    ty: Some(et),
                                                    value: Expr {
                                                        kind: ExprKind::TupleIndex {
                                                            target: Box::new(Expr {
                                                                kind: ExprKind::Ident(item_name.clone()),
                                                                span: sp,
                                                            }),
                                                            index: k,
                                                        },
                                                        span: sp,
                                                    },
                                                    is_mut: false,
                                                    span: sp,
                                                });
                                            }
                                        }
                                    }
                                }
                                let lb = self.lower_block(body, &mut body_vars, ret_ty);
                                some_stmts.extend(lb.stmts);
                                if let Some(t) = lb.tail {
                                    some_stmts.push(Stmt::Expr {
                                        expr: *t,
                                        is_discard: false,
                                        span: sp,
                                    });
                                }
                                let loop_stmts = vec![
                                    Stmt::Let {
                                        name: opt_name.clone(),
                                        ty: Some(opt_ty),
                                        value: lowered_next,
                                        is_mut: false,
                                        span: sp,
                                    },
                                    Stmt::Expr {
                                        expr: Expr {
                                            kind: ExprKind::Match {
                                                scrutinee: Box::new(Expr {
                                                    kind: ExprKind::Ident(opt_name),
                                                    span: sp,
                                                }),
                                                arms: vec![
                                                    MatchArm {
                                                        patterns: vec![Pattern::Variant {
                                                            name: "Some".into(),
                                                            binding: Some(item_name),
                                                            span: sp,
                                                        }],
                                                        guard: None,
                                                        body: Expr {
                                                            kind: ExprKind::Block(Block {
                                                                stmts: some_stmts,
                                                                tail: None,
                                                                span: body.span,
                                                            }),
                                                            span: body.span,
                                                        },
                                                        span: body.span,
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
                                                                stmts: vec![Stmt::Break { label: None, value: None, span: sp }],
                                                                tail: None,
                                                                span: sp,
                                                            }),
                                                            span: sp,
                                                        },
                                                        span: sp,
                                                    },
                                                ],
                                            },
                                            span: sp,
                                        },
                                        is_discard: false,
                                        span: sp,
                                    },
                                ];
                                stmts.push(Stmt::While {
                                    label: label.clone(),
                                    cond: Expr {
                                        kind: ExprKind::Bool(true),
                                        span: sp,
                                    },
                                    invariants: vec![],
                                    decreases: None,
                                    body: Block {
                                        stmts: loop_stmts,
                                        tail: None,
                                        span: body.span,
                                    },
                                    span: sp,
                                });
                            }
                            // Case 4: `Array[T, N]` or `List[T]` (default iterable)
                            _ => {
                                let (elem_ty, fixed_len) = match &iter_ty {
                                    TypeExpr::Array { elem, len, .. } => ((**elem).clone(), Some(*len)),
                                    TypeExpr::Named { name, args, .. } if name == "List" => (
                                        args.first().cloned().unwrap_or_else(|| named_ty("Any")),
                                        None,
                                    ),
                                    _ => (named_ty("Any"), None),
                                };
                                let src_name = format!("__for_src_{}", id);
                                stmts.push(Stmt::Let {
                                    name: src_name.clone(),
                                    ty: Some(iter_ty.clone()),
                                    value: li,
                                    is_mut: false,
                                    span: sp,
                                });
                                let end_expr = if let Some(n) = fixed_len {
                                    Expr {
                                        kind: ExprKind::Int(n as i64),
                                        span: sp,
                                    }
                                } else {
                                    Expr {
                                        kind: ExprKind::Call {
                                            callee: Box::new(Expr {
                                                kind: ExprKind::Ident("len".into()),
                                                span: sp,
                                            }),
                                            args: vec![CallArg {
                                                name: None,
                                                value: Expr {
                                                    kind: ExprKind::Ident(src_name.clone()),
                                                    span: sp,
                                                },
                                            }],
                                        },
                                        span: sp,
                                    }
                                };
                                stmts.push(Stmt::Let {
                                    name: end_name.clone(),
                                    ty: Some(named_ty("Int")),
                                    value: end_expr,
                                    is_mut: false,
                                    span: sp,
                                });
                                stmts.push(Stmt::Let {
                                    name: idx_name.clone(),
                                    ty: Some(named_ty("Int")),
                                    value: Expr {
                                        kind: ExprKind::Int(0),
                                        span: sp,
                                    },
                                    is_mut: true,
                                    span: sp,
                                });
                                let mut loop_stmts = Vec::new();
                                let idx_expr = Expr {
                                    kind: ExprKind::Index {
                                        target: Box::new(Expr {
                                            kind: ExprKind::Ident(src_name),
                                            span: sp,
                                        }),
                                        index: Box::new(Expr {
                                            kind: ExprKind::Ident(idx_name.clone()),
                                            span: sp,
                                        }),
                                    },
                                    span: sp,
                                };
                                match binding {
                                    ForBinding::Ident(v) => {
                                        if v != "_" {
                                            body_vars.insert(v.clone(), elem_ty.clone());
                                            loop_stmts.push(Stmt::Let {
                                                name: v.clone(),
                                                ty: Some(elem_ty),
                                                value: idx_expr,
                                                is_mut: false,
                                                span: sp,
                                            });
                                        }
                                    }
                                    ForBinding::Tuple(ns) => {
                                        let tup_name = format!("__for_tup_{}", id);
                                        loop_stmts.push(Stmt::Let {
                                            name: tup_name.clone(),
                                            ty: Some(elem_ty.clone()),
                                            value: idx_expr,
                                            is_mut: false,
                                            span: sp,
                                        });
                                        let tup_elems = match self.resolve_alias(&elem_ty) {
                                            TypeExpr::Tuple(es, _) => es,
                                            _ => Vec::new(),
                                        };
                                        for (ti, tn) in ns.iter().enumerate() {
                                            if tn != "_" {
                                                let tty = tup_elems
                                                    .get(ti)
                                                    .cloned()
                                                    .unwrap_or_else(|| named_ty("Any"));
                                                body_vars.insert(tn.clone(), tty.clone());
                                                loop_stmts.push(Stmt::Let {
                                                    name: tn.clone(),
                                                    ty: Some(tty),
                                                    value: Expr {
                                                        kind: ExprKind::TupleIndex {
                                                            target: Box::new(Expr {
                                                                kind: ExprKind::Ident(tup_name.clone()),
                                                                span: sp,
                                                            }),
                                                            index: ti,
                                                        },
                                                        span: sp,
                                                    },
                                                    is_mut: false,
                                                    span: sp,
                                                });
                                            }
                                        }
                                    }
                                }
                                loop_stmts.push(Stmt::Assign {
                                    target: Expr {
                                        kind: ExprKind::Ident(idx_name.clone()),
                                        span: sp,
                                    },
                                    op: AssignOp::AddSet,
                                    value: Expr {
                                        kind: ExprKind::Int(1),
                                        span: sp,
                                    },
                                    span: sp,
                                });
                                let lb = self.lower_block(body, &mut body_vars, ret_ty);
                                loop_stmts.extend(lb.stmts);
                                if let Some(t) = lb.tail {
                                    loop_stmts.push(Stmt::Expr {
                                        expr: *t,
                                        is_discard: false,
                                        span: sp,
                                    });
                                }
                                stmts.push(Stmt::While {
                                    label: label.clone(),
                                    cond: Expr {
                                        kind: ExprKind::Binary {
                                            op: BinOp::Lt,
                                            left: Box::new(Expr {
                                                kind: ExprKind::Ident(idx_name),
                                                span: sp,
                                            }),
                                            right: Box::new(Expr {
                                                kind: ExprKind::Ident(end_name),
                                                span: sp,
                                            }),
                                        },
                                        span: sp,
                                    },
                                    invariants: vec![],
                                    decreases: None,
                                    body: Block {
                                        stmts: loop_stmts,
                                        tail: None,
                                        span: body.span,
                                    },
                                    span: sp,
                                });
                            }
                        }
                    }
                }
                Stmt::Break { label, value, span } => {
                    let lv = value.as_deref().map(|e| Box::new(self.lower_expr(e, var_types, ret_ty, None)));
                    if let Some(top) = self.defer_stack.last() {
                        for db in top.iter().rev() {
                            stmts.push(Stmt::Expr {
                                expr: Expr {
                                    kind: ExprKind::Block(db.clone()),
                                    span: db.span,
                                },
                                is_discard: false,
                                span: db.span,
                            });
                        }
                    }
                    stmts.push(Stmt::Break { label: label.clone(), value: lv, span: *span });
                }
                Stmt::Continue { label, span } => {
                    if let Some(top) = self.defer_stack.last() {
                        for db in top.iter().rev() {
                            stmts.push(Stmt::Expr {
                                expr: Expr {
                                    kind: ExprKind::Block(db.clone()),
                                    span: db.span,
                                },
                                is_discard: false,
                                span: db.span,
                            });
                        }
                    }
                    stmts.push(Stmt::Continue { label: label.clone(), span: *span });
                }
                Stmt::Expr {
                    expr,
                    is_discard,
                    span,
                } => {
                    if self.is_ghost_call_expr(expr) {
                        continue;
                    }
                    stmts.push(Stmt::Expr {
                        expr: self.lower_expr(expr, var_types, ret_ty, None),
                        is_discard: *is_discard,
                        span: *span,
                    });
                }
            }
        }
        let scope_defers = self.defer_stack.pop().unwrap_or_default();
        let tail = if scope_defers.is_empty() {
            blk.tail.as_ref().map(|t| {
                let lt = self.lower_expr(t, var_types, ret_ty, ret_ty);
                let boxed = if let Some(rt) = ret_ty {
                    let aty = self.infer_expr_ty(&lt, var_types);
                    self.maybe_box_dyn(lt, rt, &aty)
                } else {
                    lt
                };
                Box::new(boxed)
            })
        } else if let Some(t) = blk.tail.as_ref() {
            let lt = self.lower_expr(t, var_types, ret_ty, ret_ty);
            let boxed = if let Some(rt) = ret_ty {
                let aty = self.infer_expr_ty(&lt, var_types);
                self.maybe_box_dyn(lt, rt, &aty)
            } else {
                lt
            };
            let tid = self.fresh_id();
            let tname = format!("__defer_tail_{}", tid);
            let tty = ret_ty
                .cloned()
                .unwrap_or_else(|| self.infer_expr_ty(&boxed, var_types));
            stmts.push(Stmt::Let {
                name: tname.clone(),
                ty: Some(tty),
                value: boxed,
                is_mut: false,
                span: t.span,
            });
            for db in scope_defers.iter().rev() {
                stmts.push(Stmt::Expr {
                    expr: Expr {
                        kind: ExprKind::Block(db.clone()),
                        span: db.span,
                    },
                    is_discard: false,
                    span: db.span,
                });
            }
            Some(Box::new(Expr {
                kind: ExprKind::Ident(tname),
                span: t.span,
            }))
        } else {
            for db in scope_defers.iter().rev() {
                stmts.push(Stmt::Expr {
                    expr: Expr {
                        kind: ExprKind::Block(db.clone()),
                        span: db.span,
                    },
                    is_discard: false,
                    span: db.span,
                });
            }
            None
        };
        *var_types = saved;
        self.boxed_cells = saved_cells;
        self.erased_ghost_locals = saved_ghost_locals;
        Block {
            stmts,
            tail,
            span: blk.span,
        }
    }

    pub(super) fn lower_lambda(
        &mut self,
        params: &[LambdaParam],
        ret_ty_ann: Option<&TypeExpr>,
        body: &Expr,
        var_types: &BTreeMap<String, TypeExpr>,
        expected_ty: Option<&TypeExpr>,
        sp: Span,
    ) -> Expr {
        let (exp_params, exp_ret): (Vec<TypeExpr>, Option<TypeExpr>) =
            match expected_ty.map(|t| self.resolve_alias(t)) {
                Some(TypeExpr::Fn { params: ep, ret: er, .. }) => (ep, er.map(|r| *r)),
                _ => (Vec::new(), None),
            };

        // 1. Resolve concrete parameter types for the lambda
        let mut resolved_params: Vec<ParamDecl> = Vec::with_capacity(params.len());
        let mut bound = BTreeSet::new();
        for (i, p) in params.iter().enumerate() {
            let pty = p
                .ty
                .clone()
                .or_else(|| exp_params.get(i).cloned())
                .unwrap_or_else(|| named_ty("Int"));
            if p.name != "_" {
                bound.insert(p.name.clone());
            }
            resolved_params.push(ParamDecl {
                name: p.name.clone(),
                ty: pty,
                is_inout: false,
                is_comptime: false,
                is_variadic: false,
                predicate: None,
                default: None,
                span: p.span,
            });
        }

        // 2. Collect free variables from body that exist in enclosing `var_types`
        let mut free_names = BTreeSet::new();
        collect_free_vars_expr(body, &bound, &mut free_names);
        let captures: Vec<(String, TypeExpr)> = free_names
            .into_iter()
            .filter_map(|n| var_types.get(&n).map(|t| (n, t.clone())))
            .collect();

        // 3. Build lambda's inner `var_types` = captures + resolved params
        let mut lam_vars: BTreeMap<String, TypeExpr> = BTreeMap::new();
        for (cn, ct) in &captures {
            lam_vars.insert(cn.clone(), ct.clone());
        }
        for rp in &resolved_params {
            if rp.name != "_" {
                lam_vars.insert(rp.name.clone(), rp.ty.clone());
            }
        }

        let target_ret = ret_ty_ann.cloned().or(exp_ret);

        let saved_cells = self.boxed_cells.clone();
        for rp in &resolved_params {
            self.boxed_cells.remove(&rp.name);
        }

        // 4. Lower lambda body in its own environment
        let mut fn_stmts: Vec<Stmt> = Vec::new();
        let mut rc_mask: i64 = 0;
        for (k, (cn, ct)) in captures.iter().enumerate() {
            if self.type_is_rc(ct) && k < 63 {
                rc_mask |= 1i64 << (k + 1);
            }
            fn_stmts.push(Stmt::Let {
                name: cn.clone(),
                ty: Some(ct.clone()),
                value: Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr {
                            kind: ExprKind::Ident("__closure_get".into()),
                            span: sp,
                        }),
                        args: vec![
                            CallArg {
                                name: None,
                                value: Expr {
                                    kind: ExprKind::Ident("__env".into()),
                                    span: sp,
                                },
                            },
                            CallArg {
                                name: None,
                                value: Expr {
                                    kind: ExprKind::Int((k + 1) as i64),
                                    span: sp,
                                },
                            },
                        ],
                    },
                    span: sp,
                },
                is_mut: false,
                span: sp,
            });
        }

        let (lowered_body_tail, inferred_ret) = if let ExprKind::Block(blk) = &body.kind {
            let mut bvars = lam_vars.clone();
            let lb = self.lower_block(blk, &mut bvars, target_ret.as_ref());
            let mut ivars = lam_vars.clone();
            let ret_t = if let Some(rt) = ret_ty_ann {
                Some(rt.clone())
            } else if lb.tail.is_none() {
                None
            } else {
                let it = self.infer_block_ty(&lb, &mut ivars);
                if it.display_name() == "Any" {
                    target_ret.clone()
                } else {
                    Some(it)
                }
            };
            fn_stmts.extend(lb.stmts);
            (lb.tail, ret_t)
        } else {
            let lb = self.lower_expr(body, &lam_vars, target_ret.as_ref(), target_ret.as_ref());
            let ret_t = if let Some(rt) = ret_ty_ann {
                Some(rt.clone())
            } else {
                let it = self.infer_expr_ty(&lb, &lam_vars);
                if it.display_name() == "Any" {
                    target_ret.clone()
                } else {
                    Some(it)
                }
            };
            (Some(Box::new(lb)), ret_t)
        };

        self.boxed_cells = saved_cells;

        // 5. Synthesize top-level `__closure__N(__env Int, params...) -> ret_ty`
        let cid = self.fresh_closure_id();
        let cname = format!("__closure__{}", cid);
        let mut full_params = Vec::with_capacity(resolved_params.len() + 1);
        full_params.push(ParamDecl {
            name: "__env".into(),
            ty: named_ty("Int"),
            is_inout: false,
            is_comptime: false,
            is_variadic: false,
            predicate: None,
            default: None,
            span: sp,
        });
        full_params.extend(resolved_params);

        let closure_fn = FnDecl {
            attrs: vec![],
            is_pub: false,
            is_pub_pkg: false,
            is_pure: false,
            is_async: false,
            is_test: false,
            is_unsafe: false,
            is_comptime: false,
            is_ghost: false,
            name: cname.clone(),
            type_params: vec![],
            type_param_bounds: BTreeMap::new(),
            type_param_where: BTreeMap::new(),
            params: full_params,
            ret_ty: inferred_ret,
            effects: vec![],
            requires: vec![],
            ensures: vec![],
            body: Block {
                stmts: fn_stmts,
                tail: lowered_body_tail,
                span: sp,
            },
            span: sp,
        };
        self.fn_sigs.insert(cname.clone(), closure_fn.clone());
        self.lifted_closures.push(closure_fn);

        // 6. Emit `__make_closure("__closure__N", rc_mask, cap_0, cap_1, ...)`
        let mut make_args = Vec::with_capacity(2 + captures.len());
        make_args.push(CallArg {
            name: None,
            value: Expr {
                kind: ExprKind::Str(cname),
                span: sp,
            },
        });
        make_args.push(CallArg {
            name: None,
            value: Expr {
                kind: ExprKind::Int(rc_mask),
                span: sp,
            },
        });
        for (cn, _) in captures {
            make_args.push(CallArg {
                name: None,
                value: Expr {
                    kind: ExprKind::Ident(cn),
                    span: sp,
                },
            });
        }
        Expr {
            kind: ExprKind::Call {
                callee: Box::new(Expr {
                    kind: ExprKind::Ident("__make_closure".into()),
                    span: sp,
                }),
                args: make_args,
            },
            span: sp,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_args_for_params(
        &mut self,
        params: &[ParamDecl],
        args: &[CallArg],
        type_params: &[String],
        subst: &mut BTreeMap<String, TypeExpr>,
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        sp: Span,
    ) -> Vec<CallArg> {
        let canonical: Vec<(CallArg, bool)> = match resolve_call_args(params, args, sp) {
            Ok(res) => res.into_iter().map(|r| (r.arg, r.is_default)).collect(),
            Err(_) => args
                .iter()
                .map(|a| (CallArg { name: None, value: a.value.clone() }, false))
                .collect(),
        };
        let empty_vars: BTreeMap<String, TypeExpr> = BTreeMap::new();
        let mut out: Vec<Option<CallArg>> = vec![None; canonical.len()];
        // Pass 1: lower non-lambda arguments and unify generic type parameters
        for (i, (a, is_default)) in canonical.iter().enumerate() {
            if !matches!(a.value.kind, ExprKind::Lambda { .. }) {
                let exp = params.get(i).map(|p| subst_type(&p.effective_type(), subst));
                let scope_vars = if *is_default { &empty_vars } else { var_types };
                let lv = self.lower_expr(&a.value, scope_vars, ret_ty, exp.as_ref());
                if !type_params.is_empty() {
                    if let Some(p) = params.get(i) {
                        let aty = self.infer_expr_ty(&lv, scope_vars);
                        let p_eff = p.effective_type();
                        self.unify_type_params(&p_eff, &aty, type_params, subst);
                    }
                }
                out[i] = Some(CallArg {
                    name: None,
                    value: lv,
                });
            }
        }
        // Pass 2: lower lambda arguments with substituted expected `TypeExpr::Fn`
        for (i, (a, is_default)) in canonical.iter().enumerate() {
            if matches!(a.value.kind, ExprKind::Lambda { .. }) {
                let exp = params.get(i).map(|p| subst_type(&p.effective_type(), subst));
                let scope_vars = if *is_default { &empty_vars } else { var_types };
                let lv = self.lower_expr(&a.value, scope_vars, ret_ty, exp.as_ref());
                if !type_params.is_empty() {
                    if let Some(p) = params.get(i) {
                        let aty = self.infer_expr_ty(&lv, scope_vars);
                        let p_eff = p.effective_type();
                        self.unify_type_params(&p_eff, &aty, type_params, subst);
                    }
                }
                out[i] = Some(CallArg {
                    name: None,
                    value: lv,
                });
            }
        }
        out.into_iter().map(|x| x.unwrap()).collect()
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_callable_object_call(
        &mut self,
        orig_target: &Expr,
        lowered_target: Expr,
        recv_ty: &TypeExpr,
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        expected_ty: Option<&TypeExpr>,
        callee_span: Span,
        sp: Span,
    ) -> Option<Expr> {
        let recv_base = self.resolve_alias(recv_ty);
        let TypeExpr::Named { name, args: rargs, .. } = &recv_base else {
            return None;
        };
        let lookup_name = if let TypeExpr::Named { name: orig, .. } = recv_ty {
            if self.has_concrete_method(orig, "call") {
                orig.clone()
            } else {
                name.clone()
            }
        } else {
            name.clone()
        };
        let mname =
            self.resolve_concrete_method(&lookup_name, "call", true, &[], args, var_types)?;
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
                let explicit_params: Vec<ParamDecl> = tmpl.params.iter().skip(1).cloned().collect();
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
        let cell_target_var = match &orig_target.kind {
            ExprKind::Ident(s) if self.boxed_cells.contains_key(s) => {
                let is_inout_self = self
                    .fn_sigs
                    .get(&final_fn)
                    .and_then(|s| s.params.first())
                    .is_some_and(|p| p.is_inout);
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
                },
            });
            call_args.extend(lowered_args);
            self.box_call_args(&final_fn, &mut call_args, var_types);
            let mcall = Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Ident(final_fn.clone()),
                        span: callee_span,
                    }),
                    args: call_args,
                },
                span: sp,
            };
            let m_ret = self.fn_sigs.get(&final_fn).and_then(|s| s.ret_ty.clone());
            let set_stmt = Stmt::Expr {
                expr: Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr {
                            kind: ExprKind::Ident("__cell_set".into()),
                            span: sp,
                        }),
                        args: vec![
                            CallArg {
                                name: None,
                                value: Expr {
                                    kind: ExprKind::Ident(cell_var),
                                    span: sp,
                                },
                            },
                            CallArg {
                                name: None,
                                value: Expr {
                                    kind: ExprKind::Ident(ctmp.clone()),
                                    span: sp,
                                },
                            },
                        ],
                    },
                    span: sp,
                },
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
                }))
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
            });
        }
        let mut full_args = Vec::with_capacity(lowered_args.len() + 1);
        full_args.push(CallArg {
            name: None,
            value: lowered_target,
        });
        full_args.extend(lowered_args);
        self.box_call_args(&final_fn, &mut full_args, var_types);
        Some(Expr {
            kind: ExprKind::Call {
                callee: Box::new(Expr {
                    kind: ExprKind::Ident(final_fn),
                    span: callee_span,
                }),
                args: full_args,
            },
            span: sp,
        })
    }

    pub(super) fn lower_args_two_pass(
        &mut self,
        args: &[CallArg],
        param_tys: &[TypeExpr],
        type_params: &[String],
        subst: &mut BTreeMap<String, TypeExpr>,
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
    ) -> Vec<CallArg> {
        let mut out: Vec<Option<CallArg>> = vec![None; args.len()];
        // Pass 1: lower non-lambda arguments and unify generic type parameters
        for (i, a) in args.iter().enumerate() {
            if !matches!(a.value.kind, ExprKind::Lambda { .. }) {
                let exp = param_tys.get(i).map(|pt| subst_type(pt, subst));
                let lv = self.lower_expr(&a.value, var_types, ret_ty, exp.as_ref());
                if !type_params.is_empty() {
                    if let Some(pt) = param_tys.get(i) {
                        let aty = self.infer_expr_ty(&lv, var_types);
                        self.unify_type_params(pt, &aty, type_params, subst);
                    }
                }
                out[i] = Some(CallArg {
                    name: a.name.clone(),
                    value: lv,
                });
            }
        }
        // Pass 2: lower lambda arguments with substituted expected `TypeExpr::Fn` and unify return type params (e.g. `U` in `map[U]`)!
        for (i, a) in args.iter().enumerate() {
            if matches!(a.value.kind, ExprKind::Lambda { .. }) {
                let exp = param_tys.get(i).map(|pt| subst_type(pt, subst));
                let lv = self.lower_expr(&a.value, var_types, ret_ty, exp.as_ref());
                if !type_params.is_empty() {
                    if let Some(pt) = param_tys.get(i) {
                        let aty = self.infer_expr_ty(&lv, var_types);
                        self.unify_type_params(pt, &aty, type_params, subst);
                    }
                }
                out[i] = Some(CallArg {
                    name: a.name.clone(),
                    value: lv,
                });
            }
        }
        out.into_iter().map(|x| x.unwrap()).collect()
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn lower_bytes_index_assign(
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
            let bi_ident = Expr { kind: ExprKind::Ident(bi_name), span };
            let cur_byte = Expr {
                kind: ExprKind::Cast {
                    expr: Box::new(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr { kind: ExprKind::Ident("bytes_get".into()), span }),
                            args: vec![
                                CallArg { name: None, value: lb.clone() },
                                CallArg { name: None, value: bi_ident.clone() },
                            ],
                        },
                        span,
                    }),
                    ty: named_ty("Int"),
                },
                span,
            };
            let rhs_int = Expr {
                kind: ExprKind::Cast {
                    expr: Box::new(lv),
                    ty: named_ty("Int"),
                },
                span,
            };
            (
                bi_ident,
                Expr {
                    kind: ExprKind::Binary {
                        op: bop,
                        left: Box::new(cur_byte),
                        right: Box::new(rhs_int),
                    },
                    span,
                },
            )
        } else {
            (li, lv)
        };
        let set_call = Expr {
            kind: ExprKind::Call {
                callee: Box::new(Expr { kind: ExprKind::Ident("bytes_set".into()), span }),
                args: vec![
                    CallArg { name: None, value: lb.clone() },
                    CallArg { name: None, value: idx_expr },
                    CallArg { name: None, value: val_expr },
                ],
            },
            span,
        };
        if let ExprKind::Ident(cell_var) = &bytes_target.kind {
            if self.boxed_cells.contains_key(cell_var) {
                stmts.push(Stmt::Expr {
                    expr: Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr { kind: ExprKind::Ident("__cell_set".into()), span }),
                            args: vec![
                                CallArg {
                                    name: None,
                                    value: Expr { kind: ExprKind::Ident(cell_var.clone()), span },
                                },
                                CallArg { name: None, value: set_call },
                            ],
                        },
                        span,
                    },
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
        });
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn try_lower_bitfield_assign(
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
                };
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
        let as_w = Self::bool_or_int_to_backing(lv, is_bool, &word_ty, span);
        let clear_mask = !(mask << bit_offset) as i64;
        let cleared = Expr {
            kind: ExprKind::Binary {
                op: BinOp::BitAnd,
                left: Box::new(target_expr.clone()),
                right: Box::new(Expr {
                    kind: ExprKind::Cast {
                        expr: Box::new(Expr {
                            kind: ExprKind::Int(clear_mask),
                            span,
                        }),
                        ty: word_ty.clone(),
                    },
                    span,
                }),
            },
            span,
        };
        let masked_v = Expr {
            kind: ExprKind::Binary {
                op: BinOp::BitAnd,
                left: Box::new(as_w),
                right: Box::new(Expr {
                    kind: ExprKind::Cast {
                        expr: Box::new(Expr {
                            kind: ExprKind::Int(mask as i64),
                            span,
                        }),
                        ty: word_ty,
                    },
                    span,
                }),
            },
            span,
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
                    }),
                },
                span,
            }
        };
        let updated = Expr {
            kind: ExprKind::Binary {
                op: BinOp::BitOr,
                left: Box::new(cleared),
                right: Box::new(shifted_v),
            },
            span,
        };
        stmts.push(Stmt::Assign {
            target: target_expr,
            op: AssignOp::Set,
            value: updated,
            span,
        });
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

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_place_rmw_method_call(
        &mut self,
        raw_target: &Expr,
        final_fn: &str,
        lowered_args: Vec<CallArg>,
        callee_span: Span,
        sp: Span,
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
    ) -> Expr {
        let mut local_vt = var_types.clone();
        let mut bstmts: Vec<Stmt> = Vec::new();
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
                        }),
                        args: call_args,
                    },
                    span: sp,
                };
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
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn lower_place_rmw_stmts<'a>(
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
                            }),
                            args: vec![CallArg {
                                name: None,
                                value: Expr {
                                    kind: ExprKind::Ident(vname.clone()),
                                    span,
                                },
                            }],
                        },
                        span,
                    };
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
                    };
                    let res_opt = inner_fn(self, tmp_ident.clone(), &inner_ty, var_types, stmts);
                    let res_ident = self.bind_rmw_result_opt(res_opt, span, var_types, stmts);
                    stmts.push(Stmt::Expr {
                        expr: Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr {
                                    kind: ExprKind::Ident("__cell_set".into()),
                                    span,
                                }),
                                args: vec![
                                    CallArg {
                                        name: None,
                                        value: Expr {
                                            kind: ExprKind::Ident(vname.clone()),
                                            span,
                                        },
                                    },
                                    CallArg {
                                        name: None,
                                        value: tmp_ident,
                                    },
                                ],
                            },
                            span,
                        },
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
                    };
                    let res_opt = inner_fn(self, val_ident.clone(), &val_ty, var_types, stmts);
                    let res_ident = self.bind_rmw_result_opt(res_opt, span, var_types, stmts);
                    self.lower_assign_stmt(raw_place, AssignOp::Set, &val_ident, span, var_types, ret_ty, stmts);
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
            ExprKind::Index { target: parent, index } => {
                let parent_direct = match &parent.kind {
                    ExprKind::Ident(v) => !self.boxed_cells.contains_key(v),
                    ExprKind::Field { target: gp, .. }
                        if matches!(&gp.kind, ExprKind::Ident(v) if !self.boxed_cells.contains_key(v)) =>
                    {
                        let pty = self.resolve_alias(&self.infer_expr_ty(parent, var_types));
                        matches!(&pty, TypeExpr::Array { .. })
                            || matches!(&pty, TypeExpr::Named { name, .. } if name == "List")
                    }
                    _ => false,
                };
                if parent_direct {
                    let li = self.lower_expr(index, var_types, ret_ty, None);
                    let idx_ty = self.infer_expr_ty(&li, var_types);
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
                    };
                    let read_expr =
                        self.lower_index_or_slice_expr(parent, &idx_ident, var_types, ret_ty, span);
                    let val_ty = self.infer_expr_ty(&read_expr, var_types);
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
                    };
                    let res_opt = inner_fn(self, val_ident.clone(), &val_ty, var_types, stmts);
                    let res_ident = self.bind_rmw_result_opt(res_opt, span, var_types, stmts);
                    let wb_target = Expr {
                        kind: ExprKind::Index {
                            target: Box::new((**parent).clone()),
                            index: Box::new(idx_ident),
                        },
                        span,
                    };
                    self.lower_assign_stmt(&wb_target, AssignOp::Set, &val_ident, span, var_types, ret_ty, stmts);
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

    fn bind_rmw_result_opt(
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
                }
            }
        })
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
                        }),
                        args: vec![CallArg {
                            name: None,
                            value: Expr {
                                kind: ExprKind::Ident(vname.clone()),
                                span,
                            },
                        }],
                    },
                    span,
                };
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
                        }),
                    AssignOp::SubSet => self
                        .lower_user_op("sub", cell_read.clone(), Some(lv.clone()), var_types, span)
                        .unwrap_or_else(|| Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Sub,
                                left: Box::new(cell_read),
                                right: Box::new(lv),
                            },
                            span,
                        }),
                    AssignOp::MulSet => self
                        .lower_user_op("mul", cell_read.clone(), Some(lv.clone()), var_types, span)
                        .unwrap_or_else(|| Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Mul,
                                left: Box::new(cell_read),
                                right: Box::new(lv),
                            },
                            span,
                        }),
                    AssignOp::DivSet => self
                        .lower_user_op("div", cell_read.clone(), Some(lv.clone()), var_types, span)
                        .unwrap_or_else(|| Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Div,
                                left: Box::new(cell_read),
                                right: Box::new(lv),
                            },
                            span,
                        }),
                    AssignOp::BitAndSet => Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::BitAnd,
                            left: Box::new(cell_read),
                            right: Box::new(lv),
                        },
                        span,
                    },
                    AssignOp::BitOrSet => Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::BitOr,
                            left: Box::new(cell_read),
                            right: Box::new(lv),
                        },
                        span,
                    },
                    AssignOp::BitXorSet => Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::BitXor,
                            left: Box::new(cell_read),
                            right: Box::new(lv),
                        },
                        span,
                    },
                    AssignOp::ShlSet => Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Shl,
                            left: Box::new(cell_read),
                            right: Box::new(lv),
                        },
                        span,
                    },
                    AssignOp::ShrSet => Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Shr,
                            left: Box::new(cell_read),
                            right: Box::new(lv),
                        },
                        span,
                    },
                };
                let rhs_ty = self.infer_expr_ty(&rhs, var_types);
                let rhs_boxed = self.maybe_box_dyn(rhs, &inner_ty, &rhs_ty);
                stmts.push(Stmt::Expr {
                    expr: Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("__cell_set".into()),
                                span,
                            }),
                            args: vec![
                                CallArg {
                                    name: None,
                                    value: Expr {
                                        kind: ExprKind::Ident(vname.clone()),
                                        span,
                                    },
                                },
                                CallArg {
                                    name: None,
                                    value: rhs_boxed,
                                },
                            ],
                        },
                        span,
                    },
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
                let val_clone = value.clone();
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
                        };
                        ctx.lower_assign_stmt(&sub_target, op, &val_clone, span, vt, ret_ty_owned.as_ref(), out);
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
        if let ExprKind::Index {
            target: list_expr,
            index,
        } = &target.kind
        {
            let raw_lty = self.infer_expr_ty(list_expr, var_types);
            let lty = self.resolve_alias(&raw_lty);
            // 1. `Bytes` index assign
            if matches!(&lty, TypeExpr::Named { name, .. } if name == "Bytes") {
                if Self::place_needs_rmw_for_inout(list_expr)
                    || matches!(&list_expr.kind, ExprKind::Ident(v) if self.boxed_cells.contains_key(v))
                {
                    let idx_clone = (**index).clone();
                    let val_clone = value.clone();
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
                            };
                            ctx.lower_assign_stmt(&sub_target, op, &val_clone, span, vt, ret_ty_owned.as_ref(), out);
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
            // 2. User `IndexMut` (`t[k] = v` / `t[k] += v` -> `t.index_set(k, v)`)
            if !matches!(&lty, TypeExpr::Array { .. })
                && !matches!(&lty, TypeExpr::Named { name, .. } if name == "List" || name == "Bytes")
            {
                let lookup_name = match (&raw_lty, &lty) {
                    (TypeExpr::Named { name: orig, .. }, _) if self.has_concrete_method(orig, "index_set") => {
                        Some(orig.clone())
                    }
                    (_, TypeExpr::Named { name, .. }) if self.has_concrete_method(name, "index_set") => {
                        Some(name.clone())
                    }
                    _ => None,
                };
                if lookup_name.is_some() {
                    if op == AssignOp::Set {
                        let set_call = Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr {
                                    kind: ExprKind::Field {
                                        target: Box::new((**list_expr).clone()),
                                        field: "index_set".into(),
                                    },
                                    span,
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
                        };
                        let lowered_call = self.lower_expr(&set_call, var_types, ret_ty, None);
                        stmts.push(Stmt::Expr {
                            expr: lowered_call,
                            is_discard: false,
                            span,
                        });
                        return;
                    }
                    if Self::place_needs_rmw_for_inout(list_expr)
                        || matches!(&list_expr.kind, ExprKind::Ident(v) if self.boxed_cells.contains_key(v))
                    {
                        let idx_clone = (**index).clone();
                        let val_clone = value.clone();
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
                                };
                                ctx.lower_assign_stmt(&sub_target, op, &val_clone, span, vt, ret_ty_owned.as_ref(), out);
                                None
                            }),
                        );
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
                    let idx_ty = self.infer_expr_ty(&li, var_types);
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
                    };
                    let cur_expr =
                        self.lower_index_or_slice_expr(list_expr, &idx_ident, var_types, ret_ty, span);
                    let cur_ty = self.infer_expr_ty(&cur_expr, var_types);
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
                            }),
                            right: Box::new(value.clone()),
                        },
                        span,
                    };
                    let set_call = Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Field {
                                    target: Box::new((**list_expr).clone()),
                                    field: "index_set".into(),
                                },
                                span,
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
                    };
                    let lowered_call = self.lower_expr(&set_call, var_types, ret_ty, None);
                    stmts.push(Stmt::Expr {
                        expr: lowered_call,
                        is_discard: false,
                        span,
                    });
                    return;
                }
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
                let idx_clone = (**index).clone();
                let val_clone = value.clone();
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
                        };
                        ctx.lower_assign_stmt(&sub_target, op, &val_clone, span, vt, ret_ty_owned.as_ref(), out);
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
        stmts.push(Stmt::Assign {
            target: lt,
            op,
            value: lv,
            span,
        });
    }

}
