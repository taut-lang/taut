use super::*;

impl LowerCtx {
    #[inline(never)]
    pub(super) fn ensure_builtin_list_method(&mut self, method: &str, elem_ty: &TypeExpr, sp: Span) -> String {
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
                decreases: Vec::new(),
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
    pub(super) fn lower_builtin_container_method(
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
    pub(super) fn apply_combinator_cb(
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
    pub(super) fn lower_combinator_method(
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

}
