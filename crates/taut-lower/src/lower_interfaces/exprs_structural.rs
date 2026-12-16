use super::*;

impl LowerCtx {
    pub(super) fn build_structural_eq(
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
            TypeExpr::Named { name, .. }
                if name == "Bool"
                    || name == "Text"
                    || matches!(name.as_str(), "Ptr" | "MutPtr" | "CStr")
                    || ScalarKind::from_name(name).is_some() =>
            {
                Some(Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Eq,
                        left: Box::new(lhs),
                        right: Box::new(rhs),
                    },
                    span: sp,
                    id: Default::default(),
                })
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
    pub(super) fn lower_elem_hash(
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
    pub(super) fn build_structural_hash(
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
        let fnv_mix = |h: Expr, v: Expr| {
            mk_call(
                "wrapping_mul",
                vec![
                    Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::BitXor,
                            left: Box::new(h),
                            right: Box::new(v),
                        },
                        span: sp,
                        id: Default::default(),
                    },
                    Expr {
                        kind: ExprKind::Int(16777619),
                        span: sp,
                        id: Default::default(),
                    },
                ],
            )
        };
        match &base {
            TypeExpr::Named { name, .. } if matches!(name.as_str(), "Int" | "Int64" | "ISize") => {
                Some(mask_expr(fnv_mix(Expr { kind: ExprKind::Int(2166136261), span: sp , id: Default::default() }, val)))
            }
            TypeExpr::Named { name, .. } if matches!(name.as_str(), "Ptr" | "MutPtr" | "CStr") => {
                Some(mask_expr(fnv_mix(
                    Expr { kind: ExprKind::Int(2166136261), span: sp, id: Default::default() },
                    Expr { kind: ExprKind::Cast { expr: Box::new(val), ty: named_ty("Int"), mode: taut_syntax::CastMode::Proved }, span: sp, id: Default::default() },
                )))
            }
            TypeExpr::Named { name, .. }
                if matches!(
                    name.as_str(),
                    "Int8" | "Int16" | "Int32" | "UInt8" | "UInt16" | "UInt32" | "UInt64" | "USize" | "Byte"
                ) =>
            {
                let iv = self.wrap_synth_cast(val, named_ty("Int"), sp);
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
                let f64v = Expr { kind: ExprKind::Cast { expr: Box::new(val), ty: named_ty("Float"), mode: taut_syntax::CastMode::Proved }, span: sp , id: Default::default() };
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
                        mode: taut_syntax::CastMode::Proved,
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
    pub(super) fn lower_elem_display(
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
    pub(super) fn build_structural_display(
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
            TypeExpr::Named { name, .. } if matches!(name.as_str(), "Ptr" | "MutPtr" | "CStr") => {
                Some(mk_call(
                    "int_to_text",
                    vec![Expr {
                        kind: ExprKind::Cast {
                            expr: Box::new(val),
                            ty: named_ty("Int"),
                            mode: taut_syntax::CastMode::Proved,
                        },
                        span: sp,
                        id: Default::default(),
                    }],
                ))
            }
            TypeExpr::Named { name, .. }
                if matches!(
                    name.as_str(),
                    "Int8" | "Int16" | "Int32" | "UInt8" | "UInt16" | "UInt32" | "UInt64" | "USize" | "Byte"
                ) =>
            {
                let iv = self.wrap_synth_cast(val, named_ty("Int"), sp);
                Some(mk_call("int_to_text", vec![iv]))
            }
            TypeExpr::Named { name, .. } if matches!(name.as_str(), "Float" | "Float64") => {
                Some(mk_call("float_to_text", vec![val]))
            }
            TypeExpr::Named { name, .. } if matches!(name.as_str(), "Float32" | "Float16" | "BFloat16") => {
                Some(mk_call("float_to_text", vec![Expr { kind: ExprKind::Cast { expr: Box::new(val), ty: named_ty("Float"), mode: taut_syntax::CastMode::Proved }, span: sp , id: Default::default() }]))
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
    pub(super) fn lower_concat_buf_fused(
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

pub(super) fn subst_self_in_expr(expr: &Expr, var: &str) -> Expr {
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
        ExprKind::Cast { expr: inner, ty, mode } => ExprKind::Cast {
            expr: Box::new(subst_self_in_expr(inner, var)),
            ty: ty.clone(),
            mode: *mode,
        },
        ExprKind::MatchPred { scrutinee, patterns } => ExprKind::MatchPred {
            scrutinee: Box::new(subst_self_in_expr(scrutinee, var)),
            patterns: patterns.clone(),
        },
        other => other.clone(),
    };
    Expr {
        kind,
        span: expr.span,
     id: Default::default() }
}

pub(super) fn collect_pattern_names(pat: &Pattern, out: &mut BTreeSet<String>) {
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

pub(super) fn expr_contains_return(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => block_contains_return(b),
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

pub(super) fn block_contains_return(blk: &Block) -> bool {
    blk.stmts.iter().any(|s| match s {
        Stmt::Return { .. } => true,
        Stmt::Let { value, .. }
        | Stmt::LetTuple { value, .. }
        | Stmt::LetRecord { value, .. }
        | Stmt::Assign { value, .. } => {
            expr_contains_return(value)
        }
        Stmt::Expr { expr, .. } => expr_contains_return(expr),
        Stmt::While { cond, body, .. } => expr_contains_return(cond) || block_contains_return(body),
        Stmt::For { iter, body, .. } => expr_contains_return(iter) || block_contains_return(body),
        Stmt::Phase { body, .. } | Stmt::Defer { body, .. } => {
            block_contains_return(body)
        }
        _ => false,
    }) || blk.tail.as_deref().is_some_and(expr_contains_return)
}

pub(super) fn find_mutably_captured_vars_in_block(blk: &Block) -> BTreeSet<String> {
    let mut local_muts = BTreeSet::new();
    for s in &blk.stmts {
        match s {
            Stmt::Let { name, is_mut: true, .. } => {
                local_muts.insert(name.clone());
            }
            Stmt::LetTuple { names, is_mut: true, .. } => {
                for n in names {
                    if n != "_" {
                        local_muts.insert(n.clone());
                    }
                }
            }
            Stmt::LetRecord { fields, is_mut: true, .. } => {
                for (_, bname, _) in fields {
                    if bname != "_" {
                        local_muts.insert(bname.clone());
                    }
                }
            }
            _ => {}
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

pub(super) fn collect_lambda_free_vars_block(blk: &Block, out: &mut BTreeSet<String>) {
    for s in &blk.stmts {
        match s {
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::LetRecord { value, .. } => {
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
            Stmt::Phase { body, .. }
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

pub(super) fn collect_lambda_free_vars_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match &expr.kind {
        ExprKind::Lambda { params, body, .. } => {
            let bound: BTreeSet<String> = params
                .iter()
                .filter(|p| p.name != "_")
                .map(|p| p.name.clone())
                .collect();
            collect_free_vars_expr(body, &bound, out);
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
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
        ExprKind::RecordUpdate { base, fields, .. } => {
            collect_lambda_free_vars_expr(base, out);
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

pub(super) fn collect_free_vars_block(blk: &Block, bound: &BTreeSet<String>, free: &mut BTreeSet<String>) {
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
            Stmt::LetRecord { fields, value, .. } => {
                collect_free_vars_expr(value, &local_bound, free);
                for (_, bname, _) in fields {
                    if bname != "_" {
                        local_bound.insert(bname.clone());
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
            Stmt::Phase { target, body, .. } => {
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
        ExprKind::RecordUpdate { base, fields, .. } => {
            collect_free_vars_expr(base, bound, free);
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
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => collect_free_vars_block(b, bound, free),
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
