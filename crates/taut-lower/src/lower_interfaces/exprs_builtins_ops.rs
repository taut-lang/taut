use super::*;

impl LowerCtx {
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
        let is_rodata_arr = matches!(&target.kind, ExprKind::Ident(s) if !var_types.contains_key(s) && self.rodata_const_arrays.contains_key(s))
            && !matches!(&index.kind, ExprKind::Range { .. });
        let lt = if is_rodata_arr {
            target.clone()
        } else {
            self.lower_expr(target, var_types, ret_ty, None)
        };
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
                IndexTargetKind::Span { elem_ty, proved_safe } => {
                    let li = self.lower_expr(index, var_types, ret_ty, Some(&named_ty("Int")));
                    let elem_sz = self.layout.size_and_align(&elem_ty).0.max(1) as i64;
                    let ptr_ty = generic_ty("Ptr", vec![elem_ty]);
                    let mk_read = |ptr_expr: Expr, idx_expr: Expr| Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("ptr_read".into()),
                                span: sp,
                                id: NodeId::DUMMY,
                            }),
                            args: vec![CallArg {
                                name: None,
                                value: Expr {
                                    kind: ExprKind::Cast {
                                        expr: Box::new(Expr {
                                            kind: ExprKind::Call {
                                                callee: Box::new(Expr {
                                                    kind: ExprKind::Ident("__ptr_add".into()),
                                                    span: sp,
                                                    id: NodeId::DUMMY,
                                                }),
                                                args: vec![
                                                    CallArg {
                                                        name: None,
                                                        value: ptr_expr,
                                                    },
                                                    CallArg {
                                                        name: None,
                                                        value: idx_expr,
                                                    },
                                                    CallArg {
                                                        name: None,
                                                        value: Expr {
                                                            kind: ExprKind::Int(elem_sz),
                                                            span: sp,
                                                            id: NodeId::DUMMY,
                                                        },
                                                    },
                                                ],
                                            },
                                            span: sp,
                                            id: NodeId::DUMMY,
                                        }),
                                        ty: ptr_ty.clone(),
                                        mode: taut_syntax::CastMode::Proved,
                                    },
                                    span: sp,
                                    id: NodeId::DUMMY,
                                },
                            }],
                        },
                        span: sp,
                        id: expr_id,
                    };
                    if proved_safe {
                        if let ExprKind::RecordLit { fields, .. } = &lt.kind
                            && let Some((_, ptr_val)) = fields.iter().find(|(k, _)| k == "ptr")
                        {
                            return mk_read(ptr_val.clone(), li);
                        }
                        if matches!(&lt.kind, ExprKind::Ident(_)) {
                            return mk_read(
                                Expr {
                                    kind: ExprKind::Field {
                                        target: Box::new(lt),
                                        field: "ptr".into(),
                                    },
                                    span: sp,
                                    id: NodeId::DUMMY,
                                },
                                li,
                            );
                        }
                    }
                    let sp_tmp = format!("__span_{}", self.next_tmp_id);
                    let idx_tmp = format!("__sidx_{}", self.next_tmp_id);
                    self.next_tmp_id += 1;
                    let mut stmts = vec![
                        Stmt::Let {
                            name: sp_tmp.clone(),
                            ty: None,
                            value: lt,
                            is_mut: false,
                            span: sp,
                        },
                        Stmt::Let {
                            name: idx_tmp.clone(),
                            ty: Some(named_ty("Int")),
                            value: li,
                            is_mut: false,
                            span: sp,
                        },
                    ];
                    if !proved_safe {
                        let cond = Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Or,
                                left: Box::new(Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::Lt,
                                        left: Box::new(Expr {
                                            kind: ExprKind::Ident(idx_tmp.clone()),
                                            span: sp,
                                            id: NodeId::DUMMY,
                                        }),
                                        right: Box::new(Expr {
                                            kind: ExprKind::Int(0),
                                            span: sp,
                                            id: NodeId::DUMMY,
                                        }),
                                    },
                                    span: sp,
                                    id: NodeId::DUMMY,
                                }),
                                right: Box::new(Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::Ge,
                                        left: Box::new(Expr {
                                            kind: ExprKind::Ident(idx_tmp.clone()),
                                            span: sp,
                                            id: NodeId::DUMMY,
                                        }),
                                        right: Box::new(Expr {
                                            kind: ExprKind::Field {
                                                target: Box::new(Expr {
                                                    kind: ExprKind::Ident(sp_tmp.clone()),
                                                    span: sp,
                                                    id: NodeId::DUMMY,
                                                }),
                                                field: "len".into(),
                                            },
                                            span: sp,
                                            id: NodeId::DUMMY,
                                        }),
                                    },
                                    span: sp,
                                    id: NodeId::DUMMY,
                                }),
                            },
                            span: sp,
                            id: NodeId::DUMMY,
                        };
                        stmts.push(Stmt::Expr {
                            expr: Expr {
                                kind: ExprKind::If {
                                    cond: Box::new(cond),
                                    then_block: Block {
                                        stmts: vec![Stmt::Expr {
                                            expr: Expr {
                                                kind: ExprKind::Call {
                                                    callee: Box::new(Expr {
                                                        kind: ExprKind::Ident("panic".into()),
                                                        span: sp,
                                                        id: NodeId::DUMMY,
                                                    }),
                                                    args: vec![CallArg {
                                                        name: None,
                                                        value: Expr {
                                                            kind: ExprKind::Str("span index out of bounds".into()),
                                                            span: sp,
                                                            id: NodeId::DUMMY,
                                                        },
                                                    }],
                                                },
                                                span: sp,
                                                id: NodeId::DUMMY,
                                            },
                                            is_discard: false,
                                            span: sp,
                                        }],
                                        tail: None,
                                        span: sp,
                                    },
                                    else_branch: None,
                                },
                                span: sp,
                                id: NodeId::DUMMY,
                            },
                            is_discard: false,
                            span: sp,
                        });
                    }
                    let tail = mk_read(
                        Expr {
                            kind: ExprKind::Field {
                                target: Box::new(Expr {
                                    kind: ExprKind::Ident(sp_tmp),
                                    span: sp,
                                    id: NodeId::DUMMY,
                                }),
                                field: "ptr".into(),
                            },
                            span: sp,
                            id: NodeId::DUMMY,
                        },
                        Expr {
                            kind: ExprKind::Ident(idx_tmp),
                            span: sp,
                            id: NodeId::DUMMY,
                        },
                    );
                    return Expr {
                        kind: ExprKind::Block(Block {
                            stmts,
                            tail: Some(Box::new(tail)),
                            span: sp,
                        }),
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
    pub(super) fn lower_builtin_bytes_text_method(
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
    pub(super) fn lower_builtin_assoc_method(
        &mut self,
        expr_id: NodeId,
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
                        mode: taut_syntax::CastMode::Proved,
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
                let pre_vty = self.infer_pre_lower_ty(&args[0].value, exp_inner, var_types);
                let lv = self.lower_expr(&args[0].value, var_types, ret_ty, exp_inner);
                let hir_elem = expr_id
                    .is_valid()
                    .then(|| self.hir.expr_type(expr_id).map(|t| self.instantiate_hir_ty(t)))
                    .flatten()
                    .and_then(|t| match self.resolve_alias(&t) {
                        TypeExpr::Named { name, args: ma, .. }
                            if name == "Mutex" && !ma.is_empty() =>
                        {
                            Some(ma[0].clone())
                        }
                        _ => None,
                    });
                let vty = exp_inner
                    .cloned()
                    .or(hir_elem)
                    .unwrap_or_else(|| {
                        self.choose_more_specific_ty(pre_vty, self.infer_expr_ty(&lv, var_types))
                    });
                let is_rc = if self.type_is_rc(&vty) { 1 } else { 0 };
                Some(mk_call("mutex_new", vec![lv, Expr { kind: ExprKind::Int(is_rc), span: sp , id: Default::default() }]))
            }
            ("Channel", "new", 0) => {
                let hir_elem = expr_id
                    .is_valid()
                    .then(|| self.hir.expr_type(expr_id).map(|t| self.instantiate_hir_ty(t)))
                    .flatten()
                    .and_then(|t| match self.resolve_alias(&t) {
                        TypeExpr::Named { name, args: ca, .. }
                            if name == "Channel" && !ca.is_empty() =>
                        {
                            Some(ca[0].clone())
                        }
                        _ => None,
                    });
                let elem_ty = type_args
                    .first()
                    .filter(|t| t.display_name() != "Any")
                    .cloned()
                    .or(hir_elem)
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
                let hir_elem = expr_id
                    .is_valid()
                    .then(|| self.hir.expr_type(expr_id).map(|t| self.instantiate_hir_ty(t)))
                    .flatten()
                    .and_then(|t| match self.resolve_alias(&t) {
                        TypeExpr::Named { name, args: ca, .. }
                            if name == "Channel" && !ca.is_empty() =>
                        {
                            Some(ca[0].clone())
                        }
                        _ => None,
                    });
                let elem_ty = type_args
                    .first()
                    .filter(|t| t.display_name() != "Any")
                    .cloned()
                    .or(hir_elem)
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
    pub(super) fn lower_builtin_scalar_ptr_sync_method(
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
                | "saturating_sub" | "saturating_mul",
                1,
            ) => {
                let lr = self.lower_expr(&args[0].value, var_types, ret_ty, Some(&named_ty(tname)));
                let lowered_ty = self.infer_expr_ty(&lowered_target, var_types).display_name();
                let typed_target = if matches!(
                    tname,
                    "UInt64" | "USize" | "UInt32" | "Int32" | "UInt16" | "Int16" | "UInt8"
                    | "Int8" | "Byte"
                ) && lowered_ty != tname
                {
                    Expr {
                        kind: ExprKind::Cast {
                            expr: Box::new(lowered_target),
                            ty: named_ty(tname),
                            mode: taut_syntax::CastMode::Proved,
                        },
                        span: sp,
                        id: Default::default(),
                    }
                } else {
                    lowered_target
                };
                Some(mk_call(field, vec![typed_target, lr]))
            }
            ("Float" | "Float64", "to_text", 0) => Some(mk_call("float_to_text", vec![lowered_target])),
            ("Float" | "Float64", "to_bits", 0) => Some(mk_call("f64_to_bits", vec![lowered_target])),
            ("Float" | "Float64", "is_nan", 0) => Some(mk_call("float_is_nan", vec![lowered_target])),
            ("Float" | "Float64", "is_finite", 0) => Some(mk_call("is_finite", vec![lowered_target])),
            (
                "Float" | "Float64",
                "trunc_as_int" | "floor_as_int" | "ceil_as_int" | "round_as_int",
                0,
            ) => Some(self.lower_float_to_int_option(lowered_target, field, sp)),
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
                    kind: ExprKind::Cast { expr: Box::new(lowered_target), ty: named_ty("Float"), mode: taut_syntax::CastMode::Proved },
                    span: sp,
                 id: Default::default() };
                Some(mk_call("float_is_nan", vec![cast]))
            }
            ("Float32", "is_finite", 0) => {
                let cast = Expr {
                    kind: ExprKind::Cast { expr: Box::new(lowered_target), ty: named_ty("Float"), mode: taut_syntax::CastMode::Proved },
                    span: sp,
                 id: Default::default() };
                Some(mk_call("is_finite", vec![cast]))
            }
            (
                "Float32",
                "trunc_as_int" | "floor_as_int" | "ceil_as_int" | "round_as_int",
                0,
            ) => {
                let cast = Expr {
                    kind: ExprKind::Cast {
                        expr: Box::new(lowered_target),
                        ty: named_ty("Float"),
                        mode: taut_syntax::CastMode::Proved,
                    },
                    span: sp,
                    id: Default::default(),
                };
                Some(self.lower_float_to_int_option(cast, field, sp))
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
                                                mode: taut_syntax::CastMode::Proved,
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
                    kind: ExprKind::Cast { expr: Box::new(lowered_target), ty: named_ty("Float"), mode: taut_syntax::CastMode::Proved },
                    span: sp,
                 id: Default::default() };
                Some(Expr {
                    kind: ExprKind::Cast {
                        expr: Box::new(mk_call("math_log", vec![f64_x])),
                        ty: named_ty("Float32"),
                        mode: taut_syntax::CastMode::Proved,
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
    pub(super) fn ensure_builtin_bytes_slice_copy(&mut self, sp: Span) -> String {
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
    pub(super) fn ensure_builtin_bytes_method(&mut self, method: &str, sp: Span) -> String {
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
                decreases: Vec::new(),
                body,
                span: sp,
            };
            self.fn_sigs.insert(fn_name.clone(), fdecl.clone());
            self.mono_queue.push_back(fdecl);
        }
        fn_name
    }

    /// Lowers safe IEEE-754 float-to-`Int` methods (`.trunc_as_int()`, `.floor_as_int()`,
    /// `.ceil_as_int()`, `.round_as_int()`) to UB-free `Option[Int]` code without extra C11 symbols.
    /// Returns `None` on `NaN`, `±Inf`, or values outside `[-2^63, 2^63)`.
    pub(super) fn lower_float_to_int_option(&mut self, val_f64: Expr, method: &str, sp: Span) -> Expr {
        let v_name = format!("__fti_v_{}", self.fresh_id());
        let t_name = format!("__fti_t_{}", self.fresh_id());
        let f_name = format!("__fti_f_{}", self.fresh_id());
        let id = |s: &str| Expr {
            kind: ExprKind::Ident(s.to_string()),
            span: sp,
            id: NodeId::DUMMY,
        };
        let flt = |x: f64| Expr {
            kind: ExprKind::Float(x),
            span: sp,
            id: NodeId::DUMMY,
        };
        let int_lit = |n: i64| Expr {
            kind: ExprKind::Int(n),
            span: sp,
            id: NodeId::DUMMY,
        };
        let bin = |op: BinOp, l: Expr, r: Expr| Expr {
            kind: ExprKind::Binary {
                op,
                left: Box::new(l),
                right: Box::new(r),
            },
            span: sp,
            id: NodeId::DUMMY,
        };
        let mk_some = |inner: Expr| Expr {
            kind: ExprKind::Call {
                callee: Box::new(id("Some")),
                args: vec![CallArg {
                    name: None,
                    value: inner,
                }],
            },
            span: sp,
            id: NodeId::DUMMY,
        };
        let mk_none_blk = || Expr {
            kind: ExprKind::Block(Block {
                stmts: Vec::new(),
                tail: Some(Box::new(id("None"))),
                span: sp,
            }),
            span: sp,
            id: NodeId::DUMMY,
        };
        let cast_to = |e: Expr, ty_name: &str| Expr {
            kind: ExprKind::Cast {
                expr: Box::new(e),
                ty: named_ty(ty_name),
                mode: taut_syntax::CastMode::Wrapping,
            },
            span: sp,
            id: NodeId::DUMMY,
        };

        // `v >= -9223372036854775808.0 && v < 9223372036854775808.0` is false for NaN, ±Inf, and OOB.
        let in_range = bin(
            BinOp::And,
            bin(BinOp::Ge, id(&v_name), flt(-9223372036854775808.0)),
            bin(BinOp::Lt, id(&v_name), flt(9223372036854775808.0)),
        );
        let t_let = Stmt::Let {
            name: t_name.clone(),
            ty: Some(named_ty("Int")),
            value: cast_to(id(&v_name), "Int"),
            is_mut: false,
            span: sp,
        };
        let in_range_blk = match method {
            "trunc_as_int" => Block {
                stmts: Vec::new(),
                tail: Some(Box::new(mk_some(cast_to(id(&v_name), "Int")))),
                span: sp,
            },
            "floor_as_int" => {
                // If v < 0.0 && v > -2^52 && v < (t as Float) => Some(t - 1) else Some(t)
                let cond = bin(
                    BinOp::And,
                    bin(
                        BinOp::And,
                        bin(BinOp::Lt, id(&v_name), flt(0.0)),
                        bin(BinOp::Gt, id(&v_name), flt(-4503599627370496.0)),
                    ),
                    bin(BinOp::Lt, id(&v_name), cast_to(id(&t_name), "Float")),
                );
                let adjusted = Expr {
                    kind: ExprKind::If {
                        cond: Box::new(cond),
                        then_block: Block {
                            stmts: Vec::new(),
                            tail: Some(Box::new(mk_some(bin(BinOp::Sub, id(&t_name), int_lit(1))))),
                            span: sp,
                        },
                        else_branch: Some(Box::new(Expr {
                            kind: ExprKind::Block(Block {
                                stmts: Vec::new(),
                                tail: Some(Box::new(mk_some(id(&t_name)))),
                                span: sp,
                            }),
                            span: sp,
                            id: NodeId::DUMMY,
                        })),
                    },
                    span: sp,
                    id: NodeId::DUMMY,
                };
                Block {
                    stmts: vec![t_let],
                    tail: Some(Box::new(adjusted)),
                    span: sp,
                }
            }
            "ceil_as_int" => {
                // If v > 0.0 && v < 2^52 && v > (t as Float) => Some(t + 1) else Some(t)
                let cond = bin(
                    BinOp::And,
                    bin(
                        BinOp::And,
                        bin(BinOp::Gt, id(&v_name), flt(0.0)),
                        bin(BinOp::Lt, id(&v_name), flt(4503599627370496.0)),
                    ),
                    bin(BinOp::Gt, id(&v_name), cast_to(id(&t_name), "Float")),
                );
                let adjusted = Expr {
                    kind: ExprKind::If {
                        cond: Box::new(cond),
                        then_block: Block {
                            stmts: Vec::new(),
                            tail: Some(Box::new(mk_some(bin(BinOp::Add, id(&t_name), int_lit(1))))),
                            span: sp,
                        },
                        else_branch: Some(Box::new(Expr {
                            kind: ExprKind::Block(Block {
                                stmts: Vec::new(),
                                tail: Some(Box::new(mk_some(id(&t_name)))),
                                span: sp,
                            }),
                            span: sp,
                            id: NodeId::DUMMY,
                        })),
                    },
                    span: sp,
                    id: NodeId::DUMMY,
                };
                Block {
                    stmts: vec![t_let],
                    tail: Some(Box::new(adjusted)),
                    span: sp,
                }
            }
            _ => {
                // `round_as_int`: exact half-away-from-zero; |v| >= 2^52 are already exact integers.
                let is_large_exact = bin(
                    BinOp::Or,
                    bin(BinOp::Ge, id(&v_name), flt(4503599627370496.0)),
                    bin(BinOp::Le, id(&v_name), flt(-4503599627370496.0)),
                );
                let frac_let = Stmt::Let {
                    name: f_name.clone(),
                    ty: Some(named_ty("Float")),
                    value: bin(BinOp::Sub, id(&v_name), cast_to(id(&t_name), "Float")),
                    is_mut: false,
                    span: sp,
                };
                let neg_branch = Expr {
                    kind: ExprKind::If {
                        cond: Box::new(bin(BinOp::Le, id(&f_name), flt(-0.5))),
                        then_block: Block {
                            stmts: Vec::new(),
                            tail: Some(Box::new(mk_some(bin(BinOp::Sub, id(&t_name), int_lit(1))))),
                            span: sp,
                        },
                        else_branch: Some(Box::new(Expr {
                            kind: ExprKind::Block(Block {
                                stmts: Vec::new(),
                                tail: Some(Box::new(mk_some(id(&t_name)))),
                                span: sp,
                            }),
                            span: sp,
                            id: NodeId::DUMMY,
                        })),
                    },
                    span: sp,
                    id: NodeId::DUMMY,
                };
                let frac_if = Expr {
                    kind: ExprKind::If {
                        cond: Box::new(bin(BinOp::Ge, id(&f_name), flt(0.5))),
                        then_block: Block {
                            stmts: Vec::new(),
                            tail: Some(Box::new(mk_some(bin(BinOp::Add, id(&t_name), int_lit(1))))),
                            span: sp,
                        },
                        else_branch: Some(Box::new(neg_branch)),
                    },
                    span: sp,
                    id: NodeId::DUMMY,
                };
                let round_if = Expr {
                    kind: ExprKind::If {
                        cond: Box::new(is_large_exact),
                        then_block: Block {
                            stmts: Vec::new(),
                            tail: Some(Box::new(mk_some(id(&t_name)))),
                            span: sp,
                        },
                        else_branch: Some(Box::new(Expr {
                            kind: ExprKind::Block(Block {
                                stmts: vec![frac_let],
                                tail: Some(Box::new(frac_if)),
                                span: sp,
                            }),
                            span: sp,
                            id: NodeId::DUMMY,
                        })),
                    },
                    span: sp,
                    id: NodeId::DUMMY,
                };
                Block {
                    stmts: vec![t_let],
                    tail: Some(Box::new(round_if)),
                    span: sp,
                }
            }
        };

        Expr {
            kind: ExprKind::Block(Block {
                stmts: vec![Stmt::Let {
                    name: v_name,
                    ty: Some(named_ty("Float")),
                    value: val_f64,
                    is_mut: false,
                    span: sp,
                }],
                tail: Some(Box::new(Expr {
                    kind: ExprKind::If {
                        cond: Box::new(in_range),
                        then_block: in_range_blk,
                        else_branch: Some(Box::new(mk_none_blk())),
                    },
                    span: sp,
                    id: NodeId::DUMMY,
                })),
                span: sp,
            }),
            span: sp,
            id: NodeId::DUMMY,
        }
    }
}
