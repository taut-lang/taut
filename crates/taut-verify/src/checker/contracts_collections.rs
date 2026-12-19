//! Library-boundary collection propagation (`List`, `List[Record]` SoA, `Bytes`, `Map`):
//! length/prefix/element/key-presence tracking on `let`/`var` bindings and in-place OOP/functional mutations.

use super::*;

impl CheckerCtx {
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn track_let_list_length(
        &mut self,
        name: &str,
        value: &Expr,
        effective_ty: &TypeExpr,
        pre_list_filled_n: Option<AbsInt>,
        span: Span,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
    ) {
        match &value.kind {
            ExprKind::ArrayRepeat { value: elem_v, len } => {
                let lk = format!("__len__{}", name);
                let n = *len as i64;
                env.set_int(lk.clone(), AbsInt::exact(n as i128));
                smt_int_vars.insert(lk.clone());
                smt_premises.push((
                    Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(Expr { kind: ExprKind::Ident(lk), span, id: Default::default() }),
                            right: Box::new(Expr { kind: ExprKind::Int(n), span, id: Default::default() }),
                        },
                        span,
                        id: Default::default(),
                    },
                    BTreeMap::new(),
                ));
                let elem_ty = self.infer_expr_type(elem_v, var_types);
                if self.is_int_ty(&elem_ty) && self.expr_smt_encodable(elem_v) {
                    let ak = format!("__arr__{}", name);
                    smt_premises.push((
                        Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Eq,
                                left: Box::new(Expr { kind: ExprKind::Ident(ak), span, id: Default::default() }),
                                right: Box::new(Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Ident("__smt_const_array".into()),
                                            span,
                                            id: Default::default(),
                                        }),
                                        args: vec![CallArg {
                                            name: None,
                                            value: (**elem_v).clone(),
                                        }],
                                    },
                                    span,
                                    id: Default::default(),
                                }),
                            },
                            span,
                            id: Default::default(),
                        },
                        BTreeMap::new(),
                    ));
                }
            }
            ExprKind::List(elems) => {
                let lk = format!("__len__{}", name);
                let n = elems.len() as i64;
                env.set_int(lk.clone(), AbsInt::exact(n as i128));
                smt_int_vars.insert(lk.clone());
                smt_premises.push((
                    Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(Expr { kind: ExprKind::Ident(lk), span , id: Default::default() }),
                            right: Box::new(Expr { kind: ExprKind::Int(n), span , id: Default::default() }),
                        },
                        span,
                     id: Default::default() },
                    BTreeMap::new(),
                ));
                let esort = self.container_smt_array_elem_sort(effective_ty);
                let ak = format!("__arr__{}", name);
                if let Some(ref es) = esort
                    && matches!(
                        es,
                        crate::smt::SmtArrayElemSort::Int
                            | crate::smt::SmtArrayElemSort::Bool
                            | crate::smt::SmtArrayElemSort::Adt(_)
                    )
                    && elems.len() <= 16
                {
                    for (idx, el) in elems.iter().enumerate() {
                        if self.expr_smt_encodable(el) {
                            smt_premises.push((
                                Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::Eq,
                                        left: Box::new(Expr {
                                            kind: ExprKind::Index {
                                                target: Box::new(Expr { kind: ExprKind::Ident(ak.clone()), span, id: Default::default() }),
                                                index: Box::new(Expr { kind: ExprKind::Int(idx as i64), span, id: Default::default() }),
                                            },
                                            span,
                                            id: Default::default(),
                                        }),
                                        right: Box::new(el.clone()),
                                    },
                                    span,
                                    id: Default::default(),
                                },
                                BTreeMap::new(),
                            ));
                        }
                    }
                }
                if self.fn_state.cur_uses_list_view
                    && esort == Some(crate::smt::SmtArrayElemSort::Int)
                {
                    let vk = format!("__view__{}", name);
                    self.fn_state
                        .cur_ghost_view_sorts
                        .insert(vk.clone(), crate::smt::SmtSort::IntSeq);
                    if elems.len() <= 16 && elems.iter().all(|e| self.expr_smt_encodable(e)) {
                        let mut seq_expr = Self::make_ghost_seq_empty_expr(span);
                        for el in elems {
                            seq_expr = Self::make_ghost_seq_push_expr(seq_expr, el.clone(), span);
                        }
                        smt_premises.push((Self::make_bind_eq(vk, seq_expr, span), BTreeMap::new()));
                    } else {
                        self.seed_list_view_bridge(name, effective_ty, span, smt_int_vars, smt_premises);
                    }
                }
            }
            ExprKind::Call { callee, args }
                if is_bytes_new_callee(callee)
                    && args.len() <= 1 =>
            {
                let lk = format!("__len__{}", name);
                env.set_int(lk.clone(), AbsInt::exact(0));
                smt_int_vars.insert(lk.clone());
                smt_premises.push((
                    Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(Expr { kind: ExprKind::Ident(lk), span , id: Default::default() }),
                            right: Box::new(Expr { kind: ExprKind::Int(0), span , id: Default::default() }),
                        },
                        span,
                     id: Default::default() },
                    BTreeMap::new(),
                ));
            }
            ExprKind::Call { callee, args }
                if (is_list_filled_callee(callee) || is_bytes_filled_callee(callee))
                    && args.len() == 2 =>
            {
                let lk = format!("__len__{}", name);
                let n_abs = pre_list_filled_n.unwrap_or_else(AbsInt::top);
                let non_neg_iv = Interval {
                    min: n_abs.interval.min.max(0),
                    max: n_abs.interval.max.max(0),
                };
                env.set_int(lk.clone(), AbsInt::top().refine_interval(non_neg_iv));
                smt_int_vars.insert(lk.clone());
                if n_abs.interval.min >= 0 {
                    if let ExprKind::Ident(nvar) = &args[0].value.kind {
                        env.diffs.insert((lk.clone(), nvar.clone()), 0);
                        env.diffs.insert((nvar.clone(), lk.clone()), 0);
                        if let Some(prods) = env.product_lbs.get(nvar).cloned() {
                            for (a, b) in prods {
                                env.record_product_lb(lk.clone(), a, b);
                            }
                        }
                    } else if let ExprKind::Binary {
                        op: BinOp::Mul,
                        left: ma,
                        right: mb,
                    } = &args[0].value.kind
                    {
                        if let (Some(a), Some(b)) = (expr_simple_path(ma), expr_simple_path(mb)) {
                            env.record_product_lb(lk.clone(), a, b);
                        }
                    }
                    if self.expr_smt_encodable(&args[0].value) {
                        smt_premises.push((
                            Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Eq,
                                    left: Box::new(Expr { kind: ExprKind::Ident(lk), span , id: Default::default() }),
                                    right: Box::new(args[0].value.clone()),
                                },
                                span,
                             id: Default::default() },
                            BTreeMap::new(),
                        ));
                    }
                    let fill_elem_ty = self.infer_expr_type(&args[1].value, var_types);
                    if (is_list_filled_callee(callee) || is_bytes_filled_callee(callee))
                        && self.is_int_ty(&fill_elem_ty)
                        && self.expr_smt_encodable(&args[1].value)
                    {
                        let ak = format!("__arr__{}", name);
                        let fill_val = if is_bytes_filled_callee(callee) {
                            Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::BitAnd,
                                    left: Box::new(args[1].value.clone()),
                                    right: Box::new(Expr { kind: ExprKind::Int(255), span, id: Default::default() }),
                                },
                                span,
                                id: Default::default(),
                            }
                        } else {
                            args[1].value.clone()
                        };
                        smt_premises.push((
                            Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Eq,
                                    left: Box::new(Expr { kind: ExprKind::Ident(ak), span , id: Default::default() }),
                                    right: Box::new(Expr {
                                        kind: ExprKind::Call {
                                            callee: Box::new(Expr {
                                                kind: ExprKind::Ident("__smt_const_array".into()),
                                                span,
                                             id: Default::default() }),
                                            args: vec![CallArg {
                                                name: None,
                                                value: fill_val,
                                            }],
                                        },
                                        span,
                                     id: Default::default() }),
                                },
                                span,
                             id: Default::default() },
                            BTreeMap::new(),
                        ));
                    }
                } else if self.expr_smt_encodable(&args[0].value) {
                    // Runtime `list_filled(n, v)` clamps negative `n` to length 0:
                    // `len(xs) == (if n >= 0 { n } else { 0 })`.
                    // Recording this exact piecewise equality lets downstream loops like
                    // `while i <= limit { flags[i] = ... }` automatically prove `limit >= 0`
                    // and `i < len(flags)` even without an explicit `requires limit >= 0`!
                    let clamped_rhs = Expr {
                        kind: ExprKind::If {
                            cond: Box::new(Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Ge,
                                    left: Box::new(args[0].value.clone()),
                                    right: Box::new(Expr { kind: ExprKind::Int(0), span , id: Default::default() }),
                                },
                                span,
                             id: Default::default() }),
                            then_block: Block {
                                stmts: Vec::new(),
                                tail: Some(Box::new(args[0].value.clone())),
                                span,
                            },
                            else_branch: Some(Box::new(Expr { kind: ExprKind::Int(0), span , id: Default::default() })),
                        },
                        span,
                     id: Default::default() };
                    smt_premises.push((
                        Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Eq,
                                left: Box::new(Expr { kind: ExprKind::Ident(lk), span , id: Default::default() }),
                                right: Box::new(clamped_rhs),
                            },
                            span,
                         id: Default::default() },
                        BTreeMap::new(),
                    ));
                }
            }
            ExprKind::Call { callee, args }
                if matches!(&callee.kind, ExprKind::Ident(fnm) if fnm == "push")
                    && args.len() == 2 =>
            {
                if let Some(sp_src) = expr_simple_path(&args[0].value) {
                    if sp_src != name {
                        let lk = format!("__len__{}", name);
                        let slk = format!("__len__{}", sp_src.replace('.', "__"));
                        let sl_abs = env.get_int(&slk);
                        env.set_int(
                            lk.clone(),
                            AbsInt::top().refine_interval(sl_abs.interval.add(Interval::exact(1))),
                        );
                        smt_int_vars.insert(lk.clone());
                        smt_int_vars.insert(slk.clone());
                        smt_premises.push((
                            Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Eq,
                                    left: Box::new(Expr { kind: ExprKind::Ident(lk), span , id: Default::default() }),
                                    right: Box::new(Expr {
                                        kind: ExprKind::Binary {
                                            op: BinOp::Add,
                                            left: Box::new(Expr { kind: ExprKind::Ident(slk), span , id: Default::default() }),
                                            right: Box::new(Expr { kind: ExprKind::Int(1), span , id: Default::default() }),
                                        },
                                        span,
                                     id: Default::default() }),
                                },
                                span,
                             id: Default::default() },
                            BTreeMap::new(),
                        ));
                    }
                }
            }
            _ => {
                if taut_prove::l0::parse_bytes_write_call(value).is_some()
                    && let Some(root) = taut_prove::l0::bytes_length_preserving_root(value, None)
                    && root != name
                {
                    env.bind_bytes_from_expr(name, value, None);
                    let lk = format!("__len__{}", name);
                    let slk = format!("__len__{}", root.replace('.', "__"));
                    smt_int_vars.insert(lk.clone());
                    smt_int_vars.insert(slk.clone());
                    smt_premises.push((
                        Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Eq,
                                left: Box::new(Expr { kind: ExprKind::Ident(lk), span, id: Default::default() }),
                                right: Box::new(Expr { kind: ExprKind::Ident(slk), span, id: Default::default() }),
                            },
                            span,
                            id: Default::default(),
                        },
                        BTreeMap::new(),
                    ));
                    if let ExprKind::Call { callee, args } = &value.kind
                        && let ExprKind::Ident(fname) = &callee.kind
                        && args.len() == 3
                        && let Some(src_sp) = expr_simple_path(&args[0].value)
                        && self.expr_smt_encodable(&args[1].value)
                        && self.expr_smt_encodable(&args[2].value)
                    {
                        let helper = match fname.as_str() {
                            "bytes_write_u16_le" => Some("__smt_bytes_write_u16_le"),
                            "bytes_write_u16_be" => Some("__smt_bytes_write_u16_be"),
                            "bytes_write_u32_le" => Some("__smt_bytes_write_u32_le"),
                            "bytes_write_u32_be" => Some("__smt_bytes_write_u32_be"),
                            "bytes_write_u64_le" => Some("__smt_bytes_write_u64_le"),
                            "bytes_write_u64_be" => Some("__smt_bytes_write_u64_be"),
                            "bytes_set" => Some("__smt_bytes_set_guarded"),
                            _ => None,
                        };
                        if let Some(h) = helper {
                            let src_flat = src_sp.replace('.', "__");
                            smt_premises.push((
                                Self::make_bind_eq(
                                    format!("__arr__{}", name),
                                    Expr {
                                        kind: ExprKind::Call {
                                            callee: Box::new(Expr { kind: ExprKind::Ident(h.into()), span, id: Default::default() }),
                                            args: vec![
                                                CallArg { name: None, value: Expr { kind: ExprKind::Ident(format!("__arr__{}", src_flat)), span, id: Default::default() } },
                                                CallArg { name: None, value: Expr { kind: ExprKind::Ident(format!("__len__{}", src_flat)), span, id: Default::default() } },
                                                CallArg { name: None, value: args[1].value.clone() },
                                                CallArg { name: None, value: args[2].value.clone() },
                                            ],
                                        },
                                        span,
                                        id: Default::default(),
                                    },
                                    span,
                                ),
                                BTreeMap::new(),
                            ));
                        }
                    }
                } else if let Some(sp_src) = expr_simple_path(value) {
                    let eff_name = effective_ty.display_name();
                    if sp_src != name
                        && (eff_name.starts_with("List[")
                            || eff_name.starts_with("Array[")
                            || eff_name == "Text"
                            || eff_name == "Bytes")
                    {
                        let lk = format!("__len__{}", name);
                        let src_flat = sp_src.replace('.', "__");
                        let slk = format!("__len__{}", src_flat);
                        env.set_int(lk.clone(), env.get_int(&slk));
                        env.diffs.insert((lk.clone(), slk.clone()), 0);
                        env.diffs.insert((slk.clone(), lk.clone()), 0);
                        if let Some(prods) = env.product_lbs.get(&slk).cloned() {
                            for (a, b) in prods {
                                env.record_product_lb(lk.clone(), a, b);
                            }
                        }
                        smt_int_vars.insert(lk.clone());
                        smt_int_vars.insert(slk.clone());
                        smt_premises.push((
                            Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Eq,
                                    left: Box::new(Expr { kind: ExprKind::Ident(lk), span , id: Default::default() }),
                                    right: Box::new(Expr { kind: ExprKind::Ident(slk), span , id: Default::default() }),
                                },
                                span,
                             id: Default::default() },
                            BTreeMap::new(),
                        ));
                        let copy_sort = self.container_smt_array_elem_sort(effective_ty);
                        if matches!(
                            copy_sort,
                            Some(
                                crate::smt::SmtArrayElemSort::Int
                                    | crate::smt::SmtArrayElemSort::Bool
                                    | crate::smt::SmtArrayElemSort::Adt(_)
                            )
                        ) {
                            if eff_name == "Bytes" {
                                env.copy_bytes_state(&src_flat, name);
                            }
                            let ak = format!("__arr__{}", name);
                            let sak = format!("__arr__{}", src_flat);
                            smt_premises.push((
                                Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::Eq,
                                        left: Box::new(Expr { kind: ExprKind::Ident(ak), span, id: Default::default() }),
                                        right: Box::new(Expr { kind: ExprKind::Ident(sak), span, id: Default::default() }),
                                    },
                                    span,
                                    id: Default::default(),
                                },
                                BTreeMap::new(),
                            ));
                        }
                        for (ef_name, _) in self.list_elem_record_soa_fields(effective_ty) {
                            smt_premises.push((
                                Self::make_bind_eq(
                                    format!("__arr__{}__f_{}", name, ef_name),
                                    Expr {
                                        kind: ExprKind::Ident(format!("__arr__{}__f_{}", src_flat, ef_name)),
                                        span,
                                        id: Default::default(),
                                    },
                                    span,
                                ),
                                BTreeMap::new(),
                            ));
                        }
                    } else if sp_src != name && self.is_std_int_map_ty(effective_ty) {
                        let src_flat = sp_src.replace('.', "__");
                        smt_premises.push((
                            Self::make_bind_eq(
                                format!("__set__{}", name),
                                Expr { kind: ExprKind::Ident(format!("__set__{}", src_flat)), span, id: Default::default() },
                                span,
                            ),
                            BTreeMap::new(),
                        ));
                        smt_premises.push((
                            Self::make_bind_eq(
                                format!("__arr__map__{}", name),
                                Expr { kind: ExprKind::Ident(format!("__arr__map__{}", src_flat)), span, id: Default::default() },
                                span,
                            ),
                            BTreeMap::new(),
                        ));
                    }
                } else if let ExprKind::Call { callee, args } = &value.kind
                    && self.is_std_int_map_ty(effective_ty)
                    && Self::is_std_map_empty_ctor(callee, args)
                {
                    smt_premises.push((
                        Self::make_bind_eq(
                            format!("__set__{}", name),
                            Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr {
                                        kind: ExprKind::Ident("__smt_const_set".into()),
                                        span,
                                        id: Default::default(),
                                    }),
                                    args: vec![CallArg {
                                        name: None,
                                        value: Expr { kind: ExprKind::Bool(false), span, id: Default::default() },
                                    }],
                                },
                                span,
                                id: Default::default(),
                            },
                            span,
                        ),
                        BTreeMap::new(),
                    ));
                }
            }
        }
    }

    pub(super) fn is_std_map_empty_ctor(callee: &Expr, args: &[CallArg]) -> bool {
        let ExprKind::Field { target, field } = &callee.kind else {
            return false;
        };
        let arity_ok = match field.as_str() {
            "new" => args.is_empty(),
            "with_capacity" | "with_seed" => args.len() == 1,
            "with_capacity_and_seed" => args.len() == 2,
            _ => false,
        };
        if !arity_ok {
            return false;
        }
        let head_is_map = |e: &Expr| -> bool {
            match &e.kind {
                ExprKind::Ident(n) => n == "Map",
                ExprKind::Field { field: f, .. } => f == "Map",
                _ => false,
            }
        };
        match &target.kind {
            ExprKind::GenericInst { expr, .. } => head_is_map(expr),
            _ => head_is_map(target),
        }
    }


    /// Snapshot pre-call length & array facts before an in-place OOP sequence/Bytes mutation
    /// (`xs.push`, `arena.ops.push`, `b.push_u{16,32,64}_{le,be}`, `b.write_u{16,32,64}_{le,be}`, `b.set`).
    pub(super) fn snapshot_oop_seq_mut(
        &self,
        expr: &Expr,
        env: &L0Env,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> Option<OopSeqMutSnap> {
        let ExprKind::Call { callee, args } = &expr.kind else {
            return None;
        };
        let ExprKind::Field { target, field } = &callee.kind else {
            return None;
        };
        if !args.iter().all(|a| a.name.is_none()) {
            return None;
        }
        let lpath = expr_simple_path(target)?;
        let recv_ty = self.resolve_base_type(&self.infer_expr_type(target, var_types));
        let is_bytes = matches!(&recv_ty, TypeExpr::Named { name, .. } if name == "Bytes");
        let is_list = matches!(&recv_ty, TypeExpr::Named { name, .. } if name == "List");
        let is_map = self.is_std_int_map_ty(&recv_ty);
        if !is_list && !is_bytes && !is_map {
            return None;
        }
        let kind = if is_map {
            match (field.as_str(), args.len()) {
                ("set" | "insert", 2) => OopSeqMutKind::MapSet {
                    key: args[0].value.clone(),
                    val: args[1].value.clone(),
                },
                ("remove", 1) => OopSeqMutKind::MapRemove {
                    key: args[0].value.clone(),
                },
                ("clear", 0) => OopSeqMutKind::MapClear,
                ("reserve" | "rehash" | "shrink_to_fit", _) => OopSeqMutKind::MapPreserve,
                _ => return None,
            }
        } else {
            match (field.as_str(), args.len(), is_bytes) {
                ("push", 1, false) => OopSeqMutKind::ListPush(args[0].value.clone()),
                ("pop", 0, false) => OopSeqMutKind::ListPop,
                ("push", 1, true) => OopSeqMutKind::BytesPush {
                    width: 1,
                    helper: "__smt_bytes_push_u8",
                    val: args[0].value.clone(),
                },
                ("push_u16_le", 1, true) => OopSeqMutKind::BytesPush { width: 2, helper: "__smt_bytes_push_u16_le", val: args[0].value.clone() },
                ("push_u16_be", 1, true) => OopSeqMutKind::BytesPush { width: 2, helper: "__smt_bytes_push_u16_be", val: args[0].value.clone() },
                ("push_u32_le", 1, true) => OopSeqMutKind::BytesPush { width: 4, helper: "__smt_bytes_push_u32_le", val: args[0].value.clone() },
                ("push_u32_be", 1, true) => OopSeqMutKind::BytesPush { width: 4, helper: "__smt_bytes_push_u32_be", val: args[0].value.clone() },
                ("push_u64_le", 1, true) => OopSeqMutKind::BytesPush { width: 8, helper: "__smt_bytes_push_u64_le", val: args[0].value.clone() },
                ("push_u64_be", 1, true) => OopSeqMutKind::BytesPush { width: 8, helper: "__smt_bytes_push_u64_be", val: args[0].value.clone() },
                ("write_u16_le", 2, true) => OopSeqMutKind::BytesWrite { helper: "__smt_bytes_write_u16_le", off: args[0].value.clone(), val: args[1].value.clone() },
                ("write_u16_be", 2, true) => OopSeqMutKind::BytesWrite { helper: "__smt_bytes_write_u16_be", off: args[0].value.clone(), val: args[1].value.clone() },
                ("write_u32_le", 2, true) => OopSeqMutKind::BytesWrite { helper: "__smt_bytes_write_u32_le", off: args[0].value.clone(), val: args[1].value.clone() },
                ("write_u32_be", 2, true) => OopSeqMutKind::BytesWrite { helper: "__smt_bytes_write_u32_be", off: args[0].value.clone(), val: args[1].value.clone() },
                ("write_u64_le", 2, true) => OopSeqMutKind::BytesWrite { helper: "__smt_bytes_write_u64_le", off: args[0].value.clone(), val: args[1].value.clone() },
                ("write_u64_be", 2, true) => OopSeqMutKind::BytesWrite { helper: "__smt_bytes_write_u64_be", off: args[0].value.clone(), val: args[1].value.clone() },
                ("set", 2, true) => OopSeqMutKind::BytesWrite { helper: "__smt_bytes_set_guarded", off: args[0].value.clone(), val: args[1].value.clone() },
                ("append", 1, true)
                | ("append_range", 3, true)
                | ("append_text", 1, true)
                | ("push_text", 1, true)
                | ("extend", 1, false) => OopSeqMutKind::SeqGrow,
                _ => return None,
            }
        };
        let flat = lpath.replace('.', "__");
        let lk = format!("__len__{}", flat);
        let ak = format!("__arr__{}", flat);
        let vk = format!("__view__{}", flat);
        let sk = format!("__set__{}", flat);
        let map_ak = format!("__arr__map__{}", flat);
        let elem_ty = match &recv_ty {
            TypeExpr::Named { name, args: targs, .. } if name == "List" => targs.first().cloned(),
            _ => None,
        };
        let soa_field_keys: Vec<String> = self
            .list_elem_record_soa_fields(&recv_ty)
            .into_iter()
            .map(|(ef_name, _)| format!("__arr__{}__f_{}", flat, ef_name))
            .collect();
        let saved_premises: Vec<(Expr, BTreeMap<String, String>)> = smt_premises
            .iter()
            .filter(|(p, s)| {
                premise_mentions_target(p, s, &lk)
                    || premise_mentions_target(p, s, &ak)
                    || premise_mentions_target(p, s, &vk)
                    || premise_mentions_target(p, s, &lpath)
                    || expr_mentions_ident(p, &ak)
                    || expr_mentions_ident(p, &vk)
                    || (is_map
                        && (premise_mentions_target(p, s, &sk)
                            || premise_mentions_target(p, s, &map_ak)
                            || expr_mentions_ident(p, &sk)
                            || expr_mentions_ident(p, &map_ak)))
                    || soa_field_keys
                        .iter()
                        .any(|fk| premise_mentions_target(p, s, fk) || expr_mentions_ident(p, fk))
            })
            .cloned()
            .collect();
        let old_len_diffs: Vec<((String, String), i128)> = env
            .diffs
            .iter()
            .filter(|((a, b), _)| a == &lk || b == &lk)
            .map(|(k, &v)| (k.clone(), v))
            .collect();
        let old_bytes_writes = env.bytes_writes.get(&flat).cloned();
        let old_bytes_base = env.bytes_base.get(&flat).cloned();
        let elem_kind = self
            .fn_state
            .cur_elem_int_kinds
            .get(&lpath)
            .copied()
            .or_else(|| self.container_elem_scalar_kind(&recv_ty));
        Some(OopSeqMutSnap {
            flat,
            lpath,
            old_len: env.get_int(&lk),
            old_len_diffs,
            old_bytes_writes,
            old_bytes_base,
            elem_kind,
            elem_ty,
            kind,
            saved_premises,
        })
    }

    /// Resolves a record field value expression from a pushed/stored record value
    /// (`RecordLit`, `RecordUpdate`, or simple path `e` -> `e.<field>`).
    pub(super) fn resolve_record_field_val_expr(&self, rec_expr: &Expr, field_name: &str, span: Span) -> Option<Expr> {
        match &rec_expr.kind {
            ExprKind::RecordLit { fields, .. } => fields
                .iter()
                .find(|(fnm, _)| fnm == field_name)
                .map(|(_, e)| e.clone()),
            ExprKind::RecordUpdate { base, fields, .. } => {
                if let Some((_, e)) = fields.iter().find(|(fnm, _)| fnm == field_name) {
                    return Some(e.clone());
                }
                self.resolve_record_field_val_expr(base, field_name, span)
            }
            _ => expr_simple_path(rec_expr).map(|p| Expr {
                kind: ExprKind::Ident(format!("{}.{}", p, field_name)),
                span,
                id: Default::default(),
            }),
        }
    }

    /// Unified semantic `List.push` boundary propagation shared by BOTH in-place OOP
    /// (`xs.push(v)`, `self.files.push(FileEntry { ... })`) AND functional assignment
    /// (`xs = push(xs, v)`):
    /// 1. `len(xs) == old_len + 1` (with `old_len >= 0` & shifted difference constraints)
    /// 2. Old prefix `0 <= i < old_len` preserved via SSA McCarthy array `store`
    /// 3. New last element `xs[old_len] == v` (for scalar elements) AND `xs[old_len].f == v.f`
    ///    (for `List[Record]` SoA field arrays `__arr__{flat}__f_{f}`!)
    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_list_push_facts(
        &mut self,
        flat: &str,
        lpath: &str,
        old_len: AbsInt,
        old_len_diffs: Vec<((String, String), i128)>,
        elem_kind: Option<ScalarKind>,
        elem_ty: Option<&TypeExpr>,
        push_val: Expr,
        mut saved_premises: Vec<(Expr, BTreeMap<String, String>)>,
        span: Span,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
    ) {
        self.clear_abstract_var(lpath);
        let lk = format!("__len__{}", flat);
        let ak = format!("__arr__{}", flat);
        let prev_ak = self.fresh_internal_name(&format!("__arr__ssa_{}", flat));
        if let Some(esk) = elem_kind {
            self.fn_state.cur_elem_int_kinds.insert(prev_ak.clone(), esk);
        } else {
            self.copy_elem_int_kind(&prev_ak, lpath);
        }
        let non_neg_old = old_len.refine_interval(Interval {
            min: 0,
            max: i64::MAX as i128,
        });
        env.set_int(
            lk.clone(),
            AbsInt::top().refine_interval(non_neg_old.interval.add(Interval::exact(1))),
        );
        for ((a, b), dv) in old_len_diffs {
            if b == lk {
                if let Some(nd) = dv.checked_sub(1) {
                    env.diffs.entry((a, b)).and_modify(|cur| *cur = (*cur).min(nd)).or_insert(nd);
                }
            } else if a == lk {
                if let Some(nd) = dv.checked_add(1) {
                    env.diffs.entry((a, b)).and_modify(|cur| *cur = (*cur).min(nd)).or_insert(nd);
                }
            }
        }
        let prev_l = self.fresh_internal_name(&format!("__ssa_{}", lk));
        smt_int_vars.insert(lk.clone());
        smt_int_vars.insert(prev_l.clone());

        // Advance SoA field arrays `__arr__{flat}__f_{ef}` for `List[Record]` BEFORE
        // renaming `ak`/`lk` so `arr[i].f` rewrites cleanly to `__smt_list_get(prev_fak, prev_l, i)`.
        let push_val_ty = self.infer_expr_type(&push_val, var_types);
        let resolved_elem_ty = elem_ty
            .map(|t| self.resolve_repr_type(t))
            .unwrap_or_else(|| self.resolve_repr_type(&push_val_ty));
        let elem_esort = self.smt_array_elem_sort_of_ty(&resolved_elem_ty);
        self.fn_state
            .cur_array_elem_sorts
            .insert(ak.clone(), elem_esort.clone());
        self.fn_state
            .cur_array_elem_sorts
            .insert(prev_ak.clone(), elem_esort.clone());
        let mut soa_prevs: Vec<(String, String, String)> = Vec::new();
        for (ef_name, ef_sort) in self.record_elem_soa_fields(&resolved_elem_ty) {
            let fak = format!("__arr__{}__f_{}", flat, ef_name);
            let prev_fak = self.fresh_internal_name(&format!("__arr__ssa_{}__f_{}", flat, ef_name));
            self.fn_state
                .cur_array_elem_sorts
                .insert(fak.clone(), ef_sort.clone());
            self.fn_state
                .cur_array_elem_sorts
                .insert(prev_fak.clone(), ef_sort);
            rename_ident_in_premises(smt_premises, &fak, &prev_fak);
            rename_ident_in_premises(&mut saved_premises, &fak, &prev_fak);
            soa_prevs.push((ef_name, fak, prev_fak));
        }
        rename_ident_in_premises(smt_premises, &ak, &prev_ak);
        rename_ident_in_premises(&mut saved_premises, &ak, &prev_ak);
        rename_ident_in_premises(smt_premises, &lk, &prev_l);
        rename_ident_in_premises(&mut saved_premises, &lk, &prev_l);
        let view_update: Option<(String, String)> = if self.fn_state.cur_uses_list_view
            && elem_esort == crate::smt::SmtArrayElemSort::Int
        {
            let vk = format!("__view__{}", flat);
            let prev_vk = self.fresh_internal_name(&format!("__view__ssa_{}", flat));
            self.fn_state
                .cur_ghost_view_sorts
                .insert(vk.clone(), crate::smt::SmtSort::IntSeq);
            self.fn_state
                .cur_ghost_view_sorts
                .insert(prev_vk.clone(), crate::smt::SmtSort::IntSeq);
            rename_ident_in_premises(smt_premises, &vk, &prev_vk);
            rename_ident_in_premises(&mut saved_premises, &vk, &prev_vk);
            Some((vk, prev_vk))
        } else {
            None
        };
        smt_premises.extend(saved_premises);
        smt_premises.push((
            Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Ge,
                    left: Box::new(Expr { kind: ExprKind::Ident(prev_l.clone()), span, id: Default::default() }),
                    right: Box::new(Expr { kind: ExprKind::Int(0), span, id: Default::default() }),
                },
                span,
                id: Default::default(),
            },
            BTreeMap::new(),
        ));
        smt_premises.push((
            Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Eq,
                    left: Box::new(Expr { kind: ExprKind::Ident(lk.clone()), span, id: Default::default() }),
                    right: Box::new(Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Add,
                            left: Box::new(Expr { kind: ExprKind::Ident(prev_l.clone()), span, id: Default::default() }),
                            right: Box::new(Expr { kind: ExprKind::Int(1), span, id: Default::default() }),
                        },
                        span,
                        id: Default::default(),
                    }),
                },
                span,
                id: Default::default(),
            },
            BTreeMap::new(),
        ));
        let push_val_esort = self.smt_array_elem_sort_of_ty(&push_val_ty);
        if elem_esort != crate::smt::SmtArrayElemSort::Unsupported
            && push_val_esort == elem_esort
            && self.expr_smt_encodable(&push_val)
        {
            let mut val_ren = push_val;
            rename_ident_in_expr(&mut val_ren, &ak, &prev_ak);
            rename_ident_in_expr(&mut val_ren, &lk, &prev_l);
            if let Some((ref vk, ref prev_vk)) = view_update {
                rename_ident_in_expr(&mut val_ren, vk, prev_vk);
                let push_seq = Self::make_ghost_seq_push_expr(
                    Expr { kind: ExprKind::Ident(prev_vk.clone()), span, id: Default::default() },
                    val_ren.clone(),
                    span,
                );
                smt_premises.push((Self::make_bind_eq(vk.clone(), push_seq, span), BTreeMap::new()));
            }
            smt_premises.push((
                Self::make_bind_eq(
                    ak,
                    Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr { kind: ExprKind::Ident("__smt_store".into()), span, id: Default::default() }),
                            args: vec![
                                CallArg { name: None, value: Expr { kind: ExprKind::Ident(prev_ak), span, id: Default::default() } },
                                CallArg { name: None, value: Expr { kind: ExprKind::Ident(prev_l), span, id: Default::default() } },
                                CallArg { name: None, value: val_ren },
                            ],
                        },
                        span,
                        id: Default::default(),
                    },
                    span,
                ),
                BTreeMap::new(),
            ));
        } else if !soa_prevs.is_empty() {
            for (ef_name, fak, prev_fak) in &soa_prevs {
                if let Some(mut fval) = self.resolve_record_field_val_expr(&push_val, ef_name, span)
                    && self.expr_smt_encodable(&fval)
                {
                    for (_, ofak, oprev) in &soa_prevs {
                        rename_ident_in_expr(&mut fval, ofak, oprev);
                    }
                    rename_ident_in_expr(&mut fval, &ak, &prev_ak);
                    rename_ident_in_expr(&mut fval, &lk, &prev_l);
                    smt_premises.push((
                        Self::make_bind_eq(
                            fak.clone(),
                            Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr { kind: ExprKind::Ident("__smt_store".into()), span, id: Default::default() }),
                                    args: vec![
                                        CallArg { name: None, value: Expr { kind: ExprKind::Ident(prev_fak.clone()), span, id: Default::default() } },
                                        CallArg { name: None, value: Expr { kind: ExprKind::Ident(prev_l.clone()), span, id: Default::default() } },
                                        CallArg { name: None, value: fval },
                                    ],
                                },
                                span,
                                id: Default::default(),
                            },
                            span,
                        ),
                        BTreeMap::new(),
                    ));
                }
            }
        }
    }

    /// Apply exact SSA length & array update after an in-place OOP sequence/Bytes/Map mutation,
    /// preserving all sibling SoA record fields and pre-mutation quantified invariants.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_oop_seq_mut(
        &mut self,
        snap: OopSeqMutSnap,
        span: Span,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
    ) {
        let OopSeqMutSnap {
            flat,
            lpath,
            old_len,
            old_len_diffs,
            old_bytes_writes,
            old_bytes_base,
            elem_kind,
            elem_ty,
            kind,
            mut saved_premises,
        } = snap;
        if let OopSeqMutKind::ListPush(push_val) = kind {
            self.apply_list_push_facts(
                &flat,
                &lpath,
                old_len,
                old_len_diffs,
                elem_kind,
                elem_ty.as_ref(),
                push_val,
                saved_premises,
                span,
                env,
                smt_int_vars,
                smt_premises,
                var_types,
            );
            return;
        }
        self.clear_abstract_var(&lpath);
        let lk = format!("__len__{}", flat);
        let ak = format!("__arr__{}", flat);
        let prev_ak = self.fresh_internal_name(&format!("__arr__ssa_{}", flat));
        self.copy_array_elem_sort(&prev_ak, &ak);
        if let Some(esk) = elem_kind {
            self.fn_state.cur_elem_int_kinds.insert(prev_ak.clone(), esk);
        }

        match kind {
            OopSeqMutKind::ListPush(_) => unreachable!(),
            OopSeqMutKind::ListPop => {
                let mut soa_prevs: Vec<(String, String)> = Vec::new();
                if let Some(et) = elem_ty.as_ref() {
                    for (ef_name, ef_sort) in self.record_elem_soa_fields(et) {
                        let fak = format!("__arr__{}__f_{}", flat, ef_name);
                        let prev_fak = self.fresh_internal_name(&format!("__arr__ssa_{}__f_{}", flat, ef_name));
                        self.fn_state
                            .cur_array_elem_sorts
                            .insert(fak.clone(), ef_sort.clone());
                        self.fn_state
                            .cur_array_elem_sorts
                            .insert(prev_fak.clone(), ef_sort);
                        soa_prevs.push((fak, prev_fak));
                    }
                }
                for (fak, prev_fak) in &soa_prevs {
                    rename_ident_in_premises(smt_premises, fak, prev_fak);
                    rename_ident_in_premises(&mut saved_premises, fak, prev_fak);
                }
                if old_len.interval.min >= 1 {
                    env.set_int(
                        lk.clone(),
                        AbsInt::top().refine_interval(old_len.interval.sub(Interval::exact(1))),
                    );
                    for ((a, b), dv) in old_len_diffs {
                        if b == lk {
                            if let Some(nd) = dv.checked_add(1) {
                                env.diffs.entry((a, b)).and_modify(|cur| *cur = (*cur).min(nd)).or_insert(nd);
                            }
                        } else if a == lk {
                            if let Some(nd) = dv.checked_sub(1) {
                                env.diffs.entry((a, b)).and_modify(|cur| *cur = (*cur).min(nd)).or_insert(nd);
                            }
                        }
                    }
                } else {
                    let lo = old_len.interval.min.saturating_sub(1).max(0);
                    let hi = old_len.interval.max.max(0);
                    env.set_int(
                        lk.clone(),
                        AbsInt::top().refine_interval(Interval { min: lo, max: hi }),
                    );
                    for ((a, b), dv) in old_len_diffs {
                        if a == lk {
                            env.diffs.entry((a, b)).and_modify(|cur| *cur = (*cur).min(dv)).or_insert(dv);
                        }
                    }
                }
                let prev_l = self.fresh_internal_name(&format!("__ssa_{}", lk));
                smt_int_vars.insert(lk.clone());
                smt_int_vars.insert(prev_l.clone());
                rename_ident_in_premises(smt_premises, &ak, &prev_ak);
                rename_ident_in_premises(&mut saved_premises, &ak, &prev_ak);
                rename_ident_in_premises(smt_premises, &lk, &prev_l);
                rename_ident_in_premises(&mut saved_premises, &lk, &prev_l);
                if self.fn_state.cur_uses_list_view
                    && matches!(
                        self.fn_state.cur_array_elem_sorts.get(&ak),
                        Some(crate::smt::SmtArrayElemSort::Int)
                    )
                {
                    let vk = format!("__view__{}", flat);
                    let prev_vk = self.fresh_internal_name(&format!("__view__ssa_{}", flat));
                    self.fn_state
                        .cur_ghost_view_sorts
                        .insert(vk.clone(), crate::smt::SmtSort::IntSeq);
                    self.fn_state
                        .cur_ghost_view_sorts
                        .insert(prev_vk.clone(), crate::smt::SmtSort::IntSeq);
                    rename_ident_in_premises(smt_premises, &vk, &prev_vk);
                    rename_ident_in_premises(&mut saved_premises, &vk, &prev_vk);
                    self.seed_list_view_bridge_raw(&vk, &ak, &lk, span, smt_int_vars, smt_premises);
                }
                smt_premises.extend(saved_premises);
                // Pop preserves all remaining prefix elements (guarded by `< lk`).
                if !matches!(
                    self.fn_state.cur_array_elem_sorts.get(&ak),
                    Some(crate::smt::SmtArrayElemSort::Unsupported)
                ) {
                    smt_premises.push((
                        Self::make_bind_eq(
                            ak.clone(),
                            Expr { kind: ExprKind::Ident(prev_ak.clone()), span, id: Default::default() },
                            span,
                        ),
                        BTreeMap::new(),
                    ));
                }
                for (fak, prev_fak) in soa_prevs {
                    smt_premises.push((
                        Self::make_bind_eq(
                            fak,
                            Expr { kind: ExprKind::Ident(prev_fak), span, id: Default::default() },
                            span,
                        ),
                        BTreeMap::new(),
                    ));
                }
                // `lk >= 0` and `lk == (if prev_l > 0 { prev_l - 1 } else { 0 })`
                smt_premises.push((
                    Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Ge,
                            left: Box::new(Expr { kind: ExprKind::Ident(lk.clone()), span, id: Default::default() }),
                            right: Box::new(Expr { kind: ExprKind::Int(0), span, id: Default::default() }),
                        },
                        span,
                        id: Default::default(),
                    },
                    BTreeMap::new(),
                ));
                let eq_dec = Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Eq,
                        left: Box::new(Expr { kind: ExprKind::Ident(lk.clone()), span, id: Default::default() }),
                        right: Box::new(Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Sub,
                                left: Box::new(Expr { kind: ExprKind::Ident(prev_l.clone()), span, id: Default::default() }),
                                right: Box::new(Expr { kind: ExprKind::Int(1), span, id: Default::default() }),
                            },
                            span,
                            id: Default::default(),
                        }),
                    },
                    span,
                    id: Default::default(),
                };
                if old_len.interval.min >= 1 {
                    smt_premises.push((eq_dec, BTreeMap::new()));
                } else {
                    // `(prev_l <= 0 || lk == prev_l - 1) && (prev_l > 0 || lk == 0)`
                    smt_premises.push((
                        Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Or,
                                left: Box::new(Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::Le,
                                        left: Box::new(Expr { kind: ExprKind::Ident(prev_l.clone()), span, id: Default::default() }),
                                        right: Box::new(Expr { kind: ExprKind::Int(0), span, id: Default::default() }),
                                    },
                                    span,
                                    id: Default::default(),
                                }),
                                right: Box::new(eq_dec),
                            },
                            span,
                            id: Default::default(),
                        },
                        BTreeMap::new(),
                    ));
                    smt_premises.push((
                        Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Or,
                                left: Box::new(Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::Gt,
                                        left: Box::new(Expr { kind: ExprKind::Ident(prev_l), span, id: Default::default() }),
                                        right: Box::new(Expr { kind: ExprKind::Int(0), span, id: Default::default() }),
                                    },
                                    span,
                                    id: Default::default(),
                                }),
                                right: Box::new(Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::Eq,
                                        left: Box::new(Expr { kind: ExprKind::Ident(lk), span, id: Default::default() }),
                                        right: Box::new(Expr { kind: ExprKind::Int(0), span, id: Default::default() }),
                                    },
                                    span,
                                    id: Default::default(),
                                }),
                            },
                            span,
                            id: Default::default(),
                        },
                        BTreeMap::new(),
                    ));
                }
            }
            OopSeqMutKind::BytesPush { width, helper, val } => {
                env.set_int(
                    lk.clone(),
                    AbsInt::top().refine_interval(old_len.interval.add(Interval::exact(width as i128))),
                );
                for ((a, b), dv) in old_len_diffs {
                    if b == lk {
                        if let Some(nd) = dv.checked_sub(width as i128) {
                            env.diffs.entry((a, b)).and_modify(|cur| *cur = (*cur).min(nd)).or_insert(nd);
                        }
                    } else if a == lk {
                        if let Some(nd) = dv.checked_add(width as i128) {
                            env.diffs.entry((a, b)).and_modify(|cur| *cur = (*cur).min(nd)).or_insert(nd);
                        }
                    }
                }
                let prev_l = self.fresh_internal_name(&format!("__ssa_{}", lk));
                smt_int_vars.insert(lk.clone());
                smt_int_vars.insert(prev_l.clone());
                rename_ident_in_premises(smt_premises, &ak, &prev_ak);
                rename_ident_in_premises(&mut saved_premises, &ak, &prev_ak);
                rename_ident_in_premises(smt_premises, &lk, &prev_l);
                rename_ident_in_premises(&mut saved_premises, &lk, &prev_l);
                smt_premises.extend(saved_premises);
                smt_premises.push((
                    Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(Expr { kind: ExprKind::Ident(lk.clone()), span, id: Default::default() }),
                            right: Box::new(Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Add,
                                    left: Box::new(Expr { kind: ExprKind::Ident(prev_l.clone()), span, id: Default::default() }),
                                    right: Box::new(Expr { kind: ExprKind::Int(width as i64), span, id: Default::default() }),
                                },
                                span,
                                id: Default::default(),
                            }),
                        },
                        span,
                        id: Default::default(),
                    },
                    BTreeMap::new(),
                ));
                if self.expr_smt_encodable(&val) {
                    let mut val_ren = val;
                    rename_ident_in_expr(&mut val_ren, &ak, &prev_ak);
                    rename_ident_in_expr(&mut val_ren, &lk, &prev_l);
                    smt_premises.push((
                        Self::make_bind_eq(
                            ak,
                            Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr { kind: ExprKind::Ident(helper.into()), span, id: Default::default() }),
                                    args: vec![
                                        CallArg { name: None, value: Expr { kind: ExprKind::Ident(prev_ak), span, id: Default::default() } },
                                        CallArg { name: None, value: Expr { kind: ExprKind::Ident(prev_l), span, id: Default::default() } },
                                        CallArg { name: None, value: val_ren },
                                    ],
                                },
                                span,
                                id: Default::default(),
                            },
                            span,
                        ),
                        BTreeMap::new(),
                    ));
                }
            }
            OopSeqMutKind::BytesWrite { helper, off, val } => {
                // Length-preserving in-place Bytes write: restore exact L0 length, length diffs,
                // and prior disjoint write history, then record the new write in `L0Env` + SMT.
                env.set_int(lk.clone(), old_len);
                for (dk, dv) in old_len_diffs {
                    env.diffs.entry(dk).and_modify(|cur| *cur = (*cur).min(dv)).or_insert(dv);
                }
                if let Some(prev_writes) = old_bytes_writes {
                    env.bytes_writes.insert(flat.clone(), prev_writes);
                }
                if let Some(prev_base) = old_bytes_base {
                    env.bytes_base.insert(flat.clone(), prev_base);
                }
                if let Some((width, is_le)) = taut_prove::l0::parse_bytes_write_op_name(helper) {
                    env.record_bytes_write(&flat, &off, width, is_le, &val, None);
                }
                smt_int_vars.insert(lk.clone());
                rename_ident_in_premises(smt_premises, &ak, &prev_ak);
                rename_ident_in_premises(&mut saved_premises, &ak, &prev_ak);
                smt_premises.extend(saved_premises);
                if self.expr_smt_encodable(&off) && self.expr_smt_encodable(&val) {
                    let mut off_ren = off;
                    let mut val_ren = val;
                    rename_ident_in_expr(&mut off_ren, &ak, &prev_ak);
                    rename_ident_in_expr(&mut val_ren, &ak, &prev_ak);
                    smt_premises.push((
                        Self::make_bind_eq(
                            ak,
                            Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr { kind: ExprKind::Ident(helper.into()), span, id: Default::default() }),
                                    args: vec![
                                        CallArg { name: None, value: Expr { kind: ExprKind::Ident(prev_ak), span, id: Default::default() } },
                                        CallArg { name: None, value: Expr { kind: ExprKind::Ident(lk), span, id: Default::default() } },
                                        CallArg { name: None, value: off_ren },
                                        CallArg { name: None, value: val_ren },
                                    ],
                                },
                                span,
                                id: Default::default(),
                            },
                            span,
                        ),
                        BTreeMap::new(),
                    ));
                }
            }
            OopSeqMutKind::SeqGrow => {
                if let Some(et) = elem_ty.as_ref() {
                    for (ef_name, ef_sort) in self.record_elem_soa_fields(et) {
                        let fak = format!("__arr__{}__f_{}", flat, ef_name);
                        let prev_fak = self.fresh_internal_name(&format!("__arr__ssa_{}__f_{}", flat, ef_name));
                        self.fn_state
                            .cur_array_elem_sorts
                            .insert(fak.clone(), ef_sort.clone());
                        self.fn_state
                            .cur_array_elem_sorts
                            .insert(prev_fak.clone(), ef_sort);
                        rename_ident_in_premises(smt_premises, &fak, &prev_fak);
                        rename_ident_in_premises(&mut saved_premises, &fak, &prev_fak);
                    }
                }
                let lo = old_len.interval.min.max(0);
                env.set_int(lk.clone(), AbsInt::top().refine_interval(Interval { min: lo, max: i128::MAX }));
                for ((a, b), dv) in old_len_diffs {
                    if b == lk {
                        env.diffs.entry((a, b)).and_modify(|cur| *cur = (*cur).min(dv)).or_insert(dv);
                    }
                }
                let prev_l = self.fresh_internal_name(&format!("__ssa_{}", lk));
                smt_int_vars.insert(lk.clone());
                smt_int_vars.insert(prev_l.clone());
                rename_ident_in_premises(smt_premises, &ak, &prev_ak);
                rename_ident_in_premises(&mut saved_premises, &ak, &prev_ak);
                rename_ident_in_premises(smt_premises, &lk, &prev_l);
                rename_ident_in_premises(&mut saved_premises, &lk, &prev_l);
                if self.fn_state.cur_uses_list_view
                    && matches!(
                        self.fn_state.cur_array_elem_sorts.get(&ak),
                        Some(crate::smt::SmtArrayElemSort::Int)
                    )
                {
                    let vk = format!("__view__{}", flat);
                    let prev_vk = self.fresh_internal_name(&format!("__view__ssa_{}", flat));
                    self.fn_state
                        .cur_ghost_view_sorts
                        .insert(vk.clone(), crate::smt::SmtSort::IntSeq);
                    self.fn_state
                        .cur_ghost_view_sorts
                        .insert(prev_vk.clone(), crate::smt::SmtSort::IntSeq);
                    rename_ident_in_premises(smt_premises, &vk, &prev_vk);
                    rename_ident_in_premises(&mut saved_premises, &vk, &prev_vk);
                    self.seed_list_view_bridge_raw(&vk, &ak, &lk, span, smt_int_vars, smt_premises);
                }
                smt_premises.extend(saved_premises);
                smt_premises.push((
                    Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Ge,
                            left: Box::new(Expr { kind: ExprKind::Ident(lk.clone()), span, id: Default::default() }),
                            right: Box::new(Expr { kind: ExprKind::Ident(prev_l), span, id: Default::default() }),
                        },
                        span,
                        id: Default::default(),
                    },
                    BTreeMap::new(),
                ));
            }
            OopSeqMutKind::MapSet { key, val } => {
                let sk = format!("__set__{}", flat);
                let map_ak = format!("__arr__map__{}", flat);
                let prev_sk = self.fresh_internal_name(&format!("__set__ssa_{}", flat));
                let prev_map_ak = self.fresh_internal_name(&format!("__arr__map__ssa_{}", flat));
                rename_ident_in_premises(smt_premises, &sk, &prev_sk);
                rename_ident_in_premises(&mut saved_premises, &sk, &prev_sk);
                rename_ident_in_premises(smt_premises, &map_ak, &prev_map_ak);
                rename_ident_in_premises(&mut saved_premises, &map_ak, &prev_map_ak);
                smt_premises.extend(saved_premises);
                if self.expr_smt_encodable(&key) && self.expr_smt_encodable(&val) {
                    let mut k_ren = key;
                    let mut v_ren = val;
                    rename_ident_in_expr(&mut k_ren, &sk, &prev_sk);
                    rename_ident_in_expr(&mut k_ren, &map_ak, &prev_map_ak);
                    rename_ident_in_expr(&mut v_ren, &sk, &prev_sk);
                    rename_ident_in_expr(&mut v_ren, &map_ak, &prev_map_ak);
                    smt_premises.push((
                        Self::make_bind_eq(
                            sk,
                            Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr { kind: ExprKind::Ident("__smt_set_store".into()), span, id: Default::default() }),
                                    args: vec![
                                        CallArg { name: None, value: Expr { kind: ExprKind::Ident(prev_sk), span, id: Default::default() } },
                                        CallArg { name: None, value: k_ren.clone() },
                                        CallArg { name: None, value: Expr { kind: ExprKind::Bool(true), span, id: Default::default() } },
                                    ],
                                },
                                span,
                                id: Default::default(),
                            },
                            span,
                        ),
                        BTreeMap::new(),
                    ));
                    smt_premises.push((
                        Self::make_bind_eq(
                            map_ak,
                            Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr { kind: ExprKind::Ident("__smt_store".into()), span, id: Default::default() }),
                                    args: vec![
                                        CallArg { name: None, value: Expr { kind: ExprKind::Ident(prev_map_ak), span, id: Default::default() } },
                                        CallArg { name: None, value: k_ren },
                                        CallArg { name: None, value: v_ren },
                                    ],
                                },
                                span,
                                id: Default::default(),
                            },
                            span,
                        ),
                        BTreeMap::new(),
                    ));
                }
            }
            OopSeqMutKind::MapRemove { key } => {
                let sk = format!("__set__{}", flat);
                let map_ak = format!("__arr__map__{}", flat);
                let prev_sk = self.fresh_internal_name(&format!("__set__ssa_{}", flat));
                let prev_map_ak = self.fresh_internal_name(&format!("__arr__map__ssa_{}", flat));
                rename_ident_in_premises(smt_premises, &sk, &prev_sk);
                rename_ident_in_premises(&mut saved_premises, &sk, &prev_sk);
                rename_ident_in_premises(smt_premises, &map_ak, &prev_map_ak);
                rename_ident_in_premises(&mut saved_premises, &map_ak, &prev_map_ak);
                smt_premises.extend(saved_premises);
                if self.expr_smt_encodable(&key) {
                    let mut k_ren = key;
                    rename_ident_in_expr(&mut k_ren, &sk, &prev_sk);
                    rename_ident_in_expr(&mut k_ren, &map_ak, &prev_map_ak);
                    smt_premises.push((
                        Self::make_bind_eq(
                            sk,
                            Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr { kind: ExprKind::Ident("__smt_set_store".into()), span, id: Default::default() }),
                                    args: vec![
                                        CallArg { name: None, value: Expr { kind: ExprKind::Ident(prev_sk), span, id: Default::default() } },
                                        CallArg { name: None, value: k_ren },
                                        CallArg { name: None, value: Expr { kind: ExprKind::Bool(false), span, id: Default::default() } },
                                    ],
                                },
                                span,
                                id: Default::default(),
                            },
                            span,
                        ),
                        BTreeMap::new(),
                    ));
                    smt_premises.push((
                        Self::make_bind_eq(
                            map_ak,
                            Expr { kind: ExprKind::Ident(prev_map_ak), span, id: Default::default() },
                            span,
                        ),
                        BTreeMap::new(),
                    ));
                }
            }
            OopSeqMutKind::MapClear => {
                let sk = format!("__set__{}", flat);
                let map_ak = format!("__arr__map__{}", flat);
                let prev_sk = self.fresh_internal_name(&format!("__set__ssa_{}", flat));
                let prev_map_ak = self.fresh_internal_name(&format!("__arr__map__ssa_{}", flat));
                rename_ident_in_premises(smt_premises, &sk, &prev_sk);
                rename_ident_in_premises(&mut saved_premises, &sk, &prev_sk);
                rename_ident_in_premises(smt_premises, &map_ak, &prev_map_ak);
                rename_ident_in_premises(&mut saved_premises, &map_ak, &prev_map_ak);
                smt_premises.extend(saved_premises);
                smt_premises.push((
                    Self::make_bind_eq(
                        sk,
                        Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr { kind: ExprKind::Ident("__smt_const_set".into()), span, id: Default::default() }),
                                args: vec![CallArg {
                                    name: None,
                                    value: Expr { kind: ExprKind::Bool(false), span, id: Default::default() },
                                }],
                            },
                            span,
                            id: Default::default(),
                        },
                        span,
                    ),
                    BTreeMap::new(),
                ));
            }
            OopSeqMutKind::MapPreserve => {
                let sk = format!("__set__{}", flat);
                let map_ak = format!("__arr__map__{}", flat);
                let prev_sk = self.fresh_internal_name(&format!("__set__ssa_{}", flat));
                let prev_map_ak = self.fresh_internal_name(&format!("__arr__map__ssa_{}", flat));
                rename_ident_in_premises(smt_premises, &sk, &prev_sk);
                rename_ident_in_premises(&mut saved_premises, &sk, &prev_sk);
                rename_ident_in_premises(smt_premises, &map_ak, &prev_map_ak);
                rename_ident_in_premises(&mut saved_premises, &map_ak, &prev_map_ak);
                smt_premises.extend(saved_premises);
                smt_premises.push((
                    Self::make_bind_eq(sk, Expr { kind: ExprKind::Ident(prev_sk), span, id: Default::default() }, span),
                    BTreeMap::new(),
                ));
                smt_premises.push((
                    Self::make_bind_eq(map_ak, Expr { kind: ExprKind::Ident(prev_map_ak), span, id: Default::default() }, span),
                    BTreeMap::new(),
                ));
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn finish_oop_seq_mut_stmt(
        &mut self,
        prev_defer: bool,
        oop_seq_snap: Option<OopSeqMutSnap>,
        span: Span,
        active_mutate: &Option<String>,
        var_types: &BTreeMap<String, TypeExpr>,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        self.fn_state.cur_defer_field_inv_check = prev_defer;
        if let Some(snap) = oop_seq_snap {
            self.apply_oop_seq_mut(snap, span, env, smt_int_vars, smt_premises, var_types);
        }
        let pending = std::mem::take(&mut self.fn_state.pending_inout_field_inv_checks);
        for (fexpr, lbl) in pending {
            self.check_inout_field_parent_invariants(
                &fexpr,
                &lbl,
                active_mutate,
                var_types,
                env,
                smt_int_vars,
                smt_premises,
            );
        }
    }

    pub(super) fn make_ghost_seq_empty_expr(span: Span) -> Expr {
        Expr {
            kind: ExprKind::Call {
                callee: Box::new(Expr {
                    kind: ExprKind::Field {
                        target: Box::new(Expr { kind: ExprKind::Ident("GhostSeq".into()), span, id: Default::default() }),
                        field: "empty".into(),
                    },
                    span,
                    id: Default::default(),
                }),
                args: Vec::new(),
            },
            span,
            id: Default::default(),
        }
    }

    pub(super) fn make_ghost_seq_push_expr(seq_expr: Expr, val_expr: Expr, span: Span) -> Expr {
        Expr {
            kind: ExprKind::Call {
                callee: Box::new(Expr {
                    kind: ExprKind::Field {
                        target: Box::new(seq_expr),
                        field: "push".into(),
                    },
                    span,
                    id: Default::default(),
                }),
                args: vec![CallArg { name: None, value: val_expr }],
            },
            span,
            id: Default::default(),
        }
    }

    pub(super) fn make_ghost_seq_set_expr(seq_expr: Expr, idx_expr: Expr, val_expr: Expr, span: Span) -> Expr {
        Expr {
            kind: ExprKind::Call {
                callee: Box::new(Expr {
                    kind: ExprKind::Field {
                        target: Box::new(seq_expr),
                        field: "set".into(),
                    },
                    span,
                    id: Default::default(),
                }),
                args: vec![
                    CallArg { name: None, value: idx_expr },
                    CallArg { name: None, value: val_expr },
                ],
            },
            span,
            id: Default::default(),
        }
    }

    /// Seeds the sound definitional bridge linking `__view__<flat>` (`GhostSeq`) to
    /// `(__arr__<flat>, __len__<flat>)` via `len(vk) == lk` and
    /// `forall __vk in 0..lk: vk.get(__vk) == ak[__vk]`.
    pub(super) fn seed_list_view_bridge_raw(
        &mut self,
        vk: &str,
        ak: &str,
        lk: &str,
        span: Span,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        self.fn_state
            .cur_ghost_view_sorts
            .insert(vk.to_string(), crate::smt::SmtSort::IntSeq);
        self.fn_state
            .cur_array_elem_sorts
            .entry(ak.to_string())
            .or_insert(crate::smt::SmtArrayElemSort::Int);
        smt_int_vars.insert(lk.to_string());
        let len_eq = Expr {
            kind: ExprKind::Binary {
                op: BinOp::Eq,
                left: Box::new(Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr { kind: ExprKind::Ident("len".into()), span, id: Default::default() }),
                        args: vec![CallArg {
                            name: None,
                            value: Expr { kind: ExprKind::Ident(vk.to_string()), span, id: Default::default() },
                        }],
                    },
                    span,
                    id: Default::default(),
                }),
                right: Box::new(Expr { kind: ExprKind::Ident(lk.to_string()), span, id: Default::default() }),
            },
            span,
            id: Default::default(),
        };
        let elem_bridge = Expr {
            kind: ExprKind::Quantifier {
                is_forall: true,
                var: "__vk".into(),
                var_ty: None,
                triggers: Vec::new(),
                lo: Box::new(Expr { kind: ExprKind::Int(0), span, id: Default::default() }),
                hi: Box::new(Expr { kind: ExprKind::Ident(lk.to_string()), span, id: Default::default() }),
                body: Box::new(Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Eq,
                        left: Box::new(Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr {
                                    kind: ExprKind::Field {
                                        target: Box::new(Expr { kind: ExprKind::Ident(vk.to_string()), span, id: Default::default() }),
                                        field: "get".into(),
                                    },
                                    span,
                                    id: Default::default(),
                                }),
                                args: vec![CallArg {
                                    name: None,
                                    value: Expr { kind: ExprKind::Ident("__vk".into()), span, id: Default::default() },
                                }],
                            },
                            span,
                            id: Default::default(),
                        }),
                        right: Box::new(Expr {
                            kind: ExprKind::Index {
                                target: Box::new(Expr { kind: ExprKind::Ident(ak.to_string()), span, id: Default::default() }),
                                index: Box::new(Expr { kind: ExprKind::Ident("__vk".into()), span, id: Default::default() }),
                            },
                            span,
                            id: Default::default(),
                        }),
                    },
                    span,
                    id: Default::default(),
                }),
            },
            span,
            id: Default::default(),
        };
        smt_premises.push((len_eq, BTreeMap::new()));
        smt_premises.push((elem_bridge, BTreeMap::new()));
    }

    pub(super) fn seed_list_view_bridge(
        &mut self,
        var_path: &str,
        ty: &TypeExpr,
        span: Span,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        if self.container_smt_array_elem_sort(ty) != Some(crate::smt::SmtArrayElemSort::Int) {
            return;
        }
        let flat = var_path.replace('.', "__");
        let vk = format!("__view__{}", flat);
        let ak = format!("__arr__{}", flat);
        let lk = format!("__len__{}", flat);
        self.seed_list_view_bridge_raw(&vk, &ak, &lk, span, smt_int_vars, smt_premises);
    }

    pub(super) fn seed_list_view_old_snapshot(
        &mut self,
        flat_path: &str,
        ty: &TypeExpr,
        span: Span,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        if !self.fn_state.cur_uses_list_view
            || self.container_smt_array_elem_sort(ty) != Some(crate::smt::SmtArrayElemSort::Int)
        {
            return;
        }
        let vk = format!("__view__{}", flat_path);
        let old_vk = format!("__view__old__{}", flat_path);
        self.fn_state.cur_used_idents.insert(old_vk.clone());
        self.fn_state
            .cur_ghost_view_sorts
            .insert(vk.clone(), crate::smt::SmtSort::IntSeq);
        self.fn_state
            .cur_ghost_view_sorts
            .insert(old_vk.clone(), crate::smt::SmtSort::IntSeq);
        smt_premises.push((
            Self::make_bind_eq(
                old_vk,
                Expr { kind: ExprKind::Ident(vk), span, id: Default::default() },
                span,
            ),
            BTreeMap::new(),
        ));
    }
}

pub(super) fn is_list_view_call_expr(callee: &Expr, argc: usize) -> bool {
    if argc != 1 {
        return false;
    }
    let head = match &callee.kind {
        ExprKind::GenericInst { expr, .. } => expr.as_ref(),
        _ => callee,
    };
    match &head.kind {
        ExprKind::Ident(n) => n == "list_view",
        ExprKind::Field { field, .. } => field == "list_view",
        _ => false,
    }
}

pub(super) fn expr_mentions_list_view(expr: &Expr) -> bool {
    struct ViewFinder(bool);
    impl<'ast> AstVisitor<'ast> for ViewFinder {
        fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
        fn visit_pattern(&mut self, _: &'ast Pattern) {}
        fn visit_expr(&mut self, e: &'ast Expr) {
            if self.0 {
                return;
            }
            if let ExprKind::Call { callee, args } = &e.kind
                && is_list_view_call_expr(callee, args.len())
            {
                self.0 = true;
                return;
            }
            if matches!(
                e.kind,
                ExprKind::QuoteExpr(_) | ExprKind::QuoteItems(_) | ExprKind::QuoteMatchArms(_)
            ) {
                return;
            }
            walk_expr(self, e);
        }
    }
    let mut f = ViewFinder(false);
    f.visit_expr(expr);
    f.0
}

pub(super) fn fn_uses_list_view(f: &FnDecl) -> bool {
    if f.name == "list_view" || f.name == "list_view_prefix" {
        return false;
    }
    if f.requires.iter().any(expr_mentions_list_view)
        || f.ensures.iter().any(expr_mentions_list_view)
    {
        return true;
    }
    struct BlockViewFinder(bool);
    impl<'ast> AstVisitor<'ast> for BlockViewFinder {
        fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
        fn visit_pattern(&mut self, _: &'ast Pattern) {}
        fn visit_expr(&mut self, e: &'ast Expr) {
            if self.0 {
                return;
            }
            if let ExprKind::Call { callee, args } = &e.kind
                && is_list_view_call_expr(callee, args.len())
            {
                self.0 = true;
                return;
            }
            if matches!(
                e.kind,
                ExprKind::QuoteExpr(_) | ExprKind::QuoteItems(_) | ExprKind::QuoteMatchArms(_)
            ) {
                return;
            }
            walk_expr(self, e);
        }
    }
    let mut bf = BlockViewFinder(false);
    bf.visit_block(&f.body);
    bf.0
}


pub(super) enum OopSeqMutKind {
    ListPush(Expr),
    ListPop,
    BytesPush { width: usize, helper: &'static str, val: Expr },
    BytesWrite { helper: &'static str, off: Expr, val: Expr },
    SeqGrow,
    MapSet { key: Expr, val: Expr },
    MapRemove { key: Expr },
    MapClear,
    MapPreserve,
}

pub(super) struct OopSeqMutSnap {
    flat: String,
    lpath: String,
    old_len: AbsInt,
    old_len_diffs: Vec<((String, String), i128)>,
    old_bytes_writes: Option<Vec<taut_prove::l0::BytesWriteEntry>>,
    old_bytes_base: Option<String>,
    elem_kind: Option<ScalarKind>,
    elem_ty: Option<TypeExpr>,
    kind: OopSeqMutKind,
    saved_premises: Vec<(Expr, BTreeMap<String, String>)>,
}
