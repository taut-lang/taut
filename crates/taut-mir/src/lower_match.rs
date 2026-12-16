use super::*;

impl<'a> FnLowerer<'a> {
    /// Lowers first-class `Stmt::LetRecord` (`let Rec { f1, f2 = alias, .. } = value`)
    /// directly to a single evaluation of `value` tagged with `DesugarOrigin::LetRecord`,
    /// followed by typed `MirInst::FieldLoad` + `MirInst::StoreLocal` for each non-`_` binding.
    pub(crate) fn lower_let_record_stmt(
        &mut self,
        ty: &TypeExpr,
        fields: &[(String, String, Span)],
        value: &Expr,
        span: Span,
    ) -> bool {
        let resolved_rec_ty = self.resolve_self_ty(ty);
        let prev_exp = self.pending_expected_ast.take();
        self.pending_expected_ast = Some(resolved_rec_ty.clone());
        let res = self.lower_expr(value, None);
        self.pending_expected_ast = prev_exp;
        let Some(v) = res else {
            return false;
        };
        let rec_name = resolve_record_name_ty(&resolved_rec_ty, self.aliases, self.known_records)
            .or_else(|| self.val_records.get(&v).cloned())
            .unwrap_or_else(|| match &resolved_rec_ty {
                TypeExpr::Named { name, .. } => name.clone(),
                _ => resolved_rec_ty.display_name(),
            });
        self.val_records.entry(v).or_insert_with(|| rec_name.clone());
        self.val_ast_types
            .entry(v)
            .or_insert_with(|| resolved_rec_ty.clone());
        self.val_origins.insert(v, DesugarOrigin::LetRecord);
        let short_rec = rec_name.rsplit('.').next().unwrap_or(&rec_name);
        for (fname, bname, fspan) in fields {
            if bname == "_" {
                continue;
            }
            let field_ast = self
                .record_field_ast_types
                .get(&(rec_name.clone(), fname.clone()))
                .or_else(|| {
                    self.record_field_ast_types
                        .get(&(short_rec.to_string(), fname.clone()))
                })
                .cloned();
            let field_mty = self
                .record_field_types
                .get(&(rec_name.clone(), fname.clone()))
                .or_else(|| {
                    self.record_field_types
                        .get(&(short_rec.to_string(), fname.clone()))
                })
                .copied()
                .or_else(|| field_ast.as_ref().map(|t| resolve_mir_type(t, self.aliases)))
                .unwrap_or(MirType::Any);
            let prev_span = self.cur_span;
            self.cur_span = if fspan.line > 0 { *fspan } else { span };
            let fval = self.fresh_val(field_mty);
            self.val_lines.insert(fval, self.cur_span.line as u32);
            self.emit(MirInst::FieldLoad {
                dst: fval,
                target: v,
                field: fname.clone(),
                ty: field_mty,
            });
            let slot = self.alloc_local_slot(bname, field_mty);
            if let Some(at) = field_ast {
                if let Some(rn) = resolve_record_name_ty(&at, self.aliases, self.known_records) {
                    self.val_records.insert(fval, rn.clone());
                    self.local_records.insert(slot.clone(), rn);
                }
                self.val_ast_types.insert(fval, at.clone());
                self.local_ast_types.insert(slot.clone(), at);
            }
            self.emit(MirInst::StoreLocal {
                name: slot,
                val: fval,
            });
            self.cur_span = prev_span;
        }
        true
    }

    pub(crate) fn lower_pattern_test_and_bind(&mut self, val: MirVal, pat: &Pattern, fail_bb: BlockId) {
        match pat {
            Pattern::Wildcard(_) | Pattern::ConstRange { .. } => {}
            Pattern::Int(n, _) => {
                let c = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: c, val: *n });
                let eq = self.fresh_val(MirType::Bool);
                self.emit(MirInst::BinOp {
                    dst: eq,
                    op: "Eq".into(),
                    lhs: val,
                    rhs: c,
                    ty: MirType::Bool,
                    proved_no_overflow: true,
                    proved_nonzero_div: false,
                });
                let ok_bb = self.new_block("pat_ok");
                self.set_term(MirTerminator::Branch {
                    cond: eq,
                    then_bb: ok_bb,
                    then_args: Vec::new(),
                    else_bb: fail_bb,
                    else_args: Vec::new(),
                });
                self.switch_to(ok_bb);
            }
            Pattern::Bool(b, _) => {
                let c = self.fresh_val(MirType::Bool);
                self.emit(MirInst::ConstBool { dst: c, val: *b });
                let eq = self.fresh_val(MirType::Bool);
                self.emit(MirInst::BinOp {
                    dst: eq,
                    op: "Eq".into(),
                    lhs: val,
                    rhs: c,
                    ty: MirType::Bool,
                    proved_no_overflow: true,
                    proved_nonzero_div: false,
                });
                let ok_bb = self.new_block("pat_ok");
                self.set_term(MirTerminator::Branch {
                    cond: eq,
                    then_bb: ok_bb,
                    then_args: Vec::new(),
                    else_bb: fail_bb,
                    else_args: Vec::new(),
                });
                self.switch_to(ok_bb);
            }
            Pattern::Str(s, _) => {
                let c = self.fresh_val(MirType::Text);
                self.emit(MirInst::ConstText { dst: c, val: s.clone() });
                let eq = self.fresh_val(MirType::Bool);
                self.emit(MirInst::BinOp {
                    dst: eq,
                    op: "Eq".into(),
                    lhs: val,
                    rhs: c,
                    ty: MirType::Bool,
                    proved_no_overflow: true,
                    proved_nonzero_div: false,
                });
                let ok_bb = self.new_block("pat_ok");
                self.set_term(MirTerminator::Branch {
                    cond: eq,
                    then_bb: ok_bb,
                    then_args: Vec::new(),
                    else_bb: fail_bb,
                    else_args: Vec::new(),
                });
                self.switch_to(ok_bb);
            }
            Pattern::Ident(name, _) => {
                if let Some((_, 0)) = self.enum_variants.get(name) {
                    let vname = name.rsplit('.').next().unwrap_or(name).to_string();
                    let eq = self.fresh_val(MirType::Bool);
                    self.emit(MirInst::EnumTagEq {
                        dst: eq,
                        target: val,
                        variant: vname,
                    });
                    let ok_bb = self.new_block("pat_ok");
                    self.set_term(MirTerminator::Branch {
                        cond: eq,
                        then_bb: ok_bb,
                        then_args: Vec::new(),
                        else_bb: fail_bb,
                        else_args: Vec::new(),
                    });
                    self.switch_to(ok_bb);
                } else if name != "_" {
                    let ty = self.val_ty(val);
                    let slot = self.alloc_local_slot(name, ty);
                    if let Some(rn) = self.val_records.get(&val).cloned() {
                        self.local_records.insert(slot.clone(), rn);
                    }
                    if let Some(at) = self.val_ast_types.get(&val).cloned() {
                        self.local_ast_types.insert(slot.clone(), at);
                    }
                    self.emit(MirInst::StoreLocal { name: slot, val });
                }
            }
            Pattern::Variant { name, binding, .. } => {
                let vname = name.rsplit('.').next().unwrap_or(name).to_string();
                let eq = self.fresh_val(MirType::Bool);
                self.emit(MirInst::EnumTagEq {
                    dst: eq,
                    target: val,
                    variant: vname.clone(),
                });
                let ok_bb = self.new_block("pat_v_ok");
                self.set_term(MirTerminator::Branch {
                    cond: eq,
                    then_bb: ok_bb,
                    then_args: Vec::new(),
                    else_bb: fail_bb,
                    else_args: Vec::new(),
                });
                self.switch_to(ok_bb);
                if let Some(b) = binding {
                    if b != "_" {
                        let payload_ast = self.val_ast_types.get(&val).cloned().and_then(|at| {
                            match self.resolve_alias_ast(&at) {
                                TypeExpr::Named { name: en, args, .. }
                                    if en == "Option" && vname == "Some" =>
                                {
                                    args.first().cloned()
                                }
                                TypeExpr::Named { name: en, args, .. }
                                    if en == "Result" && vname == "Ok" =>
                                {
                                    args.first().cloned()
                                }
                                TypeExpr::Named { name: en, args, .. }
                                    if en == "Result" && vname == "Err" =>
                                {
                                    args.get(1).cloned()
                                }
                                _ => None,
                            }
                        });
                        let fty = payload_ast
                            .as_ref()
                            .map(|t| resolve_mir_type(t, self.aliases))
                            .unwrap_or(MirType::Any);
                        let fv = self.fresh_val(fty);
                        if let Some(pt) = payload_ast {
                            self.record_val_ast_type(fv, pt);
                        }
                        self.emit(MirInst::EnumFieldLoad {
                            dst: fv,
                            target: val,
                            index: 0,
                            ty: fty,
                        });
                        let slot = self.alloc_local_slot(b, fty);
                        if let Some(rn) = self.val_records.get(&fv).cloned() {
                            self.local_records.insert(slot.clone(), rn);
                        }
                        if let Some(at) = self.val_ast_types.get(&fv).cloned() {
                            self.local_ast_types.insert(slot.clone(), at);
                        }
                        self.emit(MirInst::StoreLocal { name: slot, val: fv });
                    }
                }
            }
            Pattern::VariantMulti { name, patterns, .. } => {
                let vname = name.rsplit('.').next().unwrap_or(name).to_string();
                let eq = self.fresh_val(MirType::Bool);
                self.emit(MirInst::EnumTagEq {
                    dst: eq,
                    target: val,
                    variant: vname.clone(),
                });
                let ok_bb = self.new_block("pat_vm_ok");
                self.set_term(MirTerminator::Branch {
                    cond: eq,
                    then_bb: ok_bb,
                    then_args: Vec::new(),
                    else_bb: fail_bb,
                    else_args: Vec::new(),
                });
                self.switch_to(ok_bb);
                let payload_ast_0 = self.val_ast_types.get(&val).cloned().and_then(|at| {
                    match self.resolve_alias_ast(&at) {
                        TypeExpr::Named { name: en, args, .. }
                            if en == "Option" && vname == "Some" =>
                        {
                            args.first().cloned()
                        }
                        TypeExpr::Named { name: en, args, .. }
                            if en == "Result" && vname == "Ok" =>
                        {
                            args.first().cloned()
                        }
                        TypeExpr::Named { name: en, args, .. }
                            if en == "Result" && vname == "Err" =>
                        {
                            args.get(1).cloned()
                        }
                        _ => None,
                    }
                });
                for (idx, sp) in patterns.iter().enumerate() {
                    let pt = if idx == 0 { payload_ast_0.clone() } else { None };
                    let fty = pt
                        .as_ref()
                        .map(|t| resolve_mir_type(t, self.aliases))
                        .unwrap_or(MirType::Any);
                    let fv = self.fresh_val(fty);
                    if let Some(at) = pt {
                        self.record_val_ast_type(fv, at);
                    }
                    self.emit(MirInst::EnumFieldLoad {
                        dst: fv,
                        target: val,
                        index: idx,
                        ty: fty,
                    });
                    self.lower_pattern_test_and_bind(fv, sp, fail_bb);
                }
            }
            Pattern::Tuple(pats, _) => {
                let tuple_elems = self.val_ast_types.get(&val).cloned().and_then(|at| {
                    match self.resolve_alias_ast(&at) {
                        TypeExpr::Tuple(ts, _) => Some(ts),
                        _ => None,
                    }
                });
                for (idx, sp) in pats.iter().enumerate() {
                    let et = tuple_elems.as_ref().and_then(|ts| ts.get(idx)).cloned();
                    let mty = et
                        .as_ref()
                        .map(|t| resolve_mir_type(t, self.aliases))
                        .unwrap_or(MirType::Any);
                    let ev = self.fresh_val(mty);
                    if let Some(at) = et {
                        self.record_val_ast_type(ev, at);
                    }
                    self.emit(MirInst::TupleLoad {
                        dst: ev,
                        target: val,
                        index: idx,
                        ty: mty,
                    });
                    self.lower_pattern_test_and_bind(ev, sp, fail_bb);
                }
            }
            Pattern::Record { name, fields, .. } => {
                if let Some((_en, vn, fspecs)) = self
                    .resolve_enum_variant_fields_mir(name, self.val_ast_types.get(&val))
                    .cloned()
                {
                    let eq = self.fresh_val(MirType::Bool);
                    self.emit(MirInst::EnumTagEq {
                        dst: eq,
                        target: val,
                        variant: vn,
                    });
                    let ok_bb = self.new_block("pat_er_ok");
                    self.set_term(MirTerminator::Branch {
                        cond: eq,
                        then_bb: ok_bb,
                        then_args: Vec::new(),
                        else_bb: fail_bb,
                        else_args: Vec::new(),
                    });
                    self.switch_to(ok_bb);
                    for (fname, sp) in fields {
                        if let Some((idx, (_, fty, f_ast, _))) = fspecs
                            .iter()
                            .enumerate()
                            .find(|(_, (fnm, _, _, _))| fnm == fname)
                        {
                            let fv = self.fresh_val(*fty);
                            self.record_val_ast_type(fv, f_ast.clone());
                            self.emit(MirInst::EnumFieldLoad {
                                dst: fv,
                                target: val,
                                index: idx,
                                ty: *fty,
                            });
                            self.lower_pattern_test_and_bind(fv, sp, fail_bb);
                        }
                    }
                    return;
                }
                let rname = self.resolve_val_record_name(val);
                for (fname, sp) in fields {
                    let fty = rname
                        .as_ref()
                        .and_then(|rn| {
                            self.record_field_types
                                .get(&(rn.clone(), fname.clone()))
                                .copied()
                        })
                        .unwrap_or(MirType::Any);
                    let fv = self.fresh_val(fty);
                    if let Some(f_ast) = rname.as_ref().and_then(|rn| {
                        self.record_field_ast_types
                            .get(&(rn.clone(), fname.clone()))
                            .cloned()
                    }) {
                        self.record_val_ast_type(fv, f_ast);
                    }
                    self.emit(MirInst::FieldLoad {
                        dst: fv,
                        target: val,
                        field: fname.clone(),
                        ty: fty,
                    });
                    self.lower_pattern_test_and_bind(fv, sp, fail_bb);
                }
            }
            Pattern::Range { start, end, inclusive, .. } => {
                let lo = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: lo, val: *start });
                let hi = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: hi, val: *end });
                let is_u64 = self.val_ty(val).is_u64();
                let c_lo = self.fresh_val(MirType::Bool);
                self.emit(MirInst::BinOp {
                    dst: c_lo,
                    op: if is_u64 { "UGe" } else { "Ge" }.into(),
                    lhs: val,
                    rhs: lo,
                    ty: MirType::Bool,
                    proved_no_overflow: false,
                    proved_nonzero_div: false,
                });
                let c_hi = self.fresh_val(MirType::Bool);
                self.emit(MirInst::BinOp {
                    dst: c_hi,
                    op: match (is_u64, *inclusive) {
                        (true, true) => "ULe",
                        (true, false) => "ULt",
                        (false, true) => "Le",
                        (false, false) => "Lt",
                    }
                    .into(),
                    lhs: val,
                    rhs: hi,
                    ty: MirType::Bool,
                    proved_no_overflow: false,
                    proved_nonzero_div: false,
                });
                let ok = self.fresh_val(MirType::Bool);
                self.emit(MirInst::BinOp {
                    dst: ok,
                    op: "And".into(),
                    lhs: c_lo,
                    rhs: c_hi,
                    ty: MirType::Bool,
                    proved_no_overflow: false,
                    proved_nonzero_div: false,
                });
                let ok_bb = self.new_block("pat_rng_ok");
                self.set_term(MirTerminator::Branch {
                    cond: ok,
                    then_bb: ok_bb,
                    then_args: Vec::new(),
                    else_bb: fail_bb,
                    else_args: Vec::new(),
                });
                self.switch_to(ok_bb);
            }
            Pattern::Bind { name, pat, .. } => {
                self.lower_pattern_test_and_bind(val, pat, fail_bb);
                if name != "_" {
                    let vty = self.val_types.get(&val).copied().unwrap_or(MirType::Any);
                    let slot = self.alloc_local_slot(name, vty);
                    if let Some(rn) = self.val_records.get(&val).cloned() {
                        self.local_records.insert(slot.clone(), rn);
                    }
                    if let Some(at) = self.val_ast_types.get(&val).cloned() {
                        self.local_ast_types.insert(slot.clone(), at);
                    }
                    self.emit(MirInst::StoreLocal { name: slot, val });
                }
            }
        }
    }

    #[inline(never)]
    pub(crate) fn build_combinator_apply_expr(fn_expr: &Expr, arg_exprs: Vec<Expr>, sp: Span) -> Expr {
        if let ExprKind::Lambda { params, body, .. } = &fn_expr.kind {
            if params.len() == arg_exprs.len() {
                let mut stmts = Vec::with_capacity(params.len());
                for (p, a) in params.iter().zip(arg_exprs) {
                    if p.name != "_" {
                        stmts.push(Stmt::Let {
                            name: p.name.clone(),
                            ty: p.ty.clone(),
                            value: a,
                            is_mut: false,
                            span: sp,
                        });
                    } else {
                        stmts.push(Stmt::Expr {
                            expr: a,
                            is_discard: true,
                            span: sp,
                        });
                    }
                }
                return Expr {
                    kind: ExprKind::Block(Block {
                        stmts,
                        tail: Some(body.clone()),
                        span: sp,
                    }),
                    span: sp,
                 id: Default::default() };
            }
        }
        Expr {
            kind: ExprKind::Call {
                callee: Box::new(fn_expr.clone()),
                args: arg_exprs
                    .into_iter()
                    .map(|value| CallArg { name: None, value })
                    .collect(),
            },
            span: sp,
         id: Default::default() }
    }

    /// Lowers zero-import functional combinators (`Option`/`Result`/`List`: `map`, `filter`,
    /// `and_then`, `map_err`, `unwrap_or_else`, `or_else`, `fold`, `any`, `all`) directly into
    /// Shared-MIR control flow with inline lambda beta-reduction so they run natively in
    /// Playground WASM and Shared-MIR without closure heap allocations.
    #[inline(never)]
    pub(crate) fn try_lower_combinator_method(
        &mut self,
        target: &Expr,
        field: &str,
        args: &[CallArg],
        sp: Span,
    ) -> Option<Option<MirVal>> {
        let is_comb = matches!(
            (field, args.len()),
            ("map" | "filter" | "and_then" | "map_err" | "unwrap_or_else" | "or_else" | "any" | "all", 1)
                | ("fold", 2)
        );
        if !is_comb {
            return None;
        }
        let recv_val = match self.lower_expr(target, None) {
            Some(v) => v,
            None => return Some(None),
        };
        // Never shadow user-defined record methods (e.g. a custom `Stream.map` or `Iter.filter`)
        if let Some(rn) = self.val_records.get(&recv_val) {
            if self.fn_ret_types.contains_key(&format!("{}.{}", rn, field)) {
                return None;
            }
        }
        let cid = self.next_val;
        let recv_name = format!("__comb_r_{}", cid);
        let recv_slot = self.alloc_local_slot(&recv_name, self.val_ty(recv_val));
        self.emit(MirInst::StoreLocal {
            name: recv_slot,
            val: recv_val,
        });
        let recv_ident = Expr {
            kind: ExprKind::Ident(recv_name),
            span: sp,
         id: Default::default() };
        let mk_ident = |n: &str| Expr {
            kind: ExprKind::Ident(n.to_string()),
            span: sp,
         id: Default::default() };
        let mk_call = |fname: &str, a: Vec<Expr>| Expr {
            kind: ExprKind::Call {
                callee: Box::new(mk_ident(fname)),
                args: a.into_iter().map(|value| CallArg { name: None, value }).collect(),
            },
            span: sp,
         id: Default::default() };

        let desugared = match field {
            "map" => {
                let fn_e = &args[0].value;
                let v = format!("__cm_v_{}", cid);
                let e = format!("__cm_e_{}", cid);
                let out_n = format!("__cm_out_{}", cid);
                let elem_n = format!("__cm_x_{}", cid);
                let list_loop = Expr {
                    kind: ExprKind::Block(Block {
                        stmts: vec![
                            Stmt::Let {
                                name: out_n.clone(),
                                ty: None,
                                value: Expr { kind: ExprKind::List(Vec::new()), span: sp , id: Default::default() },
                                is_mut: true,
                                span: sp,
                            },
                            Stmt::For {
                                label: None,
                                binding: ForBinding::Ident(elem_n.clone()),
                                iter: recv_ident.clone(),
                                step: None,
                                invariants: Vec::new(),
                                decreases: None,
                                body: Block {
                                    stmts: vec![Stmt::Assign {
                                        target: mk_ident(&out_n),
                                        op: AssignOp::Set,
                                        value: mk_call(
                                            "push",
                                            vec![
                                                mk_ident(&out_n),
                                                Self::build_combinator_apply_expr(fn_e, vec![mk_ident(&elem_n)], sp),
                                            ],
                                        ),
                                        span: sp,
                                     id: Default::default() }],
                                    tail: None,
                                    span: sp,
                                },
                                span: sp,
                            },
                        ],
                        tail: Some(Box::new(mk_ident(&out_n))),
                        span: sp,
                    }),
                    span: sp,
                 id: Default::default() };
                Expr {
                    kind: ExprKind::Match {
                        scrutinee: Box::new(recv_ident),
                        arms: vec![
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Some".into(), binding: Some(v.clone()), span: sp }],
                                guard: None,
                                body: mk_call("Some", vec![Self::build_combinator_apply_expr(fn_e, vec![mk_ident(&v)], sp)]),
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "None".into(), binding: None, span: sp }],
                                guard: None,
                                body: mk_ident("None"),
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Ok".into(), binding: Some(v.clone()), span: sp }],
                                guard: None,
                                body: mk_call("Ok", vec![Self::build_combinator_apply_expr(fn_e, vec![mk_ident(&v)], sp)]),
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Err".into(), binding: Some(e.clone()), span: sp }],
                                guard: None,
                                body: mk_call("Err", vec![mk_ident(&e)]),
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Wildcard(sp)],
                                guard: None,
                                body: list_loop,
                                span: sp,
                            },
                        ],
                    },
                    span: sp,
                 id: Default::default() }
            }
            "filter" => {
                let fn_e = &args[0].value;
                let v = format!("__cf_v_{}", cid);
                let out_n = format!("__cf_out_{}", cid);
                let elem_n = format!("__cf_x_{}", cid);
                let list_loop = Expr {
                    kind: ExprKind::Block(Block {
                        stmts: vec![
                            Stmt::Let {
                                name: out_n.clone(),
                                ty: None,
                                value: Expr { kind: ExprKind::List(Vec::new()), span: sp , id: Default::default() },
                                is_mut: true,
                                span: sp,
                            },
                            Stmt::For {
                                label: None,
                                binding: ForBinding::Ident(elem_n.clone()),
                                iter: recv_ident.clone(),
                                step: None,
                                invariants: Vec::new(),
                                decreases: None,
                                body: Block {
                                    stmts: vec![Stmt::Expr {
                                        expr: Expr {
                                            kind: ExprKind::If {
                                                cond: Box::new(Self::build_combinator_apply_expr(
                                                    fn_e,
                                                    vec![mk_ident(&elem_n)],
                                                    sp,
                                                )),
                                                then_block: Block {
                                                    stmts: vec![Stmt::Assign {
                                                        target: mk_ident(&out_n),
                                                        op: AssignOp::Set,
                                                        value: mk_call("push", vec![mk_ident(&out_n), mk_ident(&elem_n)]),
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
                                    }],
                                    tail: None,
                                    span: sp,
                                },
                                span: sp,
                            },
                        ],
                        tail: Some(Box::new(mk_ident(&out_n))),
                        span: sp,
                    }),
                    span: sp,
                 id: Default::default() };
                Expr {
                    kind: ExprKind::Match {
                        scrutinee: Box::new(recv_ident),
                        arms: vec![
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Some".into(), binding: Some(v.clone()), span: sp }],
                                guard: None,
                                body: Expr {
                                    kind: ExprKind::If {
                                        cond: Box::new(Self::build_combinator_apply_expr(fn_e, vec![mk_ident(&v)], sp)),
                                        then_block: Block {
                                            stmts: Vec::new(),
                                            tail: Some(Box::new(mk_call("Some", vec![mk_ident(&v)]))),
                                            span: sp,
                                        },
                                        else_branch: Some(Box::new(mk_ident("None"))),
                                    },
                                    span: sp,
                                 id: Default::default() },
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "None".into(), binding: None, span: sp }],
                                guard: None,
                                body: mk_ident("None"),
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Wildcard(sp)],
                                guard: None,
                                body: list_loop,
                                span: sp,
                            },
                        ],
                    },
                    span: sp,
                 id: Default::default() }
            }
            "and_then" => {
                let fn_e = &args[0].value;
                let v = format!("__cat_v_{}", cid);
                let e = format!("__cat_e_{}", cid);
                Expr {
                    kind: ExprKind::Match {
                        scrutinee: Box::new(recv_ident),
                        arms: vec![
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Some".into(), binding: Some(v.clone()), span: sp }],
                                guard: None,
                                body: Self::build_combinator_apply_expr(fn_e, vec![mk_ident(&v)], sp),
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "None".into(), binding: None, span: sp }],
                                guard: None,
                                body: mk_ident("None"),
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Ok".into(), binding: Some(v.clone()), span: sp }],
                                guard: None,
                                body: Self::build_combinator_apply_expr(fn_e, vec![mk_ident(&v)], sp),
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Err".into(), binding: Some(e.clone()), span: sp }],
                                guard: None,
                                body: mk_call("Err", vec![mk_ident(&e)]),
                                span: sp,
                            },
                        ],
                    },
                    span: sp,
                 id: Default::default() }
            }
            "map_err" => {
                let fn_e = &args[0].value;
                let v = format!("__cme_v_{}", cid);
                let e = format!("__cme_e_{}", cid);
                Expr {
                    kind: ExprKind::Match {
                        scrutinee: Box::new(recv_ident),
                        arms: vec![
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Ok".into(), binding: Some(v.clone()), span: sp }],
                                guard: None,
                                body: mk_call("Ok", vec![mk_ident(&v)]),
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Err".into(), binding: Some(e.clone()), span: sp }],
                                guard: None,
                                body: mk_call("Err", vec![Self::build_combinator_apply_expr(fn_e, vec![mk_ident(&e)], sp)]),
                                span: sp,
                            },
                        ],
                    },
                    span: sp,
                 id: Default::default() }
            }
            "unwrap_or_else" => {
                let fn_e = &args[0].value;
                let v = format!("__cuoe_v_{}", cid);
                let e = format!("__cuoe_e_{}", cid);
                let none_body = if matches!(&fn_e.kind, ExprKind::Lambda { params, .. } if params.is_empty()) {
                    Self::build_combinator_apply_expr(fn_e, Vec::new(), sp)
                } else {
                    Self::build_combinator_apply_expr(fn_e, Vec::new(), sp)
                };
                let err_body = if matches!(&fn_e.kind, ExprKind::Lambda { params, .. } if params.is_empty()) {
                    Self::build_combinator_apply_expr(fn_e, Vec::new(), sp)
                } else {
                    Self::build_combinator_apply_expr(fn_e, vec![mk_ident(&e)], sp)
                };
                Expr {
                    kind: ExprKind::Match {
                        scrutinee: Box::new(recv_ident),
                        arms: vec![
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Some".into(), binding: Some(v.clone()), span: sp }],
                                guard: None,
                                body: mk_ident(&v),
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "None".into(), binding: None, span: sp }],
                                guard: None,
                                body: none_body,
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Ok".into(), binding: Some(v.clone()), span: sp }],
                                guard: None,
                                body: mk_ident(&v),
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Err".into(), binding: Some(e.clone()), span: sp }],
                                guard: None,
                                body: err_body,
                                span: sp,
                            },
                        ],
                    },
                    span: sp,
                 id: Default::default() }
            }
            "or_else" => {
                let fn_e = &args[0].value;
                let v = format!("__coe_v_{}", cid);
                let e = format!("__coe_e_{}", cid);
                let none_body = Self::build_combinator_apply_expr(fn_e, Vec::new(), sp);
                let err_body = if matches!(&fn_e.kind, ExprKind::Lambda { params, .. } if params.is_empty()) {
                    Self::build_combinator_apply_expr(fn_e, Vec::new(), sp)
                } else {
                    Self::build_combinator_apply_expr(fn_e, vec![mk_ident(&e)], sp)
                };
                Expr {
                    kind: ExprKind::Match {
                        scrutinee: Box::new(recv_ident),
                        arms: vec![
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Some".into(), binding: Some(v.clone()), span: sp }],
                                guard: None,
                                body: mk_call("Some", vec![mk_ident(&v)]),
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "None".into(), binding: None, span: sp }],
                                guard: None,
                                body: none_body,
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Ok".into(), binding: Some(v.clone()), span: sp }],
                                guard: None,
                                body: mk_call("Ok", vec![mk_ident(&v)]),
                                span: sp,
                            },
                            MatchArm {
                                patterns: vec![Pattern::Variant { name: "Err".into(), binding: Some(e.clone()), span: sp }],
                                guard: None,
                                body: err_body,
                                span: sp,
                            },
                        ],
                    },
                    span: sp,
                 id: Default::default() }
            }
            "fold" => {
                let init_e = args[0].value.clone();
                let fn_e = &args[1].value;
                let acc_n = format!("__cfold_acc_{}", cid);
                let elem_n = format!("__cfold_x_{}", cid);
                Expr {
                    kind: ExprKind::Block(Block {
                        stmts: vec![
                            Stmt::Let {
                                name: acc_n.clone(),
                                ty: None,
                                value: init_e,
                                is_mut: true,
                                span: sp,
                            },
                            Stmt::For {
                                label: None,
                                binding: ForBinding::Ident(elem_n.clone()),
                                iter: recv_ident,
                                step: None,
                                invariants: Vec::new(),
                                decreases: None,
                                body: Block {
                                    stmts: vec![Stmt::Assign {
                                        target: mk_ident(&acc_n),
                                        op: AssignOp::Set,
                                        value: Self::build_combinator_apply_expr(
                                            fn_e,
                                            vec![mk_ident(&acc_n), mk_ident(&elem_n)],
                                            sp,
                                        ),
                                        span: sp,
                                     id: Default::default() }],
                                    tail: None,
                                    span: sp,
                                },
                                span: sp,
                            },
                        ],
                        tail: Some(Box::new(mk_ident(&acc_n))),
                        span: sp,
                    }),
                    span: sp,
                 id: Default::default() }
            }
            "any" | "all" => {
                let is_any = field == "any";
                let fn_e = &args[0].value;
                let res_n = format!("__cpred_r_{}", cid);
                let elem_n = format!("__cpred_x_{}", cid);
                let cond_raw = Self::build_combinator_apply_expr(fn_e, vec![mk_ident(&elem_n)], sp);
                let check_cond = if is_any {
                    cond_raw
                } else {
                    Expr {
                        kind: ExprKind::Unary {
                            op: UnOp::Not,
                            expr: Box::new(cond_raw),
                        },
                        span: sp,
                     id: Default::default() }
                };
                Expr {
                    kind: ExprKind::Block(Block {
                        stmts: vec![
                            Stmt::Let {
                                name: res_n.clone(),
                                ty: None,
                                value: Expr { kind: ExprKind::Bool(!is_any), span: sp , id: Default::default() },
                                is_mut: true,
                                span: sp,
                            },
                            Stmt::For {
                                label: None,
                                binding: ForBinding::Ident(elem_n.clone()),
                                iter: recv_ident,
                                step: None,
                                invariants: Vec::new(),
                                decreases: None,
                                body: Block {
                                    stmts: vec![Stmt::Expr {
                                        expr: Expr {
                                            kind: ExprKind::If {
                                                cond: Box::new(check_cond),
                                                then_block: Block {
                                                    stmts: vec![
                                                        Stmt::Assign {
                                                            target: mk_ident(&res_n),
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
                                    }],
                                    tail: None,
                                    span: sp,
                                },
                                span: sp,
                            },
                        ],
                        tail: Some(Box::new(mk_ident(&res_n))),
                        span: sp,
                    }),
                    span: sp,
                 id: Default::default() }
            }
            _ => return None,
        };
        Some(self.lower_expr(&desugared, None))
    }

    pub(crate) fn is_irrefutable_pattern(&self, pat: &Pattern) -> bool {
        match pat {
            Pattern::Wildcard(_) => true,
            Pattern::Ident(name, _) => !matches!(self.enum_variants.get(name), Some((_, 0))),
            Pattern::Tuple(pats, _) => pats.iter().all(|p| self.is_irrefutable_pattern(p)),
            _ => false,
        }
    }

    pub(crate) fn enum_variant_head(&self, pat: &Pattern) -> Option<(String, String)> {
        match pat {
            Pattern::Variant { name, .. } => {
                let short = name.rsplit('.').next().unwrap_or(name);
                if matches!(short, "Some" | "None") {
                    Some(("Option".into(), short.into()))
                } else if matches!(short, "Ok" | "Err") {
                    Some(("Result".into(), short.into()))
                } else {
                    self.enum_variants
                        .get(name)
                        .or_else(|| self.enum_variants.get(short))
                        .map(|(en, _)| (en.clone(), short.into()))
                }
            }
            Pattern::VariantMulti { name, patterns, .. } => {
                if !patterns.iter().all(|p| self.is_irrefutable_pattern(p)) {
                    return None;
                }
                let short = name.rsplit('.').next().unwrap_or(name);
                if matches!(short, "Some" | "None") {
                    Some(("Option".into(), short.into()))
                } else if matches!(short, "Ok" | "Err") {
                    Some(("Result".into(), short.into()))
                } else {
                    self.enum_variants
                        .get(name)
                        .or_else(|| self.enum_variants.get(short))
                        .map(|(en, _)| (en.clone(), short.into()))
                }
            }
            Pattern::Ident(name, _) => {
                if matches!(name.as_str(), "None") {
                    Some(("Option".into(), "None".into()))
                } else {
                    self.enum_variants
                        .get(name)
                        .filter(|(_, arity)| *arity == 0)
                        .map(|(en, _)| (en.clone(), name.clone()))
                }
            }
            Pattern::Record { name, fields, .. } => {
                if !fields.iter().all(|(_, p)| self.is_irrefutable_pattern(p)) {
                    return None;
                }
                self.resolve_enum_variant_fields_mir(name, None)
                    .map(|(en, vn, _)| (en.clone(), vn.clone()))
            }
            Pattern::Bind { pat, .. } => self.enum_variant_head(pat),
            _ => None,
        }
    }

    pub(crate) fn resolve_enum_variant_fields_mir(
        &self,
        name: &str,
        expected_ty: Option<&TypeExpr>,
    ) -> Option<&crate::EnumVariantFieldSpec> {
        if let Some(short) = name.strip_prefix('.') {
            if let Some(exp) = expected_ty
                && let TypeExpr::Named { name: en, .. } = self.resolve_alias_ast(exp)
                && let Some(spec) = self.enum_variant_fields.get(&format!("{}.{}", en, short))
            {
                return Some(spec);
            }
            return self.enum_variant_fields.get(short);
        }
        if name.contains('.') {
            return self.enum_variant_fields.get(name);
        }
        if self.known_records.contains(name) {
            return None;
        }
        if let Some(exp) = expected_ty
            && let TypeExpr::Named { name: en, .. } = self.resolve_alias_ast(exp)
            && let Some(spec) = self.enum_variant_fields.get(&format!("{}.{}", en, name))
        {
            return Some(spec);
        }
        self.enum_variant_fields.get(name)
    }

    pub(crate) fn lower_dot_variant_ident_mir(&mut self, dot_name: &str) -> Option<MirVal> {
        let short = dot_name.strip_prefix('.')?;
        let (ename, vname) = if let Some(exp) = self.pending_expected_ast.clone()
            && let TypeExpr::Named { name: en, .. } = self.resolve_alias_ast(&exp)
        {
            if en == "Option" && short == "None" {
                ("Option".to_string(), "None".to_string())
            } else if self.enum_variants.contains_key(&format!("{}.{}", en, short)) {
                (en, short.to_string())
            } else if let Some((en2, 0)) = self.enum_variants.get(short) {
                (en2.clone(), short.to_string())
            } else {
                return None;
            }
        } else if short == "None" {
            ("Option".to_string(), "None".to_string())
        } else if let Some((en2, 0)) = self.enum_variants.get(short) {
            (en2.clone(), short.to_string())
        } else {
            return None;
        };
        let d = self.fresh_val(MirType::Any);
        self.emit(MirInst::AllocEnum {
            dst: d,
            enum_name: ename,
            variant: vname,
            fields: Vec::new(),
        });
        Some(d)
    }

    pub(crate) fn lower_dot_variant_call_mir(
        &mut self,
        dot_name: &str,
        args: &[CallArg],
        span: Span,
    ) -> Option<MirVal> {
        let short = dot_name.strip_prefix('.')?;
        let ename = if let Some(exp) = self.pending_expected_ast.clone()
            && let TypeExpr::Named { name: en, .. } = self.resolve_alias_ast(&exp)
        {
            if (en == "Option" && short == "Some")
                || (en == "Result" && matches!(short, "Ok" | "Err"))
                || self.enum_variants.contains_key(&format!("{}.{}", en, short))
            {
                en
            } else {
                self.enum_variants.get(short).map(|(e, _)| e.clone())?
            }
        } else {
            self.enum_variants.get(short).map(|(e, _)| e.clone())?
        };
        let mut fvs = Vec::with_capacity(args.len());
        for a in args {
            fvs.push(self.lower_expr(&a.value, None)?);
        }
        let d = self.fresh_val(MirType::Any);
        if ename == "Option" && short == "Some" && fvs.len() == 1 {
            if let Some(ity) = self.val_ast_types.get(&fvs[0]).cloned() {
                self.record_val_ast_type(
                    d,
                    TypeExpr::Named {
                        name: "Option".into(),
                        version: None,
                        args: vec![ity],
                        span,
                    },
                );
            }
        } else {
            self.record_val_ast_type(
                d,
                TypeExpr::Named {
                    name: ename.clone(),
                    version: None,
                    args: Vec::new(),
                    span,
                },
            );
        }
        self.emit(MirInst::AllocEnum {
            dst: d,
            enum_name: ename,
            variant: short.to_string(),
            fields: fvs,
        });
        Some(d)
    }

    pub(crate) fn try_lower_enum_variant_record_lit_mir(
        &mut self,
        eff_name: &str,
        fields: &[(String, Expr)],
        span: Span,
    ) -> Option<Option<MirVal>> {
        let (ename, vname, fspecs) = self
            .resolve_enum_variant_fields_mir(eff_name, self.pending_expected_ast.as_ref())?
            .clone();
        let provided: BTreeMap<&str, &Expr> = fields.iter().map(|(k, v)| (k.as_str(), v)).collect();
        let mut fvs = Vec::with_capacity(fspecs.len());
        for (fnm, fty, _fast, def_opt) in &fspecs {
            let v_opt = if let Some(&fex) = provided.get(fnm.as_str()) {
                self.lower_expr(fex, None)
            } else if let Some(def_e) = def_opt {
                let saved = std::mem::take(&mut self.var_map);
                let r = self.lower_expr(def_e, None);
                self.var_map = saved;
                r
            } else {
                let z = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: z, val: 0 });
                Some(z)
            };
            let Some(mut fv) = v_opt else {
                return Some(None);
            };
            if let Some(spec) = fty.int_spec() {
                fv = self.maybe_normalize_int(fv, spec);
            }
            fvs.push(fv);
        }
        let d = self.fresh_val(MirType::Any);
        self.record_val_ast_type(
            d,
            TypeExpr::Named {
                name: ename.clone(),
                version: None,
                args: Vec::new(),
                span,
            },
        );
        self.emit(MirInst::AllocEnum {
            dst: d,
            enum_name: ename,
            variant: vname,
            fields: fvs,
        });
        Some(Some(d))
    }

    pub(crate) fn lower_opt_chain_wrap_mir(
        &mut self,
        args: &[CallArg],
        span: Span,
    ) -> Option<MirVal> {
        let a0 = args.first()?;
        let iv = self.lower_expr(&a0.value, None)?;
        let inner_ast = self.val_ast_types.get(&iv).cloned();
        if let Some(ref at) = inner_ast
            && matches!(self.resolve_alias_ast(at), TypeExpr::Named { ref name, .. } if name == "Option")
        {
            return Some(iv);
        }
        let d = self.fresh_val(MirType::Any);
        if let Some(at) = inner_ast {
            self.record_val_ast_type(
                d,
                TypeExpr::Named {
                    name: "Option".into(),
                    version: None,
                    args: vec![at],
                    span,
                },
            );
        }
        self.emit(MirInst::AllocEnum {
            dst: d,
            enum_name: "Option".into(),
            variant: "Some".into(),
            fields: vec![iv],
        });
        Some(d)
    }

    pub(crate) fn all_variants_of_enum(&self, enum_name: &str) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        if enum_name == "Option" {
            out.insert("Some".into());
            out.insert("None".into());
            return out;
        }
        if enum_name == "Result" {
            out.insert("Ok".into());
            out.insert("Err".into());
            return out;
        }
        for (k, (en, _)) in self.enum_variants {
            if en == enum_name {
                let short = k.rsplit('.').next().unwrap_or(k);
                out.insert(short.to_string());
            }
        }
        out
    }

    pub(crate) fn lower_general_match(&mut self, sv: MirVal, arms: &[MatchArm]) -> Option<MirVal> {
        let merge_bb = self.new_block("gmatch_merge");
        let mut reaching_arms: Vec<(usize, Option<MirVal>)> = Vec::new();
        let mut exhaustive = false;
        let mut covered_bool_t = false;
        let mut covered_bool_f = false;
        let mut covered_enum_name: Option<String> = None;
        let mut covered_enum_variants: BTreeSet<String> = BTreeSet::new();

        for (arm_idx, arm) in arms.iter().enumerate() {
            let arm_irrefutable = arm.guard.is_none()
                && arm.patterns.iter().any(|p| self.is_irrefutable_pattern(p));
            let mut arm_completes_exhaustive = arm_irrefutable;
            if !arm_completes_exhaustive && arm.guard.is_none() {
                for p in &arm.patterns {
                    match p {
                        Pattern::Bool(true, _) => covered_bool_t = true,
                        Pattern::Bool(false, _) => covered_bool_f = true,
                        _ => {
                            if let Some((en, vname)) = self.enum_variant_head(p) {
                                if covered_enum_name.is_none() {
                                    covered_enum_name = Some(en.clone());
                                }
                                if covered_enum_name.as_deref() == Some(en.as_str()) {
                                    covered_enum_variants.insert(vname);
                                }
                            }
                        }
                    }
                }
                let is_last_arm = arm_idx + 1 == arms.len();
                if is_last_arm && covered_bool_t && covered_bool_f {
                    arm_completes_exhaustive = true;
                } else if is_last_arm {
                    if let Some(ref en) = covered_enum_name {
                        let all_vs = self.all_variants_of_enum(en);
                        if !all_vs.is_empty() && all_vs.is_subset(&covered_enum_variants) {
                            arm_completes_exhaustive = true;
                        }
                    }
                }
            }
            let next_arm_bb = if arm_completes_exhaustive {
                None
            } else {
                Some(self.new_block(format!("gmatch_next_{}", arm_idx)))
            };
            let body_bb = self.new_block(format!("gmatch_body_{}", arm_idx));
            let saved_vars = self.var_map.clone();
            self.local_scopes.push(Vec::new());

            if arm.patterns.len() <= 1 {
                if let Some(pat) = arm.patterns.first() {
                    if let Some(fail_bb) = next_arm_bb {
                        self.lower_pattern_test_and_bind(sv, pat, fail_bb);
                    } else if arm_irrefutable {
                        // Irrefutable pattern: bind without branching to a fail block.
                        self.lower_pattern_test_and_bind(sv, pat, body_bb);
                    } else {
                        // Exhaustive final variant arm: verify tag explicitly and trap via
                        // `__mir_assert(false)` on mismatched dynamic values (zero `Unsupported`,
                        // strictly fail-closed in `eval_mir_fn`, passes `verify_mir_program`).
                        let trap_bb = self.new_block(format!("gmatch_trap_{}", arm_idx));
                        self.lower_pattern_test_and_bind(sv, pat, trap_bb);
                        let after_bind_bb = self.cur_bb;
                        self.switch_to(trap_bb);
                        let f_val = self.fresh_val(MirType::Bool);
                        self.emit(MirInst::ConstBool {
                            dst: f_val,
                            val: false,
                        });
                        let u_val = self.fresh_val(MirType::Unit);
                        self.emit(MirInst::Call {
                            dst: u_val,
                            callee: "__mir_assert".into(),
                            args: vec![f_val],
                            ty: MirType::Unit,
                        });
                        self.set_term(MirTerminator::Return(None));
                        self.cur_bb = after_bind_bb;
                        self.cur_terminated = false;
                    }
                }
                if let Some(g) = &arm.guard {
                    let fail_bb = next_arm_bb.unwrap();
                    if let Some(gv) = self.lower_expr(g, None) {
                        let arm_bound: Vec<String> = self
                            .local_scopes
                            .last()
                            .cloned()
                            .unwrap_or_default()
                            .into_iter()
                            .filter(|sl| self.slot_may_need_drop(sl))
                            .collect();
                        let else_tgt = if arm_bound.is_empty() {
                            fail_bb
                        } else {
                            self.new_block(format!("gmatch_gfail_{}", arm_idx))
                        };
                        self.set_term(MirTerminator::Branch {
                            cond: gv,
                            then_bb: body_bb,
                            then_args: Vec::new(),
                            else_bb: else_tgt,
                            else_args: Vec::new(),
                        });
                        if !arm_bound.is_empty() {
                            self.switch_to(else_tgt);
                            self.emit_drop_locals_slice(&arm_bound);
                            self.set_term(MirTerminator::Jump {
                                target: fail_bb,
                                args: Vec::new(),
                            });
                        }
                    }
                } else {
                    self.set_term(MirTerminator::Jump {
                        target: body_bb,
                        args: Vec::new(),
                    });
                }
            } else {
                // Or-pattern arm: try each sub-pattern in sequence; any match jumps to `guard_or_body`.
                let guard_bb = if arm.guard.is_some() {
                    self.new_block(format!("gmatch_guard_{}", arm_idx))
                } else {
                    body_bb
                };
                for (pi, pat) in arm.patterns.iter().enumerate() {
                    let is_last = pi + 1 == arm.patterns.len();
                    let fail_bb = if is_last {
                        next_arm_bb.unwrap_or(guard_bb)
                    } else {
                        self.new_block(format!("gmatch_or_{}_{}", arm_idx, pi))
                    };
                    self.var_map = saved_vars.clone();
                    self.lower_pattern_test_and_bind(sv, pat, fail_bb);
                    self.set_term(MirTerminator::Jump {
                        target: guard_bb,
                        args: Vec::new(),
                    });
                    if !is_last {
                        self.switch_to(fail_bb);
                    }
                }
                if let Some(g) = &arm.guard {
                    let fail_bb = next_arm_bb.unwrap();
                    self.switch_to(guard_bb);
                    if let Some(gv) = self.lower_expr(g, None) {
                        self.set_term(MirTerminator::Branch {
                            cond: gv,
                            then_bb: body_bb,
                            then_args: Vec::new(),
                            else_bb: fail_bb,
                            else_args: Vec::new(),
                        });
                    }
                }
            }

            self.switch_to(body_bb);
            let av = self.lower_expr(&arm.body, None);
            let arm_locals = self.local_scopes.pop().unwrap_or_default();
            if !self.cur_terminated {
                self.emit_drop_locals_slice(&arm_locals);
            }
            self.var_map = saved_vars;
            if !self.cur_terminated {
                reaching_arms.push((self.cur_bb, av));
            }
            if let Some(nxt) = next_arm_bb {
                self.switch_to(nxt);
            } else {
                exhaustive = true;
                break;
            }
        }

        if !exhaustive {
            self.emit(MirInst::Trap {
                reason: "non-exhaustive match fallthrough".into(),
            });
            self.set_term(MirTerminator::Unreachable);
        }

        if reaching_arms.is_empty() {
            self.cur_terminated = true;
            return None;
        }
        let mut res_ty = MirType::Any;
        for (_, opt_v) in &reaching_arms {
            if let Some(v) = opt_v {
                res_ty = res_ty.unify(self.val_ty(*v));
            } else {
                res_ty = res_ty.unify(MirType::Unit);
            }
        }
        if res_ty == MirType::Unit {
            for (arm_end, _) in reaching_arms {
                self.blocks[arm_end].term = MirTerminator::Jump {
                    target: merge_bb,
                    args: Vec::new(),
                };
            }
            self.switch_to(merge_bb);
            Some(self.emit_unit())
        } else {
            let merge_param = self.add_block_param(merge_bb, res_ty);
            let mut arm_vals = Vec::with_capacity(reaching_arms.len());
            for (arm_end, opt_v) in reaching_arms {
                let arg = opt_v.unwrap_or_else(|| {
                    self.switch_to(BlockId(arm_end as u32));
                    self.emit_unit()
                });
                arm_vals.push(arg);
                self.blocks[arm_end].term = MirTerminator::Jump {
                    target: merge_bb,
                    args: vec![arg],
                };
            }
            self.propagate_merge_meta(merge_param, &arm_vals);
            self.switch_to(merge_bb);
            Some(merge_param)
        }
    }
}


pub(crate) fn can_lower_scalar_match(sv_ty: MirType, arms: &[MatchArm]) -> bool {
    if !(sv_ty.is_int_like() || sv_ty == MirType::Bool) || arms.is_empty() {
        return false;
    }
    for arm in arms {
        if arm.patterns.is_empty() {
            return false;
        }
        if arm.patterns.len() == 1 {
            let ok = match &arm.patterns[0] {
                Pattern::Wildcard(_) | Pattern::Ident(_, _) => true,
                Pattern::Int(_, _) | Pattern::Range { .. } => sv_ty.is_int_like(),
                Pattern::Bool(_, _) => sv_ty == MirType::Bool,
                _ => false,
            };
            if !ok {
                return false;
            }
        } else {
            // Multi-patterns (`p1 | p2`) support only scalar literals and wildcards (no bindings).
            for p in &arm.patterns {
                let ok = match p {
                    Pattern::Wildcard(_) => true,
                    Pattern::Int(_, _) | Pattern::Range { .. } => sv_ty.is_int_like(),
                    Pattern::Bool(_, _) => sv_ty == MirType::Bool,
                    _ => false,
                };
                if !ok {
                    return false;
                }
            }
        }
    }
    true
}

pub(crate) fn assign_op_mir_name(op: AssignOp, is_u64: bool) -> &'static str {
    match op {
        AssignOp::Set => "Set",
        AssignOp::AddSet => "Add",
        AssignOp::SubSet => "Sub",
        AssignOp::MulSet => "Mul",
        AssignOp::DivSet => if is_u64 { "UDiv" } else { "Div" },
        AssignOp::BitAndSet => "BitAnd",
        AssignOp::BitOrSet => "BitOr",
        AssignOp::BitXorSet => "BitXor",
        AssignOp::ShlSet => "Shl",
        AssignOp::ShrSet => if is_u64 { "UShr" } else { "Shr" },
    }
}

pub(crate) fn binop_mir_name(op: BinOp, is_u64: bool) -> &'static str {
    match op {
        BinOp::Add => "Add",
        BinOp::Sub => "Sub",
        BinOp::Mul => "Mul",
        BinOp::Div => if is_u64 { "UDiv" } else { "Div" },
        BinOp::Mod => if is_u64 { "UMod" } else { "Mod" },
        BinOp::MatMul => "MatMul",
        BinOp::Eq => "Eq",
        BinOp::Ne => "Ne",
        BinOp::Lt => if is_u64 { "ULt" } else { "Lt" },
        BinOp::Le => if is_u64 { "ULe" } else { "Le" },
        BinOp::Gt => if is_u64 { "UGt" } else { "Gt" },
        BinOp::Ge => if is_u64 { "UGe" } else { "Ge" },
        BinOp::And => "And",
        BinOp::Or => "Or",
        BinOp::Implies => "Implies",
        BinOp::Concat => "Concat",
        BinOp::BitAnd => "BitAnd",
        BinOp::BitOr => "BitOr",
        BinOp::BitXor => "BitXor",
        BinOp::Shl => "Shl",
        BinOp::Shr => if is_u64 { "UShr" } else { "Shr" },
    }
}

/// Removes basic blocks unreachable from `bb0`, compacts remaining `BlockId`s, and remaps
/// `MirLoopInfo`, `inst_spans`, and `term_spans` block references accordingly.
pub(crate) fn prune_unreachable_blocks(
    blocks: Vec<BasicBlock>,
    loops: Vec<MirLoopInfo>,
    inst_spans: BTreeMap<(BlockId, usize), Span>,
    term_spans: BTreeMap<BlockId, Span>,
) -> (
    Vec<BasicBlock>,
    Vec<MirLoopInfo>,
    BTreeMap<(BlockId, usize), Span>,
    BTreeMap<BlockId, Span>,
) {
    let n = blocks.len();
    if n == 0 {
        return (blocks, Vec::new(), BTreeMap::new(), BTreeMap::new());
    }
    let mut reachable = vec![false; n];
    let mut q = VecDeque::new();
    reachable[0] = true;
    q.push_back(0usize);
    while let Some(bi) = q.pop_front() {
        for (target, _) in verify::terminator_edges(&blocks[bi].term) {
            let ti = target.0 as usize;
            if ti < n && !reachable[ti] {
                reachable[ti] = true;
                q.push_back(ti);
            }
        }
    }
    let mut remap: Vec<Option<BlockId>> = vec![None; n];
    let mut next_id = 0u32;
    for (bi, &is_r) in reachable.iter().enumerate() {
        if is_r {
            remap[bi] = Some(BlockId(next_id));
            next_id += 1;
        }
    }
    let mut out = Vec::with_capacity(next_id as usize);
    for (bi, mut bb) in blocks.into_iter().enumerate() {
        let Some(new_id) = remap[bi] else {
            continue;
        };
        bb.id = new_id;
        match &mut bb.term {
            MirTerminator::Jump { target, .. } => {
                if let Some(nt) = remap.get(target.0 as usize).copied().flatten() {
                    *target = nt;
                }
            }
            MirTerminator::Branch { then_bb, else_bb, .. } => {
                if let Some(nt) = remap.get(then_bb.0 as usize).copied().flatten() {
                    *then_bb = nt;
                }
                if let Some(ne) = remap.get(else_bb.0 as usize).copied().flatten() {
                    *else_bb = ne;
                }
            }
            MirTerminator::Return(_) | MirTerminator::Unreachable => {}
        }
        out.push(bb);
    }
    let mut out_loops = Vec::with_capacity(loops.len());
    for lp in loops {
        let Some(new_hdr) = remap.get(lp.hdr_bb.0 as usize).copied().flatten() else {
            continue;
        };
        let new_body = lp
            .body_bb
            .and_then(|b| remap.get(b.0 as usize).copied().flatten());
        let new_exit = lp
            .exit_bb
            .and_then(|b| remap.get(b.0 as usize).copied().flatten());
        let mut new_cond_blocks = BTreeSet::new();
        for b in lp.cond_blocks {
            if let Some(nb) = remap.get(b.0 as usize).copied().flatten() {
                new_cond_blocks.insert(nb);
            }
        }
        let mut new_blocks = BTreeSet::new();
        for b in lp.loop_blocks {
            if let Some(nb) = remap.get(b.0 as usize).copied().flatten() {
                new_blocks.insert(nb);
            }
        }
        out_loops.push(MirLoopInfo {
            hdr_bb: new_hdr,
            body_bb: new_body,
            exit_bb: new_exit,
            cond_blocks: new_cond_blocks,
            loop_blocks: new_blocks,
            entry_var_map: lp.entry_var_map,
            has_break: lp.has_break,
            has_continue: lp.has_continue,
            has_nested_loop: lp.has_nested_loop,
            cond_has_side_effect_or_exit: lp.cond_has_side_effect_or_exit,
            invariants: lp.invariants,
            decreases: lp.decreases,
        });
    }
    let mut out_inst_spans = BTreeMap::new();
    for ((old_bb, idx), sp) in inst_spans {
        if let Some(new_bb) = remap.get(old_bb.0 as usize).copied().flatten() {
            out_inst_spans.insert((new_bb, idx), sp);
        }
    }
    let mut out_term_spans = BTreeMap::new();
    for (old_bb, sp) in term_spans {
        if let Some(new_bb) = remap.get(old_bb.0 as usize).copied().flatten() {
            out_term_spans.insert(new_bb, sp);
        }
    }
    (out, out_loops, out_inst_spans, out_term_spans)
}

/// Collects the **resolved lexical slot IDs** (via `var_map`, never raw source spellings) of all
/// outer variables referenced inside `blk`, respecting inner `let` shadowing.
pub(crate) fn collect_bound_slots_in_block(
    var_map: &BTreeMap<String, String>,
    blk: &Block,
    out: &mut BTreeSet<String>,
) {
    let mut scope = var_map.clone();
    for st in &blk.stmts {
        match st {
            Stmt::Let { name, value, .. } => {
                collect_bound_slots_in_expr(&scope, value, out);
                scope.remove(name);
            }
            Stmt::LetTuple { names, value, .. } => {
                collect_bound_slots_in_expr(&scope, value, out);
                for n in names {
                    scope.remove(n);
                }
            }
            Stmt::LetRecord { fields, value, .. } => {
                collect_bound_slots_in_expr(&scope, value, out);
                for (_, bname, _) in fields {
                    scope.remove(bname);
                }
            }
            Stmt::Assign { target, value, .. } => {
                collect_bound_slots_in_expr(&scope, target, out);
                collect_bound_slots_in_expr(&scope, value, out);
            }
            Stmt::Return { value: Some(v), .. } => collect_bound_slots_in_expr(&scope, v, out),
            Stmt::Expr { expr, .. } | Stmt::Assert { cond: expr, .. } => {
                collect_bound_slots_in_expr(&scope, expr, out)
            }
            Stmt::While { cond, body, .. } => {
                collect_bound_slots_in_expr(&scope, cond, out);
                collect_bound_slots_in_block(&scope, body, out);
            }
            Stmt::For { binding, iter, body, .. } => {
                collect_bound_slots_in_expr(&scope, iter, out);
                let mut inner_scope = scope.clone();
                match binding {
                    ForBinding::Ident(v) => {
                        inner_scope.remove(v);
                    }
                    ForBinding::Tuple(vs) => {
                        for v in vs {
                            inner_scope.remove(v);
                        }
                    }
                }
                collect_bound_slots_in_block(&inner_scope, body, out);
            }
            Stmt::Phase { target, body, .. } => {
                if let Some(slot) = scope.get(target) {
                    out.insert(slot.clone());
                }
                collect_bound_slots_in_block(&scope, body, out);
            }
            Stmt::Defer { body, .. } | Stmt::Ghost { body, .. } => {
                collect_bound_slots_in_block(&scope, body, out);
            }
            Stmt::Return { value: None, .. } | Stmt::Break { .. } | Stmt::Continue { .. } => {}
        }
    }
    if let Some(t) = &blk.tail {
        collect_bound_slots_in_expr(&scope, t, out);
    }
}

pub(crate) fn collect_bound_slots_in_expr(
    var_map: &BTreeMap<String, String>,
    expr: &Expr,
    out: &mut BTreeSet<String>,
) {
    match &expr.kind {
        ExprKind::Ident(s) => {
            if let Some(slot) = var_map.get(s) {
                out.insert(slot.clone());
            }
        }
        ExprKind::Binary { left, right, .. } | ExprKind::Range { start: left, end: right } => {
            collect_bound_slots_in_expr(var_map, left, out);
            collect_bound_slots_in_expr(var_map, right, out);
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Await(e)
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::GenericInst { expr: e, .. }
        | ExprKind::Old(e)
        | ExprKind::ArrayRepeat { value: e, .. }
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::MatchPred { scrutinee: e, .. } => collect_bound_slots_in_expr(var_map, e, out),
        ExprKind::Index { target, index } => {
            collect_bound_slots_in_expr(var_map, target, out);
            collect_bound_slots_in_expr(var_map, index, out);
        }
        ExprKind::Call { callee, args } => {
            collect_bound_slots_in_expr(var_map, callee, out);
            for a in args {
                collect_bound_slots_in_expr(var_map, &a.value, out);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                collect_bound_slots_in_expr(var_map, v, out);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            collect_bound_slots_in_expr(var_map, base, out);
            for (_, v) in fields {
                collect_bound_slots_in_expr(var_map, v, out);
            }
        }
        ExprKind::List(es) | ExprKind::Tuple(es) | ExprKind::MacroCall { args: es, .. } => {
            for e in es {
                collect_bound_slots_in_expr(var_map, e, out);
            }
        }
        ExprKind::If { cond, then_block, else_branch }
        | ExprKind::ComptimeIf { cond, then_block, else_branch } => {
            collect_bound_slots_in_expr(var_map, cond, out);
            collect_bound_slots_in_block(var_map, then_block, out);
            if let Some(eb) = else_branch {
                collect_bound_slots_in_expr(var_map, eb, out);
            }
        }
        ExprKind::ComptimeFor { binding, iter, body } => {
            collect_bound_slots_in_expr(var_map, iter, out);
            let mut inner = var_map.clone();
            inner.remove(binding);
            collect_bound_slots_in_block(&inner, body, out);
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_bound_slots_in_expr(var_map, scrutinee, out);
            for a in arms {
                if let Some(g) = &a.guard {
                    collect_bound_slots_in_expr(var_map, g, out);
                }
                collect_bound_slots_in_expr(var_map, &a.body, out);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
            collect_bound_slots_in_block(var_map, b, out)
        }
        ExprKind::Lambda { params, body, .. } => {
            let mut inner = var_map.clone();
            for p in params {
                inner.remove(&p.name);
            }
            collect_bound_slots_in_expr(&inner, body, out);
        }
        ExprKind::Quantifier { var, lo, hi, body, .. } => {
            collect_bound_slots_in_expr(var_map, lo, out);
            collect_bound_slots_in_expr(var_map, hi, out);
            let mut inner = var_map.clone();
            inner.remove(var);
            collect_bound_slots_in_expr(&inner, body, out);
        }
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::CStr(_)
        | ExprKind::ByteStr(_)
        | ExprKind::UnitValue { .. }
        | ExprKind::QuoteExpr(_)
        | ExprKind::QuoteItems(_)
        | ExprKind::QuoteMatchArms(_) => {}
    }
}

