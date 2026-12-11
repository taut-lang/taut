use super::*;

impl<'a> FnLowerer<'a> {
    /// Lowers an expression to `Some(MirVal)` if normal control flow continues,
    /// or `None` if evaluating the expression unconditionally terminated (e.g. `return`).
    pub(crate) fn lower_expr(&mut self, expr: &Expr, bind_name: Option<&str>) -> Option<MirVal> {
        if self.cur_terminated {
            return None;
        }
        let prev_span = self.cur_span;
        if expr.span.line > 0 {
            self.cur_span = expr.span;
        }
        let res = self.lower_expr_inner(expr, bind_name);
        if let Some(v) = res {
            if expr.span.line > 0 {
                self.val_spans.entry(v).or_insert(expr.span);
            }
            if expr.id.is_valid() {
                if let Some(prov) = self.node_provenance.get(&expr.id) {
                    if let Some(orig) = prov.desugar_origin {
                        self.val_origins.entry(v).or_insert(orig);
                    }
                }
            }
        }
        self.cur_span = prev_span;
        res
    }

    fn lower_expr_inner(&mut self, expr: &Expr, bind_name: Option<&str>) -> Option<MirVal> {
        match &expr.kind {
            ExprKind::Int(n) => {
                let d = self.fresh_val(MirType::Int);
                self.val_is_int_lit.insert(d);
                self.emit(MirInst::ConstInt { dst: d, val: *n });
                Some(d)
            }
            ExprKind::Float(x) => {
                let d = self.fresh_val(MirType::Float);
                self.emit(MirInst::ConstFloat { dst: d, val: *x });
                Some(d)
            }
            ExprKind::Bool(b) => {
                let d = self.fresh_val(MirType::Bool);
                self.emit(MirInst::ConstBool { dst: d, val: *b });
                Some(d)
            }
            ExprKind::Str(s) => {
                let d = self.fresh_val(MirType::Text);
                self.emit(MirInst::ConstText { dst: d, val: s.clone() });
                Some(d)
            }
            ExprKind::Ident(name) => {
                // 1. Local variable / parameter takes lexical precedence
                if self.var_map.contains_key(name) {
                    return Some(self.record_load(name, expr.id));
                }
                // 2. Top-level scalar `const`
                if let Some(cv) = self.const_values.get(name) {
                    return Some(match cv {
                        MirConst::Int(n) => {
                            let d = self.fresh_val(MirType::Int);
                            self.val_is_int_lit.insert(d);
                            self.emit(MirInst::ConstInt { dst: d, val: *n });
                            d
                        }
                        MirConst::Bool(b) => {
                            let d = self.fresh_val(MirType::Bool);
                            self.emit(MirInst::ConstBool { dst: d, val: *b });
                            d
                        }
                        MirConst::Float(x) => {
                            let d = self.fresh_val(MirType::Float);
                            self.emit(MirInst::ConstFloat { dst: d, val: *x });
                            d
                        }
                        MirConst::Text(s) => {
                            let d = self.fresh_val(MirType::Text);
                            self.emit(MirInst::ConstText { dst: d, val: s.clone() });
                            d
                        }
                    });
                }
                if let Some(cexpr) = self.const_exprs.get(name).cloned() {
                    return self.lower_expr(&cexpr, bind_name);
                }
                // 3. Unit enum variant (`None`, `TermNone`, `Expire`, ...)
                if let Some((enum_name, arity)) = self.enum_variants.get(name) {
                    if *arity == 0 {
                        let d = self.fresh_val(MirType::Any);
                        self.emit(MirInst::AllocEnum {
                            dst: d,
                            enum_name: enum_name.clone(),
                            variant: name.clone(),
                            fields: Vec::new(),
                        });
                        return Some(d);
                    }
                }
                Some(self.record_load(name, expr.id))
            }
            ExprKind::Binary { op, left, right }
                if matches!(op, BinOp::And | BinOp::Or | BinOp::Implies) =>
            {
                // True short-circuit lowering via CFG branching + MLIR block arguments:
                // RHS is evaluated ONLY when LHS does not short-circuit!
                let lv = self.lower_expr(left, None)?;
                let rhs_bb = self.new_block(match op {
                    BinOp::And => "and_rhs",
                    BinOp::Or => "or_rhs",
                    BinOp::Implies => "imp_rhs",
                    _ => "sc_rhs",
                });
                let merge_bb = self.new_block(match op {
                    BinOp::And => "and_merge",
                    BinOp::Or => "or_merge",
                    BinOp::Implies => "imp_merge",
                    _ => "sc_merge",
                });
                let res_param = self.add_block_param(merge_bb, MirType::Bool);
                match op {
                    BinOp::And => {
                        let sc_false = self.fresh_val(MirType::Bool);
                        self.emit(MirInst::ConstBool { dst: sc_false, val: false });
                        self.set_term(MirTerminator::Branch {
                            cond: lv,
                            then_bb: rhs_bb,
                            then_args: Vec::new(),
                            else_bb: merge_bb,
                            else_args: vec![sc_false],
                        });
                    }
                    BinOp::Or => {
                        let sc_true = self.fresh_val(MirType::Bool);
                        self.emit(MirInst::ConstBool { dst: sc_true, val: true });
                        self.set_term(MirTerminator::Branch {
                            cond: lv,
                            then_bb: merge_bb,
                            then_args: vec![sc_true],
                            else_bb: rhs_bb,
                            else_args: Vec::new(),
                        });
                    }
                    BinOp::Implies => {
                        let sc_true = self.fresh_val(MirType::Bool);
                        self.emit(MirInst::ConstBool { dst: sc_true, val: true });
                        self.set_term(MirTerminator::Branch {
                            cond: lv,
                            then_bb: rhs_bb,
                            then_args: Vec::new(),
                            else_bb: merge_bb,
                            else_args: vec![sc_true],
                        });
                    }
                    _ => unreachable!(),
                }
                self.switch_to(rhs_bb);
                if let Some(rv) = self.lower_expr(right, None) {
                    self.set_term(MirTerminator::Jump {
                        target: merge_bb,
                        args: vec![rv],
                    });
                }
                // `merge_bb` is always reachable via the short-circuit edge from the LHS block!
                self.switch_to(merge_bb);
                Some(res_param)
            }
            ExprKind::Binary { op, left, right } => {
                let l = self.lower_expr(left, None)?;
                let r = self.lower_expr(right, None)?;
                let is_cmp = matches!(
                    op,
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
                );
                let ty = match op {
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        MirType::Bool
                    }
                    BinOp::Concat => MirType::Text,
                    _ => self.val_ty(l).unify(self.val_ty(r)),
                };
                let ls = self.val_int_specs.get(&l).copied();
                let rs = self.val_int_specs.get(&r).copied();
                let eff = match (ls, rs) {
                    (None, Some(k)) if self.val_is_int_lit.contains(&l) => Some(k),
                    (Some((64, true)), Some(k)) if self.val_is_int_lit.contains(&l) => Some(k),
                    (Some(k), _) => Some(k),
                    (None, _) if self.val_ty(l) == MirType::Int => Some((64, true)),
                    (None, k) => k,
                };
                let is_u64 = eff == Some((64, false))
                    && self.val_ty(l) != MirType::Float
                    && self.val_ty(r) != MirType::Float;
                let op_name = binop_mir_name(*op, is_u64);
                let d = self.fresh_val(ty);
                let nsw = self
                    .hints
                    .proved_no_overflow
                    .contains_for(expr.id, Some(&self.fn_name));
                self.val_lines.insert(d, expr.span.line as u32);
                self.emit(MirInst::BinOp {
                    dst: d,
                    op: op_name.to_string(),
                    lhs: l,
                    rhs: r,
                    ty,
                    proved_no_overflow: nsw,
                });
                if !is_cmp && ty == MirType::Int {
                    if let Some(spec) = eff {
                        self.val_int_specs.insert(d, spec);
                        if spec.0 < 64 {
                            return Some(self.maybe_normalize_int(d, spec));
                        }
                    }
                }
                Some(d)
            }
            ExprKind::Unary { op, expr: inner } => {
                let ov = self.lower_expr(inner, None)?;
                let ty = match op {
                    UnOp::Not => MirType::Bool,
                    UnOp::Neg | UnOp::BitNot => self.val_ty(ov),
                };
                let d = self.fresh_val(ty);
                self.val_lines.insert(d, expr.span.line as u32);
                if self
                    .hints
                    .proved_no_overflow
                    .contains_for(expr.id, Some(&self.fn_name))
                {
                    self.proved_no_overflow_vals.insert(d);
                }
                self.emit(MirInst::UnaryOp {
                    dst: d,
                    op: format!("{:?}", op),
                    operand: ov,
                    ty,
                });
                if matches!(op, UnOp::Neg | UnOp::BitNot) && ty == MirType::Int {
                    if let Some(&spec) = self.val_int_specs.get(&ov) {
                        self.val_int_specs.insert(d, spec);
                        if spec.0 < 64 {
                            return Some(self.maybe_normalize_int(d, spec));
                        }
                    }
                }
                Some(d)
            }
            ExprKind::Index { target, index } => {
                let t = self.lower_expr(target, None)?;
                if let ExprKind::Range { start, end } = &index.kind {
                    let s = self.lower_expr(start, None)?;
                    let e = self.lower_expr(end, None)?;
                    let d = self.fresh_val(MirType::Any);
                    self.emit(MirInst::Call {
                        dst: d,
                        callee: "__mir_slice".into(),
                        args: vec![t, s, e],
                        ty: MirType::Any,
                    });
                    return Some(d);
                }
                let i = self.lower_expr(index, None)?;
                let d = self.fresh_val(MirType::Any);
                if let Some(target_ast) = self.val_ast_types.get(&t).cloned() {
                    let elem_ty = match &target_ast {
                        TypeExpr::Named { name, args, .. }
                            if matches!(name.as_str(), "List" | "Array") && args.len() == 1 =>
                        {
                            Some(args[0].clone())
                        }
                        TypeExpr::Array { elem, .. } => Some((**elem).clone()),
                        _ => None,
                    };
                    if let Some(et) = elem_ty {
                        if let Some(spec) =
                            resolve_int_cast_spec(&et, self.aliases, self.refined_aliases)
                        {
                            self.val_int_specs.insert(d, spec);
                        }
                        self.val_ast_types.insert(d, et);
                    }
                }
                let safe = self
                    .hints
                    .proved_safe_indices
                    .contains_for(expr.id, Some(&self.fn_name));
                self.emit(MirInst::LoadIndex {
                    dst: d,
                    target: t,
                    index: i,
                    proved_in_bounds: safe,
                });
                Some(d)
            }
            ExprKind::Field { target, field } => {
                // Qualified unit enum variant (`LeaseTerminal.TermNone`, `Option.None`, ...)
                if let ExprKind::Ident(ename) = &target.kind {
                    if !self.var_map.contains_key(ename) {
                        let qkey = format!("{}.{}", ename, field);
                        if let Some((enum_name, arity)) = self.enum_variants.get(&qkey) {
                            if *arity == 0 {
                                let d = self.fresh_val(MirType::Any);
                                self.emit(MirInst::AllocEnum {
                                    dst: d,
                                    enum_name: enum_name.clone(),
                                    variant: field.clone(),
                                    fields: Vec::new(),
                                });
                                return Some(d);
                            }
                        }
                    }
                }
                let t = self.lower_expr(target, None)?;
                let rname = self.val_records.get(&t).cloned();
                let fty = rname
                    .as_ref()
                    .and_then(|rn| {
                        self.record_field_types
                            .get(&(rn.clone(), field.clone()))
                            .copied()
                    })
                    .unwrap_or(MirType::Any);
                let d = self.fresh_val(fty);
                if let Some(spec) = rname.as_ref().and_then(|rn| {
                    self.record_field_int_specs
                        .get(&(rn.clone(), field.clone()))
                        .copied()
                }) {
                    self.val_int_specs.insert(d, spec);
                }
                self.emit(MirInst::FieldLoad {
                    dst: d,
                    target: t,
                    field: field.clone(),
                    ty: fty,
                });
                Some(d)
            }
            ExprKind::TupleIndex { target, index } => {
                let t = self.lower_expr(target, None)?;
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::TupleLoad {
                    dst: d,
                    target: t,
                    index: *index,
                    ty: MirType::Any,
                });
                Some(d)
            }
            ExprKind::RecordLit { name, fields, .. } => {
                let eff_name = if name == "Self" {
                    self.self_type_name.clone().unwrap_or_else(|| name.clone())
                } else {
                    name.clone()
                };
                let mut fvs = Vec::with_capacity(fields.len());
                let mut provided_names: BTreeSet<&str> = BTreeSet::new();
                for (fnm, fex) in fields {
                    provided_names.insert(fnm.as_str());
                    let mut fv = self.lower_expr(fex, None)?;
                    if let Some(&spec) = self.record_field_int_specs.get(&(eff_name.clone(), fnm.clone())) {
                        fv = self.maybe_normalize_int(fv, spec);
                    }
                    fvs.push((fnm.clone(), fv));
                }
                if let Some(defs) = self.record_field_defaults.get(&eff_name) {
                    let saved_var_map = std::mem::take(&mut self.var_map);
                    for (fnm, def_e) in defs {
                        if provided_names.contains(fnm.as_str()) {
                            continue;
                        }
                        let mut fv = self.lower_expr(def_e, None)?;
                        if let Some(&spec) = self
                            .record_field_int_specs
                            .get(&(eff_name.clone(), fnm.clone()))
                        {
                            fv = self.maybe_normalize_int(fv, spec);
                        }
                        fvs.push((fnm.clone(), fv));
                    }
                    self.var_map = saved_var_map;
                }
                let d = self.fresh_val(MirType::Any);
                self.val_records.insert(d, eff_name.clone());
                self.val_ast_types.insert(
                    d,
                    TypeExpr::Named {
                        name: eff_name.clone(),
                        version: None,
                        args: Vec::new(),
                        span: expr.span,
                    },
                );
                let stk = bind_name.is_some_and(|bn| self.stack_promoted.contains(bn));
                self.emit(MirInst::AllocRecord {
                    dst: d,
                    record: eff_name,
                    fields: fvs,
                    stack_promoted: stk,
                    reuse_from: None,
                });
                Some(d)
            }
            ExprKind::RecordUpdate { name, base, fields, .. } => {
                let eff_name = if name == "Self" {
                    self.self_type_name.clone().unwrap_or_else(|| name.clone())
                } else {
                    name.clone()
                };
                let bv = self.lower_expr(base, None)?;
                let mut fvs = Vec::with_capacity(fields.len());
                let mut overridden: BTreeSet<&str> = BTreeSet::new();
                for (fnm, fex) in fields {
                    overridden.insert(fnm.as_str());
                    let mut fv = self.lower_expr(fex, None)?;
                    if let Some(&spec) = self.record_field_int_specs.get(&(eff_name.clone(), fnm.clone())) {
                        fv = self.maybe_normalize_int(fv, spec);
                    }
                    fvs.push((fnm.clone(), fv));
                }
                for ((rn, fnm), &fty) in self.record_field_types {
                    if rn == &eff_name && !overridden.contains(fnm.as_str()) {
                        let fv = self.fresh_val(fty);
                        self.emit(MirInst::FieldLoad { dst: fv, target: bv, field: fnm.clone(), ty: fty });
                        fvs.push((fnm.clone(), fv));
                    }
                }
                let d = self.fresh_val(MirType::Any);
                self.val_records.insert(d, eff_name.clone());
                self.val_ast_types.insert(
                    d,
                    TypeExpr::Named {
                        name: eff_name.clone(),
                        version: None,
                        args: Vec::new(),
                        span: expr.span,
                    },
                );
                self.emit(MirInst::AllocRecord {
                    dst: d,
                    record: eff_name,
                    fields: fvs,
                    stack_promoted: false,
                    reuse_from: None,
                });
                Some(d)
            }
            ExprKind::List(elems) => {
                let mut avs = Vec::with_capacity(elems.len());
                for e in elems {
                    avs.push(self.lower_expr(e, None)?);
                }
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::AllocList {
                    dst: d,
                    elems: avs,
                });
                Some(d)
            }
            ExprKind::Tuple(elems) => {
                let mut avs = Vec::with_capacity(elems.len());
                for e in elems {
                    avs.push(self.lower_expr(e, None)?);
                }
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::AllocTuple {
                    dst: d,
                    elems: avs,
                });
                Some(d)
            }
            ExprKind::ArrayRepeat { value, len } => {
                let v = self.lower_expr(value, None)?;
                if *len <= 64 {
                    let d = self.fresh_val(MirType::Any);
                    self.emit(MirInst::AllocList {
                        dst: d,
                        elems: vec![v; *len],
                    });
                    return Some(d);
                }
                let n = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: n, val: *len as i64 });
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::Call {
                    dst: d,
                    callee: "list_filled".into(),
                    args: vec![n, v],
                    ty: MirType::Any,
                });
                Some(d)
            }
            ExprKind::Call { callee, args } => {
                // 0. Direct call to an immediately-invoked or local pure capture-by-value lambda
                if let ExprKind::Lambda { params, body, .. } = &callee.kind {
                    if params.len() == args.len() {
                        let mut arg_vals = Vec::with_capacity(args.len());
                        for a in args {
                            arg_vals.push(self.lower_expr(&a.value, None)?);
                        }
                        let saved_vars = self.var_map.clone();
                        for (p, av) in params.iter().zip(arg_vals.into_iter()) {
                            let pty = self.val_ty(av);
                            let slot = self.alloc_local_slot(&p.name, pty);
                            if let Some(&spec) = self.val_int_specs.get(&av) {
                                self.local_int_specs.insert(slot.clone(), spec);
                            }
                            if let Some(rn) = self.val_records.get(&av).cloned() {
                                self.local_records.insert(slot.clone(), rn);
                            }
                            if let Some(at) = self.val_ast_types.get(&av).cloned() {
                                self.local_ast_types.insert(slot.clone(), at);
                            }
                            self.emit(MirInst::StoreLocal { name: slot, val: av });
                        }
                        let out = self.lower_expr(body, bind_name);
                        self.var_map = saved_vars;
                        return out;
                    }
                }
                if let ExprKind::Ident(s) = &callee.kind {
                    if let Some((lparams, lbody, captured)) = self.local_lambdas.get(s).cloned() {
                        if lparams.len() == args.len() {
                            let mut arg_vals = Vec::with_capacity(args.len());
                            for a in args {
                                arg_vals.push(self.lower_expr(&a.value, None)?);
                            }
                            let saved_vars = self.var_map.clone();
                            for (cname, cval) in captured {
                                let cty = self.val_ty(cval);
                                let slot = self.alloc_local_slot(&cname, cty);
                                if let Some(&spec) = self.val_int_specs.get(&cval) {
                                    self.local_int_specs.insert(slot.clone(), spec);
                                }
                                if let Some(rn) = self.val_records.get(&cval).cloned() {
                                    self.local_records.insert(slot.clone(), rn);
                                }
                                if let Some(at) = self.val_ast_types.get(&cval).cloned() {
                                    self.local_ast_types.insert(slot.clone(), at);
                                }
                                self.emit(MirInst::StoreLocal { name: slot, val: cval });
                            }
                            for (pname, av) in lparams.into_iter().zip(arg_vals.into_iter()) {
                                let pty = self.val_ty(av);
                                let slot = self.alloc_local_slot(&pname, pty);
                                if let Some(&spec) = self.val_int_specs.get(&av) {
                                    self.local_int_specs.insert(slot.clone(), spec);
                                }
                                if let Some(rn) = self.val_records.get(&av).cloned() {
                                    self.local_records.insert(slot.clone(), rn);
                                }
                                if let Some(at) = self.val_ast_types.get(&av).cloned() {
                                    self.local_ast_types.insert(slot.clone(), at);
                                }
                                self.emit(MirInst::StoreLocal { name: slot, val: av });
                            }
                            let out = self.lower_expr(&lbody, bind_name);
                            self.var_map = saved_vars;
                            return out;
                        }
                    }
                }
                // 1. Direct payload enum constructor (`Ok(x)`, `Err(e)`, `Some(x)`, `Takeover(w)`)
                if let ExprKind::Ident(s) = &callee.kind {
                    if !self.var_map.contains_key(s) && !self.fn_ret_types.contains_key(s) {
                        if let Some((enum_name, arity)) = self.enum_variants.get(s) {
                            if *arity == args.len() {
                                let mut fvs = Vec::with_capacity(args.len());
                                for a in args {
                                    fvs.push(self.lower_expr(&a.value, None)?);
                                }
                                let d = self.fresh_val(MirType::Any);
                                if s == "Err" && fvs.len() == 1 {
                                    if let Some(ety) = self.val_ast_types.get(&fvs[0]).cloned() {
                                        self.val_ast_types.insert(
                                            d,
                                            TypeExpr::Named {
                                                name: "Result".into(),
                                                version: None,
                                                args: vec![
                                                    TypeExpr::Named {
                                                        name: "Any".into(),
                                                        version: None,
                                                        args: Vec::new(),
                                                        span: expr.span,
                                                    },
                                                    ety,
                                                ],
                                                span: expr.span,
                                            },
                                        );
                                    }
                                } else {
                                    self.val_ast_types.insert(
                                        d,
                                        TypeExpr::Named {
                                            name: enum_name.clone(),
                                            version: None,
                                            args: Vec::new(),
                                            span: expr.span,
                                        },
                                    );
                                }
                                self.emit(MirInst::AllocEnum {
                                    dst: d,
                                    enum_name: enum_name.clone(),
                                    variant: s.clone(),
                                    fields: fvs,
                                });
                                return Some(d);
                            }
                        }
                    }
                }
                // 2. Qualified enum constructor OR static type method (`Map.new()`, `Map[K, V].new()`, `Set[Int].from_list(...)`, `LeaseEvent.Takeover(w)`)
                if let ExprKind::Field { target, field } = &callee.kind {
                    let static_ty_name = match &target.kind {
                        ExprKind::Ident(tn) if tn == "Self" && self.self_type_name.is_some() => {
                            self.self_type_name.clone()
                        }
                        ExprKind::Ident(tn) if !self.var_map.contains_key(tn) && self.known_type_names.contains(tn) => Some(tn.clone()),
                        ExprKind::GenericInst { expr: inner, .. } => match &inner.kind {
                            ExprKind::Ident(tn) if tn == "Self" && self.self_type_name.is_some() => {
                                self.self_type_name.clone()
                            }
                            ExprKind::Ident(tn) if !self.var_map.contains_key(tn) && self.known_type_names.contains(tn) => Some(tn.clone()),
                            _ => None,
                        },
                        _ => None,
                    };
                    if let Some(tn) = static_ty_name {
                        let qkey = format!("{}.{}", tn, field);
                        if let Some((enum_name, arity)) = self.enum_variants.get(&qkey) {
                            if *arity == args.len() {
                                let mut fvs = Vec::with_capacity(args.len());
                                for a in args {
                                    fvs.push(self.lower_expr(&a.value, None)?);
                                }
                                let d = self.fresh_val(MirType::Any);
                                self.val_ast_types.insert(
                                    d,
                                    TypeExpr::Named {
                                        name: enum_name.clone(),
                                        version: None,
                                        args: Vec::new(),
                                        span: expr.span,
                                    },
                                );
                                self.emit(MirInst::AllocEnum {
                                    dst: d,
                                    enum_name: enum_name.clone(),
                                    variant: field.clone(),
                                    fields: fvs,
                                });
                                return Some(d);
                            }
                        }
                        let mut avs = Vec::with_capacity(args.len());
                        for a in args {
                            avs.push(self.lower_expr(&a.value, None)?);
                        }
                        let mut eff_callee = qkey.clone();
                        if field == "from" && avs.len() == 1 {
                            if let Some(src_name) = self.val_type_name(avs[0]) {
                                if let Some(ffn) = self.from_impls.get(&(tn.clone(), src_name)) {
                                    eff_callee = ffn.clone();
                                }
                            }
                        }
                        let ret_ty = self.fn_ret_types.get(&eff_callee).copied().unwrap_or(MirType::Any);
                        let d = self.fresh_val(ret_ty);
                        if let Some(&spec) = self.fn_ret_int_specs.get(&eff_callee) {
                            self.val_int_specs.insert(d, spec);
                        }
                        if let Some(rn) = self.fn_ret_records.get(&eff_callee).cloned() {
                            self.val_records.insert(d, rn);
                        }
                        if let Some(at) = self.fn_ret_ast.get(&eff_callee).cloned() {
                            self.val_ast_types.insert(d, at);
                        }
                        self.emit(MirInst::Call {
                            dst: d,
                            callee: eff_callee,
                            args: avs,
                            ty: ret_ty,
                        });
                        return Some(d);
                    }

                    // 3. Receiver method call (`recv.method(args)` / `s.field.method(args)`)
                    if let Some(comb_res) = self.try_lower_combinator_method(target, field, args, expr.span) {
                        return comb_res;
                    }
                    // 3a. `.into()` via `From[Src] for Dst`
                    if field == "into" && args.is_empty() {
                        let recv = self.lower_expr(target, None)?;
                        let recv_rec = self.val_records.get(&recv).cloned();
                        let has_explicit_into = recv_rec
                            .as_ref()
                            .is_some_and(|rn| self.fn_ret_types.contains_key(&format!("{}.into", rn)));
                        if !has_explicit_into {
                            if let Some(src_name) = self.val_type_name(recv) {
                                let from_fn_opt = self
                                    .pending_expected_ast
                                    .as_ref()
                                    .and_then(|exp| {
                                        let dname = exp.display_name();
                                        self.from_impls.get(&(dname, src_name.clone())).cloned()
                                    })
                                    .or_else(|| {
                                        let mut matches: Vec<String> = self
                                            .from_impls
                                            .iter()
                                            .filter(|((_, s), _)| s == &src_name)
                                            .map(|(_, f)| f.clone())
                                            .collect();
                                        matches.sort();
                                        matches.dedup();
                                        if matches.len() == 1 {
                                            Some(matches.remove(0))
                                        } else {
                                            None
                                        }
                                    });
                                if let Some(ffn) = from_fn_opt {
                                    let ret_ty = self.fn_ret_types.get(&ffn).copied().unwrap_or(MirType::Any);
                                    let d = self.fresh_val(ret_ty);
                                    if let Some(rn) = self.fn_ret_records.get(&ffn).cloned() {
                                        self.val_records.insert(d, rn);
                                    }
                                    if let Some(at) = self.fn_ret_ast.get(&ffn).cloned() {
                                        self.val_ast_types.insert(d, at);
                                    }
                                    self.emit(MirInst::Call {
                                        dst: d,
                                        callee: ffn,
                                        args: vec![recv],
                                        ty: ret_ty,
                                    });
                                    return Some(d);
                                }
                            }
                        }
                    }
                    let is_inout = self.inout_self_methods.contains(field);
                    let needs_nested_rmw = is_inout
                        && !matches!(&target.kind, ExprKind::Ident(_))
                        && !matches!(&target.kind, ExprKind::Field { target: obj, .. } if matches!(&obj.kind, ExprKind::Ident(_)));
                    if needs_nested_rmw {
                        self.has_try_or_closure_or_loop_break = true;
                        let field_owned = field.clone();
                        let args_clone: Vec<Expr> = args.iter().map(|a| a.value.clone()).collect();
                        let ret_opt = self.lower_place_update_mir(target, Box::new(move |this, cur_recv| {
                            let mut avs = Vec::with_capacity(args_clone.len());
                            for ae in &args_clone {
                                avs.push(this.lower_expr(ae, None)?);
                            }
                            let tmp_slot = this.alloc_local_slot("__mir_rmw_recv", MirType::Any);
                            this.emit(MirInst::StoreLocal {
                                name: tmp_slot.clone(),
                                val: cur_recv,
                            });
                            let recv_rec = this.val_records.get(&cur_recv).cloned();
                            let qualified = recv_rec.as_ref().map(|rn| format!("{}.{}", rn, field_owned));
                            let ret_ty = qualified
                                .as_ref()
                                .and_then(|q| this.fn_ret_types.get(q).copied())
                                .unwrap_or(MirType::Any);
                            let d = this.fresh_val(ret_ty);
                            if let Some(q) = &qualified {
                                if let Some(&spec) = this.fn_ret_int_specs.get(q) {
                                    this.val_int_specs.insert(d, spec);
                                }
                                if let Some(rn) = this.fn_ret_records.get(q).cloned() {
                                    this.val_records.insert(d, rn);
                                }
                                if let Some(at) = this.fn_ret_ast.get(q).cloned() {
                                    this.val_ast_types.insert(d, at);
                                }
                            }
                            this.emit(MirInst::MethodCall {
                                dst: d,
                                receiver: cur_recv,
                                method: field_owned,
                                args: avs,
                                ty: ret_ty,
                                inout_slot: Some(tmp_slot.clone()),
                                inout_field: None,
                            });
                            let updated = this.fresh_val(MirType::Any);
                            this.emit(MirInst::LoadLocal {
                                dst: updated,
                                name: tmp_slot,
                                ty: MirType::Any,
                                is_last_use_move: false,
                                node_id: NodeId::DUMMY,
                            });
                            Some((updated, Some(d)))
                        }))?;
                        return Some(ret_opt.unwrap_or_else(|| self.emit_unit()));
                    }
                    let recv = self.lower_expr(target, None)?;
                    let mut avs = Vec::with_capacity(args.len());
                    for a in args {
                        avs.push(self.lower_expr(&a.value, None)?);
                    }
                    let mut inout_slot = None;
                    let mut inout_field = None;
                    if is_inout {
                        self.has_try_or_closure_or_loop_break = true;
                        match &target.kind {
                            ExprKind::Ident(vname) => {
                                let sl = self.resolve_slot(vname);
                                self.non_movable.insert(sl.clone());
                                inout_slot = Some(sl);
                            }
                            ExprKind::Field { target: obj, field: fname } => {
                                if let ExprKind::Ident(vname) = &obj.kind {
                                    let sl = self.resolve_slot(vname);
                                    self.non_movable.insert(sl.clone());
                                    inout_field = Some((sl, fname.clone()));
                                }
                            }
                            _ => {}
                        }
                    }
                    let recv_rec = self.val_records.get(&recv).cloned();
                    let qualified = recv_rec.as_ref().map(|rn| format!("{}.{}", rn, field));
                    let ret_ty = qualified
                        .as_ref()
                        .and_then(|q| self.fn_ret_types.get(q).copied())
                        .unwrap_or(MirType::Any);
                    let d = self.fresh_val(ret_ty);
                    if let Some(q) = &qualified {
                        if let Some(&spec) = self.fn_ret_int_specs.get(q) {
                            self.val_int_specs.insert(d, spec);
                        }
                        if let Some(rn) = self.fn_ret_records.get(q).cloned() {
                            self.val_records.insert(d, rn);
                        }
                        if let Some(at) = self.fn_ret_ast.get(q).cloned() {
                            self.val_ast_types.insert(d, at);
                        }
                    } else if matches!(
                        field.as_str(),
                        "wrapping_add"
                            | "wrapping_sub"
                            | "wrapping_mul"
                            | "saturating_add"
                            | "saturating_sub"
                            | "saturating_mul"
                            | "rotl"
                            | "rotr"
                    ) {
                        if let Some(&spec) = self.val_int_specs.get(&recv) {
                            self.val_int_specs.insert(d, spec);
                        }
                    }
                    self.emit(MirInst::MethodCall {
                        dst: d,
                        receiver: recv,
                        method: field.clone(),
                        args: avs,
                        ty: ret_ty,
                        inout_slot,
                        inout_field,
                    });
                    return Some(d);
                }

                // 4. Plain free function / builtin call
                if let ExprKind::Ident(fname) = &callee.kind {
                    if let Some(v) = self.try_lower_typed_mem_builtin(fname, args)? {
                        return Some(v);
                    }
                }
                let mut avs = Vec::with_capacity(args.len() + 1);
                let mut arg_tys = Vec::with_capacity(args.len());
                let raw_ident = match &callee.kind {
                    ExprKind::Ident(s) => Some(s.clone()),
                    _ => {
                        avs.push(self.lower_expr(callee, None)?);
                        None
                    }
                };
                for a in args {
                    let v = self.lower_expr(&a.value, None)?;
                    arg_tys.push(self.val_types.get(&v).copied().unwrap_or(MirType::Any));
                    avs.push(v);
                }
                let cname = if let Some(ref s) = raw_ident {
                    if let Some(ov_list) = self.fn_overloads.get(s) {
                        // Prefer exact non-variadic matches over variadic matches
                        ov_list
                            .iter()
                            .find(|(_, ptys, var_ty)| {
                                var_ty.is_none()
                                    && ptys.len() == arg_tys.len()
                                    && ptys.iter().zip(arg_tys.iter()).all(|(p, a)| {
                                        *p == *a || *p == MirType::Any || *a == MirType::Any
                                    })
                            })
                            .or_else(|| {
                                ov_list.iter().find(|(_, ptys, var_ty)| {
                                    if let Some(vt) = var_ty {
                                        arg_tys.len() >= ptys.len()
                                            && ptys.iter().zip(arg_tys.iter()).all(|(p, a)| {
                                                *p == *a || *p == MirType::Any || *a == MirType::Any
                                            })
                                            && arg_tys[ptys.len()..].iter().all(|a| {
                                                *vt == *a || *vt == MirType::Any || *a == MirType::Any
                                            })
                                    } else {
                                        false
                                    }
                                })
                            })
                            .or_else(|| ov_list.iter().find(|(_, ptys, v)| v.is_none() && ptys.len() == arg_tys.len()))
                            .or_else(|| ov_list.iter().find(|(_, ptys, v)| v.is_some() && arg_tys.len() >= ptys.len()))
                            .map(|(m, _, _)| m.clone())
                            .unwrap_or_else(|| s.clone())
                    } else {
                        s.clone()
                    }
                } else {
                    "<indirect>".into()
                };
                if raw_ident.is_some() {
                    if let Some(&(fixed_n, _)) = self.fn_variadic.get(&cname) {
                        if avs.len() >= fixed_n {
                            let tail = avs.split_off(fixed_n);
                            let pack_v = self.fresh_val(MirType::Any);
                            self.emit(MirInst::AllocList {
                                dst: pack_v,
                                elems: tail,
                            });
                            avs.push(pack_v);
                        }
                    }
                }
                let ret_ty = if raw_ident.is_some() {
                    self.fn_ret_types
                        .get(&cname)
                        .copied()
                        .unwrap_or(MirType::Any)
                } else {
                    MirType::Any
                };
                let d = self.fresh_val(ret_ty);
                if raw_ident.is_some() {
                    if let Some(inout_idxs) = self.fn_inout_params.get(&cname) {
                        let mut wbs = Vec::new();
                        for &pidx in inout_idxs {
                            if let Some(arg) = args.get(pidx) {
                                if let ExprKind::Ident(vname) = &arg.value.kind {
                                    let slot = self.resolve_slot(vname);
                                    self.non_movable.insert(slot.clone());
                                    wbs.push((pidx, slot));
                                }
                            }
                        }
                        if !wbs.is_empty() {
                            self.call_inout_writebacks.insert(d, wbs);
                        }
                    }
                    if let Some(&spec) = self.fn_ret_int_specs.get(&cname) {
                        self.val_int_specs.insert(d, spec);
                    }
                    if let Some(rn) = self.fn_ret_records.get(&cname).cloned() {
                        self.val_records.insert(d, rn);
                    }
                    if let Some(at) = self.fn_ret_ast.get(&cname).cloned() {
                        self.val_ast_types.insert(d, at);
                    }
                }
                self.emit(MirInst::Call {
                    dst: d,
                    callee: cname,
                    args: avs,
                    ty: ret_ty,
                });
                Some(d)
            }
            ExprKind::If { cond, then_block, else_branch } => {
                let cv = self.lower_expr(cond, None)?;
                let then_bb = self.new_block("if_then");
                let else_bb = self.new_block("if_else");
                let merge_bb = self.new_block("if_merge");
                self.set_term(MirTerminator::Branch {
                    cond: cv,
                    then_bb,
                    then_args: Vec::new(),
                    else_bb,
                    else_args: Vec::new(),
                });

                // Lower `then` branch
                self.switch_to(then_bb);
                let tv = self.lower_block(then_block);
                let then_end = self.cur_bb;
                let then_reaches = !self.cur_terminated;

                // Lower `else` branch
                self.switch_to(else_bb);
                let saved_else = self.var_map.clone();
                let ev = match else_branch {
                    Some(eb) => self.lower_expr(eb, None),
                    None => Some(self.emit_unit()),
                };
                self.var_map = saved_else;
                let else_end = self.cur_bb;
                let else_reaches = !self.cur_terminated;

                // Both branches terminated (e.g. `if flag { return 10 } else { return 20 }`):
                // neither edge connects to `merge_bb`, and control flow terminates here!
                if !then_reaches && !else_reaches {
                    self.cur_terminated = true;
                    return None;
                }

                // Determine unified merge type & attach MLIR block parameter when value-producing
                let res_ty = match (then_reaches, else_reaches, tv, ev) {
                    (true, true, Some(t), Some(e)) => self.val_ty(t).unify(self.val_ty(e)),
                    (true, false, Some(t), _) => self.val_ty(t),
                    (false, true, _, Some(e)) => self.val_ty(e),
                    _ => MirType::Unit,
                };
                if res_ty == MirType::Unit {
                    if then_reaches {
                        self.blocks[then_end].term = MirTerminator::Jump {
                            target: merge_bb,
                            args: Vec::new(),
                        };
                    }
                    if else_reaches {
                        self.blocks[else_end].term = MirTerminator::Jump {
                            target: merge_bb,
                            args: Vec::new(),
                        };
                    }
                    self.switch_to(merge_bb);
                    Some(self.emit_unit())
                } else {
                    let merge_param = self.add_block_param(merge_bb, res_ty);
                    let mut arm_vals = Vec::new();
                    if then_reaches {
                        let t_arg = tv.unwrap_or_else(|| {
                            self.switch_to(BlockId(then_end as u32));
                            self.emit_unit()
                        });
                        arm_vals.push(t_arg);
                        self.blocks[then_end].term = MirTerminator::Jump {
                            target: merge_bb,
                            args: vec![t_arg],
                        };
                    }
                    if else_reaches {
                        let e_arg = ev.unwrap_or_else(|| {
                            self.switch_to(BlockId(else_end as u32));
                            self.emit_unit()
                        });
                        arm_vals.push(e_arg);
                        self.blocks[else_end].term = MirTerminator::Jump {
                            target: merge_bb,
                            args: vec![e_arg],
                        };
                    }
                    if let Some(first) = arm_vals.first() {
                        if let Some(at) = self.val_ast_types.get(first).cloned() {
                            if arm_vals.iter().all(|v| {
                                self.val_ast_types
                                    .get(v)
                                    .is_some_and(|ot| ot.display_name() == at.display_name())
                            }) {
                                self.val_ast_types.insert(merge_param, at);
                            }
                        }
                        if let Some(rn) = self.val_records.get(first).cloned() {
                            if arm_vals.iter().all(|v| self.val_records.get(v) == Some(&rn)) {
                                self.val_records.insert(merge_param, rn);
                            }
                        }
                        if let Some(&spec) = self.val_int_specs.get(first) {
                            let merged = if spec == (64, true) && self.val_is_int_lit.contains(first) {
                                arm_vals
                                    .iter()
                                    .skip(1)
                                    .find_map(|v| self.val_int_specs.get(v).copied())
                                    .unwrap_or(spec)
                            } else {
                                spec
                            };
                            self.val_int_specs.insert(merge_param, merged);
                        } else if self.val_is_int_lit.contains(first) {
                            if let Some(spec) = arm_vals
                                .iter()
                                .skip(1)
                                .find_map(|v| self.val_int_specs.get(v).copied())
                            {
                                self.val_int_specs.insert(merge_param, spec);
                            }
                        } else if self.val_ty(*first) == MirType::Int {
                            self.val_int_specs.insert(merge_param, (64, true));
                        }
                    }
                    self.switch_to(merge_bb);
                    Some(merge_param)
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                let sv = self.lower_expr(scrutinee, None)?;
                let sv_ty = self.val_ty(sv);
                if !can_lower_scalar_match(sv_ty, arms) {
                    self.has_try_or_closure_or_loop_break = true;
                    for arm in arms {
                        if let Some(g) = &arm.guard {
                            collect_bound_slots_in_expr(&self.var_map, g, &mut self.non_movable);
                        }
                        collect_bound_slots_in_expr(&self.var_map, &arm.body, &mut self.non_movable);
                    }
                    return self.lower_general_match(sv, arms);
                }

                let merge_bb = self.new_block("match_merge");
                let mut reaching_arms: Vec<(usize, Option<MirVal>)> = Vec::new();
                let mut covered_bool_true = false;
                let mut covered_bool_false = false;
                let mut exhaustive = false;

                for (arm_idx, arm) in arms.iter().enumerate() {
                    let pat_has_wild_or_ident = arm
                        .patterns
                        .iter()
                        .any(|p| matches!(p, Pattern::Wildcard(_) | Pattern::Ident(_, _)));
                    let mut arm_covers_true = false;
                    let mut arm_covers_false = false;
                    if sv_ty == MirType::Bool {
                        for p in &arm.patterns {
                            match p {
                                Pattern::Bool(true, _) => arm_covers_true = true,
                                Pattern::Bool(false, _) => arm_covers_false = true,
                                Pattern::Wildcard(_) | Pattern::Ident(_, _) => {
                                    arm_covers_true = true;
                                    arm_covers_false = true;
                                }
                                _ => {}
                            }
                        }
                    }
                    let pat_always_matches = pat_has_wild_or_ident
                        || (sv_ty == MirType::Bool
                            && (covered_bool_true || arm_covers_true)
                            && (covered_bool_false || arm_covers_false));
                    let arm_is_exhaustive = arm.guard.is_none() && pat_always_matches;

                    if arm.guard.is_none() && sv_ty == MirType::Bool {
                        covered_bool_true |= arm_covers_true;
                        covered_bool_false |= arm_covers_false;
                    }

                    let next_arm_bb = if arm_is_exhaustive {
                        None
                    } else {
                        Some(self.new_block(format!("match_next_{}", arm_idx)))
                    };

                    if !pat_always_matches {
                        let mut pat_cond: Option<MirVal> = None;
                        for p in &arm.patterns {
                            let eq = match p {
                                Pattern::Int(n, _) => {
                                    let c = self.fresh_val(MirType::Int);
                                    self.emit(MirInst::ConstInt { dst: c, val: *n });
                                    let cmp = self.fresh_val(MirType::Bool);
                                    self.emit(MirInst::BinOp {
                                        dst: cmp,
                                        op: "Eq".into(),
                                        lhs: sv,
                                        rhs: c,
                                        ty: MirType::Bool,
                                        proved_no_overflow: false,
                                    });
                                    cmp
                                }
                                Pattern::Range {
                                    start,
                                    end,
                                    inclusive,
                                    ..
                                } => {
                                    let lo = self.fresh_val(MirType::Int);
                                    self.emit(MirInst::ConstInt { dst: lo, val: *start });
                                    let hi = self.fresh_val(MirType::Int);
                                    self.emit(MirInst::ConstInt { dst: hi, val: *end });
                                    let c_lo = self.fresh_val(MirType::Bool);
                                    self.emit(MirInst::BinOp {
                                        dst: c_lo,
                                        op: "Ge".into(),
                                        lhs: sv,
                                        rhs: lo,
                                        ty: MirType::Bool,
                                        proved_no_overflow: false,
                                    });
                                    let c_hi = self.fresh_val(MirType::Bool);
                                    self.emit(MirInst::BinOp {
                                        dst: c_hi,
                                        op: if *inclusive { "Le" } else { "Lt" }.into(),
                                        lhs: sv,
                                        rhs: hi,
                                        ty: MirType::Bool,
                                        proved_no_overflow: false,
                                    });
                                    let both = self.fresh_val(MirType::Bool);
                                    self.emit(MirInst::BinOp {
                                        dst: both,
                                        op: "And".into(),
                                        lhs: c_lo,
                                        rhs: c_hi,
                                        ty: MirType::Bool,
                                        proved_no_overflow: false,
                                    });
                                    both
                                }
                                Pattern::Bool(b, _) => {
                                    let c = self.fresh_val(MirType::Bool);
                                    self.emit(MirInst::ConstBool { dst: c, val: *b });
                                    let cmp = self.fresh_val(MirType::Bool);
                                    self.emit(MirInst::BinOp {
                                        dst: cmp,
                                        op: "Eq".into(),
                                        lhs: sv,
                                        rhs: c,
                                        ty: MirType::Bool,
                                        proved_no_overflow: false,
                                    });
                                    cmp
                                }
                                _ => unreachable!("validated by can_lower_scalar_match"),
                            };
                            pat_cond = Some(match pat_cond {
                                None => eq,
                                Some(prev) => {
                                    let comb = self.fresh_val(MirType::Bool);
                                    self.emit(MirInst::BinOp {
                                        dst: comb,
                                        op: "Or".into(),
                                        lhs: prev,
                                        rhs: eq,
                                        ty: MirType::Bool,
                                        proved_no_overflow: false,
                                    });
                                    comb
                                }
                            });
                        }
                        let cond_v = pat_cond.unwrap();
                        let arm_bb = self.new_block(format!("match_arm_{}", arm_idx));
                        self.set_term(MirTerminator::Branch {
                            cond: cond_v,
                            then_bb: arm_bb,
                            then_args: Vec::new(),
                            else_bb: next_arm_bb.unwrap(),
                            else_args: Vec::new(),
                        });
                        self.switch_to(arm_bb);
                    }

                    let saved_arm_vars = self.var_map.clone();
                    if arm.patterns.len() == 1 {
                        if let Pattern::Ident(bname, _) = &arm.patterns[0] {
                            if bname != "_" {
                                let slot = self.alloc_local_slot(bname, sv_ty);
                                self.emit(MirInst::StoreLocal { name: slot, val: sv });
                            }
                        }
                    }

                    if let Some(guard_expr) = &arm.guard {
                        let gres = self.lower_expr(guard_expr, None);
                        if let Some(gv) = gres {
                            let body_bb = self.new_block(format!("match_body_{}", arm_idx));
                            self.set_term(MirTerminator::Branch {
                                cond: gv,
                                then_bb: body_bb,
                                then_args: Vec::new(),
                                else_bb: next_arm_bb.unwrap(),
                                else_args: Vec::new(),
                            });
                            self.switch_to(body_bb);
                        } else {
                            // Guard unconditionally terminated (e.g. `return`/`break`/`continue`).
                            self.var_map = saved_arm_vars;
                            if let Some(nxt) = next_arm_bb {
                                self.switch_to(nxt);
                                continue;
                            } else {
                                exhaustive = true;
                                break;
                            }
                        }
                    }

                    let av = self.lower_expr(&arm.body, None);
                    self.var_map = saved_arm_vars;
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
                    if let Some(first) = arm_vals.first() {
                        if let Some(at) = self.val_ast_types.get(first).cloned() {
                            if arm_vals.iter().all(|v| {
                                self.val_ast_types
                                    .get(v)
                                    .is_some_and(|ot| ot.display_name() == at.display_name())
                            }) {
                                self.val_ast_types.insert(merge_param, at);
                            }
                        }
                        if let Some(rn) = self.val_records.get(first).cloned() {
                            if arm_vals.iter().all(|v| self.val_records.get(v) == Some(&rn)) {
                                self.val_records.insert(merge_param, rn);
                            }
                        }
                        if let Some(&spec) = self.val_int_specs.get(first) {
                            let merged = if spec == (64, true) && self.val_is_int_lit.contains(first) {
                                arm_vals
                                    .iter()
                                    .skip(1)
                                    .find_map(|v| self.val_int_specs.get(v).copied())
                                    .unwrap_or(spec)
                            } else {
                                spec
                            };
                            self.val_int_specs.insert(merge_param, merged);
                        } else if self.val_is_int_lit.contains(first) {
                            if let Some(spec) = arm_vals
                                .iter()
                                .skip(1)
                                .find_map(|v| self.val_int_specs.get(v).copied())
                            {
                                self.val_int_specs.insert(merge_param, spec);
                            }
                        } else if self.val_ty(*first) == MirType::Int {
                            self.val_int_specs.insert(merge_param, (64, true));
                        }
                    }
                    self.switch_to(merge_bb);
                    Some(merge_param)
                }
            }
            ExprKind::Lambda { body, .. } => {
                self.has_try_or_closure_or_loop_break = true;
                collect_bound_slots_in_expr(&self.var_map, body, &mut self.non_movable);
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::Unsupported {
                    dst: d,
                    reason: "closure/lambda not lowered in MIR Milestone 1".into(),
                });
                Some(d)
            }
            ExprKind::Range { start, end } => {
                let sv = self.lower_expr(start, None)?;
                let ev = self.lower_expr(end, None)?;
                let d = self.fresh_val(MirType::Any);
                self.val_records.insert(d, "Range".into());
                self.emit(MirInst::AllocRecord {
                    dst: d,
                    record: "Range".into(),
                    fields: vec![("start".into(), sv), ("end".into(), ev)],
                    stack_promoted: false,
                    reuse_from: None,
                });
                Some(d)
            }
            ExprKind::Try(inner) => {
                self.has_try_or_closure_or_loop_break = true;
                let v = self.lower_expr(inner, None)?;
                let is_ok = self.fresh_val(MirType::Bool);
                self.emit(MirInst::EnumTagEq {
                    dst: is_ok,
                    target: v,
                    variant: "Ok".into(),
                });
                let is_some = self.fresh_val(MirType::Bool);
                self.emit(MirInst::EnumTagEq {
                    dst: is_some,
                    target: v,
                    variant: "Some".into(),
                });
                let is_good = self.fresh_val(MirType::Bool);
                self.emit(MirInst::BinOp {
                    dst: is_good,
                    op: "Or".into(),
                    lhs: is_ok,
                    rhs: is_some,
                    ty: MirType::Bool,
                    proved_no_overflow: true,
                });
                let ok_bb = self.new_block("try_ok");
                let err_bb = self.new_block("try_err");
                self.set_term(MirTerminator::Branch {
                    cond: is_good,
                    then_bb: ok_bb,
                    then_args: Vec::new(),
                    else_bb: err_bb,
                    else_args: Vec::new(),
                });
                self.switch_to(err_bb);
                let src_err_name = self.val_ast_types.get(&v).and_then(|t| match t {
                    TypeExpr::Named { name, args, .. } if name == "Result" && args.len() >= 2 => {
                        Some(args[1].display_name())
                    }
                    _ => None,
                });
                let dst_err_name = self.cur_fn_ret_ast.as_ref().and_then(|t| match t {
                    TypeExpr::Named { name, args, .. } if name == "Result" && args.len() >= 2 => {
                        Some(args[1].display_name())
                    }
                    _ => None,
                });
                let converted_err = match (src_err_name, dst_err_name) {
                    (Some(se), Some(de)) if se != de => self
                        .from_impls
                        .get(&(de, se))
                        .cloned()
                        .map(|from_fn| {
                            let raw_e = self.fresh_val(MirType::Any);
                            self.emit(MirInst::EnumFieldLoad {
                                dst: raw_e,
                                target: v,
                                index: 0,
                                ty: MirType::Any,
                            });
                            let conv_e = self.fresh_val(MirType::Any);
                            self.emit(MirInst::Call {
                                dst: conv_e,
                                callee: from_fn,
                                args: vec![raw_e],
                                ty: MirType::Any,
                            });
                            let wrapped = self.fresh_val(MirType::Any);
                            self.emit(MirInst::AllocEnum {
                                dst: wrapped,
                                enum_name: "Result".into(),
                                variant: "Err".into(),
                                fields: vec![conv_e],
                            });
                            wrapped
                        }),
                    _ => None,
                };
                self.set_term(MirTerminator::Return(Some(converted_err.unwrap_or(v))));
                self.switch_to(ok_bb);
                let unwrapped = self.fresh_val(MirType::Any);
                self.emit(MirInst::EnumFieldLoad {
                    dst: unwrapped,
                    target: v,
                    index: 0,
                    ty: MirType::Any,
                });
                Some(unwrapped)
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) => self.lower_block(b),
            ExprKind::Comptime(b) => {
                let _ = self.lower_block(b)?;
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::Unsupported {
                    dst: d,
                    reason: "`comptime` block not lowered in MIR Milestone 1".into(),
                });
                Some(d)
            }
            ExprKind::Cast { expr: inner, ty } => self.lower_cast_expr(inner, ty),
            ExprKind::TryCast { expr: inner, ty } => {
                // Lower `x as? T` to `Result[T, Text]`: narrow integer targets emit an exact
                // range check branching to `Ok(casted)` vs `Err(0)`; widening / same-width
                // casts emit `Ok(casted)` directly with zero `MirInst::Unsupported`.
                let raw = self.lower_expr(inner, None)?;
                let src_ty = self.val_ty(raw);
                if src_ty == MirType::Int
                    && let Some((bits, signed)) =
                        resolve_int_cast_spec(ty, self.aliases, self.refined_aliases)
                {
                    if bits < 64 {
                        let (lo, hi): (i64, i64) = if signed {
                            (-(1i64 << (bits - 1)), (1i64 << (bits - 1)) - 1)
                        } else {
                            (0, ((1u64 << bits) - 1) as i64)
                        };
                        let lo_v = self.fresh_val(MirType::Int);
                        self.emit(MirInst::ConstInt { dst: lo_v, val: lo });
                        let hi_v = self.fresh_val(MirType::Int);
                        self.emit(MirInst::ConstInt { dst: hi_v, val: hi });
                        let ge_lo = self.fresh_val(MirType::Bool);
                        self.emit(MirInst::BinOp {
                            dst: ge_lo,
                            op: "Ge".into(),
                            lhs: raw,
                            rhs: lo_v,
                            ty: MirType::Bool,
                            proved_no_overflow: true,
                        });
                        let le_hi = self.fresh_val(MirType::Bool);
                        self.emit(MirInst::BinOp {
                            dst: le_hi,
                            op: "Le".into(),
                            lhs: raw,
                            rhs: hi_v,
                            ty: MirType::Bool,
                            proved_no_overflow: true,
                        });
                        let in_range = self.fresh_val(MirType::Bool);
                        self.emit(MirInst::BinOp {
                            dst: in_range,
                            op: "And".into(),
                            lhs: ge_lo,
                            rhs: le_hi,
                            ty: MirType::Bool,
                            proved_no_overflow: true,
                        });
                        let ok_bb = self.new_block("trycast_ok");
                        let err_bb = self.new_block("trycast_err");
                        let join_bb = self.new_block("trycast_join");
                        let join_param = self.fresh_val(MirType::Any);
                        self.blocks[join_bb.0 as usize].params.push(crate::BlockParam {
                            val: join_param,
                            ty: MirType::Any,
                        });
                        self.set_term(MirTerminator::Branch {
                            cond: in_range,
                            then_bb: ok_bb,
                            then_args: Vec::new(),
                            else_bb: err_bb,
                            else_args: Vec::new(),
                        });
                        self.switch_to(ok_bb);
                        let casted = self.fresh_val(MirType::Int);
                        self.val_int_specs.insert(casted, (bits, signed));
                        self.emit(MirInst::CastInt {
                            dst: casted,
                            operand: raw,
                            bits,
                            signed,
                        });
                        let ok_val = self.fresh_val(MirType::Any);
                        self.emit(MirInst::AllocEnum {
                            dst: ok_val,
                            enum_name: "Result".into(),
                            variant: "Ok".into(),
                            fields: vec![casted],
                        });
                        self.set_term(MirTerminator::Jump {
                            target: join_bb,
                            args: vec![ok_val],
                        });
                        self.switch_to(err_bb);
                        let err_msg = self.fresh_val(MirType::Any);
                        self.emit(MirInst::ConstText {
                            dst: err_msg,
                            val: format!("try-cast out of range for {}", ty.display_name()),
                        });
                        let err_val = self.fresh_val(MirType::Any);
                        self.emit(MirInst::AllocEnum {
                            dst: err_val,
                            enum_name: "Result".into(),
                            variant: "Err".into(),
                            fields: vec![err_msg],
                        });
                        self.set_term(MirTerminator::Jump {
                            target: join_bb,
                            args: vec![err_val],
                        });
                        self.switch_to(join_bb);
                        return Some(join_param);
                    }
                    let casted = self.fresh_val(MirType::Int);
                    self.val_int_specs.insert(casted, (bits, signed));
                    self.emit(MirInst::CastInt {
                        dst: casted,
                        operand: raw,
                        bits,
                        signed,
                    });
                    let ok_val = self.fresh_val(MirType::Any);
                    self.emit(MirInst::AllocEnum {
                        dst: ok_val,
                        enum_name: "Result".into(),
                        variant: "Ok".into(),
                        fields: vec![casted],
                    });
                    return Some(ok_val);
                }
                let ok_val = self.fresh_val(MirType::Any);
                self.emit(MirInst::AllocEnum {
                    dst: ok_val,
                    enum_name: "Result".into(),
                    variant: "Ok".into(),
                    fields: vec![raw],
                });
                Some(ok_val)
            }
            ExprKind::GenericInst { expr: inner, .. } => self.lower_expr(inner, bind_name),
            ExprKind::Await(inner)
            | ExprKind::Old(inner) => {
                let _ = self.lower_expr(inner, None)?;
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::Unsupported {
                    dst: d,
                    reason: "`await`/`old` not modeled in MIR Milestone 1".into(),
                });
                Some(d)
            }
            ExprKind::Quantifier { body, .. } => {
                collect_bound_slots_in_expr(&self.var_map, body, &mut self.non_movable);
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::Unsupported {
                    dst: d,
                    reason: "quantifier expression not modeled in MIR Milestone 1".into(),
                });
                Some(d)
            }
            ExprKind::ComptimeIf { cond, then_block, else_branch } => {
                let _ = self.lower_expr(cond, None);
                let _ = self.lower_block(then_block);
                if let Some(eb) = else_branch {
                    let _ = self.lower_expr(eb, None);
                }
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::Unsupported {
                    dst: d,
                    reason: "`comptime if` not modeled in MIR Milestone 1".into(),
                });
                Some(d)
            }
            ExprKind::ComptimeFor { iter, body, .. } => {
                let _ = self.lower_expr(iter, None);
                let _ = self.lower_block(body);
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::Unsupported {
                    dst: d,
                    reason: "`comptime for` not modeled in MIR Milestone 1".into(),
                });
                Some(d)
            }
            ExprKind::MacroCall { args, .. } => {
                for a in args {
                    let _ = self.lower_expr(a, None);
                }
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::Unsupported {
                    dst: d,
                    reason: "macro call not modeled in MIR Milestone 1".into(),
                });
                Some(d)
            }
            ExprKind::UnitValue { value, unit } => {
                let d = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt {
                    dst: d,
                    val: taut_syntax::unit_value_scaled(*value, unit),
                });
                Some(d)
            }
            ExprKind::QuoteExpr(_)
            | ExprKind::QuoteItems(_)
            | ExprKind::QuoteMatchArms(_) => {
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::Unsupported {
                    dst: d,
                    reason: "unit/quote literal not modeled in MIR Milestone 1".into(),
                });
                Some(d)
            }
        }
    }

    #[inline(never)]
    pub(crate) fn lower_cast_expr(&mut self, inner: &Expr, ty: &TypeExpr) -> Option<MirVal> {
        let v = self.lower_expr(inner, None)?;
        let src_ty = self.val_ty(v);
        let resolved_dst_ty = self.resolve_alias_ast(ty);
        let dst_name = resolved_dst_ty.display_name();
        if let TypeExpr::Named { name, .. } = &resolved_dst_ty
            && matches!(name.as_str(), "Ptr" | "MutPtr" | "CStr")
            && matches!(src_ty, MirType::Int | MirType::Any)
        {
            let d = self.fresh_val(MirType::Int);
            self.val_ast_types.insert(d, resolved_dst_ty);
            self.val_int_specs.insert(d, (64, false));
            self.emit(MirInst::CastInt {
                dst: d,
                operand: v,
                bits: 64,
                signed: false,
            });
            return Some(d);
        }
        if src_ty == MirType::Int {
            if let Some((bits, signed)) =
                resolve_int_cast_spec(ty, self.aliases, self.refined_aliases)
            {
                let d = self.fresh_val(MirType::Int);
                self.val_int_specs.insert(d, (bits, signed));
                self.emit(MirInst::CastInt {
                    dst: d,
                    operand: v,
                    bits,
                    signed,
                });
                return Some(d);
            }
            if dst_name == "Bool" {
                let zero = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: zero, val: 0 });
                let d = self.fresh_val(MirType::Bool);
                self.emit(MirInst::BinOp {
                    dst: d,
                    op: "Ne".into(),
                    lhs: v,
                    rhs: zero,
                    ty: MirType::Bool,
                    proved_no_overflow: true,
                });
                return Some(d);
            }
            if matches!(dst_name.as_str(), "Float" | "Float64" | "Float32") {
                let src_ast = self.val_ast_types.get(&v).map(|t| t.display_name());
                let callee = match src_ast.as_deref() {
                    Some("Float16") => "__mir_f16_to_f64",
                    Some("BFloat16") => "__mir_bf16_to_f64",
                    _ if dst_name == "Float32" => "int_to_f32",
                    _ => "int_to_float",
                };
                let d = self.fresh_val(MirType::Float);
                self.val_ast_types.insert(d, ty.clone());
                self.emit(MirInst::Call {
                    dst: d,
                    callee: callee.into(),
                    args: vec![v],
                    ty: MirType::Float,
                });
                return Some(d);
            }
            if dst_name == "Bool" {
                let z = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: z, val: 0 });
                let d = self.fresh_val(MirType::Bool);
                self.emit(MirInst::BinOp {
                    dst: d,
                    op: "Ne".into(),
                    lhs: v,
                    rhs: z,
                    ty: MirType::Bool,
                    proved_no_overflow: true,
                });
                return Some(d);
            }
        } else if src_ty == MirType::Bool {
            if dst_name == "Bool" {
                return Some(v);
            }
            if let Some((bits, signed)) =
                resolve_int_cast_spec(ty, self.aliases, self.refined_aliases)
            {
                let t_bb = self.new_block("b2i_true");
                let f_bb = self.new_block("b2i_false");
                let m_bb = self.new_block("b2i_merge");
                let m_val = self.add_block_param(m_bb, MirType::Int);
                self.set_term(MirTerminator::Branch {
                    cond: v,
                    then_bb: t_bb,
                    then_args: Vec::new(),
                    else_bb: f_bb,
                    else_args: Vec::new(),
                });
                self.switch_to(t_bb);
                let one = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: one, val: 1 });
                self.set_term(MirTerminator::Jump {
                    target: m_bb,
                    args: vec![one],
                });
                self.switch_to(f_bb);
                let zero = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: zero, val: 0 });
                self.set_term(MirTerminator::Jump {
                    target: m_bb,
                    args: vec![zero],
                });
                self.switch_to(m_bb);
                let d = self.fresh_val(MirType::Int);
                self.val_int_specs.insert(d, (bits, signed));
                self.emit(MirInst::CastInt {
                    dst: d,
                    operand: m_val,
                    bits,
                    signed,
                });
                return Some(d);
            }
        } else if src_ty == MirType::Float {
            if matches!(dst_name.as_str(), "Float" | "Float64") {
                if self
                    .val_ast_types
                    .get(&v)
                    .is_some_and(|t| t.display_name() == "Float32")
                {
                    let d = self.fresh_val(MirType::Float);
                    self.val_ast_types.insert(d, ty.clone());
                    self.emit(MirInst::Call {
                        dst: d,
                        callee: "f32_to_f64".into(),
                        args: vec![v],
                        ty: MirType::Float,
                    });
                    return Some(d);
                }
                return Some(v);
            }
            if dst_name == "Float32" {
                let d = self.fresh_val(MirType::Float);
                self.val_ast_types.insert(d, ty.clone());
                self.emit(MirInst::Call {
                    dst: d,
                    callee: "float_to_f32".into(),
                    args: vec![v],
                    ty: MirType::Float,
                });
                return Some(d);
            }
            if let Some((bits, signed)) =
                resolve_int_cast_spec(ty, self.aliases, self.refined_aliases)
            {
                let tmp = self.fresh_val(MirType::Int);
                self.emit(MirInst::Call {
                    dst: tmp,
                    callee: "float_to_int".into(),
                    args: vec![v],
                    ty: MirType::Int,
                });
                let d = self.fresh_val(MirType::Int);
                self.val_int_specs.insert(d, (bits, signed));
                self.emit(MirInst::CastInt {
                    dst: d,
                    operand: tmp,
                    bits,
                    signed,
                });
                return Some(d);
            }
            if dst_name == "Bool" {
                let z = self.fresh_val(MirType::Float);
                self.emit(MirInst::ConstFloat { dst: z, val: 0.0 });
                let d = self.fresh_val(MirType::Bool);
                self.emit(MirInst::BinOp {
                    dst: d,
                    op: "Ne".into(),
                    lhs: v,
                    rhs: z,
                    ty: MirType::Bool,
                    proved_no_overflow: true,
                });
                return Some(d);
            }
        } else if src_ty == MirType::Any {
            if dst_name == "Bool" {
                let tmp = self.fresh_val(MirType::Int);
                self.emit(MirInst::Call {
                    dst: tmp,
                    callee: "__mir_to_int".into(),
                    args: vec![v],
                    ty: MirType::Int,
                });
                let z = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: z, val: 0 });
                let d = self.fresh_val(MirType::Bool);
                self.emit(MirInst::BinOp {
                    dst: d,
                    op: "Ne".into(),
                    lhs: tmp,
                    rhs: z,
                    ty: MirType::Bool,
                    proved_no_overflow: true,
                });
                return Some(d);
            }
            if let Some((bits, signed)) =
                resolve_int_cast_spec(ty, self.aliases, self.refined_aliases)
            {
                let tmp = self.fresh_val(MirType::Int);
                self.emit(MirInst::Call {
                    dst: tmp,
                    callee: "__mir_to_int".into(),
                    args: vec![v],
                    ty: MirType::Int,
                });
                let d = self.fresh_val(MirType::Int);
                self.val_int_specs.insert(d, (bits, signed));
                self.emit(MirInst::CastInt {
                    dst: d,
                    operand: tmp,
                    bits,
                    signed,
                });
                return Some(d);
            }
            if dst_name == "Bool" {
                let zero = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: zero, val: 0 });
                let d = self.fresh_val(MirType::Bool);
                self.emit(MirInst::BinOp {
                    dst: d,
                    op: "Ne".into(),
                    lhs: v,
                    rhs: zero,
                    ty: MirType::Bool,
                    proved_no_overflow: true,
                });
                return Some(d);
            }
            if matches!(dst_name.as_str(), "Float" | "Float64" | "Float32") {
                let d = self.fresh_val(MirType::Float);
                self.emit(MirInst::Call {
                    dst: d,
                    callee: if dst_name == "Float32" {
                        "__mir_to_f32".into()
                    } else {
                        "__mir_to_float".into()
                    },
                    args: vec![v],
                    ty: MirType::Float,
                });
                return Some(d);
            }
        }
        // Pointer-to-pointer / opaque C pointer casts (representation-identical in MIR/KIR)
        if matches!(dst_name.as_str(), "CPtr" | "CCharPtr" | "RawPtr")
            || dst_name.starts_with("Ptr[")
            || dst_name.starts_with("MutPtr[")
        {
            return Some(v);
        }
        // IEEE-754 Float16 / BFloat16 half-precision scalar casts
        if matches!(dst_name.as_str(), "Float16" | "BFloat16") {
            let d = self.fresh_val(MirType::Int);
            self.val_ast_types.insert(d, ty.clone());
            self.emit(MirInst::Call {
                dst: d,
                callee: if dst_name == "Float16" {
                    "__mir_to_f16".into()
                } else {
                    "__mir_to_bf16".into()
                },
                args: vec![v],
                ty: MirType::Int,
            });
            return Some(d);
        }
        // Statically-verified refined scalar alias casts (`x as Range2to6`); note `as?`
        // routes through `lower_try_cast_expr` which keeps refined aliases fail-closed.
        let no_refined = BTreeSet::new();
        if let Some((bits, signed)) = resolve_int_cast_spec(ty, self.aliases, &no_refined) {
            let op_v = if src_ty == MirType::Int {
                v
            } else {
                let tmp = self.fresh_val(MirType::Int);
                self.emit(MirInst::Call {
                    dst: tmp,
                    callee: if src_ty == MirType::Float {
                        "float_to_int".into()
                    } else {
                        "__mir_to_int".into()
                    },
                    args: vec![v],
                    ty: MirType::Int,
                });
                tmp
            };
            let d = self.fresh_val(MirType::Int);
            self.val_int_specs.insert(d, (bits, signed));
            self.emit(MirInst::CastInt {
                dst: d,
                operand: op_v,
                bits,
                signed,
            });
            return Some(d);
        }
        let d = self.fresh_val(MirType::Any);
        self.emit(MirInst::Unsupported {
            dst: d,
            reason: format!("cast to `{}` not modeled in MIR Milestone 3", dst_name),
        });
        Some(d)
    }

    pub(crate) fn resolve_alias_ast(&self, ty: &TypeExpr) -> TypeExpr {
        let mut cur = ty;
        let mut seen = BTreeSet::new();
        for _ in 0..16 {
            if let TypeExpr::Named { name, args, .. } = cur
                && args.is_empty()
                && seen.insert(name.clone())
                && let Some(base) = self.aliases.get(name)
            {
                cur = base;
                continue;
            }
            break;
        }
        cur.clone()
    }

    fn resolve_mem_scalar_spec(&self, ty: &TypeExpr) -> Option<(u8, bool, bool, bool, MirType)> {
        let resolved = self.resolve_alias_ast(ty);
        match resolved {
            TypeExpr::Named { name, args, .. } => match name.as_str() {
                "Int8" if args.is_empty() => Some((1, true, false, false, MirType::Int)),
                "UInt8" | "Byte" if args.is_empty() => Some((1, false, false, false, MirType::Int)),
                "Bool" if args.is_empty() => Some((1, false, false, true, MirType::Bool)),
                "Int16" if args.is_empty() => Some((2, true, false, false, MirType::Int)),
                "UInt16" if args.is_empty() => Some((2, false, false, false, MirType::Int)),
                "Int32" | "CInt" if args.is_empty() => Some((4, true, false, false, MirType::Int)),
                "UInt32" | "CUInt" if args.is_empty() => Some((4, false, false, false, MirType::Int)),
                "Float32" if args.is_empty() => Some((4, false, true, false, MirType::Float)),
                "Int" | "Int64" | "ISize" if args.is_empty() => Some((8, true, false, false, MirType::Int)),
                "UInt64" | "USize" | "CSize" if args.is_empty() => {
                    Some((8, false, false, false, MirType::Int))
                }
                "Float" | "Float64" if args.is_empty() => Some((8, false, true, false, MirType::Float)),
                "Ptr" | "MutPtr" | "CStr" => Some((8, false, false, false, MirType::Int)),
                _ => None,
            },
            _ => None,
        }
    }

    fn is_c_or_buf_ast(&self, ty: &TypeExpr) -> bool {
        let resolved = self.resolve_alias_ast(ty);
        match resolved {
            TypeExpr::Named { name, .. } => {
                matches!(name.as_str(), "Bytes" | "Text" | "String")
                    || self.c_value_records.contains(&name)
            }
            _ => false,
        }
    }

    fn extract_pointee_ty(&self, ty: &TypeExpr) -> Option<TypeExpr> {
        let resolved = self.resolve_alias_ast(ty);
        match resolved {
            TypeExpr::Named { name, args, .. }
                if (name == "Ptr" || name == "MutPtr") && args.len() == 1 =>
            {
                Some(args[0].clone())
            }
            _ => None,
        }
    }

    fn int_spec_to_ast(spec: (u8, bool)) -> TypeExpr {
        let name = match spec {
            (8, true) => "Int8",
            (8, false) => "UInt8",
            (16, true) => "Int16",
            (16, false) => "UInt16",
            (32, true) => "Int32",
            (32, false) => "UInt32",
            (64, false) => "UInt64",
            _ => "Int64",
        };
        TypeExpr::Named {
            name: name.into(),
            version: None,
            args: Vec::new(),
            span: Span::default(),
        }
    }

    fn infer_scalar_slot_ast(&self, slot: &str) -> Option<TypeExpr> {
        if let Some(at) = self.local_ast_types.get(slot) {
            if self.is_c_or_buf_ast(at) {
                return None;
            }
            return Some(at.clone());
        }
        if self.local_records.contains_key(slot) {
            return None;
        }
        if let Some(&spec) = self.local_int_specs.get(slot) {
            return Some(Self::int_spec_to_ast(spec));
        }
        match self.local_types.get(slot).copied() {
            Some(MirType::Int) => Some(Self::int_spec_to_ast((64, true))),
            Some(MirType::Bool) => Some(TypeExpr::Named {
                name: "Bool".into(),
                version: None,
                args: Vec::new(),
                span: Span::default(),
            }),
            Some(MirType::Float) => Some(TypeExpr::Named {
                name: "Float64".into(),
                version: None,
                args: Vec::new(),
                span: Span::default(),
            }),
            _ => None,
        }
    }

    fn infer_scalar_val_ast(&self, v: MirVal) -> Option<TypeExpr> {
        if let Some(at) = self.val_ast_types.get(&v) {
            if self.is_c_or_buf_ast(at) {
                return None;
            }
            return Some(at.clone());
        }
        if self.val_records.contains_key(&v) {
            return None;
        }
        if let Some(&spec) = self.val_int_specs.get(&v) {
            return Some(Self::int_spec_to_ast(spec));
        }
        match self.val_ty(v) {
            MirType::Int => Some(Self::int_spec_to_ast((64, true))),
            MirType::Bool => Some(TypeExpr::Named {
                name: "Bool".into(),
                version: None,
                args: Vec::new(),
                span: Span::default(),
            }),
            MirType::Float => Some(TypeExpr::Named {
                name: "Float64".into(),
                version: None,
                args: Vec::new(),
                span: Span::default(),
            }),
            _ => None,
        }
    }

    /// D-37: Lowers typed raw pointer & memory primitives (`ptr_of`, `mut_ptr_of`,
    /// `ptr_read`, `volatile_read`, `ptr_write`, `volatile_write`, `ptr_is_null`,
    /// `__ptr_add`) into canonical width-typed MIR instructions.
    ///
    /// Returns:
    /// - `None` if an operand terminated control flow (early return),
    /// - `Some(Some(val))` if handled as canonical D-37 MIR,
    /// - `Some(None)` if not a typed-scalar memory op (fall through to generic `MirInst::Call`,
    ///   e.g. `@ffi.repr(C)` struct / `Bytes` / `Text` buffer pointers).
    fn try_lower_typed_mem_builtin(
        &mut self,
        fname: &str,
        args: &[CallArg],
    ) -> Option<Option<MirVal>> {
        if fname == "ptr_is_null" && args.len() == 1 {
            let p = self.lower_expr(&args[0].value, None)?;
            let z = self.fresh_val(MirType::Int);
            self.emit(MirInst::ConstInt { dst: z, val: 0 });
            let d = self.fresh_val(MirType::Bool);
            self.emit(MirInst::BinOp {
                dst: d,
                op: "Eq".into(),
                lhs: p,
                rhs: z,
                ty: MirType::Bool,
                proved_no_overflow: true,
            });
            return Some(Some(d));
        }
        if fname == "__ptr_add" && args.len() == 3 {
            let p = self.lower_expr(&args[0].value, None)?;
            let n = self.lower_expr(&args[1].value, None)?;
            let sz = self.lower_expr(&args[2].value, None)?;
            let off = self.fresh_val(MirType::Int);
            self.emit(MirInst::Call {
                dst: off,
                callee: "wrapping_mul".into(),
                args: vec![n, sz],
                ty: MirType::Int,
            });
            let d = self.fresh_val(MirType::Int);
            if let Some(pat) = self.val_ast_types.get(&p).cloned() {
                self.val_ast_types.insert(d, pat);
            }
            self.emit(MirInst::Call {
                dst: d,
                callee: "wrapping_add".into(),
                args: vec![p, off],
                ty: MirType::Int,
            });
            return Some(Some(d));
        }
        if (fname == "ptr_of" || fname == "mut_ptr_of") && args.len() == 1 {
            let is_mut = fname == "mut_ptr_of";
            let arg = &args[0].value;
            if let ExprKind::Ident(vname) = &arg.kind
                && self.var_map.contains_key(vname)
            {
                let slot = self.resolve_slot(vname);
                if let Some(elem_ast) = self.infer_scalar_slot_ast(&slot)
                    && let Some((w, signed, is_float, _is_bool, _mty)) =
                        self.resolve_mem_scalar_spec(&elem_ast)
                {
                    self.non_movable.insert(slot.clone());
                    let d = self.fresh_val(MirType::Int);
                    self.val_int_specs.insert(d, (64, false));
                    self.val_ast_types.insert(
                        d,
                        TypeExpr::Named {
                            name: if is_mut { "MutPtr" } else { "Ptr" }.into(),
                            version: None,
                            args: vec![elem_ast],
                            span: Span::default(),
                        },
                    );
                    self.emit(MirInst::AddrOfLocal {
                        dst: d,
                        name: slot,
                        is_mut,
                        width_bytes: w,
                        signed,
                        is_float,
                    });
                    return Some(Some(d));
                }
                return Some(None);
            }
            // Non-ident scalar rvalue (e.g. `Ptr.of(42)` or `Ptr.of(CONST_X)`):
            // materialize into an anonymous stack slot only if it's a scalar/ptr value.
            let v = self.lower_expr(arg, None)?;
            if let Some(elem_ast) = self.infer_scalar_val_ast(v)
                && let Some((w, signed, is_float, _is_bool, mty)) =
                    self.resolve_mem_scalar_spec(&elem_ast)
            {
                let tmp = self.alloc_local_slot("__ptrof_tmp", mty);
                self.non_movable.insert(tmp.clone());
                self.local_ast_types.insert(tmp.clone(), elem_ast.clone());
                if !is_float && mty == MirType::Int {
                    self.local_int_specs.insert(tmp.clone(), (w * 8, signed));
                }
                self.emit(MirInst::StoreLocal {
                    name: tmp.clone(),
                    val: v,
                });
                let d = self.fresh_val(MirType::Int);
                self.val_int_specs.insert(d, (64, false));
                self.val_ast_types.insert(
                    d,
                    TypeExpr::Named {
                        name: if is_mut { "MutPtr" } else { "Ptr" }.into(),
                        version: None,
                        args: vec![elem_ast],
                        span: Span::default(),
                    },
                );
                self.emit(MirInst::AddrOfLocal {
                    dst: d,
                    name: tmp,
                    is_mut,
                    width_bytes: w,
                    signed,
                    is_float,
                });
                return Some(Some(d));
            }
            // Buffer/cstruct rvalue: emit Call with already-lowered `v` so we don't lower `arg` twice!
            let d = self.fresh_val(MirType::Int);
            self.emit(MirInst::Call {
                dst: d,
                callee: fname.to_string(),
                args: vec![v],
                ty: MirType::Int,
            });
            return Some(Some(d));
        }
        if (fname == "ptr_read" || fname == "volatile_read") && args.len() == 1 {
            let pv = self.lower_expr(&args[0].value, None)?;
            if let Some(pat) = self.val_ast_types.get(&pv).cloned()
                && let Some(elem_ty) = self.extract_pointee_ty(&pat)
                && let Some((w, signed, is_float, is_bool, mty)) =
                    self.resolve_mem_scalar_spec(&elem_ty)
            {
                let d = self.fresh_val(mty);
                self.val_ast_types.insert(d, elem_ty);
                if mty == MirType::Int {
                    self.val_int_specs.insert(d, (w * 8, signed));
                }
                self.emit(MirInst::MemLoad {
                    dst: d,
                    ptr: pv,
                    width_bytes: w,
                    signed,
                    is_float,
                    is_bool,
                    volatile: fname == "volatile_read",
                });
                return Some(Some(d));
            }
            let d = self.fresh_val(MirType::Any);
            self.emit(MirInst::Call {
                dst: d,
                callee: fname.to_string(),
                args: vec![pv],
                ty: MirType::Any,
            });
            return Some(Some(d));
        }
        if (fname == "ptr_write" || fname == "volatile_write") && args.len() == 2 {
            let pv = self.lower_expr(&args[0].value, None)?;
            let vv = self.lower_expr(&args[1].value, None)?;
            let elem_ty = self
                .val_ast_types
                .get(&pv)
                .and_then(|pat| self.extract_pointee_ty(pat))
                .or_else(|| self.infer_scalar_val_ast(vv));
            if let Some(et) = elem_ty
                && let Some((w, _signed, is_float, _is_bool, _mty)) =
                    self.resolve_mem_scalar_spec(&et)
            {
                self.emit(MirInst::MemStore {
                    ptr: pv,
                    val: vv,
                    width_bytes: w,
                    is_float,
                    volatile: fname == "volatile_write",
                });
                return Some(Some(self.emit_unit()));
            }
            let d = self.fresh_val(MirType::Unit);
            self.emit(MirInst::Call {
                dst: d,
                callee: fname.to_string(),
                args: vec![pv, vv],
                ty: MirType::Unit,
            });
            return Some(Some(d));
        }
        Some(None)
    }
}
