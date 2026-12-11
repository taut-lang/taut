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
                let l_is_float = self.is_val_float_like(l);
                let r_is_float = self.is_val_float_like(r);
                let is_fp = l_is_float || r_is_float;
                let int_ty = if !is_fp {
                    self.binary_int_result_ty(*op, l, r)
                } else {
                    MirType::Any
                };
                let ty = match op {
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        MirType::Bool
                    }
                    BinOp::Concat => MirType::Text,
                    _ if is_fp => {
                        if self.is_val_f32(l) || self.is_val_f32(r) {
                            MirType::Float32
                        } else {
                            MirType::Float
                        }
                    }
                    _ => int_ty,
                };
                let is_u64 = !is_fp && int_ty.is_u64();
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
                if !is_cmp && ty == MirType::Float32 {
                    self.val_ast_types.insert(
                        d,
                        TypeExpr::Named {
                            name: "Float32".into(),
                            version: None,
                            args: Vec::new(),
                            span: expr.span,
                        },
                    );
                } else if !is_cmp && !is_fp {
                    if let Some(spec) = ty.int_spec() {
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
                    UnOp::Neg | UnOp::BitNot => {
                        if self.is_val_f32(ov) {
                            MirType::Float32
                        } else if self.is_val_float_like(ov) {
                            MirType::Float
                        } else {
                            self.val_ty(ov)
                        }
                    }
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
                if matches!(op, UnOp::Neg) && self.is_val_f32(ov) {
                    if let Some(at) = self.val_ast_types.get(&ov).cloned() {
                        self.val_ast_types.insert(d, at);
                    }
                }
                if matches!(op, UnOp::Neg | UnOp::BitNot) && !self.is_val_float_like(ov) {
                    if let Some(spec) = ty.int_spec() {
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
                    if let Some(at) = self.val_ast_types.get(&t).cloned() {
                        self.val_ast_types.insert(d, at);
                    }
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
                if let Some(et) = self
                    .val_ast_types
                    .get(&t)
                    .cloned()
                    .and_then(|a| self.resolve_seq_elem_ast(&a))
                {
                    self.record_val_ast_type(d, et);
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
                let rname = self.resolve_val_record_name(t);
                let fty = rname
                    .as_ref()
                    .and_then(|rn| {
                        self.record_field_types
                            .get(&(rn.clone(), field.clone()))
                            .copied()
                    })
                    .unwrap_or(MirType::Any);
                let d = self.fresh_val(fty);
                if let Some(f_ast) = rname.as_ref().and_then(|rn| {
                    self.record_field_ast_types
                        .get(&(rn.clone(), field.clone()))
                        .cloned()
                }) {
                    self.record_val_ast_type(d, f_ast);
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
                let elem_ast = self.val_ast_types.get(&t).cloned().and_then(|at| {
                    match self.resolve_alias_ast(&at) {
                        TypeExpr::Tuple(ts, _) => ts.get(*index).cloned(),
                        _ => None,
                    }
                });
                let elem_ty = elem_ast
                    .as_ref()
                    .map(|et| resolve_mir_type(et, self.aliases))
                    .unwrap_or(MirType::Any);
                let d = self.fresh_val(elem_ty);
                if let Some(et) = elem_ast {
                    self.record_val_ast_type(d, et);
                }
                self.emit(MirInst::TupleLoad {
                    dst: d,
                    target: t,
                    index: *index,
                    ty: elem_ty,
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
                    if let Some(spec) = self
                        .record_field_types
                        .get(&(eff_name.clone(), fnm.clone()))
                        .and_then(|t| t.int_spec())
                    {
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
                        if let Some(spec) = self
                            .record_field_types
                            .get(&(eff_name.clone(), fnm.clone()))
                            .and_then(|t| t.int_spec())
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
                    if let Some(spec) = self
                        .record_field_types
                        .get(&(eff_name.clone(), fnm.clone()))
                        .and_then(|t| t.int_spec())
                    {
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
                if let Some(first_et) = avs.first().and_then(|v| self.val_ast_types.get(v).cloned()) {
                    self.val_ast_types.insert(
                        d,
                        TypeExpr::Named {
                            name: "List".into(),
                            version: None,
                            args: vec![first_et],
                            span: expr.span,
                        },
                    );
                }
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
                let elem_ats: Option<Vec<TypeExpr>> = avs
                    .iter()
                    .map(|v| self.val_ast_types.get(v).cloned())
                    .collect();
                if let Some(ts) = elem_ats {
                    self.val_ast_types.insert(d, TypeExpr::Tuple(ts, expr.span));
                }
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
                self.lower_call_expr(expr, callee, args, bind_name)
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
                    self.propagate_merge_meta(merge_param, &arm_vals);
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
                                    let is_u64 = self.val_ty(sv).is_u64();
                                    let c_lo = self.fresh_val(MirType::Bool);
                                    self.emit(MirInst::BinOp {
                                        dst: c_lo,
                                        op: if is_u64 { "UGe" } else { "Ge" }.into(),
                                        lhs: sv,
                                        rhs: lo,
                                        ty: MirType::Bool,
                                        proved_no_overflow: false,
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
                                self.bind_local_from_val(bname, sv);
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
                    self.propagate_merge_meta(merge_param, &arm_vals);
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
                let ok_ast = self.val_ast_types.get(&v).cloned().and_then(|at| {
                    match self.resolve_alias_ast(&at) {
                        TypeExpr::Named { name, args, .. }
                            if matches!(name.as_str(), "Result" | "Option") =>
                        {
                            args.first().cloned()
                        }
                        _ => None,
                    }
                });
                let ok_ty = ok_ast
                    .as_ref()
                    .map(|t| resolve_mir_type(t, self.aliases))
                    .unwrap_or(MirType::Any);
                let unwrapped = self.fresh_val(ok_ty);
                if let Some(at) = ok_ast {
                    self.record_val_ast_type(unwrapped, at);
                }
                self.emit(MirInst::EnumFieldLoad {
                    dst: unwrapped,
                    target: v,
                    index: 0,
                    ty: ok_ty,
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
                if src_ty.is_int_like()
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
                        let casted = self.fresh_val(MirType::from_int_spec(bits, signed));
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
                    let casted = self.fresh_val(MirType::from_int_spec(bits, signed));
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
}
