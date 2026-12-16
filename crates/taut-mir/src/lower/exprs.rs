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
            ExprKind::CStr(bytes) => {
                let d = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstCStr { dst: d, bytes: bytes.clone() });
                Some(d)
            }
            ExprKind::ByteStr(bytes) => {
                let mut rodata = bytes.clone();
                rodata.push(0);
                let ptr_v = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstCStr { dst: ptr_v, bytes: rodata });
                let len_v = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: len_v, val: bytes.len() as i64 });
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::AllocRecord {
                    dst: d,
                    record: "Span".into(),
                    fields: vec![("ptr".into(), ptr_v), ("len".into(), len_v)],
                    stack_promoted: false,
                    reuse_from: None,
                });
                Some(d)
            }
            ExprKind::Ident(name) => {
                // 1. Local variable / parameter takes lexical precedence
                if self.var_map.contains_key(name) {
                    return Some(self.record_load(name, expr.id));
                }
                // 1b. Module-level `@static_global` / `@thread_local` mutable storage (`DEF-81`)
                if let Some(sg) = self.static_globals.get(name) {
                    let d = self.fresh_val(sg.ty);
                    if let Some(at) = self.static_global_ast_types.get(name).cloned() {
                        self.record_val_ast_type(d, at);
                    }
                    self.emit(MirInst::Call {
                        dst: d,
                        callee: format!("__mir_static_load::{}", sg.name),
                        args: Vec::new(),
                        ty: sg.ty,
                    });
                    return Some(d);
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
                        MirConst::CStr(bytes) => {
                            let d = self.fresh_val(MirType::Int);
                            self.emit(MirInst::ConstCStr { dst: d, bytes: bytes.clone() });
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
                // First-class SIMD vector operators (`+`, `-`, `*`, `/`, `&`, `|`, `^`) across all 7 SimdKinds
                let simd_ast = self
                    .val_ast_types
                    .get(&l)
                    .or_else(|| self.val_ast_types.get(&r))
                    .cloned();
                if let Some(ref sat) = simd_ast
                    && let Some(sk) = taut_syntax::layout::SimdKind::from_type_expr(sat)
                    && let Some((builtin, code)) = sk.binop_builtin(*op)
                {
                    let code_v = self.fresh_val(MirType::Int);
                    self.emit(MirInst::ConstInt { dst: code_v, val: code });
                    let d = self.fresh_val(MirType::Any);
                    self.val_ast_types.insert(d, sat.clone());
                    self.emit(MirInst::Call {
                        dst: d,
                        callee: builtin.to_string(),
                        args: vec![l, r, code_v],
                        ty: MirType::Any,
                    });
                    return Some(d);
                }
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
                let is_hir_text_cmp = matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
                    && (self.hints.text_cmp_nodes.contains(&expr.id)
                        || self.val_ty(l) == MirType::Text
                        || self.val_ty(r) == MirType::Text);
                let is_u64 = !is_fp && !is_hir_text_cmp && int_ty.is_u64();
                let op_name = binop_mir_name(*op, is_u64);
                let d = self.fresh_val(ty);
                if is_hir_text_cmp {
                    self.text_cmp_vals.insert(d);
                }
                self.val_lines.insert(d, expr.span.line as u32);
                if self.in_wrapping
                    && !is_fp
                    && matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul)
                {
                    let wfn = match op {
                        BinOp::Add => "wrapping_add",
                        BinOp::Sub => "wrapping_sub",
                        _ => "wrapping_mul",
                    };
                    self.emit(MirInst::Call {
                        dst: d,
                        callee: wfn.to_string(),
                        args: vec![l, r],
                        ty,
                    });
                } else {
                    let nsw = self
                        .hints
                        .proved_no_overflow
                        .contains_for(expr.id, Some(&self.fn_name));
                    let nonzero_div = matches!(op, BinOp::Div | BinOp::Mod)
                        && self
                            .hints
                            .proved_nonzero_divs
                            .contains_for(expr.id, Some(&self.fn_name));
                    self.emit(MirInst::BinOp {
                        dst: d,
                        op: op_name.to_string(),
                        lhs: l,
                        rhs: r,
                        ty,
                        proved_no_overflow: nsw,
                        proved_nonzero_div: nonzero_div,
                    });
                }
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
                if self.in_wrapping
                    && matches!(op, UnOp::Neg)
                    && let ExprKind::Int(v) = inner.kind
                {
                    let d = self.fresh_val(MirType::Int);
                    self.val_lines.insert(d, expr.span.line as u32);
                    self.emit(MirInst::ConstInt {
                        dst: d,
                        val: v.wrapping_neg(),
                    });
                    return Some(d);
                }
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
                if self.in_wrapping && matches!(op, UnOp::Neg) && !self.is_val_float_like(ov) {
                    let z = self.fresh_val(ty);
                    self.emit(MirInst::ConstInt { dst: z, val: 0 });
                    self.emit(MirInst::Call {
                        dst: d,
                        callee: "wrapping_sub".to_string(),
                        args: vec![z, ov],
                        ty,
                    });
                } else {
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
                }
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
                if !matches!(&index.kind, ExprKind::Range { .. })
                    && let ExprKind::Ident(cname) = &target.kind
                    && !self.var_map.contains_key(cname)
                    && let Some(spec) = self.rodata_arrays.get(cname).cloned()
                {
                    let idx_v = self.lower_expr(index, None)?;
                    let safe = self
                        .hints
                        .proved_safe_indices
                        .contains_for(expr.id, Some(&self.fn_name));
                    let elem_ty = match spec.elem_ty_name.as_str() {
                        "Int8" => MirType::Int8,
                        "UInt8" | "Byte" => MirType::UInt8,
                        "Int16" => MirType::Int16,
                        "UInt16" => MirType::UInt16,
                        "Int32" => MirType::Int32,
                        "UInt32" => MirType::UInt32,
                        "UInt64" | "USize" => MirType::UInt64,
                        "Bool" => MirType::Bool,
                        "Float32" => MirType::Float32,
                        "Float" | "Float64" => MirType::Float,
                        _ => MirType::Int,
                    };
                    let d = self.fresh_val(elem_ty);
                    self.record_val_ast_type(
                        d,
                        TypeExpr::Named {
                            name: spec.elem_ty_name.clone(),
                            version: None,
                            args: Vec::new(),
                            span: expr.span,
                        },
                    );
                    let callee = if safe {
                        format!("__mir_rodata_load::{}", cname)
                    } else {
                        format!("__mir_rodata_load_chk::{}", cname)
                    };
                    self.emit(MirInst::Call {
                        dst: d,
                        callee,
                        args: vec![idx_v],
                        ty: elem_ty,
                    });
                    return Some(d);
                }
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
                if let Some(bfl) = self.resolve_val_bitfield(t).cloned() {
                    return Some(self.lower_bitfield_field_read(t, &bfl, field));
                }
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
                if let Some(bfl) = self.bitfields.get(&eff_name).cloned() {
                    return self.lower_bitfield_lit(&eff_name, &bfl, fields, expr.span);
                }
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
                // Only record `List[T]` when the element carries an explicit AST type (e.g.
                // `UInt64`, `Int32`, `Record`). Never fabricate `List[Int]` from untyped integer
                // literals (`[10, 11]` or lowered `@ffi.repr(Int32)` enum discriminants), or
                // `StoreLocal` back-propagation into `var ops List[Op]` (`Scalar4`) is blocked!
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
                let mut elem_ats = Vec::with_capacity(elems.len());
                for e in elems {
                    let v = self.lower_expr(e, None)?;
                    let at = self.val_ast_types.get(&v).cloned().unwrap_or_else(|| {
                        TypeExpr::Named {
                            name: self.val_ty(v).display_str().into(),
                            version: None,
                            args: Vec::new(),
                            span: e.span,
                        }
                    });
                    elem_ats.push(at);
                    avs.push(v);
                }
                let d = self.fresh_val(MirType::Any);
                self.val_ast_types.insert(d, TypeExpr::Tuple(elem_ats, expr.span));
                self.emit(MirInst::AllocTuple {
                    dst: d,
                    elems: avs,
                });
                Some(d)
            }
            ExprKind::ArrayRepeat { value, len } => {
                let v = self.lower_expr(value, None)?;
                let elem_ast = self.val_ast_types.get(&v).cloned().unwrap_or_else(|| TypeExpr::Named {
                    name: self.val_ty(v).display_str().into(),
                    version: None,
                    args: Vec::new(),
                    span: value.span,
                });
                let arr_ast = TypeExpr::Array {
                    elem: Box::new(elem_ast),
                    len: *len,
                    span: expr.span,
                };
                if *len <= 64 {
                    let d = self.fresh_val(MirType::Any);
                    self.val_ast_types.insert(d, arr_ast);
                    self.emit(MirInst::AllocList {
                        dst: d,
                        elems: vec![v; *len],
                    });
                    return Some(d);
                }
                let n = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: n, val: *len as i64 });
                let d = self.fresh_val(MirType::Any);
                self.val_ast_types.insert(d, arr_ast);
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
                // W0451 zero-cost dead-branch folding: when `taut-verify` proved a pure
                // `if cond` is unconditionally true/false from `@distinct` / `type ... where`
                // invariants, elide the runtime branch completely!
                if let Some(&const_val) = self.hints.const_if_conds.get(&expr.id) {
                    if const_val {
                        return self.lower_block(then_block);
                    } else {
                        return match else_branch {
                            Some(eb) => self.lower_expr(eb, bind_name),
                            None => Some(self.emit_unit()),
                        };
                    }
                }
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
proved_nonzero_div: false,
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
                                        lhs: sv,
                                        rhs: hi,
                                        ty: MirType::Bool,
                                        proved_no_overflow: false,
proved_nonzero_div: false,
                                    });
                                    let both = self.fresh_val(MirType::Bool);
                                    self.emit(MirInst::BinOp {
                                        dst: both,
                                        op: "And".into(),
                                        lhs: c_lo,
                                        rhs: c_hi,
                                        ty: MirType::Bool,
                                        proved_no_overflow: false,
proved_nonzero_div: false,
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
proved_nonzero_div: false,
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
proved_nonzero_div: false,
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
                    self.local_scopes.push(Vec::new());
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
                            let arm_bound: Vec<String> = self
                                .local_scopes
                                .last()
                                .cloned()
                                .unwrap_or_default()
                                .into_iter()
                                .filter(|sl| self.slot_may_need_drop(sl))
                                .collect();
                            let else_tgt = if arm_bound.is_empty() {
                                next_arm_bb.unwrap()
                            } else {
                                let gfail = self.new_block(format!("match_gfail_{}", arm_idx));
                                gfail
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
                                    target: next_arm_bb.unwrap(),
                                    args: Vec::new(),
                                });
                            }
                            self.switch_to(body_bb);
                        } else {
                            // Guard unconditionally terminated (e.g. `return`/`break`/`continue`).
                            let _ = self.local_scopes.pop();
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
                    let arm_locals = self.local_scopes.pop().unwrap_or_default();
                    if !self.cur_terminated {
                        self.emit_drop_locals_slice(&arm_locals);
                    }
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
proved_nonzero_div: false,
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
                let resolved_from_fn = if expr.id.is_valid()
                    && let Some(conv) = self.hints.try_error_conversions.get(&expr.id)
                {
                    if !conv.resolved_sym.is_empty()
                        && self.fn_ret_types.contains_key(&conv.resolved_sym)
                    {
                        Some(conv.resolved_sym.clone())
                    } else {
                        self.from_impls
                            .get(&(conv.dst_ty.display_name(), conv.src_ty.display_name()))
                            .cloned()
                    }
                } else {
                    match (src_err_name, dst_err_name) {
                        (Some(se), Some(de)) if se != de => self.from_impls.get(&(de, se)).cloned(),
                        _ => None,
                    }
                };
                let converted_err = resolved_from_fn.map(|from_fn| {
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
                });
                let ret_err_val = converted_err.unwrap_or(v);
                let defers = self.collect_defers_from_depth(0);
                self.run_defer_blocks(defers);
                self.emit_drop_locals_from_depth(0);
                self.set_term(MirTerminator::Return(Some(ret_err_val)));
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
            ExprKind::Wrapping(b) => {
                let prev = self.in_wrapping;
                self.in_wrapping = true;
                let res = self.lower_block(b);
                self.in_wrapping = prev;
                res
            }
            ExprKind::Comptime(b) => {
                let _ = self.lower_block(b)?;
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::Unsupported {
                    dst: d,
                    reason: "`comptime` block not lowered in MIR Milestone 1".into(),
                });
                Some(d)
            }
            ExprKind::Cast { expr: inner, ty } => self.lower_cast_expr(expr.id, inner, ty),
            ExprKind::TryCast { expr: inner, ty } => {
                // Lower `x as? T` to `Result[T, Text]`: narrowing/sign-changing integer targets
                // emit an exact range check branching to `Ok(casted)` vs `Err(msg)`; widening /
                // lossless casts emit `Ok(casted)` directly with zero `MirInst::Unsupported`.
                // Always attach `Result[ty, Text]` AST metadata so downstream `?` unwraps to the
                // exact target type instead of degrading to `MirType::Any`.
                let result_ast_ty = TypeExpr::Named {
                    name: "Result".into(),
                    version: None,
                    args: vec![
                        ty.clone(),
                        TypeExpr::Named {
                            name: "Text".into(),
                            version: None,
                            args: Vec::new(),
                            span: expr.span,
                        },
                    ],
                    span: expr.span,
                };
                let raw = self.lower_expr(inner, None)?;
                let option_ast_ty = TypeExpr::Named {
                    name: "Option".into(),
                    version: None,
                    args: vec![ty.clone()],
                    span: expr.span,
                };
                let dst_raw_name = ty.display_name();
                let src_raw_name = self
                    .val_ast_types
                    .get(&raw)
                    .map(|t| t.display_name())
                    .or_else(|| self.peek_expr_ast_type(inner).map(|t| t.display_name()));
                if expr.id.is_valid()
                    && let Some(conv) = self.hints.cast_conversions.get(&expr.id).cloned()
                {
                    if conv.trait_name == "TryFrom" || conv.trait_name == "Distinct" {
                        let target_fn = if !conv.resolved_sym.is_empty()
                            && self.fn_ret_types.contains_key(&conv.resolved_sym)
                        {
                            Some(conv.resolved_sym)
                        } else if conv.trait_name == "TryFrom" {
                            self.try_from_impls
                                .get(&(conv.dst_ty.display_name(), conv.src_ty.display_name()))
                                .cloned()
                        } else {
                            let q = format!("{}.try_from", dst_raw_name);
                            self.fn_ret_types.contains_key(&q).then_some(q)
                        };
                        if let Some(tf_fn) = target_fn {
                            let d = self.fresh_val(MirType::Any);
                            self.val_ast_types.insert(d, option_ast_ty);
                            self.emit(MirInst::Call {
                                dst: d,
                                callee: tf_fn,
                                args: vec![raw],
                                ty: MirType::Any,
                            });
                            return Some(d);
                        }
                        let some_val = self.fresh_val(MirType::Any);
                        self.val_ast_types.insert(some_val, option_ast_ty);
                        self.emit(MirInst::AllocEnum {
                            dst: some_val,
                            enum_name: "Option".into(),
                            variant: "Some".into(),
                            fields: vec![raw],
                        });
                        return Some(some_val);
                    }
                }
                if let Some(ref srn) = src_raw_name
                    && let Some(tf_fn) = self.try_from_impls.get(&(dst_raw_name.clone(), srn.clone())).cloned()
                {
                    let d = self.fresh_val(MirType::Any);
                    self.val_ast_types.insert(d, option_ast_ty);
                    self.emit(MirInst::Call {
                        dst: d,
                        callee: tf_fn,
                        args: vec![raw],
                        ty: MirType::Any,
                    });
                    return Some(d);
                }
                if let TypeExpr::Named { name: dn, .. } = ty
                    && self.distinct_aliases.contains(dn)
                {
                    let q = format!("{}.try_from", dn);
                    if self.fn_ret_types.contains_key(&q) {
                        let d = self.fresh_val(MirType::Any);
                        self.val_ast_types.insert(d, option_ast_ty);
                        self.emit(MirInst::Call {
                            dst: d,
                            callee: q,
                            args: vec![raw],
                            ty: MirType::Any,
                        });
                        return Some(d);
                    }
                    let some_val = self.fresh_val(MirType::Any);
                    self.val_ast_types.insert(some_val, option_ast_ty);
                    self.emit(MirInst::AllocEnum {
                        dst: some_val,
                        enum_name: "Option".into(),
                        variant: "Some".into(),
                        fields: vec![raw],
                    });
                    return Some(some_val);
                }
                let orig_src_ty = self.val_ty(raw);
                if let Some((bits, signed)) =
                    resolve_int_cast_spec(ty, self.aliases, self.refined_aliases)
                    && (orig_src_ty.is_int_like() || orig_src_ty == MirType::Any)
                {
                    let (check_val, src_ty) = if orig_src_ty.is_int_like() {
                        (raw, orig_src_ty)
                    } else {
                        // Fail-closed for `MirType::Any`: recover scalar integer type from
                        // `val_ast_types` or AST peek; if signedness is genuinely unknown, do NOT
                        // assume signed `Int` already fits `Int` (could hide `UInt64 >= 2^63`).
                        let ast_int_ty_opt = self
                            .val_ast_types
                            .get(&raw)
                            .cloned()
                            .or_else(|| self.peek_expr_ast_type(inner))
                            .map(|at| resolve_mir_type(&at, self.aliases))
                            .filter(|mt| mt.is_int_like());
                        let Some(ast_int_ty) = ast_int_ty_opt else {
                            let d = self.fresh_val(MirType::Any);
                            self.emit(MirInst::Unsupported {
                                dst: d,
                                reason: "ambiguous `Any` source type for integer `as?` cast".into(),
                            });
                            return Some(d);
                        };
                        let tmp = self.fresh_val(ast_int_ty);
                        self.emit(MirInst::Call {
                            dst: tmp,
                            callee: "__mir_to_int".into(),
                            args: vec![raw],
                            ty: ast_int_ty,
                        });
                        (tmp, ast_int_ty)
                    };
                    let (src_bits, src_signed) = src_ty.int_spec().unwrap_or((64, true));
                    let (slo, shi) = super::exprs_calls::int_spec_bounds(src_bits, src_signed);
                    let (dlo, dhi) = super::exprs_calls::int_spec_bounds(bits, signed);
                    if slo < dlo || shi > dhi {
                        let in_range =
                            self.emit_int_range_check_cond(check_val, src_ty, slo, shi, dlo, dhi);
                        let ok_bb = self.new_block("trycast_ok");
                        let err_bb = self.new_block("trycast_err");
                        let join_bb = self.new_block("trycast_join");
                        let join_param = self.fresh_val(MirType::Any);
                        self.val_ast_types.insert(join_param, result_ast_ty.clone());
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
                        self.val_ast_types.insert(casted, ty.clone());
                        self.emit(MirInst::CastInt {
                            dst: casted,
                            operand: check_val,
                            bits,
                            signed,
                        });
                        let ok_val = self.fresh_val(MirType::Any);
                        self.val_ast_types.insert(ok_val, result_ast_ty.clone());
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
                        self.val_ast_types.insert(err_val, result_ast_ty);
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
                    self.val_ast_types.insert(casted, ty.clone());
                    self.emit(MirInst::CastInt {
                        dst: casted,
                        operand: check_val,
                        bits,
                        signed,
                    });
                    let ok_val = self.fresh_val(MirType::Any);
                    self.val_ast_types.insert(ok_val, result_ast_ty);
                    self.emit(MirInst::AllocEnum {
                        dst: ok_val,
                        enum_name: "Result".into(),
                        variant: "Ok".into(),
                        fields: vec![casted],
                    });
                    return Some(ok_val);
                }
                let ok_val = self.fresh_val(MirType::Any);
                self.val_ast_types.insert(ok_val, result_ast_ty);
                self.emit(MirInst::AllocEnum {
                    dst: ok_val,
                    enum_name: "Result".into(),
                    variant: "Ok".into(),
                    fields: vec![raw],
                });
                Some(ok_val)
            }
            ExprKind::GenericInst { expr: inner, .. } => self.lower_expr(inner, bind_name),
            ExprKind::Await(inner) => {
                let _ = self.lower_expr(inner, None)?;
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::Unsupported {
                    dst: d,
                    reason: "`await` suspension point".into(),
                });
                Some(d)
            }
            ExprKind::Old(inner) => {
                let _ = self.lower_expr(inner, None)?;
                let d = self.fresh_val(MirType::Any);
                self.emit(MirInst::Unsupported {
                    dst: d,
                    reason: "`old` not modeled in MIR Milestone 1".into(),
                });
                Some(d)
            }
            ExprKind::Quantifier {
                is_forall,
                var,
                var_ty,
                lo,
                hi,
                body,
                ..
            } => {
                if var_ty.is_some() {
                    collect_bound_slots_in_expr(&self.var_map, body, &mut self.non_movable);
                    let d = self.fresh_val(MirType::Bool);
                    self.emit(MirInst::Unsupported {
                        dst: d,
                        reason: "unbounded typed quantifier is spec-only in MIR".into(),
                    });
                    return Some(d);
                }
                // Lower bounded integer quantifier `forall/exists var in lo..hi { body }`
                // directly into a clean SSA loop returning `MirType::Bool` (zero Unsupported!).
                let lo_v = self.lower_expr(lo, None)?;
                let hi_v = self.lower_expr(hi, None)?;
                let res_slot = self.alloc_local_slot("__q_res", MirType::Bool);
                let idx_slot = self.alloc_local_slot("__q_idx", MirType::Int);
                self.non_movable.insert(res_slot.clone());
                self.non_movable.insert(idx_slot.clone());
                let init_res = self.fresh_val(MirType::Bool);
                self.emit(MirInst::ConstBool {
                    dst: init_res,
                    val: *is_forall,
                });
                self.emit(MirInst::StoreLocal {
                    name: res_slot.clone(),
                    val: init_res,
                });
                self.emit(MirInst::StoreLocal {
                    name: idx_slot.clone(),
                    val: lo_v,
                });
                let hdr_bb = self.new_block("quant_hdr");
                let body_bb = self.new_block("quant_body");
                let step_bb = self.new_block("quant_step");
                let short_bb = self.new_block("quant_short");
                let exit_bb = self.new_block("quant_exit");
                self.set_term(MirTerminator::Jump {
                    target: hdr_bb,
                    args: Vec::new(),
                });

                self.switch_to(hdr_bb);
                let cur_i = self.fresh_val(MirType::Int);
                self.emit(MirInst::LoadLocal {
                    dst: cur_i,
                    name: idx_slot.clone(),
                    ty: MirType::Int,
                    is_last_use_move: false,
                    node_id: NodeId::DUMMY,
                });
                let in_range = self.fresh_val(MirType::Bool);
                self.emit(MirInst::BinOp {
                    dst: in_range,
                    op: "Lt".into(),
                    lhs: cur_i,
                    rhs: hi_v,
                    ty: MirType::Bool,
                    proved_no_overflow: true,
proved_nonzero_div: false,
                });
                self.set_term(MirTerminator::Branch {
                    cond: in_range,
                    then_bb: body_bb,
                    then_args: Vec::new(),
                    else_bb: exit_bb,
                    else_args: Vec::new(),
                });

                self.switch_to(body_bb);
                let saved_vars = self.var_map.clone();
                let var_slot = self.alloc_local_slot(var, MirType::Int);
                self.emit(MirInst::StoreLocal {
                    name: var_slot,
                    val: cur_i,
                });
                let pred_v = self.lower_expr(body, None)?;
                self.var_map = saved_vars;
                if !self.cur_terminated {
                    if *is_forall {
                        self.set_term(MirTerminator::Branch {
                            cond: pred_v,
                            then_bb: step_bb,
                            then_args: Vec::new(),
                            else_bb: short_bb,
                            else_args: Vec::new(),
                        });
                    } else {
                        self.set_term(MirTerminator::Branch {
                            cond: pred_v,
                            then_bb: short_bb,
                            then_args: Vec::new(),
                            else_bb: step_bb,
                            else_args: Vec::new(),
                        });
                    }
                }

                self.switch_to(short_bb);
                let short_res = self.fresh_val(MirType::Bool);
                self.emit(MirInst::ConstBool {
                    dst: short_res,
                    val: !*is_forall,
                });
                self.emit(MirInst::StoreLocal {
                    name: res_slot.clone(),
                    val: short_res,
                });
                self.set_term(MirTerminator::Jump {
                    target: exit_bb,
                    args: Vec::new(),
                });

                self.switch_to(step_bb);
                let prev_i = self.fresh_val(MirType::Int);
                self.emit(MirInst::LoadLocal {
                    dst: prev_i,
                    name: idx_slot.clone(),
                    ty: MirType::Int,
                    is_last_use_move: false,
                    node_id: NodeId::DUMMY,
                });
                let one_v = self.fresh_val(MirType::Int);
                self.emit(MirInst::ConstInt { dst: one_v, val: 1 });
                let next_i = self.fresh_val(MirType::Int);
                self.emit(MirInst::BinOp {
                    dst: next_i,
                    op: "Add".into(),
                    lhs: prev_i,
                    rhs: one_v,
                    ty: MirType::Int,
                    proved_no_overflow: true,
proved_nonzero_div: false,
                });
                self.emit(MirInst::StoreLocal {
                    name: idx_slot,
                    val: next_i,
                });
                self.set_term(MirTerminator::Jump {
                    target: hdr_bb,
                    args: Vec::new(),
                });

                self.switch_to(exit_bb);
                let out_v = self.fresh_val(MirType::Bool);
                self.emit(MirInst::LoadLocal {
                    dst: out_v,
                    name: res_slot,
                    ty: MirType::Bool,
                    is_last_use_move: false,
                    node_id: NodeId::DUMMY,
                });
                Some(out_v)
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

    pub(crate) fn resolve_val_bitfield(
        &self,
        v: MirVal,
    ) -> Option<&taut_syntax::layout::BitfieldLayout> {
        let ast = self.val_ast_types.get(&v)?;
        if let TypeExpr::Named { name, args, .. } = ast
            && args.is_empty()
        {
            return self.bitfields.get(name);
        }
        None
    }

    pub(crate) fn resolve_slot_bitfield(
        &self,
        slot: &str,
    ) -> Option<&taut_syntax::layout::BitfieldLayout> {
        let ast = self.local_ast_types.get(slot)?;
        if let TypeExpr::Named { name, args, .. } = ast
            && args.is_empty()
        {
            return self.bitfields.get(name);
        }
        None
    }

    pub(crate) fn bitfield_backing_mir_ty(sk: taut_syntax::layout::ScalarKind) -> MirType {
        use taut_syntax::layout::ScalarKind;
        match sk {
            ScalarKind::I8 => MirType::Int8,
            ScalarKind::U8 => MirType::UInt8,
            ScalarKind::I16 => MirType::Int16,
            ScalarKind::U16 => MirType::UInt16,
            ScalarKind::I32 => MirType::Int32,
            ScalarKind::U32 => MirType::UInt32,
            ScalarKind::I64 => MirType::Int,
            ScalarKind::U64 => MirType::UInt64,
            _ => MirType::Int,
        }
    }

    fn bool_or_int_to_word(&mut self, v: MirVal, is_bool: bool, word_ty: MirType) -> MirVal {
        let out = if is_bool || self.val_ty(v) == MirType::Bool {
            let t_bb = self.new_block("bf_bt");
            let f_bb = self.new_block("bf_bf");
            let j_bb = self.new_block("bf_bj");
            let jp = self.fresh_val(word_ty);
            self.blocks[j_bb.0 as usize].params.push(crate::BlockParam {
                val: jp,
                ty: word_ty,
            });
            self.set_term(MirTerminator::Branch {
                cond: v,
                then_bb: t_bb,
                then_args: Vec::new(),
                else_bb: f_bb,
                else_args: Vec::new(),
            });
            self.switch_to(t_bb);
            let one = self.fresh_val(word_ty);
            self.emit(MirInst::ConstInt { dst: one, val: 1 });
            self.set_term(MirTerminator::Jump {
                target: j_bb,
                args: vec![one],
            });
            self.switch_to(f_bb);
            let zero = self.fresh_val(word_ty);
            self.emit(MirInst::ConstInt { dst: zero, val: 0 });
            self.set_term(MirTerminator::Jump {
                target: j_bb,
                args: vec![zero],
            });
            self.switch_to(j_bb);
            jp
        } else if self.val_ty(v) != word_ty {
            if let Some((bits, signed)) = word_ty.int_spec() {
                let c = self.fresh_val(word_ty);
                self.emit(MirInst::CastInt {
                    dst: c,
                    operand: v,
                    bits,
                    signed,
                });
                c
            } else {
                v
            }
        } else {
            v
        };
        out
    }

    fn lower_bitfield_lit(
        &mut self,
        name: &str,
        bfl: &taut_syntax::layout::BitfieldLayout,
        fields: &[(String, Expr)],
        span: Span,
    ) -> Option<MirVal> {
        let back_ty = Self::bitfield_backing_mir_ty(bfl.backing);
        let word_ty = if back_ty.is_u64() {
            MirType::UInt64
        } else {
            MirType::Int
        };
        let mut acc: Option<MirVal> = None;
        for (fnm, fex) in fields {
            let fv = self.lower_expr(fex, None)?;
            let Some(fl) = bfl.fields.iter().find(|f| f.name == *fnm) else {
                continue;
            };
            let wv = self.bool_or_int_to_word(fv, fl.is_bool, word_ty);
            let masked = if fl.is_bool && fl.bit_width == 1 {
                // `bool_or_int_to_word` already yields `0` or `1`, so `& 1` is redundant.
                wv
            } else {
                let mask_v = self.fresh_val(word_ty);
                self.emit(MirInst::ConstInt {
                    dst: mask_v,
                    val: fl.mask as i64,
                });
                let m = self.fresh_val(word_ty);
                self.emit(MirInst::BinOp {
                    dst: m,
                    op: "BitAnd".into(),
                    lhs: wv,
                    rhs: mask_v,
                    ty: word_ty,
                    proved_no_overflow: true,
proved_nonzero_div: false,
                });
                m
            };
            let shifted = if fl.bit_offset == 0 {
                masked
            } else if (fl.bit_offset + fl.bit_width) <= 63 {
                // `masked` fits in `0..2^bit_width`, so multiplying by `2^bit_offset` is exact
                // with zero 64-bit wrap and keeps SMT encoding strictly pure linear integer arithmetic.
                let mul_v = self.fresh_val(word_ty);
                self.emit(MirInst::ConstInt {
                    dst: mul_v,
                    val: 1i64 << fl.bit_offset,
                });
                let s = self.fresh_val(word_ty);
                self.emit(MirInst::BinOp {
                    dst: s,
                    op: "Mul".into(),
                    lhs: masked,
                    rhs: mul_v,
                    ty: word_ty,
                    proved_no_overflow: true,
proved_nonzero_div: false,
                });
                s
            } else {
                let sh_v = self.fresh_val(word_ty);
                self.emit(MirInst::ConstInt {
                    dst: sh_v,
                    val: fl.bit_offset as i64,
                });
                let s = self.fresh_val(word_ty);
                self.emit(MirInst::BinOp {
                    dst: s,
                    op: "Shl".into(),
                    lhs: masked,
                    rhs: sh_v,
                    ty: word_ty,
                    proved_no_overflow: true,
proved_nonzero_div: false,
                });
                s
            };
            acc = Some(match acc {
                None => shifted,
                Some(prev) => {
                    // Bitfield slices are pairwise disjoint, so `prev + shifted` is bit-identical
                    // to `prev | shifted` with zero carries and remains pure linear integer arithmetic.
                    let next_acc = self.fresh_val(word_ty);
                    self.emit(MirInst::BinOp {
                        dst: next_acc,
                        op: "Add".into(),
                        lhs: prev,
                        rhs: shifted,
                        ty: word_ty,
                        proved_no_overflow: true,
proved_nonzero_div: false,
                    });
                    next_acc
                }
            });
        }
        let acc = acc.unwrap_or_else(|| {
            let z = self.fresh_val(word_ty);
            self.emit(MirInst::ConstInt { dst: z, val: 0 });
            z
        });
        let final_v = if let Some(spec) = back_ty.int_spec() {
            self.maybe_normalize_int(acc, spec)
        } else {
            acc
        };
        self.val_ast_types.insert(
            final_v,
            TypeExpr::Named {
                name: name.to_string(),
                version: None,
                args: Vec::new(),
                span,
            },
        );
        Some(final_v)
    }

    pub(crate) fn lower_bitfield_field_read(
        &mut self,
        raw: MirVal,
        bfl: &taut_syntax::layout::BitfieldLayout,
        field: &str,
    ) -> MirVal {
        let back_ty = Self::bitfield_backing_mir_ty(bfl.backing);
        let word_ty = if back_ty.is_u64() {
            MirType::UInt64
        } else {
            MirType::Int
        };
        let Some(fl) = bfl.fields.iter().find(|f| f.name == field) else {
            let d = self.fresh_val(MirType::Any);
            self.emit(MirInst::FieldLoad {
                dst: d,
                target: raw,
                field: field.to_string(),
                ty: MirType::Any,
            });
            return d;
        };
        let shifted = if fl.bit_offset == 0 {
            raw
        } else {
            let sh_v = self.fresh_val(word_ty);
            self.emit(MirInst::ConstInt {
                dst: sh_v,
                val: fl.bit_offset as i64,
            });
            let s = self.fresh_val(word_ty);
            self.emit(MirInst::BinOp {
                dst: s,
                op: if back_ty.is_u64() { "UShr" } else { "Shr" }.into(),
                lhs: raw,
                rhs: sh_v,
                ty: word_ty,
                proved_no_overflow: true,
proved_nonzero_div: false,
            });
            s
        };
        let mask_v = self.fresh_val(word_ty);
        self.emit(MirInst::ConstInt {
            dst: mask_v,
            val: fl.mask as i64,
        });
        let extracted = self.fresh_val(word_ty);
        self.emit(MirInst::BinOp {
            dst: extracted,
            op: "BitAnd".into(),
            lhs: shifted,
            rhs: mask_v,
            ty: word_ty,
            proved_no_overflow: true,
proved_nonzero_div: false,
        });
        if fl.is_bool {
            let zero = self.fresh_val(word_ty);
            self.emit(MirInst::ConstInt { dst: zero, val: 0 });
            let b = self.fresh_val(MirType::Bool);
            self.emit(MirInst::BinOp {
                dst: b,
                op: "Ne".into(),
                lhs: extracted,
                rhs: zero,
                ty: MirType::Bool,
                proved_no_overflow: true,
proved_nonzero_div: false,
            });
            b
        } else {
            extracted
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn lower_bitfield_field_update(
        &mut self,
        cur_obj: MirVal,
        bfl: &taut_syntax::layout::BitfieldLayout,
        field: &str,
        op: AssignOp,
        rhs: MirVal,
        stmt_id: NodeId,
        assign_span: Span,
    ) -> Option<MirVal> {
        let fl = bfl.fields.iter().find(|f| f.name == field)?;
        let back_ty = Self::bitfield_backing_mir_ty(bfl.backing);
        let word_ty = if back_ty.is_u64() {
            MirType::UInt64
        } else {
            MirType::Int
        };
        let new_fv = if op != AssignOp::Set {
            let old_f = self.lower_bitfield_field_read(cur_obj, bfl, field);
            let bop = assign_op_mir_name(op, back_ty.is_u64());
            let d = self.fresh_val(word_ty);
            let nsw = self
                .hints
                .proved_no_overflow
                .contains_for(stmt_id, Some(&self.fn_name));
            let nonzero_div = matches!(op, AssignOp::DivSet)
                && self
                    .hints
                    .proved_nonzero_divs
                    .contains_for(stmt_id, Some(&self.fn_name));
            self.val_lines.insert(d, assign_span.line as u32);
            self.emit(MirInst::BinOp {
                dst: d,
                op: bop.to_string(),
                lhs: old_f,
                rhs,
                ty: word_ty,
                proved_no_overflow: nsw,
                proved_nonzero_div: nonzero_div,
            });
            d
        } else {
            rhs
        };
        let wv = self.bool_or_int_to_word(new_fv, fl.is_bool, word_ty);
        // Clear the disjoint bit slice without a negative ~mask via exact borrow-free subtraction:
        //   cleared = cur_obj - (((cur_obj >> off) & mask) << off)
        //   combined = cleared + ((wv & mask) << off)
        let old_shifted = if fl.bit_offset == 0 {
            cur_obj
        } else {
            let sh_v = self.fresh_val(word_ty);
            self.emit(MirInst::ConstInt {
                dst: sh_v,
                val: fl.bit_offset as i64,
            });
            let s = self.fresh_val(word_ty);
            self.emit(MirInst::BinOp {
                dst: s,
                op: if back_ty.is_u64() { "UShr" } else { "Shr" }.into(),
                lhs: cur_obj,
                rhs: sh_v,
                ty: word_ty,
                proved_no_overflow: true,
proved_nonzero_div: false,
            });
            s
        };
        let old_mask_v = self.fresh_val(word_ty);
        self.emit(MirInst::ConstInt {
            dst: old_mask_v,
            val: fl.mask as i64,
        });
        let old_masked = self.fresh_val(word_ty);
        self.emit(MirInst::BinOp {
            dst: old_masked,
            op: "BitAnd".into(),
            lhs: old_shifted,
            rhs: old_mask_v,
            ty: word_ty,
            proved_no_overflow: true,
proved_nonzero_div: false,
        });
        let old_aligned = if fl.bit_offset == 0 {
            old_masked
        } else {
            let sh_v = self.fresh_val(word_ty);
            self.emit(MirInst::ConstInt {
                dst: sh_v,
                val: fl.bit_offset as i64,
            });
            let s = self.fresh_val(word_ty);
            self.emit(MirInst::BinOp {
                dst: s,
                op: "Shl".into(),
                lhs: old_masked,
                rhs: sh_v,
                ty: word_ty,
                proved_no_overflow: true,
proved_nonzero_div: false,
            });
            s
        };
        let cleared = self.fresh_val(word_ty);
        self.emit(MirInst::BinOp {
            dst: cleared,
            op: "Sub".into(),
            lhs: cur_obj,
            rhs: old_aligned,
            ty: word_ty,
            proved_no_overflow: true,
proved_nonzero_div: false,
        });
        let mask_v = self.fresh_val(word_ty);
        self.emit(MirInst::ConstInt {
            dst: mask_v,
            val: fl.mask as i64,
        });
        let masked = self.fresh_val(word_ty);
        self.emit(MirInst::BinOp {
            dst: masked,
            op: "BitAnd".into(),
            lhs: wv,
            rhs: mask_v,
            ty: word_ty,
            proved_no_overflow: true,
proved_nonzero_div: false,
        });
        let shifted = if fl.bit_offset == 0 {
            masked
        } else {
            let sh_v = self.fresh_val(word_ty);
            self.emit(MirInst::ConstInt {
                dst: sh_v,
                val: fl.bit_offset as i64,
            });
            let s = self.fresh_val(word_ty);
            self.emit(MirInst::BinOp {
                dst: s,
                op: "Shl".into(),
                lhs: masked,
                rhs: sh_v,
                ty: word_ty,
                proved_no_overflow: true,
proved_nonzero_div: false,
            });
            s
        };
        let combined = self.fresh_val(word_ty);
        self.emit(MirInst::BinOp {
            dst: combined,
            op: "Add".into(),
            lhs: cleared,
            rhs: shifted,
            ty: word_ty,
            proved_no_overflow: true,
proved_nonzero_div: false,
        });
        let final_v = if let Some(spec) = back_ty.int_spec() {
            self.maybe_normalize_int(combined, spec)
        } else {
            combined
        };
        self.val_ast_types.insert(
            final_v,
            TypeExpr::Named {
                name: bfl.name.clone(),
                version: None,
                args: Vec::new(),
                span: assign_span,
            },
        );
        Some(final_v)
    }
}
