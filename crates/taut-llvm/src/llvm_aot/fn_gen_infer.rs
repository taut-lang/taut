use super::*;

impl<'a> LlvmFnGen<'a> {
    pub(super) fn infer_expr_type(&self, expr: &Expr) -> TypeExpr {
        self.infer_expr_type_with(expr, &BTreeMap::new())
    }

    pub(super) fn infer_expr_type_with(&self, expr: &Expr, extra_vars: &BTreeMap<String, TypeExpr>) -> TypeExpr {
        match &expr.kind {
            ExprKind::Int(_) => named_ty("Int"),
            ExprKind::Float(_) => named_ty("Float"),
            ExprKind::Bool(_) => named_ty("Bool"),
            ExprKind::Str(_) => named_ty("Text"),
            ExprKind::CStr(_) => generic_ty("Ptr", vec![named_ty("UInt8")]),
            ExprKind::Ident(s) => {
                if s == "None" {
                    return generic_ty("Option", vec![named_ty("Any")]);
                }
                if let Some(ty) = extra_vars.get(s) {
                    return ty.clone();
                }
                if let Some(ty) = self.var_types.get(s) {
                    return ty.clone();
                }
                if let Some((_, ty, _, _)) = self.static_globals.get(s) {
                    return ty.clone();
                }
                if let Some(spec) = self.rodata_arrays.get(s) {
                    return TypeExpr::Array {
                        elem: Box::new(named_ty(&spec.elem_ty_name)),
                        len: spec.len,
                        span: expr.span,
                    };
                }
                if let Some(vl) = self.enum_variants.get(s) {
                    return named_ty(&vl.enum_name);
                }
                named_ty("Any")
            }
            ExprKind::RecordLit { name, .. } => named_ty(name),
            ExprKind::List(elems) => {
                if let Some(first) = elems.first() {
                    generic_ty("List", vec![self.infer_expr_type_with(first, extra_vars)])
                } else {
                    generic_ty("List", vec![named_ty("Any")])
                }
            }
            ExprKind::Tuple(elems) => TypeExpr::Tuple(
                elems.iter().map(|e| self.infer_expr_type_with(e, extra_vars)).collect(),
                expr.span,
            ),
            ExprKind::TupleIndex { target, index } => {
                let tt = resolve_alias_ty(&self.infer_expr_type_with(target, extra_vars), self.alias_bases);
                if let TypeExpr::Tuple(es, _) = tt {
                    if let Some(et) = es.get(*index) {
                        return et.clone();
                    }
                }
                named_ty("Any")
            }
            ExprKind::Cast { ty, .. } => ty.clone(),
            ExprKind::TryCast { ty, .. } => generic_ty("Result", vec![ty.clone(), named_ty("Text")]),
            ExprKind::ArrayRepeat { value, len } => TypeExpr::Array {
                elem: Box::new(self.infer_expr_type_with(value, extra_vars)),
                len: *len,
                span: expr.span,
            },
            ExprKind::Unsafe(b) => self.infer_block_type_with(b, extra_vars),
            ExprKind::Binary { op: BinOp::Concat, .. } => named_ty("Text"),
            ExprKind::Binary {
                op: BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::And | BinOp::Or,
                ..
            } => named_ty("Bool"),
            ExprKind::Binary { op, left, right } => {
                let lt = self.infer_expr_type_with(left, extra_vars);
                let rt = self.infer_expr_type_with(right, extra_vars);
                let is_lit_or_neg = |e: &Expr| match &e.kind {
                    ExprKind::Int(_) | ExprKind::Float(_) => true,
                    ExprKind::Unary { op: UnOp::Neg, expr: inner } => {
                        matches!(inner.kind, ExprKind::Int(_) | ExprKind::Float(_))
                    }
                    _ => false,
                };
                if is_lit_or_neg(left)
                    && scalar_kind_of_ty(&rt, self.alias_bases).is_some()
                {
                    rt
                } else if scalar_kind_of_ty(&lt, self.alias_bases).is_some() {
                    lt
                } else if scalar_kind_of_ty(&rt, self.alias_bases).is_some() {
                    rt
                } else if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod)
                    && (is_float_type_expr(&lt, self.alias_bases)
                        || is_float_type_expr(&rt, self.alias_bases))
                {
                    named_ty("Float")
                } else {
                    named_ty("Int")
                }
            }
            ExprKind::Unary { op: UnOp::Not, .. } => named_ty("Bool"),
            ExprKind::Unary { op: op @ (UnOp::Neg | UnOp::BitNot), expr: inner } => {
                let it = self.infer_expr_type_with(inner, extra_vars);
                if scalar_kind_of_ty(&it, self.alias_bases).is_some() {
                    it
                } else if matches!(op, UnOp::Neg) && is_float_type_expr(&it, self.alias_bases) {
                    named_ty("Float")
                } else {
                    named_ty("Int")
                }
            }
            ExprKind::Field { target, field } => {
                if let ExprKind::Ident(ename) = &target.kind {
                    if let Some(vl) = self.enum_variants.get(&format!("{}.{}", ename, field)) {
                        return named_ty(&vl.enum_name);
                    }
                }
                let obj_ty = resolve_alias_ty(&self.infer_expr_type_with(target, extra_vars), self.alias_bases);
                if let TypeExpr::Named { name: rname, .. } = obj_ty {
                    if let Some(layout) = self.records.get(&rname) {
                        if let Some(fl) = layout.fields.iter().find(|f| f.name == *field) {
                            return fl.ty.clone();
                        }
                    }
                }
                named_ty("Any")
            }
            ExprKind::Index { target, .. } => {
                let tt = self.infer_expr_type_with(target, extra_vars);
                self.list_elem_ty(&tt).unwrap_or_else(|| named_ty("Any"))
            }
            ExprKind::Call { callee, args } => match &callee.kind {
                ExprKind::Field { target, field } if field == "parse" => {
                    if let ExprKind::Ident(rname) = &target.kind {
                        return generic_ty("Result", vec![named_ty(rname), named_ty("Int")]);
                    }
                    named_ty("Any")
                }
                ExprKind::Field { target, field } => {
                    if let ExprKind::Ident(ename) = &target.kind {
                        if let Some(vl) = self.enum_variants.get(&format!("{}.{}", ename, field)) {
                            return named_ty(&vl.enum_name);
                        }
                    }
                    let recv_ty = resolve_alias_ty(
                        &self.infer_expr_type_with(target, extra_vars),
                        self.alias_bases,
                    );
                    if let TypeExpr::Dyn { interface, .. } = recv_ty {
                        if let Some(layout) = self.dyn_interfaces.get(&interface) {
                            if let Some(dm) = layout.methods.iter().find(|m| m.name == *field) {
                                return dm.ret_ty.clone().unwrap_or_else(|| named_ty("Any"));
                            }
                        }
                    }
                    named_ty("Any")
                }
                ExprKind::Ident(f) => {
                    if f == "__make_closure" {
                        if let Some(a0) = args.first() {
                            if let ExprKind::Str(csym) = &a0.value.kind {
                                if let Some(meta) = self.fn_metas.get(csym) {
                                    return TypeExpr::Fn {
                                        params: meta.param_tys.iter().skip(1).cloned().collect(),
                                        ret: meta.ret_ty.clone().map(Box::new),
                                        effects: Vec::new(),
                                        span: expr.span,
                                    };
                                }
                            }
                        }
                    }
                    if f == "__call_closure" {
                        if let Some(a0) = args.first() {
                            let cty = resolve_alias_ty(
                                &self.infer_expr_type_with(&a0.value, extra_vars),
                                self.alias_bases,
                            );
                            if let TypeExpr::Fn { ret, .. } = cty {
                                return ret.map(|r| *r).unwrap_or_else(|| named_ty("Any"));
                            }
                        }
                    }
                    if f == "__box_dyn" {
                        if let Some(a1) = args.get(1) {
                            if let ExprKind::Str(vsym) = &a1.value.kind {
                                if let Some(iface) = self.vtable_ifaces.get(vsym) {
                                    return TypeExpr::Dyn {
                                        interface: iface.clone(),
                                        args: vec![],
                                        span: expr.span,
                                    };
                                }
                            }
                        }
                    }
                    if f == "Ok" && args.len() == 1 && !self.fn_metas.contains_key(f) {
                        return generic_ty("Result", vec![self.infer_expr_type_with(&args[0].value, extra_vars), named_ty("Any")]);
                    }
                    if f == "Err" && args.len() == 1 && !self.fn_metas.contains_key(f) {
                        return generic_ty("Result", vec![named_ty("Any"), self.infer_expr_type_with(&args[0].value, extra_vars)]);
                    }
                    if f == "Some" && args.len() == 1 && !self.fn_metas.contains_key(f) {
                        return generic_ty("Option", vec![self.infer_expr_type_with(&args[0].value, extra_vars)]);
                    }
                    if f == "push" && args.len() == 2 {
                        let lt = self.infer_expr_type_with(&args[0].value, extra_vars);
                        if self.list_elem_ty(&lt).is_some_and(|e| e.display_name() != "Any") {
                            return lt;
                        }
                        return generic_ty("List", vec![self.infer_expr_type_with(&args[1].value, extra_vars)]);
                    }
                    if f == "list_filled" && args.len() == 2 {
                        return generic_ty("List", vec![self.infer_expr_type_with(&args[1].value, extra_vars)]);
                    }
                    if (f == "list_pop_shrink" || f == "list_clear") && args.len() == 1 {
                        return self.infer_expr_type_with(&args[0].value, extra_vars);
                    }
                    if f == "list_slice" && args.len() == 3 {
                        return self.infer_expr_type_with(&args[0].value, extra_vars);
                    }
                    if f == "list_extend" && args.len() == 2 {
                        let lt = self.infer_expr_type_with(&args[0].value, extra_vars);
                        if self.list_elem_ty(&lt).is_some_and(|e| e.display_name() != "Any") {
                            return lt;
                        }
                        return self.infer_expr_type_with(&args[1].value, extra_vars);
                    }
                    if f == "block_on" && args.len() == 1 {
                        let inner_ty = self.infer_expr_type_with(&args[0].value, extra_vars);
                        if let TypeExpr::Named { name, args: fa, .. } =
                            resolve_alias_ty(&inner_ty, self.alias_bases)
                        {
                            if name == "Future" && !fa.is_empty() {
                                return fa[0].clone();
                            }
                        }
                        return inner_ty;
                    }
                    if f == "async_task" && args.len() == 1 {
                        return generic_ty("Future", vec![self.infer_expr_type_with(&args[0].value, extra_vars)]);
                    }
                    if f == "future_poll" && args.len() == 1 {
                        return named_ty("Bool");
                    }
                    if f == "future_wait_hint" && args.len() == 1 {
                        return named_ty("Int");
                    }
                    if f == "future_result" && args.len() == 1 {
                        if let TypeExpr::Named { name, args: fa, .. } =
                            resolve_alias_ty(&self.infer_expr_type_with(&args[0].value, extra_vars), self.alias_bases)
                        {
                            if name == "Future" && !fa.is_empty() {
                                return fa[0].clone();
                            }
                        }
                        return named_ty("Any");
                    }
                    if (f == "mutex_get" || f == "__cell_get") && args.len() == 1 {
                        if let TypeExpr::Named { name, args: ma, .. } =
                            resolve_alias_ty(&self.infer_expr_type_with(&args[0].value, extra_vars), self.alias_bases)
                        {
                            if (name == "Mutex" || name == "Cell") && !ma.is_empty() {
                                return ma[0].clone();
                            }
                        }
                    }
                    if (f == "chan_recv" || f == "chan_try_recv") && args.len() == 1 {
                        if let TypeExpr::Named { name, args: ca, .. } =
                            resolve_alias_ty(&self.infer_expr_type_with(&args[0].value, extra_vars), self.alias_bases)
                        {
                            if name == "Channel" && !ca.is_empty() {
                                return generic_ty("Option", vec![ca[0].clone()]);
                            }
                        }
                        return generic_ty("Option", vec![named_ty("Any")]);
                    }
                    if f == "weak_new" && args.len() == 1 {
                        return generic_ty("Weak", vec![self.infer_expr_type_with(&args[0].value, extra_vars)]);
                    }
                    if f == "weak_upgrade" && args.len() == 1 {
                        if let TypeExpr::Named { name, args: wa, .. } =
                            resolve_alias_ty(&self.infer_expr_type_with(&args[0].value, extra_vars), self.alias_bases)
                        {
                            if name == "Weak" && !wa.is_empty() {
                                return generic_ty("Option", vec![wa[0].clone()]);
                            }
                        }
                        return generic_ty("Option", vec![named_ty("Any")]);
                    }
                    if f == "weak_is_alive" && args.len() == 1 {
                        return named_ty("Bool");
                    }
                    if f == "rc_freeze_immortal" && args.len() == 1 {
                        return self.infer_expr_type_with(&args[0].value, extra_vars);
                    }
                    if f == "rc_is_immortal" && args.len() == 1 {
                        return named_ty("Bool");
                    }
                    if f == "c_fn_ptr" && args.len() == 1 {
                        return generic_ty("Ptr", vec![named_ty("CVoid")]);
                    }
                    if f == "c_call_ptr" {
                        return named_ty("Int");
                    }
                    if f == "c_call_ptr_pair" {
                        return TypeExpr::Tuple(
                            vec![named_ty("Int"), named_ty("Int")],
                            Span::default(),
                        );
                    }
                    if f == "static_addr" && args.len() == 1 {
                        if let ExprKind::Ident(sn) = &args[0].value.kind
                            && let Some((_, ty, _, _)) = self.static_globals.get(sn)
                        {
                            return generic_ty("MutPtr", vec![ty.clone()]);
                        }
                        return generic_ty("MutPtr", vec![named_ty("Int")]);
                    }
                    if f == "atomic_cas_raw" {
                        return named_ty("Bool");
                    }
                    if matches!(
                        f.as_str(),
                        "atomic_load_raw"
                            | "atomic_store_raw"
                            | "atomic_xchg_raw"
                            | "atomic_fetch_add_raw"
                            | "atomic_fetch_sub_raw"
                            | "atomic_cas_val_raw"
                            | "atomic_fence"
                    ) {
                        return named_ty("Int");
                    }
                    if matches!(f.as_str(), "raw_asm" | "asm_memory_barrier") {
                        return named_ty("Unit");
                    }
                    if (f == "ptr_read" || f == "volatile_read") && args.len() == 1 {
                        let pty = self.infer_expr_type_with(&args[0].value, extra_vars);
                        if let Some(elem) = self.ptr_pointee_ty(&pty) {
                            return elem;
                        }
                    }
                    if (f == "__ptr_add" || f == "ptr_add") && !args.is_empty() {
                        return self.infer_expr_type_with(&args[0].value, extra_vars);
                    }
                    if (f == "ptr_of" || f == "mut_ptr_of") && args.len() == 1 {
                        let raw_inner = self.infer_expr_type_with(&args[0].value, extra_vars);
                        let inner = match resolve_alias_ty(&raw_inner, self.alias_bases) {
                            TypeExpr::Array { elem, .. } => *elem,
                            _ => raw_inner,
                        };
                        let pname = if f == "mut_ptr_of" { "MutPtr" } else { "Ptr" };
                        return generic_ty(pname, vec![inner]);
                    }
                    if matches!(
                        f.as_str(),
                        "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "saturating_add" | "saturating_sub"
                    ) && !args.is_empty()
                    {
                        return self.infer_expr_type_with(&args[0].value, extra_vars);
                    }
                    if let Some(ef) = self.extern_fns.get(f) {
                        if let Some(rt) = &ef.ret_ty {
                            return rt.clone();
                        }
                        return named_ty("Int");
                    }
                    if let Some(meta) = self.fn_metas.get(f) {
                        if let Some(rt) = &meta.ret_ty {
                            return rt.clone();
                        }
                    }
                    if let Some(vl) = self.enum_variants.get(f) {
                        return named_ty(&vl.enum_name);
                    }
                    named_ty("Any")
                }
                _ => named_ty("Any"),
            },
            ExprKind::If { then_block, else_branch, .. } => {
                let then_is_lit = then_block.tail.as_deref().is_some_and(|t| match &t.kind {
                    ExprKind::Int(_) | ExprKind::Float(_) => true,
                    ExprKind::Unary { op: UnOp::Neg, expr: inner } => {
                        matches!(inner.kind, ExprKind::Int(_) | ExprKind::Float(_))
                    }
                    _ => false,
                });
                if then_is_lit {
                    if let Some(eb) = else_branch {
                        let else_ty = self.infer_expr_type_with(eb, extra_vars);
                        if scalar_kind_of_ty(&else_ty, self.alias_bases).is_some() {
                            return else_ty;
                        }
                    }
                }
                let then_ty = self.infer_block_type_with(then_block, extra_vars);
                if then_ty.display_name() != "Any" {
                    return then_ty;
                }
                if let Some(eb) = else_branch {
                    return self.infer_expr_type_with(eb, extra_vars);
                }
                named_ty("Any")
            }
            ExprKind::Match { scrutinee, arms } => {
                let st = self.infer_expr_type_with(scrutinee, extra_vars);
                for arm in arms {
                    let mut arm_vars = extra_vars.clone();
                    for p in &arm.patterns {
                        self.bind_pattern_types_for_infer(&st, p, &mut arm_vars);
                    }
                    let t = self.infer_expr_type_with(&arm.body, &arm_vars);
                    if t.display_name() != "Any" {
                        return t;
                    }
                }
                named_ty("Any")
            }
            ExprKind::Block(blk) => self.infer_block_type_with(blk, extra_vars),
            _ => named_ty("Any"),
        }
    }

    pub(super) fn bind_pattern_types_for_infer(&self, sty: &TypeExpr, pat: &Pattern, out: &mut BTreeMap<String, TypeExpr>) {
        let base = resolve_alias_ty(sty, self.alias_bases);
        match pat {
            Pattern::Ident(s, _) if s != "_" => {
                out.insert(s.clone(), sty.clone());
            }
            Pattern::Tuple(ps, _) => {
                let elems = match &base {
                    TypeExpr::Tuple(es, _) => es.clone(),
                    _ => Vec::new(),
                };
                for (i, sp) in ps.iter().enumerate() {
                    let ety = elems.get(i).cloned().unwrap_or_else(|| named_ty("Any"));
                    self.bind_pattern_types_for_infer(&ety, sp, out);
                }
            }
            Pattern::Variant { name, binding: Some(b), .. } if b != "_" => {
                let ptys = self.resolve_variant_payload_tys(&base, name);
                out.insert(b.clone(), ptys.into_iter().next().unwrap_or_else(|| named_ty("Any")));
            }
            Pattern::VariantMulti { name, patterns, .. } => {
                let ptys = self.resolve_variant_payload_tys(&base, name);
                for (i, sp) in patterns.iter().enumerate() {
                    let pty = ptys.get(i).cloned().unwrap_or_else(|| named_ty("Any"));
                    self.bind_pattern_types_for_infer(&pty, sp, out);
                }
            }
            Pattern::Record { name, fields, .. } => {
                let rname = match &base {
                    TypeExpr::Named { name: sn, .. } if self.records.contains_key(sn) => sn.as_str(),
                    _ => name.rsplit('.').next().unwrap_or(name.as_str()),
                };
                if let Some(rec) = self.records.get(rname) {
                    for (fname, fpat) in fields {
                        let fty = rec
                            .fields
                            .iter()
                            .find(|f| &f.name == fname)
                            .map(|f| f.ty.clone())
                            .unwrap_or_else(|| named_ty("Any"));
                        self.bind_pattern_types_for_infer(&fty, fpat, out);
                    }
                }
            }
            Pattern::Bind { name, pat, .. } => {
                if name != "_" {
                    out.insert(name.clone(), sty.clone());
                }
                self.bind_pattern_types_for_infer(sty, pat, out);
            }
            _ => {}
        }
    }

    pub(super) fn infer_block_type_with(&self, blk: &Block, extra_vars: &BTreeMap<String, TypeExpr>) -> TypeExpr {
        let mut local = extra_vars.clone();
        for s in &blk.stmts {
            if let Stmt::Let { name, ty, value, .. } = s {
                let lt = ty.clone().unwrap_or_else(|| self.infer_expr_type_with(value, &local));
                local.insert(name.clone(), lt);
            }
        }
        blk.tail
            .as_deref()
            .map(|t| self.infer_expr_type_with(t, &local))
            .unwrap_or_else(|| named_ty("Any"))
    }

    pub(super) fn resolve_field_layout(
        &self,
        obj_expr: &Expr,
        field: &str,
    ) -> Result<(usize, Option<LlvmFieldLayout>), String> {
        let obj_ty = resolve_alias_ty(&self.infer_expr_type(obj_expr), self.alias_bases);
        if let TypeExpr::Named { name: rname, .. } = obj_ty {
            if let Some(layout) = self.records.get(&rname) {
                if let Some((pos, fl)) = layout
                    .fields
                    .iter()
                    .enumerate()
                    .find(|(_, f)| f.name == field)
                {
                    return Ok((pos, Some(fl.clone())));
                }
            }
        }
        let idx = self
            .field_to_idx
            .get(field)
            .copied()
            .ok_or_else(|| format!("unknown field `{}` in LLVM codegen", field))?;
        Ok((idx, None))
    }

    pub(super) fn is_rc_ident(&self, s: &str) -> bool {
        self.owned_rc_vars.contains(s)
            || self.borrowed_rc_vars.contains(s)
            || self.var_types.get(s).is_some_and(|t| self.type_is_rc(t))
    }

    pub(super) fn expr_produces_rc(&self, expr: &Expr) -> bool {
        if self.type_is_rc(&self.infer_expr_type(expr)) {
            return true;
        }
        match &expr.kind {
            ExprKind::RecordLit { .. }
            | ExprKind::List(_)
            | ExprKind::ArrayRepeat { .. }
            | ExprKind::Tuple(_)
            | ExprKind::Str(_) => true,
            ExprKind::Binary { op: BinOp::Concat, .. } => true,
            ExprKind::Ident(s) => {
                s == "None"
                    || self.is_rc_ident(s)
                    || (self.enum_tags.contains_key(s) && !self.var_ptrs.contains_key(s))
            }
            ExprKind::TupleIndex { target, index } => {
                let tt = resolve_alias_ty(&self.infer_expr_type(target), self.alias_bases);
                if let TypeExpr::Tuple(es, _) = tt {
                    es.get(*index).is_some_and(|et| self.type_is_rc(et))
                } else {
                    false
                }
            }
            ExprKind::Field { target, field } => {
                if let ExprKind::Ident(ename) = &target.kind {
                    if self.enum_tags.contains_key(&format!("{}.{}", ename, field)) {
                        return true;
                    }
                }
                if let TypeExpr::Named { name: rname, .. } =
                    resolve_alias_ty(&self.infer_expr_type(target), self.alias_bases)
                {
                    if let Some(cfl) = self
                        .records
                        .get(&rname)
                        .and_then(|rl| rl.c_layout.as_ref())
                        .and_then(|cl| cl.fields.iter().find(|f| f.name == *field))
                    {
                        return self.is_c_value_type(&cfl.ty);
                    }
                }
                if let Ok((_, Some(fl))) = self.resolve_field_layout(target, field) {
                    return fl.is_rc;
                }
                false
            }
            ExprKind::Index { target, .. } => {
                let tt = self.infer_expr_type(target);
                self.list_elem_ty(&tt).is_some_and(|et| self.type_is_rc(&et))
            }
            ExprKind::Call { callee, args } => match &callee.kind {
                ExprKind::Ident(f) => {
                    if f == "block_on" {
                        return args.first().is_some_and(|a| {
                            let inner_ty = self.infer_expr_type(&a.value);
                            if let TypeExpr::Named { name, args: fa, .. } =
                                resolve_alias_ty(&inner_ty, self.alias_bases)
                            {
                                if name == "Future" && !fa.is_empty() {
                                    return self.type_is_rc(&fa[0]);
                                }
                            }
                            self.type_is_rc(&inner_ty)
                        });
                    }
                    if f == "future_result" {
                        if let Some(a0) = args.first() {
                            if let TypeExpr::Named { name, args: fa, .. } =
                                resolve_alias_ty(&self.infer_expr_type(&a0.value), self.alias_bases)
                            {
                                if name == "Future" && !fa.is_empty() {
                                    return self.type_is_rc(&fa[0]);
                                }
                            }
                        }
                        return false;
                    }
                    if f == "mutex_get" || f == "__cell_get" {
                        if let Some(a0) = args.first() {
                            if let TypeExpr::Named { name, args: ma, .. } =
                                resolve_alias_ty(&self.infer_expr_type(&a0.value), self.alias_bases)
                            {
                                if (name == "Mutex" || name == "Cell") && !ma.is_empty() {
                                    return self.type_is_rc(&ma[0]);
                                }
                            }
                        }
                        return false;
                    }
                    if f == "rc_freeze_immortal" {
                        return args.first().is_some_and(|a| self.expr_produces_rc(&a.value));
                    }
                    if f == "rc_is_immortal" {
                        return false;
                    }
                    if f == "ptr_read" || f == "volatile_read" {
                        if let Some(a0) = args.first() {
                            let pty = self.infer_expr_type(&a0.value);
                            if let Some(pt) = self.ptr_pointee_ty(&pty) {
                                return self.is_c_value_type(&pt);
                            }
                        }
                        return false;
                    }
                    if let Some(ef) = self.extern_fns.get(f) {
                        return ef
                            .ret_ty
                            .as_ref()
                            .is_some_and(|rt| c_struct_layout_of_ty(rt, self.alias_bases, self.records).is_some());
                    }
                    matches!(
                        f.as_str(),
                        "Ok" | "Err" | "Some" | "push" | "list_filled" | "list_pop_shrink" | "list_clear" | "list_extend" | "yield_val" | "async_task" | "__box_dyn" | "__make_closure" | "c_call_ptr_pair"
                    )
                        || (self.enum_tags.contains_key(f) && !self.fn_metas.contains_key(f))
                        || self.fn_metas.get(f).is_some_and(|m| m.returns_rc)
                }
                ExprKind::Field { target, field } => {
                    if field == "parse"
                        || matches!(&target.kind, ExprKind::Ident(e) if self.enum_tags.contains_key(&format!("{}.{}", e, field)))
                    {
                        return true;
                    }
                    let recv_ty = resolve_alias_ty(&self.infer_expr_type(target), self.alias_bases);
                    if let TypeExpr::Dyn { interface, .. } = recv_ty {
                        if let Some(layout) = self.dyn_interfaces.get(&interface) {
                            if let Some(dm) = layout.methods.iter().find(|m| m.name == *field) {
                                return dm.returns_rc;
                            }
                        }
                    }
                    false
                }
                _ => false,
            },
            ExprKind::If { then_block, else_branch, .. } => {
                else_branch.is_some()
                    && (then_block.tail.as_deref().is_some_and(|t| self.expr_produces_rc(t))
                        || else_branch.as_deref().is_some_and(|e| self.expr_produces_rc(e)))
            }
            ExprKind::Match { arms, .. } => arms.iter().any(|a| self.expr_produces_rc(&a.body)),
            ExprKind::Block(blk) | ExprKind::Unsafe(blk) => {
                blk.tail.as_deref().is_some_and(|t| self.expr_produces_rc(t))
            }
            _ => false,
        }
    }

    pub(super) fn is_text_expr(&self, expr: &Expr) -> bool {
        let ty = self.infer_expr_type(expr);
        if is_text_type_expr(&ty, self.alias_bases) {
            return true;
        }
        match &expr.kind {
            ExprKind::Str(_) | ExprKind::Binary { op: BinOp::Concat, .. } => true,
            ExprKind::If { then_block, else_branch, .. } => {
                then_block.tail.as_deref().is_some_and(|t| self.is_text_expr(t))
                    || else_branch.as_deref().is_some_and(|e| self.is_text_expr(e))
            }
            ExprKind::Match { arms, .. } => arms.iter().any(|a| self.is_text_expr(&a.body)),
            ExprKind::Block(blk) | ExprKind::Unsafe(blk) => {
                blk.tail.as_deref().is_some_and(|t| self.is_text_expr(t))
            }
            _ => false,
        }
    }

    pub(super) fn is_float_expr(&self, expr: &Expr) -> bool {
        let ty = self.infer_expr_type(expr);
        if is_float_type_expr(&ty, self.alias_bases) {
            return true;
        }
        match &expr.kind {
            ExprKind::Float(_) => true,
            ExprKind::Unary { op: UnOp::Neg, expr: inner } => self.is_float_expr(inner),
            ExprKind::Binary { op, left, right }
                if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod) =>
            {
                self.is_float_expr(left) || self.is_float_expr(right)
            }
            ExprKind::If { then_block, else_branch, .. } => {
                then_block.tail.as_deref().is_some_and(|t| self.is_float_expr(t))
                    || else_branch.as_deref().is_some_and(|e| self.is_float_expr(e))
            }
            ExprKind::Match { arms, .. } => arms.iter().any(|a| self.is_float_expr(&a.body)),
            ExprKind::Block(blk) => blk.tail.as_deref().is_some_and(|t| self.is_float_expr(t)),
            _ => false,
        }
    }

    pub(super) fn resolve_variant_payload_tys(&self, scrutinee_base: &TypeExpr, variant_name: &str) -> Vec<TypeExpr> {
        if variant_name == "Some" {
            if let TypeExpr::Named { name, args, .. } = scrutinee_base {
                if name == "Option" && !args.is_empty() {
                    return vec![args[0].clone()];
                }
            }
            return vec![named_ty("Any")];
        }
        if variant_name == "Ok" {
            if let TypeExpr::Named { name, args, .. } = scrutinee_base {
                if name == "Result" && !args.is_empty() {
                    return vec![args[0].clone()];
                }
            }
            return vec![named_ty("Any")];
        }
        if variant_name == "Err" {
            if let TypeExpr::Named { name, args, .. } = scrutinee_base {
                if name == "Result" && args.len() >= 2 {
                    return vec![args[1].clone()];
                }
            }
            return vec![named_ty("Any")];
        }
        if let Some(vl) = self.enum_variants.get(variant_name) {
            return vl.payload_tys.clone();
        }
        Vec::new()
    }

    pub(super) fn emit_checked_int_range_guard(
        &mut self,
        val: &str,
        lo: i128,
        hi: i128,
        unsigned: bool,
        line: usize,
    ) {
        let bad = self.fresh_tmp();
        let ok_lbl = self.fresh_lbl("nov_ok");
        let trap_lbl = self.fresh_lbl("nov_trap");
        if unsigned {
            self.code.push_str(&format!(
                "  {} = icmp ugt i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n",
                bad, val, hi, bad, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl
            ));
        } else {
            let under = self.fresh_tmp();
            let over = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = icmp slt i64 {}, {}\n  {} = icmp sgt i64 {}, {}\n  {} = or i1 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n",
                under, val, lo, over, val, hi, bad, under, over, bad, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl
            ));
        }
    }

    pub(super) fn emit_checked_int_arith(
        &mut self,
        l: &str,
        r: &str,
        op: BinOp,
        sk: Option<ScalarKind>,
        proved_no_ov: bool,
        line: usize,
    ) -> String {
        let is_i64_signed = matches!(sk, None | Some(ScalarKind::I64));
        let res = self.fresh_tmp();
        if self.checked_overflow && !proved_no_ov {
            match sk {
                None | Some(ScalarKind::I64) => {
                    let intr = match op {
                        BinOp::Add => "@llvm.sadd.with.overflow.i64",
                        BinOp::Sub => "@llvm.ssub.with.overflow.i64",
                        _ => "@llvm.smul.with.overflow.i64",
                    };
                    let ov_tup = self.fresh_tmp();
                    let ov_bit = self.fresh_tmp();
                    let ok_lbl = self.fresh_lbl("ov_ok");
                    let trap_lbl = self.fresh_lbl("ov_trap");
                    self.code.push_str(&format!(
                        "  {} = call {{ i64, i1 }} {}(i64 {}, i64 {})\n  {} = extractvalue {{ i64, i1 }} {}, 1\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n  {} = extractvalue {{ i64, i1 }} {}, 0\n",
                        ov_tup, intr, l, r, ov_bit, ov_tup, ov_bit, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl, res, ov_tup
                    ));
                    return res;
                }
                Some(ScalarKind::U64) => {
                    let intr = match op {
                        BinOp::Add => "@llvm.uadd.with.overflow.i64",
                        BinOp::Sub => "@llvm.usub.with.overflow.i64",
                        _ => "@llvm.umul.with.overflow.i64",
                    };
                    let ov_tup = self.fresh_tmp();
                    let ov_bit = self.fresh_tmp();
                    let ok_lbl = self.fresh_lbl("uov_ok");
                    let trap_lbl = self.fresh_lbl("uov_trap");
                    self.code.push_str(&format!(
                        "  {} = call {{ i64, i1 }} {}(i64 {}, i64 {})\n  {} = extractvalue {{ i64, i1 }} {}, 1\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n  {} = extractvalue {{ i64, i1 }} {}, 0\n",
                        ov_tup, intr, l, r, ov_bit, ov_tup, ov_bit, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl, res, ov_tup
                    ));
                    return res;
                }
                Some(k @ (ScalarKind::I8 | ScalarKind::I16 | ScalarKind::I32)) => {
                    let iop = match op {
                        BinOp::Add => "add",
                        BinOp::Sub => "sub",
                        _ => "mul",
                    };
                    self.code.push_str(&format!("  {} = {} i64 {}, {}\n", res, iop, l, r));
                    let lo = k.min_i128().unwrap();
                    let hi = k.max_i128().unwrap();
                    self.emit_checked_int_range_guard(&res, lo, hi, false, line);
                    return res;
                }
                Some(k @ (ScalarKind::U8 | ScalarKind::U16 | ScalarKind::U32)) => {
                    if op == BinOp::Sub {
                        let bad = self.fresh_tmp();
                        let ok_lbl = self.fresh_lbl("usub_ok");
                        let trap_lbl = self.fresh_lbl("usub_trap");
                        self.code.push_str(&format!(
                            "  {} = icmp ult i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n  {} = sub i64 {}, {}\n",
                            bad, l, r, bad, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl, res, l, r
                        ));
                    } else {
                        let iop = if op == BinOp::Add { "add" } else { "mul" };
                        self.code.push_str(&format!("  {} = {} i64 {}, {}\n", res, iop, l, r));
                        let hi = k.max_i128().unwrap();
                        self.emit_checked_int_range_guard(&res, 0, hi, true, line);
                    }
                    return res;
                }
                _ => {}
            }
        }
        let iop = match (op, proved_no_ov && is_i64_signed) {
            (BinOp::Add, true) => "add nsw",
            (BinOp::Add, false) => "add",
            (BinOp::Sub, true) => "sub nsw",
            (BinOp::Sub, false) => "sub",
            (_, true) => "mul nsw",
            (_, false) => "mul",
        };
        self.code.push_str(&format!("  {} = {} i64 {}, {}\n", res, iop, l, r));
        res
    }

    pub(super) fn emit_checked_int_neg(
        &mut self,
        v: &str,
        sk: Option<ScalarKind>,
        proved_no_ov: bool,
        line: usize,
    ) -> String {
        let is_i64_signed = matches!(sk, None | Some(ScalarKind::I64));
        let r = self.fresh_tmp();
        if self.checked_overflow && !proved_no_ov {
            match sk {
                None | Some(ScalarKind::I64) => {
                    let ov_tup = self.fresh_tmp();
                    let ov_bit = self.fresh_tmp();
                    let ok_lbl = self.fresh_lbl("neg_ok");
                    let trap_lbl = self.fresh_lbl("neg_trap");
                    self.code.push_str(&format!(
                        "  {} = call {{ i64, i1 }} @llvm.ssub.with.overflow.i64(i64 0, i64 {})\n  {} = extractvalue {{ i64, i1 }} {}, 1\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n  {} = extractvalue {{ i64, i1 }} {}, 0\n",
                        ov_tup, v, ov_bit, ov_tup, ov_bit, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl, r, ov_tup
                    ));
                    return r;
                }
                Some(k @ (ScalarKind::I8 | ScalarKind::I16 | ScalarKind::I32)) => {
                    let lo = k.min_i128().unwrap();
                    let bad = self.fresh_tmp();
                    let ok_lbl = self.fresh_lbl("nneg_ok");
                    let trap_lbl = self.fresh_lbl("nneg_trap");
                    self.code.push_str(&format!(
                        "  {} = icmp eq i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n  {} = sub i64 0, {}\n",
                        bad, v, lo, bad, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl, r, v
                    ));
                    return r;
                }
                Some(k) if k.is_unsigned() => {
                    let bad = self.fresh_tmp();
                    let ok_lbl = self.fresh_lbl("uneg_ok");
                    let trap_lbl = self.fresh_lbl("uneg_trap");
                    self.code.push_str(&format!(
                        "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n  {} = sub i64 0, {}\n",
                        bad, v, bad, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl, r, v
                    ));
                    return r;
                }
                _ => {}
            }
        }
        if proved_no_ov && is_i64_signed {
            self.code.push_str(&format!("  {} = sub nsw i64 0, {}\n", r, v));
        } else {
            self.code.push_str(&format!("  {} = sub i64 0, {}\n", r, v));
        }
        r
    }

    pub(super) fn emit_checked_int_div_rem(
        &mut self,
        l: &str,
        r: &str,
        is_rem: bool,
        sk: Option<ScalarKind>,
        proved_no_ov: bool,
        proved_nonzero_div: bool,
        line: usize,
    ) -> String {
        let is_unsigned = sk.is_some_and(|k| k.is_unsigned());
        let res = self.fresh_tmp();
        let need_div0 = self.checked_overflow && !proved_nonzero_div;
        let need_min_m1 = self.checked_overflow && !proved_no_ov && !is_unsigned;
        if need_div0 || need_min_m1 {
            let div0_cond = if need_div0 {
                let is_z = self.fresh_tmp();
                self.code.push_str(&format!("  {} = icmp eq i64 {}, 0\n", is_z, r));
                Some(is_z)
            } else {
                None
            };
            let min_m1_cond = if need_min_m1 {
                let ty_min = sk.and_then(|k| k.min_i128()).unwrap_or(i64::MIN as i128);
                let is_min = self.fresh_tmp();
                let is_m1 = self.fresh_tmp();
                let ov = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = icmp eq i64 {}, {}\n  {} = icmp eq i64 {}, -1\n  {} = and i1 {}, {}\n",
                    is_min, l, ty_min, is_m1, r, ov, is_min, is_m1
                ));
                Some(ov)
            } else {
                None
            };
            let bad = match (div0_cond, min_m1_cond) {
                (Some(a), Some(b)) => {
                    let both = self.fresh_tmp();
                    self.code
                        .push_str(&format!("  {} = or i1 {}, {}\n", both, a, b));
                    both
                }
                (Some(a), None) | (None, Some(a)) => a,
                (None, None) => unreachable!(),
            };
            let ok_lbl = self.fresh_lbl(if is_rem { "rem_ok" } else { "div_ok" });
            let trap_lbl = self.fresh_lbl(if is_rem { "rem_trap" } else { "div_trap" });
            self.code.push_str(&format!(
                "  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n",
                bad, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl
            ));
        }
        let iop = match (is_rem, is_unsigned) {
            (false, true) => "udiv",
            (false, false) => "sdiv",
            (true, true) => "urem",
            (true, false) => "srem",
        };
        self.code.push_str(&format!("  {} = {} i64 {}, {}\n", res, iop, l, r));
        res
    }

    pub(super) fn emit_checked_int_shift(
        &mut self,
        l: &str,
        r: &str,
        is_shl: bool,
        sk: Option<ScalarKind>,
        proved_no_ov: bool,
        line: usize,
    ) -> String {
        let is_unsigned = sk.is_some_and(|k| k.is_unsigned());
        let bits = sk.map(|k| k.bit_width()).unwrap_or(64);
        let res = self.fresh_tmp();
        if self.checked_overflow && !proved_no_ov {
            let bad = self.fresh_tmp();
            let ok_lbl = self.fresh_lbl(if is_shl { "shl_ok" } else { "shr_ok" });
            let trap_lbl = self.fresh_lbl(if is_shl { "shl_trap" } else { "shr_trap" });
            self.code.push_str(&format!(
                "  {} = icmp uge i64 {}, {}\n  br i1 {}, label %{}, label %{}\n{}:\n  call void @taut_rt_overflow_trap(i64 {})\n  unreachable\n{}:\n",
                bad, r, bits, bad, trap_lbl, ok_lbl, trap_lbl, line, ok_lbl
            ));
        }
        let iop = if is_shl {
            "shl"
        } else if is_unsigned {
            "lshr"
        } else {
            "ashr"
        };
        self.code.push_str(&format!("  {} = {} i64 {}, {}\n", res, iop, l, r));
        res
    }

    pub(super) fn emit_compound_op_nsw(
        &mut self,
        cur: &str,
        rhs: &str,
        op: AssignOp,
        is_float: bool,
        sk: Option<ScalarKind>,
        stmt_id: NodeId,
        line: usize,
    ) -> String {
        let nsw = self.is_op_proved_no_overflow(stmt_id);
        let nonzero_div = self.is_op_proved_nonzero_div(stmt_id);
        if matches!(sk, Some(ScalarKind::F16 | ScalarKind::BF16)) {
            let fop = match op {
                AssignOp::AddSet => "fadd",
                AssignOp::SubSet => "fsub",
                AssignOp::MulSet => "fmul",
                AssignOp::DivSet => "fdiv",
                _ => return rhs.to_string(),
            };
            let is_f16 = sk == Some(ScalarKind::F16);
            let cf = if is_f16 { self.emit_f16_to_float(cur) } else { self.emit_bf16_to_float(cur) };
            let rf = if is_f16 { self.emit_f16_to_float(rhs) } else { self.emit_bf16_to_float(rhs) };
            let fres = self.fresh_tmp();
            self.code.push_str(&format!("  {} = {} float {}, {}\n", fres, fop, cf, rf));
            return if is_f16 { self.emit_float_to_f16(&fres) } else { self.emit_float_to_bf16(&fres) };
        }
        if sk == Some(ScalarKind::F32) {
            let fop = match op {
                AssignOp::AddSet => "fadd",
                AssignOp::SubSet => "fsub",
                AssignOp::MulSet => "fmul",
                AssignOp::DivSet => "fdiv",
                _ => return rhs.to_string(),
            };
            let c32 = self.fresh_tmp();
            let r32 = self.fresh_tmp();
            let cf = self.fresh_tmp();
            let rf = self.fresh_tmp();
            let fres = self.fresh_tmp();
            let b32 = self.fresh_tmp();
            let res = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = trunc i64 {} to i32\n  {} = trunc i64 {} to i32\n  {} = bitcast i32 {} to float\n  {} = bitcast i32 {} to float\n  {} = {} float {}, {}\n  {} = bitcast float {} to i32\n  {} = zext i32 {} to i64\n",
                c32, cur, r32, rhs, cf, c32, rf, r32, fres, fop, cf, rf, b32, fres, res, b32
            ));
            return res;
        }
        if is_float {
            let cf = self.fresh_tmp();
            let rf = self.fresh_tmp();
            let fop = match op {
                AssignOp::AddSet => "fadd",
                AssignOp::SubSet => "fsub",
                AssignOp::MulSet => "fmul",
                AssignOp::DivSet => "fdiv",
                _ => return rhs.to_string(),
            };
            let fres = self.fresh_tmp();
            let res = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = bitcast i64 {} to double\n  {} = bitcast i64 {} to double\n  {} = {} double {}, {}\n  {} = bitcast double {} to i64\n",
                cf, cur, rf, rhs, fres, fop, cf, rf, res, fres
            ));
            return res;
        }
        let res = match op {
            AssignOp::Set => return rhs.to_string(),
            AssignOp::AddSet => self.emit_checked_int_arith(cur, rhs, BinOp::Add, sk, nsw, line),
            AssignOp::SubSet => self.emit_checked_int_arith(cur, rhs, BinOp::Sub, sk, nsw, line),
            AssignOp::MulSet => self.emit_checked_int_arith(cur, rhs, BinOp::Mul, sk, nsw, line),
            AssignOp::DivSet => self.emit_checked_int_div_rem(cur, rhs, false, sk, nsw, nonzero_div, line),
            AssignOp::ShlSet => self.emit_checked_int_shift(cur, rhs, true, sk, nsw, line),
            AssignOp::ShrSet => self.emit_checked_int_shift(cur, rhs, false, sk, nsw, line),
            AssignOp::BitAndSet | AssignOp::BitOrSet | AssignOp::BitXorSet => {
                let res = self.fresh_tmp();
                let iop = match op {
                    AssignOp::BitAndSet => "and",
                    AssignOp::BitOrSet => "or",
                    _ => "xor",
                };
                self.code
                    .push_str(&format!("  {} = {} i64 {}, {}\n", res, iop, cur, rhs));
                res
            }
        };
        if let Some(k) = sk {
            self.normalize_scalar(&res, k)
        } else {
            res
        }
    }

    pub(super) fn infer_match_binding_type(&self, scrutinee_ty: &TypeExpr, variant_name: &str) -> TypeExpr {
        let base = resolve_alias_ty(scrutinee_ty, self.alias_bases);
        if variant_name == "Some" {
            if let TypeExpr::Named { name, args, .. } = &base {
                if name == "Option" && !args.is_empty() {
                    return args[0].clone();
                }
            }
        }
        if variant_name == "Ok" {
            if let TypeExpr::Named { name, args, .. } = &base {
                if name == "Result" && !args.is_empty() {
                    return args[0].clone();
                }
            }
        }
        if variant_name == "Err" {
            if let TypeExpr::Named { name, args, .. } = &base {
                if name == "Result" && args.len() >= 2 {
                    return args[1].clone();
                }
            }
        }
        if let Some(vl) = self.enum_variants.get(variant_name) {
            if let Some(pty) = vl.payload_tys.first() {
                return pty.clone();
            }
        }
        named_ty("Any")
    }

    pub(super) fn emit_sync_fn(&mut self, f: &FnDecl, export_external: bool) -> Result<String, String> {
        let mut param_list = Vec::new();
        for (i, p) in f.params.iter().enumerate() {
            let pname = format!("%arg_{}", i);
            param_list.push(format!("i64 {}", pname));
            let slot = self.fresh_var_slot(&p.name);
            self.code
                .push_str(&format!("  store i64 {}, ptr {}\n", pname, slot));
            self.var_types.insert(p.name.clone(), p.ty.clone());
            if self.type_is_rc(&p.ty) {
                self.borrowed_rc_vars.insert(p.name.clone());
            }
            if p.is_inout {
                self.inout_vars.insert(p.name.clone());
            }
        }

        self.fn_returns_rc = self.fn_metas.get(&f.name).is_some_and(|m| m.returns_rc);
        self.fn_ret_ty = f.ret_ty.clone();
        let (uniq_vars, uniq_fields) = collect_always_unique_locals_interproc(
            &f.body,
            self.interproc_uniqueness,
            self.records,
        );
        self.fresh_heap_unique_vars = uniq_vars.clone();
        self.known_flat_pod_list_vars.clear();
        self.flat_pod_push_cache.clear();
        self.always_unique_vars = uniq_vars;
        self.always_unique_fields = uniq_fields;
        self.pending_inout_unique_hoists.clear();
        self.stack_promoted_locals.clear();
        self.stack_record_allocas.clear();
        self.stack_cstruct_allocas.clear();
        self.stack_array_allocas.clear();
        // Hoist a single `@__tn_rc_ensure_unique` + `@__tn_assume_unique` for non-escaping
        // index-mutated `inout List/Bytes` parameters right after leading pure early-return guards.
        for (pidx, p) in f.params.iter().enumerate() {
            if !p.is_inout
                || !self
                    .interproc_uniqueness
                    .non_escaping_params
                    .contains(&(f.name.clone(), pidx))
            {
                continue;
            }
            let p_base = resolve_alias_ty(&p.ty, self.alias_bases);
            if !matches!(p_base, TypeExpr::Named { ref name, .. } if name == "List" || name == "Bytes")
            {
                continue;
            }
            if !Self::block_rebinds_whole_var(&f.body, &p.name) {
                if let Some(first_mut_idx) =
                    Self::first_inout_list_mutation_stmt(&f.body, &p.name, self.fn_metas)
                {
                    self.pending_inout_unique_hoists
                        .entry(first_mut_idx)
                        .or_default()
                        .push(p.name.clone());
                }
            }
        }
        if let Some(ne) = self.non_escaping_vars.get(&f.name) {
            self.always_unique_vars.extend(ne.iter().cloned());
        }
        self.cur_stack_promotable = self
            .stack_promotable_vars
            .get(&f.name)
            .cloned()
            .unwrap_or_default();
        self.fn_calls_freeze = block_calls_rc_freeze(&f.body);
        if self.fn_calls_freeze {
            self.cur_stack_promotable.clear();
            self.fresh_heap_unique_vars.clear();
            self.always_unique_vars.clear();
        }
        self.cur_last_use_move_nodes = self
            .last_use_move_nodes
            .get(&f.name)
            .cloned()
            .unwrap_or_default();
        self.cur_fn_preemptible = llvm_fn_is_preemptible(f);
        self.cur_fn_name = f.name.clone();
        self.cur_fn_musttail = f
            .attrs
            .iter()
            .any(|a| matches!(a.name.as_str(), "codegen.musttail" | "musttail"));
        self.cur_fn_param_count = f.params.len();
        let is_naked = taut_syntax::has_codegen_naked_attr(&f.attrs);
        if is_naked {
            self.active_arena_mark = None;
            self.no_cow_active = false;
            self.trace_active = false;
        } else {
            if f.attrs.iter().any(|a| a.name == "mem.arena") {
                let am = self.fresh_tmp();
                self.code
                    .push_str(&format!("  {} = call i64 @taut_arena_enter()\n", am));
                self.active_arena_mark = Some(am);
            } else {
                self.active_arena_mark = None;
            }
            self.no_cow_active = !self.no_runtime && f.attrs.iter().any(|a| a.name == "mem.no_cow");
            if self.no_cow_active {
                let fn_p = self.emit_cstr_ptr_i64(&f.name);
                self.code
                    .push_str(&format!("  call void @taut_no_cow_enter(i64 {})\n", fn_p));
            }
            let skip_trace_attr = f.attrs.iter().any(|a| {
                matches!(
                    a.name.as_str(),
                    "mem.no_heap" | "mem.fip" | "inline" | "codegen.musttail" | "musttail"
                )
            });
            self.trace_active = self.enable_trace && !f.name.starts_with("__") && !skip_trace_attr;
            if self.trace_active {
                let fn_p = self.emit_cstr_ptr_i64(&f.name);
                let file_s = self.source_file_for_span(f.span);
                let file_p = self.emit_cstr_ptr_i64(&file_s);
                self.code.push_str(&format!(
                    "  call void @taut_trace_push(i64 {}, i64 {}, i64 {})\n",
                    fn_p, file_p, f.span.line
                ));
            }
            if (f.name == "main" || f.is_test) && self.has_drops {
                self.code.push_str("  call void @__taut_init_drops()\n");
            }
        }

        let fn_returns_unit = f.ret_ty.as_ref().is_none_or(|rt| {
            matches!(resolve_alias_ty(rt, self.alias_bases), TypeExpr::Tuple(es, _) if es.is_empty())
                || matches!(resolve_alias_ty(rt, self.alias_bases), TypeExpr::Named { name, .. } if name == "Unit")
        });
        let body_mode = if self.fn_returns_rc {
            BlockMode::Owned
        } else if fn_returns_unit {
            BlockMode::Discarded
        } else {
            BlockMode::Scalar
        };
        let ret_val = if self.cur_fn_musttail && f.body.tail.is_some() {
            let body_only = taut_syntax::ast_helpers::rewrite_block_tail_return_for_musttail(&f.body);
            self.lower_block(&body_only, body_mode, f.ret_ty.as_ref())?
        } else {
            self.lower_block(&f.body, body_mode, f.ret_ty.as_ref())?
        };
        if !self.terminated {
            if is_naked {
                self.code.push_str("  unreachable\n");
            } else {
                if let Some(am) = &self.active_arena_mark {
                    self.code
                        .push_str(&format!("  call void @taut_arena_exit(i64 {})\n", am));
                }
                if self.no_cow_active {
                    self.code.push_str("  call void @taut_no_cow_exit()\n");
                }
                if self.trace_active {
                    self.code.push_str("  call void @taut_trace_pop()\n");
                }
                let dbg = self.dbg_suffix(f.body.span);
                self.code.push_str(&format!("  ret i64 {}{}\n", ret_val, dbg));
            }
        }

        let linkage = if (f.name == "main" && !self.lib_export_mode) || f.is_test || export_external {
            ""
        } else if self.cross_unit_linkage {
            "hidden "
        } else {
            "internal "
        };
        let mut fn_attrs = String::new();
        for attr in &f.attrs {
            if attr.name == "inline" {
                match attr.args.first().map(|a| &a.value.kind) {
                    Some(ExprKind::Ident(s) | ExprKind::Str(s)) if s == "always" => {
                        fn_attrs.push_str(" alwaysinline");
                    }
                    Some(ExprKind::Ident(s) | ExprKind::Str(s)) if s == "never" => {
                        fn_attrs.push_str(" noinline");
                    }
                    None => fn_attrs.push_str(" alwaysinline"),
                    _ => {}
                }
            } else if attr.name == "cold" {
                fn_attrs.push_str(" cold");
            } else if attr.name == "codegen.naked" {
                fn_attrs.push_str(" naked");
            }
        }
        let sec_attr = taut_syntax::codegen_link_section_attr(&f.attrs)
            .map(|s| {
                let norm = normalize_llvm_link_section(s, self.target_is_macho, false);
                format!(" section \"{}\"", norm)
            })
            .unwrap_or_default();
        let sp_dbg = self
            .debug_sp_id
            .map(|id| format!(" !dbg !{}", id))
            .unwrap_or_default();
        if self.debug_sp_id.is_some() {
            // LLVM 22 requires every inlinable `call` inside a `!DISubprogram` function to carry `!dbg !LOC`,
            // otherwise LLVM strips the module's DWARF metadata. Propagate the nearest source `!dbg` location!
            let default_loc = self.dbg_suffix(f.span);
            let mut cur_dbg = default_loc.clone();
            let mut fixed = String::with_capacity(self.code.len() + 256);
            for line in self.code.lines() {
                if let Some(pos) = line.rfind(", !dbg !") {
                    cur_dbg = line[pos..].to_string();
                    fixed.push_str(line);
                } else if line.contains("call ") && !cur_dbg.is_empty() {
                    fixed.push_str(line);
                    fixed.push_str(&cur_dbg);
                } else {
                    fixed.push_str(line);
                }
                fixed.push('\n');
            }
            self.code = fixed;
        }
        let cpu_attr = if self.target_cpu_attr { " #0" } else { "" };
        let allocas_body = if is_naked { "" } else { self.entry_allocas.as_str() };
        Ok(format!(
            "define {}i64 @taut_fn_{}({}){}{}{}{} {{\nentry:\n{}{}}}\n",
            linkage,
            sanitize(&f.name),
            param_list.join(", "),
            fn_attrs,
            cpu_attr,
            sec_attr,
            sp_dbg,
            allocas_body,
            self.code
        ))
    }

    pub(super) fn emit_sret_pod_fn(
        &mut self,
        f: &FnDecl,
        layout: &LlvmRecordLayout,
    ) -> Result<String, String> {
        let mut param_list = vec!["ptr noalias %__sret_out".to_string()];
        for (i, p) in f.params.iter().enumerate() {
            let pname = format!("%arg_{}", i);
            param_list.push(format!("i64 {}", pname));
            let slot = self.fresh_var_slot(&p.name);
            self.code
                .push_str(&format!("  store i64 {}, ptr {}\n", pname, slot));
            self.var_types.insert(p.name.clone(), p.ty.clone());
            if self.type_is_rc(&p.ty) {
                self.borrowed_rc_vars.insert(p.name.clone());
            }
            if p.is_inout {
                self.inout_vars.insert(p.name.clone());
            }
        }
        self.fn_returns_rc = true;
        self.fn_ret_ty = f.ret_ty.clone();
        self.sret_out = Some(("%__sret_out".to_string(), layout.clone()));
        self.opt_unboxed_ret = false;
        let (uniq_vars, uniq_fields) = collect_always_unique_locals_interproc(
            &f.body,
            self.interproc_uniqueness,
            self.records,
        );
        self.fresh_heap_unique_vars = uniq_vars.clone();
        self.known_flat_pod_list_vars.clear();
        self.flat_pod_push_cache.clear();
        self.always_unique_vars = uniq_vars;
        self.always_unique_fields = uniq_fields;
        self.pending_inout_unique_hoists.clear();
        self.stack_promoted_locals.clear();
        self.stack_record_allocas.clear();
        self.stack_cstruct_allocas.clear();
        self.stack_array_allocas.clear();
        if let Some(ne) = self.non_escaping_vars.get(&f.name) {
            self.always_unique_vars.extend(ne.iter().cloned());
        }
        self.cur_stack_promotable = self
            .stack_promotable_vars
            .get(&f.name)
            .cloned()
            .unwrap_or_default();
        self.fn_calls_freeze = block_calls_rc_freeze(&f.body);
        if self.fn_calls_freeze {
            self.cur_stack_promotable.clear();
            self.fresh_heap_unique_vars.clear();
            self.always_unique_vars.clear();
        }
        self.cur_last_use_move_nodes = self
            .last_use_move_nodes
            .get(&f.name)
            .cloned()
            .unwrap_or_default();
        self.cur_fn_preemptible = llvm_fn_is_preemptible(f);
        self.cur_fn_name = f.name.clone();
        self.cur_fn_musttail = f
            .attrs
            .iter()
            .any(|a| matches!(a.name.as_str(), "codegen.musttail" | "musttail"));
        self.cur_fn_param_count = f.params.len();
        self.active_arena_mark = None;
        self.no_cow_active = !self.no_runtime && f.attrs.iter().any(|a| a.name == "mem.no_cow");
        if self.no_cow_active {
            let fn_p = self.emit_cstr_ptr_i64(&f.name);
            self.code
                .push_str(&format!("  call void @taut_no_cow_enter(i64 {})\n", fn_p));
        }

        let mut synth_stmts = f.body.stmts.clone();
        if let Some(tail) = &f.body.tail {
            synth_stmts.push(Stmt::Return {
                value: Some((**tail).clone()),
                span: f.body.span,
            });
        }
        let synth_body = Block {
            stmts: synth_stmts,
            tail: None,
            span: f.body.span,
        };
        let _ = self.lower_block(&synth_body, BlockMode::Discarded, None)?;
        if !self.terminated {
            for fi in 0..layout.fields.len() {
                let dp = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = getelementptr inbounds i64, ptr %__sret_out, i64 {}\n  store i64 0, ptr {}, align 8\n",
                    dp, fi, dp
                ));
            }
            if self.no_cow_active {
                self.code.push_str("  call void @taut_no_cow_exit()\n");
            }
            self.code.push_str("  ret void\n");
        }
        let fn_attrs = llvm_specialized_fn_attrs(f);
        let cpu_attr = if self.target_cpu_attr { " #0" } else { "" };
        let linkage = if self.cross_unit_linkage { "hidden " } else { "internal " };
        Ok(format!(
            "define {}void @{}({}){}{} {{\nentry:\n{}{}}}\n",
            linkage,
            llvm_sret_symbol(&f.name),
            param_list.join(", "),
            fn_attrs,
            cpu_attr,
            self.entry_allocas,
            self.code
        ))
    }

    pub(super) fn emit_opt_unboxed_fn(&mut self, f: &FnDecl) -> Result<String, String> {
        let mut param_list = Vec::new();
        for (i, p) in f.params.iter().enumerate() {
            let pname = format!("%arg_{}", i);
            param_list.push(format!("i64 {}", pname));
            let slot = self.fresh_var_slot(&p.name);
            self.code
                .push_str(&format!("  store i64 {}, ptr {}\n", pname, slot));
            self.var_types.insert(p.name.clone(), p.ty.clone());
            if self.type_is_rc(&p.ty) {
                self.borrowed_rc_vars.insert(p.name.clone());
            }
            if p.is_inout {
                self.inout_vars.insert(p.name.clone());
            }
        }
        self.fn_returns_rc = true;
        self.fn_ret_ty = f.ret_ty.clone();
        self.sret_out = None;
        self.opt_unboxed_ret = true;
        let (uniq_vars, uniq_fields) = collect_always_unique_locals_interproc(
            &f.body,
            self.interproc_uniqueness,
            self.records,
        );
        self.fresh_heap_unique_vars = uniq_vars.clone();
        self.known_flat_pod_list_vars.clear();
        self.flat_pod_push_cache.clear();
        self.always_unique_vars = uniq_vars;
        self.always_unique_fields = uniq_fields;
        self.pending_inout_unique_hoists.clear();
        self.stack_promoted_locals.clear();
        self.stack_record_allocas.clear();
        self.stack_cstruct_allocas.clear();
        self.stack_array_allocas.clear();
        if let Some(ne) = self.non_escaping_vars.get(&f.name) {
            self.always_unique_vars.extend(ne.iter().cloned());
        }
        self.cur_stack_promotable = self
            .stack_promotable_vars
            .get(&f.name)
            .cloned()
            .unwrap_or_default();
        self.fn_calls_freeze = block_calls_rc_freeze(&f.body);
        if self.fn_calls_freeze {
            self.cur_stack_promotable.clear();
            self.fresh_heap_unique_vars.clear();
            self.always_unique_vars.clear();
        }
        self.cur_last_use_move_nodes = self
            .last_use_move_nodes
            .get(&f.name)
            .cloned()
            .unwrap_or_default();
        self.cur_fn_preemptible = llvm_fn_is_preemptible(f);
        self.cur_fn_name = f.name.clone();
        self.cur_fn_musttail = f
            .attrs
            .iter()
            .any(|a| matches!(a.name.as_str(), "codegen.musttail" | "musttail"));
        self.cur_fn_param_count = f.params.len();
        self.active_arena_mark = None;
        self.no_cow_active = !self.no_runtime && f.attrs.iter().any(|a| a.name == "mem.no_cow");
        if self.no_cow_active {
            let fn_p = self.emit_cstr_ptr_i64(&f.name);
            self.code
                .push_str(&format!("  call void @taut_no_cow_enter(i64 {})\n", fn_p));
        }

        let mut synth_stmts = f.body.stmts.clone();
        if let Some(tail) = &f.body.tail {
            synth_stmts.push(Stmt::Return {
                value: Some((**tail).clone()),
                span: f.body.span,
            });
        }
        let synth_body = Block {
            stmts: synth_stmts,
            tail: None,
            span: f.body.span,
        };
        let _ = self.lower_block(&synth_body, BlockMode::Discarded, None)?;
        if !self.terminated {
            if self.no_cow_active {
                self.code.push_str("  call void @taut_no_cow_exit()\n");
            }
            self.code
                .push_str("  ret { i1, i64 } { i1 false, i64 0 }\n");
        }
        let fn_attrs = llvm_specialized_fn_attrs(f);
        let cpu_attr = if self.target_cpu_attr { " #0" } else { "" };
        let linkage = if self.cross_unit_linkage { "hidden " } else { "internal " };
        Ok(format!(
            "define {}{{ i1, i64 }} @{}({}){}{} {{\nentry:\n{}{}}}\n",
            linkage,
            llvm_opt_unboxed_symbol(&f.name),
            param_list.join(", "),
            fn_attrs,
            cpu_attr,
            self.entry_allocas,
            self.code
        ))
    }

    pub(super) fn emit_record_parser(
        &mut self,
        rname: &str,
        layout: &LlvmRecordLayout,
    ) -> Result<String, String> {
        let mut param_list = Vec::new();
        for (i, fl) in layout.fields.iter().enumerate() {
            let pname = format!("%arg_{}", i);
            param_list.push(format!("i64 {}", pname));
            let slot = self.fresh_var_slot(&fl.name);
            self.code
                .push_str(&format!("  store i64 {}, ptr {}\n", pname, slot));
            self.var_types.insert(fl.name.clone(), fl.ty.clone());
            if fl.is_rc {
                self.borrowed_rc_vars.insert(fl.name.clone());
            }
        }

        for (idx, fl) in layout.fields.iter().enumerate() {
            for pred in &fl.preds {
                self.self_var = Some(fl.name.clone());
                let mut temps = Vec::new();
                let cv = self.lower_expr_borrowed(pred, &mut temps)?;
                self.flush_temps(&temps);
                self.self_var = None;
                let cond = self.fresh_tmp();
                let fail_l = self.fresh_lbl("pfail");
                let ok_l = self.fresh_lbl("pok");
                self.code.push_str(&format!(
                    "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n",
                    cond, cv, cond, ok_l, fail_l
                ));
                self.code.push_str(&format!("{}:\n", fail_l));
                let eo = self.fresh_tmp();
                self.code.push_str(&format!(
                    "  {} = call i64 @taut_rc_alloc(i64 {}, i64 1)\n  call void @__tn_slot_set_prim(i64 {}, i64 0, i64 {})\n  ret i64 {}\n",
                    eo, TAG_ERR, eo, idx + 1, eo
                ));
                self.code.push_str(&format!("{}:\n", ok_l));
            }
        }

        let rec_field_names: BTreeSet<String> =
            layout.fields.iter().map(|f| f.name.clone()).collect();
        for wc in &layout.where_clauses {
            let rewritten_wc = crate::rewrite_self_fields_to_idents(wc, &rec_field_names);
            let mut temps = Vec::new();
            let cv = self.lower_expr_borrowed(&rewritten_wc, &mut temps)?;
            self.flush_temps(&temps);
            let cond = self.fresh_tmp();
            let fail_l = self.fresh_lbl("wfail");
            let ok_l = self.fresh_lbl("wok");
            self.code.push_str(&format!(
                "  {} = icmp ne i64 {}, 0\n  br i1 {}, label %{}, label %{}\n",
                cond, cv, cond, ok_l, fail_l
            ));
            self.code.push_str(&format!("{}:\n", fail_l));
            let eo = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = call i64 @taut_rc_alloc(i64 {}, i64 1)\n  call void @__tn_slot_set_prim(i64 {}, i64 0, i64 99)\n  ret i64 {}\n",
                eo, TAG_ERR, eo, eo
            ));
            self.code.push_str(&format!("{}:\n", ok_l));
        }

        let rec = self.fresh_tmp();
        if !layout.rc_mask_words.is_empty() {
            let gname = self.intern_rcmask_global(&layout.rc_mask_words);
            let bm_ptr = self.fresh_tmp();
            self.code.push_str(&format!(
                "  {} = ptrtoint ptr @{} to i64\n  {} = call i64 @taut_rc_alloc_overflow(i64 {}, i64 {}, i64 {})\n",
                bm_ptr,
                gname,
                rec,
                layout.tag,
                layout.fields.len(),
                bm_ptr
            ));
        } else {
            self.code.push_str(&format!(
                "  {} = call i64 @taut_rc_alloc(i64 {}, i64 {})\n",
                rec,
                layout.tag,
                layout.fields.len()
            ));
            if layout.rc_mask != 0 {
                self.code.push_str(&format!(
                    "  call void @__tn_rc_set_rc_mask(i64 {}, i64 {})\n",
                    rec, layout.rc_mask
                ));
            }
        }
        for (idx, fl) in layout.fields.iter().enumerate() {
            let slot = self.var_ptrs[&fl.name].clone();
            let mut fv = self.fresh_tmp();
            self.code
                .push_str(&format!("  {} = load i64, ptr {}\n", fv, slot));
            if fl.is_rc {
                let inc = self.fresh_tmp();
                self.code
                    .push_str(&format!("  {} = call i64 @__tn_rc_inc(i64 {})\n", inc, fv));
                fv = inc;
            }
            self.code.push_str(&format!(
                "  call void @__tn_slot_set_prim(i64 {}, i64 {}, i64 {})\n",
                rec, idx, fv
            ));
        }
        let ok_obj = self.fresh_tmp();
        self.code.push_str(&format!(
            "  {} = call i64 @taut_rc_alloc(i64 {}, i64 1)\n  call void @__tn_rc_set_rc_mask(i64 {}, i64 1)\n  call void @__tn_slot_set_prim(i64 {}, i64 0, i64 {})\n  ret i64 {}\n",
            ok_obj, TAG_OK, ok_obj, ok_obj, rec, ok_obj
        ));

        let linkage = if self.cross_unit_linkage { "hidden " } else { "internal " };
        let attr_suffix = if self.target_cpu_attr { " #0" } else { "" };
        Ok(format!(
            "define {}i64 @taut_fn_{}__parse({}){} {{\nentry:\n{}{}}}\n",
            linkage,
            sanitize(rname),
            param_list.join(", "),
            attr_suffix,
            self.entry_allocas,
            self.code
        ))
    }

}
