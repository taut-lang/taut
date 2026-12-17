use super::*;

impl LowerCtx {
    pub(super) fn is_fn_visible(&self, orig_name: &str, def_file_id: u32, use_span: Span) -> bool {
        if self.file_visibility.is_empty() {
            return true;
        }
        let use_file_id = if use_span.file_id != 0 {
            use_span.file_id
        } else {
            self.cur_file_id
        };
        if use_file_id == 0 || def_file_id == 0 {
            return true;
        }
        let Some(vis) = self.file_visibility.get(use_file_id as usize) else {
            return true;
        };
        let def_pkg = self
            .file_packages
            .get(def_file_id as usize)
            .copied()
            .unwrap_or(0);
        if def_pkg == 0 {
            return true;
        }
        if let Some(qpkgs) = vis.qualified_spans.get(&(use_span.start, use_span.end)) {
            return qpkgs.contains(&def_pkg);
        }
        let use_pkg = self
            .file_packages
            .get(use_file_id as usize)
            .copied()
            .unwrap_or(0);
        if use_file_id == def_file_id || (use_pkg != 0 && use_pkg == def_pkg) {
            return true;
        }
        if vis.glob_pkgs.contains(&def_pkg) {
            return true;
        }
        if vis
            .direct_items
            .get(orig_name)
            .is_some_and(|pkgs| pkgs.contains(&def_pkg))
        {
            return true;
        }
        false
    }

    pub(super) fn has_visible_fn_overload(&self, orig_name: &str, callee_span: Span) -> bool {
        let Some(cands) = self.fn_overloads.get(orig_name) else {
            return false;
        };
        cands.iter().any(|cname| {
            let def_fid = self
                .fn_sigs
                .get(cname)
                .or_else(|| self.generic_templates.get(cname))
                .map(|d| d.span.file_id)
                .unwrap_or(0);
            self.is_fn_visible(orig_name, def_fid, callee_span)
        })
    }
    pub(super) fn is_ghost_record_field(&self, rec_name: &str, field_name: &str) -> bool {
        self.ghost_fields
            .get(rec_name)
            .is_some_and(|fs| fs.contains(field_name))
    }

    pub(super) fn is_ghost_field_target(
        &self,
        target: &Expr,
        field_name: &str,
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> bool {
        if self.ghost_fields.is_empty() {
            return false;
        }
        let tty = self.resolve_alias(&self.infer_expr_ty(target, var_types));
        if let TypeExpr::Named { name, .. } = &tty {
            if name != "Any" && (self.records.contains_key(name) || self.generic_records.contains_key(name)) {
                return self.is_ghost_record_field(name, field_name);
            }
        }
        self.ghost_only_field_names.contains(field_name)
    }

    pub(super) fn expr_uses_ghost_data(&self, expr: &Expr, var_types: &BTreeMap<String, TypeExpr>) -> bool {
        if self.ghost_fields.is_empty()
            && self.erased_ghost_locals.is_empty()
            && self.ghost_records.is_empty()
        {
            return false;
        }
        match &expr.kind {
            ExprKind::Ident(name) => self.erased_ghost_locals.contains(name),
            ExprKind::Field { target, field } => {
                self.is_ghost_field_target(target, field, var_types)
                    || self.expr_uses_ghost_data(target, var_types)
            }
            ExprKind::Call { callee, args } => {
                if let ExprKind::Ident(cname) = &callee.kind {
                    if cname == "reveal" || self.ghost_fns.contains(cname) {
                        return true;
                    }
                    // If calling an impure/inout function that returns a ghost linear token
                    // (e.g. `reserve(inv, 5)`), do NOT drop the call in `lower_block` — Pass 5
                    // keeps the runtime side-effect call and strips the ghost return value!
                    if let Some(sig) = self.fn_sigs.get(cname) {
                        if !sig.is_pure || sig.params.iter().any(|p| p.is_inout) {
                            return false;
                        }
                    }
                }
                if let ExprKind::Field { target, .. } = &callee.kind {
                    let tname = match &target.kind {
                        ExprKind::Ident(n) => Some(n.as_str()),
                        ExprKind::GenericInst { expr, .. } => match &expr.kind {
                            ExprKind::Ident(n) => Some(n.as_str()),
                            _ => None,
                        },
                        _ => None,
                    };
                    if let Some(tn) = tname {
                        if matches!(
                            tn,
                            "GhostSeq" | "GhostMap" | "GhostSet" | "GhostMultiset"
                        ) {
                            return true;
                        }
                    }
                }
                self.expr_uses_ghost_data(callee, var_types)
                    || args.iter().any(|a| self.expr_uses_ghost_data(&a.value, var_types))
            }
            ExprKind::RecordLit { name, fields, .. } => {
                if matches!(
                    name.as_str(),
                    "GhostSeq" | "GhostMap" | "GhostSet" | "GhostMultiset"
                ) {
                    return true;
                }
                fields.iter().any(|(k, v)| {
                    !self.is_ghost_record_field(name, k) && self.expr_uses_ghost_data(v, var_types)
                })
            }
            ExprKind::Binary { left, right, .. } => {
                self.expr_uses_ghost_data(left, var_types)
                    || self.expr_uses_ghost_data(right, var_types)
            }
            ExprKind::Unary { expr: e, .. }
            | ExprKind::Try(e)
            | ExprKind::Cast { expr: e, .. }
            | ExprKind::TryCast { expr: e, .. }
            | ExprKind::Await(e)
            | ExprKind::Old(e)
            | ExprKind::GenericInst { expr: e, .. }
            | ExprKind::TupleIndex { target: e, .. }
            | ExprKind::ArrayRepeat { value: e, .. } => self.expr_uses_ghost_data(e, var_types),
            ExprKind::Index { target, index } => {
                self.expr_uses_ghost_data(target, var_types)
                    || self.expr_uses_ghost_data(index, var_types)
            }
            ExprKind::Range { start, end } => {
                self.expr_uses_ghost_data(start, var_types)
                    || self.expr_uses_ghost_data(end, var_types)
            }
            ExprKind::Tuple(es) | ExprKind::List(es) => {
                es.iter().any(|e| self.expr_uses_ghost_data(e, var_types))
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                self.expr_uses_ghost_data(cond, var_types)
                    || then_block
                        .tail
                        .as_ref()
                        .is_some_and(|t| self.expr_uses_ghost_data(t, var_types))
                    || else_branch
                        .as_ref()
                        .is_some_and(|e| self.expr_uses_ghost_data(e, var_types))
            }
            ExprKind::Match { scrutinee, arms } => {
                self.expr_uses_ghost_data(scrutinee, var_types)
                    || arms
                        .iter()
                        .any(|a| self.expr_uses_ghost_data(&a.body, var_types))
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => b
                .tail
                .as_ref()
                .is_some_and(|t| self.expr_uses_ghost_data(t, var_types)),
            _ => false,
        }
    }

    pub(super) fn fresh_id(&mut self) -> usize {
        let id = self.next_tmp_id;
        self.next_tmp_id += 1;
        id
    }

    pub(super) fn fresh_closure_id(&mut self) -> usize {
        let id = self.next_closure_id;
        self.next_closure_id += 1;
        id
    }

    pub(super) fn resolve_alias(&self, ty: &TypeExpr) -> TypeExpr {
        let mut cur = ty.clone();
        for _ in 0..16 {
            if let TypeExpr::Named { name, args, .. } = &cur {
                if let Some(ta) = self.type_aliases.get(name) {
                    cur = instantiate_alias_base(ta, args);
                    continue;
                }
                if args.is_empty() {
                    if let Some((head, assoc)) = name.split_once('.') {
                        if let Some((impl_tps, aty)) =
                            self.impl_assoc_types.get(&(head.to_string(), assoc.to_string()))
                        {
                            if impl_tps.is_empty() {
                                cur = aty.clone();
                                continue;
                            }
                        }
                    }
                    if let Some(base) = self.alias_bases.get(name) {
                        cur = base.clone();
                        continue;
                    }
                }
            }
            break;
        }
        cur
    }

    /// Resolves transparent type aliases & associated types while preserving nominal `@distinct`
    /// type names (`D-54`) so `.raw()` and inherent `impl Distinct` methods dispatch accurately
    /// before Pass 4.4 (`erase_distinct_type_aliases`).
    pub(super) fn resolve_transparent_alias(&self, ty: &TypeExpr) -> TypeExpr {
        let mut cur = ty.clone();
        for _ in 0..8 {
            if let TypeExpr::Named { name, args, .. } = &cur {
                if let Some(ta) = self.type_aliases.get(name) {
                    if ta.is_distinct {
                        break;
                    }
                    cur = instantiate_alias_base(ta, args);
                    continue;
                }
                if args.is_empty() {
                    if let Some((head, assoc)) = name.split_once('.') {
                        if let Some((impl_tps, aty)) =
                            self.impl_assoc_types.get(&(head.to_string(), assoc.to_string()))
                        {
                            if impl_tps.is_empty() {
                                cur = aty.clone();
                                continue;
                            }
                        }
                    }
                    if let Some(base) = self.alias_bases.get(name) {
                        cur = base.clone();
                        continue;
                    }
                }
            }
            break;
        }
        cur
    }

    /// Returns the nominal `@distinct` alias name for `ty` (unwrapping any transparent aliases).
    pub(super) fn distinct_type_name(&self, ty: &TypeExpr) -> Option<String> {
        let t = self.resolve_transparent_alias(ty);
        if let TypeExpr::Named { name, .. } = t
            && self.type_aliases.get(&name).is_some_and(|ta| ta.is_distinct)
        {
            return Some(name);
        }
        None
    }

    /// Resolves the owner type name for method/operator lookup on `recv_ty`:
    /// 1. Exact declared type name first (preserving `impl Trait for TransparentAlias` overrides);
    /// 2. Nominal `@distinct` target behind transparent aliases (`type A = DistinctT`);
    /// 3. Underlying resolved `base_name`.
    pub(super) fn resolve_method_lookup_name(
        &self,
        recv_ty: &TypeExpr,
        base_name: &str,
        method: &str,
    ) -> String {
        if let TypeExpr::Named { name: orig, .. } = recv_ty
            && self.has_concrete_method(orig, method)
        {
            return orig.clone();
        }
        if let TypeExpr::Named { name: transp, .. } = self.resolve_transparent_alias(recv_ty)
            && self.has_concrete_method(&transp, method)
        {
            return transp;
        }
        base_name.to_string()
    }

    /// Returns true if `ty` is or recursively contains a `@distinct` nominal type alias
    /// (e.g. `HeaderTypeId`, `List[HeaderTypeId]`, `Option[HeaderTypeId]`, `(HeaderTypeId, Int)`).
    pub(super) fn ty_contains_distinct(&self, ty: &TypeExpr) -> bool {
        if self.distinct_type_name(ty).is_some() {
            return true;
        }
        match self.resolve_transparent_alias(ty) {
            TypeExpr::Named { args, .. } => args.iter().any(|a| self.ty_contains_distinct(a)),
            TypeExpr::Tuple(es, _) => es.iter().any(|e| self.ty_contains_distinct(e)),
            TypeExpr::Array { elem, .. } => self.ty_contains_distinct(&elem),
            TypeExpr::Fn { params, ret, .. } => {
                params.iter().any(|p| self.ty_contains_distinct(p))
                    || ret.as_deref().is_some_and(|r| self.ty_contains_distinct(r))
            }
            TypeExpr::Dyn { args, .. } => args.iter().any(|a| self.ty_contains_distinct(a)),
        }
    }

    pub(super) fn is_float_ty(&self, ty: &TypeExpr) -> bool {
        matches!(
            self.resolve_alias(ty),
            TypeExpr::Named { ref name, .. } if matches!(name.as_str(), "Float" | "Float64" | "Float32" | "Float16" | "BFloat16")
        )
    }

    pub(super) fn type_is_rc(&self, ty: &TypeExpr) -> bool {
        let resolved = self.resolve_alias(ty);
        match resolved {
            TypeExpr::Dyn { .. }
            | TypeExpr::Tuple(_, _)
            | TypeExpr::Fn { .. }
            | TypeExpr::Array { .. } => true,
            TypeExpr::Named { name, .. } => {
                matches!(
                    name.as_str(),
                    "Text"
                        | "List"
                        | "Option"
                        | "Result"
                        | "Range"
                        | "Bytes"
                        | "BytesSlice"
                        | "AtomicInt"
                        | "Mutex"
                        | "Cell"
                        | "Channel"
                        | "Weak"
                        | "Future"
                ) || SimdKind::from_name(&name).is_some()
                    || self.records.contains_key(&name)
                    || self.generic_records.contains_key(&name)
                    || self.unions.contains_key(&name)
                    || self.enum_names.contains(&name)
                    || self.generic_enums.contains_key(&name)
            }
        }
    }

    pub(super) fn maybe_cast_distinct_literal(&self, lv: Expr, base_ty: &TypeExpr, sp: Span) -> Expr {
        let is_narrow_scalar = matches!(
            base_ty,
            TypeExpr::Named { name, args, .. }
                if args.is_empty()
                    && matches!(
                        name.as_str(),
                        "Int8" | "Int16" | "Int32" | "UInt8" | "UInt16" | "UInt32" | "UInt64"
                            | "USize" | "ISize" | "Byte" | "Float32" | "Float16" | "BFloat16"
                    )
        );
        if !is_narrow_scalar {
            return lv;
        }
        let is_untyped_lit = matches!(&lv.kind, ExprKind::Int(_) | ExprKind::Float(_))
            || matches!(
                &lv.kind,
                ExprKind::Unary { op: UnOp::Neg, expr: inner }
                    if matches!(inner.kind, ExprKind::Int(_) | ExprKind::Float(_))
            );
        if is_untyped_lit {
            Expr {
                kind: ExprKind::Cast {
                    expr: Box::new(lv),
                    ty: base_ty.clone(),
                    mode: taut_syntax::CastMode::Proved,
                },
                span: sp,
                id: Default::default(),
            }
        } else {
            lv
        }
    }

    pub(super) fn is_known_type(&self, name: &str) -> bool {
        self.records.contains_key(name)
            || self.generic_records.contains_key(name)
            || self.enum_names.contains(name)
            || self.generic_enums.contains_key(name)
            || self.bitfields.contains_key(name)
            || self.unions.contains_key(name)
            || self.alias_bases.contains_key(name)
            || ScalarKind::from_name(name).is_some()
            || SimdKind::from_name(name).is_some()
            || matches!(
                name,
                "Bool"
                    | "Text"
                    | "Bytes"
                    | "BytesSlice"
                    | "Option"
                    | "Result"
                    | "List"
                    | "Range"
                    | "Array"
                    | "Ptr"
                    | "MutPtr"
                    | "CStr"
                    | "CVoid"
                    | "AtomicInt"
                    | "Mutex"
                    | "Channel"
                    | "Weak"
                    | "Future"
                    | "Simd"
            )
    }

    fn infer_builtin_assoc_ret(
        &self,
        tname: &str,
        field: &str,
        type_args: &[TypeExpr],
        args: &[CallArg],
        expected: Option<&TypeExpr>,
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> Option<TypeExpr> {
        match (tname, field, args.len()) {
            ("List", "filled", 2) => {
                let elem = if let Some(ta) = type_args.first() {
                    if ta.display_name() != "Any" {
                        ta.clone()
                    } else {
                        self.infer_expr_ty(&args[1].value, var_types)
                    }
                } else {
                    let exp_elem = match expected.map(|t| self.resolve_alias(t)) {
                        Some(TypeExpr::Named { name, args: ea, .. })
                            if name == "List" && ea.len() == 1 =>
                        {
                            Some(ea[0].clone())
                        }
                        _ => None,
                    };
                    self.infer_expr_ty_expected(&args[1].value, exp_elem.as_ref(), var_types)
                };
                Some(generic_ty("List", vec![elem]))
            }
            ("Bytes", "new", 0 | 1) | ("Bytes", "filled", 2) | ("Bytes", "from_text", 1) => {
                Some(named_ty("Bytes"))
            }
            ("Text", "from_int" | "from_float" | "from_f32" | "from_byte" | "from_cstr", 1) => {
                Some(named_ty("Text"))
            }
            ("Float" | "Float64", "from_bits" | "parse_lossy", 1) => Some(named_ty("Float")),
            ("Float32", "from_bits" | "parse_lossy", 1) => Some(named_ty("Float32")),
            ("Ptr" | "MutPtr", "null", 0) => {
                let inner = type_args
                    .first()
                    .filter(|t| t.display_name() != "Any")
                    .cloned()
                    .or_else(|| {
                        expected.and_then(|e| match self.resolve_alias(e) {
                            TypeExpr::Named { name, args: ea, .. }
                                if (name == "Ptr" || name == "MutPtr") && ea.len() == 1 =>
                            {
                                Some(ea[0].clone())
                            }
                            _ => None,
                        })
                    })
                    .unwrap_or_else(|| named_ty("CVoid"));
                Some(generic_ty(tname, vec![inner]))
            }
            ("Ptr" | "MutPtr", "of", 1) => {
                let raw_inner = self.infer_expr_ty(&args[0].value, var_types);
                let inner = match self.resolve_alias(&raw_inner) {
                    TypeExpr::Array { elem, .. } => *elem,
                    _ => raw_inner,
                };
                Some(generic_ty(tname, vec![inner]))
            }
            ("AtomicInt", "new", 1) => Some(named_ty("AtomicInt")),
            ("Mutex", "new", 1) => {
                let inner = type_args
                    .first()
                    .filter(|t| t.display_name() != "Any")
                    .cloned()
                    .unwrap_or_else(|| self.infer_expr_ty(&args[0].value, var_types));
                Some(generic_ty("Mutex", vec![inner]))
            }
            ("Channel", "new", 0) | ("Channel", "bounded", 1) => {
                let inner = type_args
                    .first()
                    .filter(|t| t.display_name() != "Any")
                    .cloned()
                    .or_else(|| {
                        expected.and_then(|e| match self.resolve_alias(e) {
                            TypeExpr::Named { name, args: ea, .. }
                                if name == "Channel" && ea.len() == 1 =>
                            {
                                Some(ea[0].clone())
                            }
                            _ => None,
                        })
                    })
                    .unwrap_or_else(|| named_ty("Any"));
                Some(generic_ty("Channel", vec![inner]))
            }
            ("Weak", "new", 1) => {
                let inner = type_args
                    .first()
                    .filter(|t| t.display_name() != "Any")
                    .cloned()
                    .unwrap_or_else(|| self.infer_expr_ty(&args[0].value, var_types));
                Some(generic_ty("Weak", vec![inner]))
            }
            _ => None,
        }
    }

    pub(super) fn infer_expr_ty(&self, expr: &Expr, var_types: &BTreeMap<String, TypeExpr>) -> TypeExpr {
        self.infer_expr_ty_expected(expr, None, var_types)
    }

    pub(super) fn infer_expr_ty_expected(
        &self,
        expr: &Expr,
        expected: Option<&TypeExpr>,
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> TypeExpr {
        match &expr.kind {
            ExprKind::Int(_) => named_ty("Int"),
            ExprKind::Float(_) => named_ty("Float"),
            ExprKind::Bool(_) => named_ty("Bool"),
            ExprKind::Str(_) => named_ty("Text"),
            ExprKind::CStr(_) => generic_ty("Ptr", vec![named_ty("UInt8")]),
            ExprKind::ByteStr(_) => generic_ty("Span", vec![named_ty("UInt8")]),
            ExprKind::Ident(s) => {
                if s.starts_with('.') {
                    if let Some((en, _)) = self.resolve_dot_variant(expr.id, s, expected) {
                        if let Some(exp) = expected {
                            if let TypeExpr::Named { name: exp_n, .. } = self.resolve_alias(exp)
                                && exp_n == en
                            {
                                return exp.clone();
                            }
                        }
                        if en == "Option" {
                            return generic_ty("Option", vec![named_ty("Any")]);
                        }
                        if en == "Result" {
                            return generic_ty("Result", vec![named_ty("Any"), named_ty("Any")]);
                        }
                        if let Some(ge) = self.generic_enums.get(&en) {
                            return generic_ty(&en, vec![named_ty("Any"); ge.type_params.len()]);
                        }
                        return named_ty(&en);
                    }
                    return named_ty("Any");
                }
                if s == "None" {
                    return generic_ty("Option", vec![named_ty("Any")]);
                }
                if let Some(t) = var_types.get(s) {
                    return t.clone();
                }
                if let Some((cty, _)) = self.consts.get(s) {
                    return cty.clone();
                }
                if let Some(sty) = self.static_var_types.get(s) {
                    return sty.clone();
                }
                if let Some((ename, _)) = self.enum_variants.get(s) {
                    if let Some(ge) = self.generic_enums.get(ename) {
                        return generic_ty(ename, vec![named_ty("Any"); ge.type_params.len()]);
                    }
                    return named_ty(ename);
                }
                named_ty("Any")
            }
            ExprKind::RecordLit { name, fields, .. } => {
                if let Some((ed, vd)) = self.resolve_enum_variant_lit_decl(expr.id, name, expected) {
                    if !ed.type_params.is_empty() {
                        let mut subst = BTreeMap::new();
                        if let Some(exp) = expected
                            && let TypeExpr::Named { name: en, args: ea, .. } = self.resolve_alias(exp)
                            && en == ed.name
                        {
                            for (tp, ta) in ed.type_params.iter().zip(ea.iter()) {
                                subst.insert(tp.clone(), ta.clone());
                            }
                        }
                        for (fname, fval) in fields {
                            if let Some(fd) = vd.fields.iter().find(|f| f.name == *fname) {
                                let aty = self.infer_expr_ty(fval, var_types);
                                self.unify_type_params(&fd.ty, &aty, &ed.type_params, &mut subst);
                            }
                        }
                        let targs: Vec<TypeExpr> = ed
                            .type_params
                            .iter()
                            .map(|tp| subst.get(tp).cloned().unwrap_or_else(|| named_ty("Any")))
                            .collect();
                        return generic_ty(&ed.name, targs);
                    }
                    return named_ty(&ed.name);
                }
                if let Some(rec) = self.generic_records.get(name) {
                    let mut subst = BTreeMap::new();
                    for (fname, fval) in fields {
                        if let Some(fd) = rec.fields.iter().find(|f| f.name == *fname) {
                            let aty = self.infer_expr_ty(fval, var_types);
                            self.unify_type_params(&fd.ty, &aty, &rec.type_params, &mut subst);
                        }
                    }
                    let targs: Vec<TypeExpr> = rec
                        .type_params
                        .iter()
                        .map(|tp| {
                            subst
                                .get(tp)
                                .cloned()
                                .or_else(|| rec.type_param_defaults.get(tp).cloned())
                                .unwrap_or_else(|| named_ty("Any"))
                        })
                        .collect();
                    return generic_ty(name, targs);
                }
                named_ty(name)
            }
            ExprKind::List(es) => {
                if let Some(first) = es.first() {
                    generic_ty("List", vec![self.infer_expr_ty(first, var_types)])
                } else {
                    generic_ty("List", vec![named_ty("Any")])
                }
            }
            ExprKind::Tuple(es) => TypeExpr::Tuple(
                es.iter().map(|e| self.infer_expr_ty(e, var_types)).collect(),
                expr.span,
            ),
            ExprKind::TupleIndex { target, index } => {
                let t = self.resolve_alias(&self.infer_expr_ty(target, var_types));
                if let TypeExpr::Tuple(es, _) = t {
                    if let Some(et) = es.get(*index) {
                        return et.clone();
                    }
                }
                named_ty("Any")
            }
            ExprKind::Range { .. } => generic_ty("Range", vec![named_ty("Int")]),
            ExprKind::Try(inner) => {
                let t = self.resolve_alias(&self.infer_expr_ty(inner, var_types));
                if let TypeExpr::Named { name, args, .. } = t {
                    if (name == "Result" || name == "Option") && !args.is_empty() {
                        return args[0].clone();
                    }
                }
                named_ty("Any")
            }
            ExprKind::Lambda { params, ret_ty, body } => {
                let (exp_params, exp_ret): (Vec<TypeExpr>, Option<TypeExpr>) =
                    match expected.map(|t| self.resolve_alias(t)) {
                        Some(TypeExpr::Fn { params: ep, ret: er, .. }) => (ep, er.map(|r| *r)),
                        _ => (Vec::new(), None),
                    };
                let mut lam_vars = var_types.clone();
                let mut resolved_params = Vec::with_capacity(params.len());
                for (i, p) in params.iter().enumerate() {
                    let pty = p
                        .ty
                        .clone()
                        .or_else(|| exp_params.get(i).cloned())
                        .unwrap_or_else(|| named_ty("Any"));
                    if p.name != "_" {
                        lam_vars.insert(p.name.clone(), pty.clone());
                    }
                    resolved_params.push(pty);
                }
                let inferred_ret = if let Some(rt) = ret_ty {
                    Some(Box::new(rt.clone()))
                } else if matches!(&body.kind, ExprKind::Block(b) if b.tail.is_none()) {
                    None
                } else {
                    Some(Box::new(self.infer_expr_ty_expected(
                        body,
                        exp_ret.as_ref(),
                        &lam_vars,
                    )))
                };
                TypeExpr::Fn {
                    params: resolved_params,
                    ret: inferred_ret,
                    effects: Vec::new(),
                    contract: None,
                    span: expr.span,
                }
            }
            ExprKind::Binary { op: BinOp::Concat, .. } => named_ty("Text"),
            ExprKind::Binary {
                op: BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::And | BinOp::Or | BinOp::Implies,
                ..
            } => named_ty("Bool"),
            ExprKind::Binary { op, left, right } => {
                if expr.id.is_valid()
                    && let Some(oc) = self.hir.op_calls.get(&expr.id).cloned()
                {
                    let inst_ret = self.instantiate_hir_ty(&oc.ret_ty);
                    if !Self::ty_contains_any(&inst_ret) {
                        return inst_ret;
                    }
                }
                let lt = self.infer_expr_ty(left, var_types);
                let lbase = self.resolve_alias(&lt);
                if let Some(sk) = SimdKind::from_type_expr(&lbase) {
                    if sk.binop_builtin(*op).is_some() {
                        return named_ty(sk.canonical_name());
                    }
                }
                let op_method = match op {
                    BinOp::Add => Some("add"),
                    BinOp::Sub => Some("sub"),
                    BinOp::Mul => Some("mul"),
                    BinOp::Div => Some("div"),
                    BinOp::Mod => Some("rem"),
                    BinOp::MatMul => Some("matmul"),
                    _ => None,
                };
                if let Some(mname) = op_method {
                    if let Some(ret_t) = self.infer_user_op_ret_ty(&lt, mname, Some(right), var_types) {
                        return ret_t;
                    }
                }
                let rt = self.infer_expr_ty(right, var_types);
                if matches!(left.kind, ExprKind::Int(_) | ExprKind::Float(_))
                    && matches!(self.resolve_alias(&rt), TypeExpr::Named { ref name, .. } if ScalarKind::from_name(name).is_some())
                {
                    rt
                } else if matches!(self.resolve_alias(&lt), TypeExpr::Named { ref name, .. } if ScalarKind::from_name(name).is_some())
                {
                    lt
                } else if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod)
                    && (self.is_float_ty(&lt) || self.is_float_ty(&rt))
                {
                    named_ty("Float")
                } else {
                    named_ty("Int")
                }
            }
            ExprKind::Unary { op: UnOp::Not, .. } => named_ty("Bool"),
            ExprKind::Unary { op: op @ (UnOp::Neg | UnOp::BitNot), expr: inner } => {
                if expr.id.is_valid()
                    && let Some(oc) = self.hir.op_calls.get(&expr.id).cloned()
                {
                    let inst_ret = self.instantiate_hir_ty(&oc.ret_ty);
                    if !Self::ty_contains_any(&inst_ret) {
                        return inst_ret;
                    }
                }
                let it = self.infer_expr_ty(inner, var_types);
                if matches!(op, UnOp::Neg) {
                    if let Some(ret_t) = self.infer_user_op_ret_ty(&it, "neg", None, var_types) {
                        return ret_t;
                    }
                }
                if matches!(self.resolve_alias(&it), TypeExpr::Named { ref name, .. } if ScalarKind::from_name(name).is_some()) {
                    it
                } else if self.is_float_ty(&it) {
                    named_ty("Float")
                } else {
                    named_ty("Int")
                }
            }
            ExprKind::Cast { ty, .. } => ty.clone(),
            ExprKind::TryCast { ty, .. } => generic_ty("Option", vec![ty.clone()]),
            ExprKind::MatchPred { .. } => named_ty("Bool"),
            ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
                let mut local = var_types.clone();
                self.infer_block_ty(b, &mut local)
            }
            ExprKind::ArrayRepeat { value, len } => {
                let et = self.infer_expr_ty(value, var_types);
                TypeExpr::Array {
                    elem: Box::new(et),
                    len: *len,
                    span: expr.span,
                }
            }
            ExprKind::Field { target, field } => {
                if matches!(&target.kind, ExprKind::Field { field: tf, .. } if tf == "type") {
                    return match field.as_str() {
                        "size" | "size_bytes" | "align" | "align_bytes" => named_ty("Int"),
                        "name" => named_ty("Text"),
                        _ => named_ty("Any"),
                    };
                }
                if let ExprKind::Ident(ename) = &target.kind {
                    if let Some((en, _)) = self.enum_variants.get(&format!("{}.{}", ename, field)) {
                        if let Some(ge) = self.generic_enums.get(en) {
                            return generic_ty(en, vec![named_ty("Any"); ge.type_params.len()]);
                        }
                        return named_ty(en);
                    }
                }
                let t = self.resolve_alias(&self.infer_expr_ty(target, var_types));
                if let TypeExpr::Named { name: rname, args: rargs, .. } = t {
                    if let Some(rec) = self
                        .records
                        .get(&rname)
                        .or_else(|| self.generic_records.get(&rname))
                    {
                        if let Some(fl) = rec.fields.iter().find(|f| f.name == *field) {
                            if !rec.type_params.is_empty() && !rargs.is_empty() {
                                let mut fsubst = BTreeMap::new();
                                for (tp, ra) in rec.type_params.iter().zip(rargs.iter()) {
                                    fsubst.insert(tp.clone(), ra.clone());
                                }
                                return subst_type(&fl.ty, &fsubst);
                            }
                            return fl.ty.clone();
                        }
                    }
                    if let Some(bf) = self.bitfields.get(&rname) {
                        if bf.fields.iter().any(|f| f.name == *field) {
                            if let Some(bfd) = self
                                .bitfield_decls
                                .get(&rname)
                                .and_then(|d| d.fields.iter().find(|f| f.name == *field))
                            {
                                if let Some(fty) = &bfd.ty {
                                    return fty.clone();
                                }
                            }
                            return named_ty(bf.backing.canonical_name());
                        }
                    }
                    if let Some(u) = self.unions.get(&rname) {
                        if let Some(fl) = u.fields.iter().find(|f| f.name == *field) {
                            return fl.ty.clone();
                        }
                    }
                }
                named_ty("Any")
            }
            ExprKind::Index { target, index } => {
                // Single-source-of-truth Typed HIR lookup (eliminates duplicate `Index` type re-inference).
                if let Some(resolved) = self.hir.index_ops.get(&expr.id).cloned() {
                    return self.instantiate_hir_ty(&resolved.output_ty);
                }
                // Synthetic lowered `ExprKind::Index` (e.g. RMW temp on List/Array/Bytes):
                let raw_t = self.infer_expr_ty(target, var_types);
                let t = self.resolve_alias(&raw_t);
                if matches!(&index.kind, ExprKind::Range { .. }) {
                    match &t {
                        TypeExpr::Named { name, .. } if name == "Text" => return named_ty("Text"),
                        TypeExpr::Named { name, .. } if name == "Bytes" => return named_ty("Bytes"),
                        TypeExpr::Named { name, .. } if name == "List" => return t,
                        _ => {}
                    }
                }
                match t {
                    TypeExpr::Array { elem, .. } => *elem,
                    TypeExpr::Named { name, args, .. }
                        if matches!(name.as_str(), "List" | "Span" | "MutSpan") && !args.is_empty() =>
                    {
                        args[0].clone()
                    }
                    TypeExpr::Named { name, .. } if name == "Bytes" || name == "BytesSlice" => {
                        named_ty("UInt8")
                    }
                    _ => named_ty("Any"),
                }
            }
            ExprKind::Call { callee, args } => {
                if let ExprKind::Field { target, field } = &callee.kind
                    && field == "offset_of"
                    && matches!(&target.kind, ExprKind::Field { field: tf, .. } if tf == "type")
                {
                    return named_ty("Int");
                }
                self.infer_call_expr_ty(expr, callee, args, expected, var_types)
            }
            ExprKind::If { then_block, else_branch, .. } => {
                let mut local = var_types.clone();
                let t = self.infer_block_ty(then_block, &mut local);
                if t.display_name() != "Any" {
                    return t;
                }
                if let Some(eb) = else_branch {
                    return self.infer_expr_ty_expected(eb, expected, var_types);
                }
                named_ty("Any")
            }
            ExprKind::Match { scrutinee, arms } => {
                let st = self.infer_expr_ty(scrutinee, var_types);
                for arm in arms {
                    let mut av = var_types.clone();
                    self.bind_arm_vars(&st, arm, &mut av);
                    let t = self.infer_expr_ty_expected(&arm.body, expected, &av);
                    if t.display_name() != "Any" {
                        return t;
                    }
                }
                named_ty("Any")
            }
            ExprKind::Block(b) => {
                let mut local = var_types.clone();
                self.infer_block_ty(b, &mut local)
            }
            ExprKind::Await(inner) => self.infer_expr_ty(inner, var_types),
            _ => named_ty("Any"),
        }
    }

    pub(super) fn infer_enum_ctor_ty(
        &self,
        ename: &str,
        ptys: &[TypeExpr],
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> TypeExpr {
        if let Some(ge) = self.generic_enums.get(ename) {
            let mut subst = BTreeMap::new();
            for (pty, a) in ptys.iter().zip(args.iter()) {
                let aty = self.infer_expr_ty(&a.value, var_types);
                self.unify_type_params(pty, &aty, &ge.type_params, &mut subst);
            }
            let targs: Vec<TypeExpr> = ge
                .type_params
                .iter()
                .map(|tp| subst.get(tp).cloned().unwrap_or_else(|| named_ty("Any")))
                .collect();
            return generic_ty(ename, targs);
        }
        named_ty(ename)
    }

    pub(super) fn infer_block_ty(&self, blk: &Block, var_types: &mut BTreeMap<String, TypeExpr>) -> TypeExpr {
        for s in &blk.stmts {
            match s {
                Stmt::Let { name, ty, value, .. } => {
                    let t = ty
                        .clone()
                        .unwrap_or_else(|| self.infer_expr_ty(value, var_types));
                    var_types.insert(name.clone(), t);
                }
                Stmt::LetTuple { names, ty, value, .. } => {
                    let t = ty
                        .clone()
                        .unwrap_or_else(|| self.infer_expr_ty(value, var_types));
                    if let TypeExpr::Tuple(es, _) = self.resolve_alias(&t) {
                        for (i, n) in names.iter().enumerate() {
                            if n != "_" {
                                let et = es.get(i).cloned().unwrap_or_else(|| named_ty("Any"));
                                var_types.insert(n.clone(), et);
                            }
                        }
                    }
                }
                Stmt::LetRecord { ty, fields, value, .. } => {
                    for (fname, bname, fspan) in fields {
                        if bname != "_" {
                            let fexpr = Expr {
                                kind: ExprKind::Field {
                                    target: Box::new(value.clone()),
                                    field: fname.clone(),
                                },
                                span: *fspan,
                                id: Default::default(),
                            };
                            let mut tmp_vars = var_types.clone();
                            tmp_vars.insert("__rec_tmp".into(), ty.clone());
                            let fty = self.infer_expr_ty(&fexpr, &tmp_vars);
                            var_types.insert(bname.clone(), fty);
                        }
                    }
                }
                _ => {}
            }
        }
        blk.tail
            .as_deref()
            .map(|t| self.infer_expr_ty(t, var_types))
            .unwrap_or_else(|| named_ty("Any"))
    }

    pub(super) fn resolve_variant_payload_tys(&self, scrutinee_base: &TypeExpr, variant_name: &str) -> Vec<TypeExpr> {
        let short = variant_name.rsplit('.').next().unwrap_or(variant_name);
        if let TypeExpr::Named { name: tn, args, .. } = scrutinee_base {
            if short == "Some" && tn == "Option" {
                return if !args.is_empty() { vec![args[0].clone()] } else { vec![named_ty("Any")] };
            }
            if short == "Ok" && tn == "Result" {
                return if !args.is_empty() { vec![args[0].clone()] } else { vec![named_ty("Any")] };
            }
            if short == "Err" && tn == "Result" {
                return if args.len() >= 2 { vec![args[1].clone()] } else { vec![named_ty("Any")] };
            }
            let tn_short = tn.rsplit('.').next().unwrap_or(tn.as_str());
            if let Some((ename, ptys)) = self
                .enum_variants
                .get(&format!("{}.{}", tn, short))
                .or_else(|| self.enum_variants.get(&format!("{}.{}", tn_short, short)))
            {
                if let Some(ge) = self.generic_enums.get(ename) {
                    if !args.is_empty() {
                        let mut subst = BTreeMap::new();
                        for (tp, ta) in ge.type_params.iter().zip(args.iter()) {
                            subst.insert(tp.clone(), ta.clone());
                        }
                        return ptys.iter().map(|t| subst_type(t, &subst)).collect();
                    }
                }
                return ptys.clone();
            }
        }
        if let Some((ename, ptys)) = self
            .enum_variants
            .get(variant_name)
            .or_else(|| self.enum_variants.get(short))
        {
            if let Some(ge) = self.generic_enums.get(ename) {
                if let TypeExpr::Named { args, .. } = scrutinee_base {
                    if !args.is_empty() {
                        let mut subst = BTreeMap::new();
                        for (tp, ta) in ge.type_params.iter().zip(args.iter()) {
                            subst.insert(tp.clone(), ta.clone());
                        }
                        return ptys.iter().map(|t| subst_type(t, &subst)).collect();
                    }
                }
            }
            return ptys.clone();
        }
        if matches!(short, "Some" | "Ok" | "Err") {
            return vec![named_ty("Any")];
        }
        Vec::new()
    }

    #[inline(never)]
    pub(super) fn infer_combinator_cb_ret_ty(
        &self,
        cb_expr: &Expr,
        param_tys: &[TypeExpr],
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> TypeExpr {
        if let ExprKind::Lambda { params, ret_ty, body, .. } = &cb_expr.kind {
            if let Some(rt) = ret_ty {
                return rt.clone();
            }
            let mut inner = var_types.clone();
            for (p, pty) in params.iter().zip(param_tys.iter()) {
                let eff = p
                    .ty
                    .as_ref()
                    .filter(|t| t.display_name() != "Any")
                    .cloned()
                    .unwrap_or_else(|| pty.clone());
                if p.name != "_" {
                    inner.insert(p.name.clone(), eff);
                }
            }
            return self.infer_expr_ty(body, &inner);
        }
        if let TypeExpr::Fn { ret: Some(r), .. } = self.resolve_alias(&self.infer_expr_ty(cb_expr, var_types)) {
            return *r;
        }
        if let ExprKind::Ident(fname) = &cb_expr.kind {
            if let Some(sig) = self.fn_sigs.get(fname) {
                if let Some(rt) = &sig.ret_ty {
                    return rt.clone();
                }
            }
        }
        named_ty("Any")
    }

    pub(super) fn bind_pattern_vars(&self, scrutinee_ty: &TypeExpr, pat: &Pattern, vars: &mut BTreeMap<String, TypeExpr>) {
        let base = self.resolve_alias(scrutinee_ty);
        match pat {
            Pattern::Ident(name, _) if name != "_" => {
                vars.insert(name.clone(), scrutinee_ty.clone());
            }
            Pattern::Tuple(pats, _) => {
                if let TypeExpr::Tuple(elems, _) = &base {
                    for (i, sp) in pats.iter().enumerate() {
                        let ety = elems.get(i).cloned().unwrap_or_else(|| named_ty("Any"));
                        self.bind_pattern_vars(&ety, sp, vars);
                    }
                } else {
                    for sp in pats {
                        self.bind_pattern_vars(&named_ty("Any"), sp, vars);
                    }
                }
            }
            Pattern::Variant { name, binding: Some(bn), .. } if bn != "_" => {
                let ptys = self.resolve_variant_payload_tys(&base, name);
                let bty = ptys.into_iter().next().unwrap_or_else(|| named_ty("Any"));
                vars.insert(bn.clone(), bty);
            }
            Pattern::VariantMulti { name, patterns, .. } => {
                let ptys = self.resolve_variant_payload_tys(&base, name);
                for (i, sp) in patterns.iter().enumerate() {
                    let pty = ptys.get(i).cloned().unwrap_or_else(|| named_ty("Any"));
                    self.bind_pattern_vars(&pty, sp, vars);
                }
            }
            Pattern::Record { name, fields, .. } => {
                let (rname, rargs) = match &base {
                    TypeExpr::Named { name: sn, args, .. } => (sn.as_str(), args.as_slice()),
                    _ => (name.as_str(), &[][..]),
                };
                if let Some(ed) = self
                    .enums
                    .get(rname)
                    .or_else(|| self.generic_enums.get(rname))
                {
                    let short = name.rsplit('.').next().unwrap_or(name);
                    if let Some(vd) = ed.variants.iter().find(|v| v.name == short) {
                        let mut tsubst = BTreeMap::new();
                        for (tp, ta) in ed.type_params.iter().zip(rargs.iter()) {
                            tsubst.insert(tp.clone(), ta.clone());
                        }
                        for (fname, fpat) in fields {
                            let fty = vd
                                .fields
                                .iter()
                                .find(|f| &f.name == fname)
                                .map(|fd| subst_type(&fd.ty, &tsubst))
                                .unwrap_or_else(|| named_ty("Any"));
                            self.bind_pattern_vars(&fty, fpat, vars);
                        }
                        return;
                    }
                }
                let rec = self
                    .records
                    .get(rname)
                    .or_else(|| self.generic_records.get(rname))
                    .or_else(|| {
                        let short = name.rsplit('.').next().unwrap_or(name);
                        self.records.get(short).or_else(|| self.generic_records.get(short))
                    });
                let mut tsubst = BTreeMap::new();
                if let Some(rd) = rec {
                    for (tp, ta) in rd.type_params.iter().zip(rargs.iter()) {
                        tsubst.insert(tp.clone(), ta.clone());
                    }
                }
                for (fname, fpat) in fields {
                    let fty = rec
                        .and_then(|rd| rd.fields.iter().find(|f| &f.name == fname))
                        .map(|fd| subst_type(&fd.ty, &tsubst))
                        .unwrap_or_else(|| named_ty("Any"));
                    self.bind_pattern_vars(&fty, fpat, vars);
                }
            }
            Pattern::Bind { name, pat, .. } => {
                if name != "_" {
                    vars.insert(name.clone(), scrutinee_ty.clone());
                }
                self.bind_pattern_vars(scrutinee_ty, pat, vars);
            }
            _ => {}
        }
    }

    pub(super) fn bind_arm_vars(&self, scrutinee_ty: &TypeExpr, arm: &MatchArm, vars: &mut BTreeMap<String, TypeExpr>) {
        for p in &arm.patterns {
            self.bind_pattern_vars(scrutinee_ty, p, vars);
        }
    }


    #[inline(never)]
    fn infer_call_expr_ty(
        &self,
        expr: &Expr,
        callee: &Expr,
        args: &[CallArg],
        expected: Option<&TypeExpr>,
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> TypeExpr {
        let is_synthetic_callee = matches!(
            &callee.kind,
            ExprKind::Ident(n) if n.starts_with("__") || n == "refine_cast"
        );
        if !is_synthetic_callee && expr.id.is_valid() {
            if let Some(mc) = self.hir.method_calls.get(&expr.id).cloned() {
                let inst_ret = self.instantiate_hir_ty(&mc.ret_ty);
                if !Self::ty_contains_any(&inst_ret) {
                    return inst_ret;
                }
            }
            if let Some(gc) = self.hir.generic_calls.get(&expr.id).cloned() {
                let inst_ret = self.instantiate_hir_ty(&gc.ret_ty);
                if !Self::ty_contains_any(&inst_ret) {
                    return inst_ret;
                }
            }
        }
        match &callee.kind {
                ExprKind::Ident(fname) => {
                    if fname == "__opt_chain_wrap" && args.len() == 1 {
                        let ity = self.infer_expr_ty(&args[0].value, var_types);
                        let should_wrap = if expr.id.is_valid()
                            && let Some(&flag) = self.hir.opt_chain_wraps.get(&expr.id)
                        {
                            flag
                        } else {
                            !matches!(self.resolve_alias(&ity), TypeExpr::Named { ref name, .. } if name == "Option")
                        };
                        return if should_wrap {
                            generic_ty("Option", vec![ity])
                        } else {
                            ity
                        };
                    }
                    if fname.starts_with('.') {
                        if let Some((en, vn)) = self.resolve_dot_variant(expr.id, fname, expected) {
                            if en == "Option" && vn == "Some" && args.len() == 1 {
                                return generic_ty("Option", vec![self.infer_expr_ty(&args[0].value, var_types)]);
                            }
                            if en == "Result" && vn == "Ok" && args.len() == 1 {
                                return generic_ty(
                                    "Result",
                                    vec![self.infer_expr_ty(&args[0].value, var_types), named_ty("Any")],
                                );
                            }
                            if en == "Result" && vn == "Err" && args.len() == 1 {
                                return generic_ty(
                                    "Result",
                                    vec![named_ty("Any"), self.infer_expr_ty(&args[0].value, var_types)],
                                );
                            }
                            if let Some((_, ptys)) = self.enum_variants.get(&format!("{}.{}", en, vn)) {
                                return self.infer_enum_ctor_ty(&en, ptys, args, var_types);
                            }
                            return named_ty(&en);
                        }
                        return named_ty("Any");
                    }
                    if fname == "__cell_get" && args.len() == 1 {
                        if let TypeExpr::Named { name, args: ca, .. } =
                            self.resolve_alias(&self.infer_expr_ty(&args[0].value, var_types))
                        {
                            if name == "Cell" && !ca.is_empty() {
                                return ca[0].clone();
                            }
                        }
                    }
                    if fname == "__make_closure" {
                        if let Some(a0) = args.first() {
                            if let ExprKind::Str(csym) = &a0.value.kind {
                                if let Some(sig) = self.fn_sigs.get(csym) {
                                    let ps: Vec<TypeExpr> =
                                        sig.params.iter().skip(1).map(|p| p.ty.clone()).collect();
                                    return TypeExpr::Fn {
                                        params: ps,
                                        ret: sig.ret_ty.clone().map(Box::new),
                                        effects: Vec::new(),
                                        contract: None,
                                        span: expr.span,
                                    };
                                }
                            }
                        }
                    }
                    if fname == "__call_closure" {
                        if let Some(a0) = args.first() {
                            if let TypeExpr::Fn { ret, .. } =
                                self.resolve_alias(&self.infer_expr_ty(&a0.value, var_types))
                            {
                                return ret.map(|r| *r).unwrap_or_else(|| named_ty("Any"));
                            }
                        }
                    }
                    if fname == "__box_dyn" {
                        if let Some(a1) = args.get(1) {
                            if let ExprKind::Str(vsym) = &a1.value.kind {
                                for ((iface, _), sym) in &self.vtable_syms {
                                    if sym == vsym {
                                        return TypeExpr::Dyn {
                                            interface: iface.clone(),
                                            args: vec![],
                                            span: expr.span,
                                        };
                                    }
                                }
                            }
                        }
                    }
                    if let Some(vty) = var_types.get(fname) {
                        if let TypeExpr::Fn { ret, .. } = self.resolve_alias(vty) {
                            return ret.map(|r| *r).unwrap_or_else(|| named_ty("Any"));
                        }
                        if let Some(ret_t) = self.infer_callable_obj_ret_ty(vty, callee, args, var_types) {
                            return ret_t;
                        }
                    }
                    if fname == "Ok"
                        && args.len() == 1
                        && !self.fn_overloads.contains_key(fname)
                        && !self.fn_sigs.contains_key(fname)
                    {
                        return generic_ty(
                            "Result",
                            vec![self.infer_expr_ty(&args[0].value, var_types), named_ty("Any")],
                        );
                    }
                    if fname == "Err"
                        && args.len() == 1
                        && !self.fn_overloads.contains_key(fname)
                        && !self.fn_sigs.contains_key(fname)
                    {
                        return generic_ty(
                            "Result",
                            vec![named_ty("Any"), self.infer_expr_ty(&args[0].value, var_types)],
                        );
                    }
                    if fname == "Some"
                        && args.len() == 1
                        && !self.fn_overloads.contains_key(fname)
                        && !self.fn_sigs.contains_key(fname)
                    {
                        return generic_ty("Option", vec![self.infer_expr_ty(&args[0].value, var_types)]);
                    }
                    if fname == "push" && args.len() == 2 {
                        let lt = self.infer_expr_ty(&args[0].value, var_types);
                        if matches!(&lt, TypeExpr::Named { name, args: la, .. } if name == "List" && la.first().is_some_and(|x| x.display_name() != "Any")) {
                            return lt;
                        }
                        return generic_ty("List", vec![self.infer_expr_ty(&args[1].value, var_types)]);
                    }
                    if fname == "list_filled" && args.len() == 2 {
                        return generic_ty("List", vec![self.infer_expr_ty(&args[1].value, var_types)]);
                    }
                    if (fname == "list_pop_shrink" || fname == "list_clear") && args.len() == 1 {
                        return self.infer_expr_ty(&args[0].value, var_types);
                    }
                    if fname == "list_slice" && args.len() == 3 {
                        return self.infer_expr_ty(&args[0].value, var_types);
                    }
                    if fname == "list_extend" && args.len() == 2 {
                        let lt = self.infer_expr_ty(&args[0].value, var_types);
                        if matches!(&lt, TypeExpr::Named { name, args: la, .. } if name == "List" && la.first().is_some_and(|x| x.display_name() != "Any")) {
                            return lt;
                        }
                        return self.infer_expr_ty(&args[1].value, var_types);
                    }
                    if matches!(
                        fname.as_str(),
                        "__print_int"
                            | "__print_float"
                            | "__print_bool"
                            | "__print_text"
                            | "__print_int_part"
                            | "__print_float_part"
                            | "__print_bool_part"
                            | "__print_text_part"
                    ) || (fname == "print"
                        && !self.has_visible_fn_overload("print", callee.span)
                        && !self.extern_fns.contains_key("print")
                        && !var_types.contains_key("print"))
                    {
                        return named_ty("Unit");
                    }
                    if let Some(resolved) = self.resolve_hir_fn_target(
                        expr.id,
                        fname,
                        &[],
                        args,
                        var_types,
                        callee.span,
                    ) {
                        if let Some(rt) =
                            self.infer_resolved_fn_ret_ty(&resolved, &[], None, args, var_types, None)
                        {
                            return rt;
                        }
                    }
                    if let Some(rt) =
                        self.infer_resolved_fn_ret_ty(fname, &[], None, args, var_types, None)
                    {
                        return rt;
                    }
                    if let Some((ename, ptys)) = self.enum_variants.get(fname) {
                        return self.infer_enum_ctor_ty(ename, ptys, args, var_types);
                    }
                    if let Some(ef) = self.extern_fns.get(fname) {
                        return ef.ret_ty.clone().unwrap_or_else(|| named_ty("Any"));
                    }
                    if !var_types.contains_key(fname) && self.is_known_type(fname) {
                        if let Some(mname) = self.resolve_hir_method_target(
                            expr.id, fname, "new", false, &[], args, var_types,
                        ) {
                            if let Some(rt) = self.infer_resolved_fn_ret_ty(
                                &mname,
                                &[],
                                None,
                                args,
                                var_types,
                                Some(named_ty(fname)),
                            ) {
                                return rt;
                            }
                        }
                    }
                    if (fname == "ptr_of" || fname == "mut_ptr_of") && args.len() == 1 {
                        let raw_inner = self.infer_expr_ty(&args[0].value, var_types);
                        let inner = match self.resolve_alias(&raw_inner) {
                            TypeExpr::Array { elem, .. } => *elem,
                            _ => raw_inner,
                        };
                        let pname = if fname == "mut_ptr_of" { "MutPtr" } else { "Ptr" };
                        return generic_ty(pname, vec![inner]);
                    }
                    if (fname == "ptr_add" || fname == "__ptr_add") && !args.is_empty() {
                        return self.infer_expr_ty(&args[0].value, var_types);
                    }
                    if (fname == "ptr_read" || fname == "volatile_read") && args.len() == 1 {
                        if let TypeExpr::Named { name, args: pa, .. } =
                            self.resolve_alias(&self.infer_expr_ty(&args[0].value, var_types))
                        {
                            if (name == "Ptr" || name == "MutPtr") && !pa.is_empty() {
                                return pa[0].clone();
                            }
                        }
                        return named_ty("Any");
                    }
                    if fname == "mutex_new" || fname == "__mutex_new" {
                        return generic_ty(
                            "Mutex",
                            vec![args
                                .first()
                                .map(|a| self.infer_expr_ty(&a.value, var_types))
                                .unwrap_or_else(|| named_ty("Any"))],
                        );
                    }
                    if fname == "weak_new" {
                        return generic_ty(
                            "Weak",
                            vec![args
                                .first()
                                .map(|a| self.infer_expr_ty(&a.value, var_types))
                                .unwrap_or_else(|| named_ty("Any"))],
                        );
                    }
                    if fname == "weak_upgrade" && args.len() == 1 {
                        if let TypeExpr::Named { name, args: wa, .. } =
                            self.resolve_alias(&self.infer_expr_ty(&args[0].value, var_types))
                        {
                            if name == "Weak" && !wa.is_empty() {
                                return generic_ty("Option", vec![wa[0].clone()]);
                            }
                        }
                        return generic_ty("Option", vec![named_ty("Any")]);
                    }
                    if fname == "rc_freeze_immortal" && args.len() == 1 {
                        return self.infer_expr_ty(&args[0].value, var_types);
                    }
                    if fname == "async_task" && args.len() == 1 {
                        return generic_ty(
                            "Future",
                            vec![self.infer_expr_ty(&args[0].value, var_types)],
                        );
                    }
                    if fname == "future_result" && args.len() == 1 {
                        if let TypeExpr::Named { name, args: fa, .. } =
                            self.resolve_alias(&self.infer_expr_ty(&args[0].value, var_types))
                        {
                            if name == "Future" && !fa.is_empty() {
                                return fa[0].clone();
                            }
                        }
                        return named_ty("Any");
                    }
                    if fname == "c_fn_ptr" && args.len() == 1 {
                        return generic_ty("Ptr", vec![named_ty("CVoid")]);
                    }
                    if fname == "mutex_get" && args.len() == 1 {
                        if let TypeExpr::Named { name, args: ma, .. } =
                            self.resolve_alias(&self.infer_expr_ty(&args[0].value, var_types))
                        {
                            if name == "Mutex" && !ma.is_empty() {
                                return ma[0].clone();
                            }
                        }
                        return named_ty("Any");
                    }
                    if (fname == "chan_recv" || fname == "chan_try_recv") && args.len() == 1 {
                        if let TypeExpr::Named { name, args: ca, .. } =
                            self.resolve_alias(&self.infer_expr_ty(&args[0].value, var_types))
                        {
                            if name == "Channel" && !ca.is_empty() {
                                return generic_ty("Option", vec![ca[0].clone()]);
                            }
                        }
                        return generic_ty("Option", vec![named_ty("Any")]);
                    }
                    if matches!(
                        fname.as_str(),
                        "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "saturating_add"
                        | "saturating_sub" | "saturating_mul"
                    ) && args.len() == 2
                    {
                        let a0_ty = self.infer_expr_ty(&args[0].value, var_types);
                        if a0_ty.display_name() != "Any" {
                            return a0_ty;
                        }
                        return named_ty("Int");
                    }
                    if let Some(spec) = crate::common::lookup_core_syscall(fname) {
                        return if spec.ret_ty == "CStr" {
                            generic_ty("Ptr", vec![named_ty("UInt8")])
                        } else {
                            crate::common::parse_syscall_ret_ty(spec.ret_ty)
                        };
                    }
                    if let Some(decl) = taut_syntax::lookup_builtin_decl(fname) {
                        if !matches!(decl.ret_type, "Any" | "AnyInt") {
                            return crate::common::parse_syscall_ret_ty(decl.ret_type);
                        }
                    }
                    named_ty("Int")
                }
                ExprKind::GenericInst { expr: inner, type_args } => {
                    if let ExprKind::Ident(fname) = &inner.kind {
                        if (fname == "chan_new" || fname == "chan_bounded") && type_args.len() == 1 {
                            return generic_ty("Channel", vec![type_args[0].clone()]);
                        }
                        if fname == "refine_cast" && type_args.len() == 1 && args.len() == 1 {
                            let dst_ty = &type_args[0];
                            let src_ty = self.infer_expr_ty(&args[0].value, var_types);
                            if self.is_refinement_cast_infallible(&src_ty, dst_ty, expr.id) {
                                return dst_ty.clone();
                            }
                            return generic_ty("Result", vec![dst_ty.clone(), named_ty("Text")]);
                        }
                        if let Some(resolved) = self.resolve_hir_fn_target(
                            expr.id,
                            fname,
                            type_args,
                            args,
                            var_types,
                            inner.span,
                        ) {
                            if let Some(rt) = self.infer_resolved_fn_ret_ty(
                                &resolved, type_args, None, args, var_types, None,
                            ) {
                                return rt;
                            }
                        } else if let Some(rt) = self.infer_resolved_fn_ret_ty(
                            fname, type_args, None, args, var_types, None,
                        ) {
                            return rt;
                        } else if !var_types.contains_key(fname) && self.is_known_type(fname) {
                            if let Some(mname) = self.resolve_hir_method_target(
                                expr.id, fname, "new", false, type_args, args, var_types,
                            ) {
                                if let Some(rt) = self.infer_resolved_fn_ret_ty(
                                    &mname,
                                    type_args,
                                    None,
                                    args,
                                    var_types,
                                    Some(generic_ty(fname, type_args.clone())),
                                ) {
                                    return rt;
                                }
                            }
                        }
                    } else if let ExprKind::Field { target, field } = &inner.kind {
                        if let ExprKind::Ident(tname) = &target.kind
                            && let Some(rt) = self.infer_assoc_call_ret_ty(
                                expr.id, tname, field, type_args, args, expected, var_types,
                            )
                        {
                            return rt;
                        }
                        let rty = self.infer_expr_ty(target, var_types);
                        let rbase = self.resolve_alias(&rty);
                        if let TypeExpr::Named { name, args: rargs, .. } = &rbase {
                            let lookup_name = self.resolve_method_lookup_name(&rty, name, field);
                            if let Some(mname) = self.resolve_hir_method_target(
                                expr.id,
                                &lookup_name,
                                field,
                                true,
                                type_args,
                                args,
                                var_types,
                            ) {
                                let mut explicit_targs = rargs.clone();
                                explicit_targs.extend(type_args.iter().cloned());
                                if let Some(rt) = self.infer_resolved_fn_ret_ty(
                                    &mname,
                                    &explicit_targs,
                                    Some(target),
                                    args,
                                    var_types,
                                    None,
                                ) {
                                    return rt;
                                }
                            }
                        }
                    }
                    named_ty("Any")
                }
                ExprKind::Field { target, field } => {
                    if let ExprKind::GenericInst { expr: inner, type_args } = &target.kind
                        && let ExprKind::Ident(tname) = &inner.kind
                        && let Some(rt) = self.infer_assoc_call_ret_ty(
                            expr.id, tname, field, type_args, args, expected, var_types,
                        )
                    {
                        return rt;
                    }
                    if field == "parse" {
                        if let ExprKind::Ident(rname) = &target.kind {
                            if self.records.contains_key(rname)
                                && !self.has_concrete_method(rname, "parse")
                            {
                                return generic_ty("Result", vec![named_ty(rname), named_ty("Int")]);
                            }
                        }
                    }
                    if let ExprKind::Ident(ename) = &target.kind {
                        if let Some((en, ptys)) = self.enum_variants.get(&format!("{}.{}", ename, field)) {
                            return self.infer_enum_ctor_ty(en, ptys, args, var_types);
                        }
                        if let Some(rt) = self.infer_assoc_call_ret_ty(
                            expr.id, ename, field, &[], args, expected, var_types,
                        ) {
                            return rt;
                        }
                    }
                    let rty = self.infer_expr_ty(target, var_types);
                    let rbase = self.resolve_alias(&rty);
                    if field == "raw" && args.is_empty() {
                        if let Some(orig) = self.distinct_type_name(&rty)
                            && !self.has_concrete_method(&orig, "raw")
                        {
                            return rbase;
                        }
                    }
                    match &rbase {
                        TypeExpr::Dyn { interface, .. } => {
                            if let Some(layout) = self.dyn_interfaces.get(interface) {
                                if let Some(dm) = layout.methods.iter().find(|m| m.name == *field) {
                                    return dm.ret_ty.clone().unwrap_or_else(|| named_ty("Any"));
                                }
                            }
                        }
                        TypeExpr::Named { name, args: rargs, .. } => {
                            let lookup_name = self.resolve_method_lookup_name(&rty, name, field);
                            if let Some(mname) = self.resolve_hir_method_target(
                                expr.id,
                                &lookup_name,
                                field,
                                true,
                                &[],
                                args,
                                var_types,
                            ) {
                                if let Some(rt) = self.infer_resolved_fn_ret_ty(
                                    &mname,
                                    rargs,
                                    Some(target),
                                    args,
                                    var_types,
                                    None,
                                ) {
                                    return rt;
                                }
                            }
                        }
                        _ => {}
                    }
                    if field == "into" && args.is_empty() {
                        if let Some(exp) = expected {
                            if exp.display_name() != "Any" && self.lookup_from_impl_fn(exp, &rty).is_some() {
                                return exp.clone();
                            }
                        } else if let Some((dst, _)) = self.unique_from_impl_target(&rty) {
                            return dst;
                        }
                    }
                    if (field == "display" || field == "to_s")
                        && args.is_empty()
                        && matches!(
                            self.resolve_alias(&self.infer_expr_ty(target, var_types)),
                            TypeExpr::Named { ref name, .. }
                                if matches!(
                                    name.as_str(),
                                    "Text" | "Int" | "Int8" | "Int16" | "Int32" | "Int64" | "ISize"
                                    | "UInt8" | "UInt16" | "UInt32" | "UInt64" | "USize" | "Byte"
                                    | "Float" | "Float64" | "Float32" | "Float16" | "BFloat16" | "Bool"
                                    | "Ptr" | "MutPtr" | "CStr"
                                )
                        )
                    {
                        return named_ty("Text");
                    }
                    let resolved_recv = self.resolve_alias(&self.infer_expr_ty(target, var_types));
                    if let TypeExpr::Array { .. } = &resolved_recv {
                        match (field.as_str(), args.len()) {
                            ("len", 0) => return named_ty("Int"),
                            ("is_empty", 0) => return named_ty("Bool"),
                            _ => {}
                        }
                    }
                    if let TypeExpr::Named { name: rname, args: rargs, .. } = resolved_recv {
                        match (rname.as_str(), field.as_str(), args.len()) {
                            ("List", "len", 0) => return named_ty("Int"),
                            ("List", "is_empty", 0) => return named_ty("Bool"),
                            ("List", "pop", 0) => {
                                let elem = rargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
                                return generic_ty("Option", vec![elem]);
                            }
                            ("List", "map", 1) => {
                                let elem = rargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
                                let out_elem = self.infer_combinator_cb_ret_ty(&args[0].value, &[elem], var_types);
                                return generic_ty("List", vec![out_elem]);
                            }
                            ("List", "filter", 1) => {
                                let elem = rargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
                                return generic_ty("List", vec![elem]);
                            }
                            ("List", "fold", 2) => {
                                let acc_ty = self.infer_expr_ty(&args[0].value, var_types);
                                if acc_ty.display_name() != "Any" {
                                    return acc_ty;
                                }
                                let elem = rargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
                                return self.infer_combinator_cb_ret_ty(&args[1].value, &[acc_ty, elem], var_types);
                            }
                            ("List", "any" | "all", 1) => return named_ty("Bool"),
                            ("Option", "is_some" | "is_none", 0) => return named_ty("Bool"),
                            ("Option", "unwrap", 0) | ("Option", "expect", 1) => {
                                return rargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
                            }
                            ("Option", "unwrap_or", 1) => {
                                let inner = rargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
                                if inner.display_name() != "Any" {
                                    return inner;
                                }
                                return self.infer_expr_ty(&args[0].value, var_types);
                            }
                            ("Option", "unwrap_or_else", 1) => {
                                let inner = rargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
                                if inner.display_name() != "Any" {
                                    return inner;
                                }
                                return self.infer_combinator_cb_ret_ty(&args[0].value, &[], var_types);
                            }
                            ("Option", "map", 1) => {
                                let inner = rargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
                                let out = self.infer_combinator_cb_ret_ty(&args[0].value, &[inner], var_types);
                                return generic_ty("Option", vec![out]);
                            }
                            ("Option", "and_then", 1) => {
                                let inner = rargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
                                return self.infer_combinator_cb_ret_ty(&args[0].value, &[inner], var_types);
                            }
                            ("Option", "filter", 1) => {
                                let inner = rargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
                                return generic_ty("Option", vec![inner]);
                            }
                            ("Option", "or_else", 1) => {
                                let inner = rargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
                                if inner.display_name() != "Any" {
                                    return generic_ty("Option", vec![inner]);
                                }
                                return self.infer_combinator_cb_ret_ty(&args[0].value, &[], var_types);
                            }
                            ("Option", "ok_or", 1) => {
                                let inner = rargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
                                let err_ty = self.infer_expr_ty(&args[0].value, var_types);
                                return generic_ty("Result", vec![inner, err_ty]);
                            }
                            ("Result", "is_ok" | "is_err", 0) => return named_ty("Bool"),
                            ("Result", "unwrap", 0) | ("Result", "expect", 1) => {
                                return rargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
                            }
                            ("Result", "unwrap_or", 1) => {
                                let inner = rargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
                                if inner.display_name() != "Any" {
                                    return inner;
                                }
                                return self.infer_expr_ty(&args[0].value, var_types);
                            }
                            ("Result", "unwrap_or_else", 1) => {
                                let inner = rargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
                                if inner.display_name() != "Any" {
                                    return inner;
                                }
                                let err_ty = rargs.get(1).cloned().unwrap_or_else(|| named_ty("Any"));
                                return self.infer_combinator_cb_ret_ty(&args[0].value, &[err_ty], var_types);
                            }
                            ("Result", "map", 1) => {
                                let ok_ty = rargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
                                let err_ty = rargs.get(1).cloned().unwrap_or_else(|| named_ty("Any"));
                                let out_ok = self.infer_combinator_cb_ret_ty(&args[0].value, &[ok_ty], var_types);
                                return generic_ty("Result", vec![out_ok, err_ty]);
                            }
                            ("Result", "map_err", 1) => {
                                let ok_ty = rargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
                                let err_ty = rargs.get(1).cloned().unwrap_or_else(|| named_ty("Any"));
                                let out_err = self.infer_combinator_cb_ret_ty(&args[0].value, &[err_ty], var_types);
                                return generic_ty("Result", vec![ok_ty, out_err]);
                            }
                            ("Result", "and_then", 1) => {
                                let ok_ty = rargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
                                return self.infer_combinator_cb_ret_ty(&args[0].value, &[ok_ty], var_types);
                            }
                            ("Result", "or_else", 1) => {
                                let err_ty = rargs.get(1).cloned().unwrap_or_else(|| named_ty("Any"));
                                return self.infer_combinator_cb_ret_ty(&args[0].value, &[err_ty], var_types);
                            }
                            ("Result", "ok", 0) => {
                                let ok_ty = rargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
                                return generic_ty("Option", vec![ok_ty]);
                            }
                            ("Result", "err", 0) => {
                                let err_ty = rargs.get(1).cloned().unwrap_or_else(|| named_ty("Any"));
                                return generic_ty("Option", vec![err_ty]);
                            }
                            ("List", "as_ptr", 0) => return generic_ty("Ptr", vec![named_ty("UInt8")]),
                            ("Bytes", "len", 0) => return named_ty("Int"),
                            ("Bytes", "is_empty", 0) => return named_ty("Bool"),
                            ("Bytes", "as_ptr", 0) => return generic_ty("Ptr", vec![named_ty("UInt8")]),
                            ("Bytes", "get", 1) => return named_ty("UInt8"),
                            ("Bytes", "to_text", 0) | ("Bytes", "slice_to_text", 2) => return named_ty("Text"),
                            ("Bytes", "eq_range", 4) | ("Bytes", "eq_text_range", 3) => return named_ty("Bool"),
                            ("Bytes", "read_u16_le" | "read_u16_be", 1) => return named_ty("UInt16"),
                            ("Bytes", "read_u32_le" | "read_u32_be", 1) => return named_ty("UInt32"),
                            ("Bytes", "read_u64_le" | "read_u64_be", 1) => return named_ty("UInt64"),
                            ("Text", "len", 0) => return named_ty("Int"),
                            ("Text", "is_empty", 0) => return named_ty("Bool"),
                            ("Text", "byte_at", 1) => return named_ty("Int"),
                            ("Text", "to_bytes", 0) => return named_ty("Bytes"),
                            ("Text", "as_cstr_ptr", 0) => return generic_ty("Ptr", vec![named_ty("UInt8")]),
                            ("Bool", "to_text", 0) => return named_ty("Text"),
                            (
                                "Int" | "Int64" | "Int32" | "Int16" | "Int8" | "ISize"
                                | "UInt64" | "UInt32" | "UInt16" | "UInt8" | "USize" | "Byte",
                                "to_text",
                                0,
                            ) => return named_ty("Text"),
                            (
                                "Int" | "Int64" | "Int32" | "Int16" | "Int8" | "ISize"
                                | "UInt64" | "UInt32" | "UInt16" | "UInt8" | "USize" | "Byte",
                                "clz" | "ctz" | "popcnt",
                                0,
                            ) => return named_ty("Int"),
                            ("UInt16" | "Int16", "bswap", 0) => return named_ty("UInt16"),
                            ("UInt32" | "Int32", "bswap", 0) => return named_ty("UInt32"),
                            (
                                "Int" | "Int64" | "Int8" | "ISize" | "UInt64" | "UInt8" | "USize" | "Byte",
                                "bswap",
                                0,
                            ) => return named_ty("UInt64"),
                            (
                                "Int" | "Int64" | "Int32" | "Int16" | "Int8" | "ISize"
                                | "UInt64" | "UInt32" | "UInt16" | "UInt8" | "USize" | "Byte",
                                "rotl" | "rotr",
                                1,
                            ) => return named_ty("UInt64"),
                            (
                                "Int" | "Int64" | "Int32" | "Int16" | "Int8" | "ISize"
                                | "UInt64" | "UInt32" | "UInt16" | "UInt8" | "USize" | "Byte",
                                "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "saturating_add"
                                | "saturating_sub" | "saturating_mul",
                                1,
                            ) => return named_ty(&rname),
                            ("Float" | "Float64", "to_text", 0) => return named_ty("Text"),
                            ("Float" | "Float64", "to_bits", 0) => return named_ty("Int"),
                            ("Float" | "Float64", "is_nan" | "is_finite", 0) => return named_ty("Bool"),
                            (
                                "Float" | "Float64",
                                "trunc_as_int" | "round_as_int" | "floor_as_int" | "ceil_as_int",
                                0,
                            ) => return generic_ty("Option", vec![named_ty("Int")]),
                            (
                                "Float" | "Float64",
                                "abs" | "sqrt" | "exp" | "ln" | "sin" | "cos" | "tanh",
                                0,
                            )
                            | ("Float" | "Float64", "pow", 1)
                            | ("Float" | "Float64", "fma", 2) => return named_ty("Float"),
                            ("Float32", "to_text", 0) => return named_ty("Text"),
                            ("Float32", "to_bits", 0) => return named_ty("Int"),
                            ("Float32", "is_nan" | "is_finite", 0) => return named_ty("Bool"),
                            (
                                "Float32",
                                "trunc_as_int" | "round_as_int" | "floor_as_int" | "ceil_as_int",
                                0,
                            ) => return generic_ty("Option", vec![named_ty("Int")]),
                            (
                                "Float32",
                                "abs" | "sqrt" | "rsqrt" | "exp" | "ln" | "sin" | "cos" | "tanh",
                                0,
                            )
                            | ("Float32", "pow", 1)
                            | ("Float32", "fma", 2) => return named_ty("Float32"),
                            ("Ptr" | "MutPtr", "is_null", 0) => return named_ty("Bool"),
                            ("Ptr" | "MutPtr", "add", 1) => return generic_ty(&rname, rargs.clone()),
                            ("Ptr" | "MutPtr", "read" | "read_volatile", 0) => {
                                return rargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
                            }
                            ("AtomicInt", "load", 1)
                            | ("AtomicInt", "fetch_add" | "fetch_sub" | "swap", 2) => {
                                return named_ty("Int");
                            }
                            ("AtomicInt", "cas", 3) => return named_ty("Bool"),
                            ("Mutex", "get", 0) => {
                                return rargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
                            }
                            ("Channel", "send" | "try_send", 1) => return named_ty("Bool"),
                            ("Channel", "recv" | "try_recv", 0) => {
                                let inner = rargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
                                return generic_ty("Option", vec![inner]);
                            }
                            ("Weak", "upgrade", 0) => {
                                let inner = rargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
                                return generic_ty("Option", vec![inner]);
                            }
                            ("Weak", "is_alive", 0) => return named_ty("Bool"),
                            _ => {}
                        }
                    }
                    let raw_fty = self.infer_expr_ty(callee, var_types);
                    if let TypeExpr::Fn { ret, .. } = self.resolve_alias(&raw_fty) {
                        return ret.map(|r| *r).unwrap_or_else(|| named_ty("Any"));
                    }
                    if let Some(ret_t) = self.infer_callable_obj_ret_ty(&raw_fty, callee, args, var_types) {
                        return ret_t;
                    }
                    named_ty("Any")
                }
                _ => {
                    let raw_cty = self.infer_expr_ty(callee, var_types);
                    if let TypeExpr::Fn { ret, .. } = self.resolve_alias(&raw_cty) {
                        ret.map(|r| *r).unwrap_or_else(|| named_ty("Any"))
                    } else if let Some(ret_t) = self.infer_callable_obj_ret_ty(&raw_cty, callee, args, var_types) {
                        ret_t
                    } else {
                        named_ty("Any")
                    }
                }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn infer_assoc_call_ret_ty(
        &self,
        expr_id: NodeId,
        tname: &str,
        field: &str,
        type_args: &[TypeExpr],
        args: &[CallArg],
        expected: Option<&TypeExpr>,
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> Option<TypeExpr> {
        if var_types.contains_key(tname) || !self.is_known_type(tname) {
            return None;
        }
        if let Some(mname) = self.resolve_hir_method_target(
            expr_id, tname, field, false, type_args, args, var_types,
        ) && let Some(rt) =
            self.infer_resolved_fn_ret_ty(&mname, type_args, None, args, var_types, None)
        {
            return Some(rt);
        }
        if args.len() == 1 {
            if tname == "Option" && field == "Some" {
                let inner = type_args
                    .first()
                    .cloned()
                    .unwrap_or_else(|| self.infer_expr_ty(&args[0].value, var_types));
                return Some(generic_ty("Option", vec![inner]));
            }
            if tname == "Result" && matches!(field, "Ok" | "Err") {
                let arg_ty = self.infer_expr_ty(&args[0].value, var_types);
                return Some(if field == "Ok" {
                    generic_ty("Result", vec![arg_ty, named_ty("Any")])
                } else {
                    generic_ty("Result", vec![named_ty("Any"), arg_ty])
                });
            }
        }
        if let Some(bt) =
            self.infer_builtin_assoc_ret(tname, field, type_args, args, expected, var_types)
        {
            return Some(bt);
        }
        if (field == "from" || field == "new")
            && args.len() == 1
            && self.type_aliases.get(tname).is_some_and(|ta| ta.is_distinct)
        {
            return Some(if type_args.is_empty() {
                named_ty(tname)
            } else {
                generic_ty(tname, type_args.to_vec())
            });
        }
        None
    }
}
