use super::*;

impl CheckerCtx {
    pub(super) fn types_compatible(&self, expected: &TypeExpr, actual: &TypeExpr) -> bool {
        let exp = self.resolve_base_type(expected);
        let act = self.resolve_base_type(actual);
        match (&exp, &act) {
            (TypeExpr::Named { name: en, .. }, _) if en == "Any" => true,
            (_, TypeExpr::Named { name: an, .. }) if an == "Any" => true,
            (TypeExpr::Named { name: en, .. }, TypeExpr::Tuple(as_, _))
                if en == "Unit" && as_.is_empty() =>
            {
                true
            }
            (TypeExpr::Tuple(es, _), TypeExpr::Named { name: an, .. })
                if es.is_empty() && an == "Unit" =>
            {
                true
            }
            (TypeExpr::Named { name: en, .. }, _) if en == "AnyInt" => self.is_int_ty(&act),
            (TypeExpr::Dyn { interface: ei, .. }, TypeExpr::Dyn { interface: ai, .. }) => ei == ai,
            (TypeExpr::Dyn { interface: ei, .. }, _) => self.type_implements(actual, ei),
            (
                TypeExpr::Array { elem: ee, len: el, .. },
                TypeExpr::Array { elem: ae, len: al, .. },
            ) => el == al && self.types_compatible(ee, ae),
            (
                TypeExpr::Named { name: en, args: ea, .. },
                TypeExpr::Named { name: an, args: aa, .. },
            ) => {
                if self.fn_state.cur_type_params.contains(en) || self.fn_state.cur_type_params.contains(an) {
                    return true;
                }
                if let (Some(ek), Some(ak)) = (self.scalar_kind_of_name(en), self.scalar_kind_of_name(an)) {
                    return ek == ak;
                }
                if let (Some(es), Some(as_)) = (SimdKind::from_type_expr(&exp), SimdKind::from_type_expr(&act)) {
                    return es == as_;
                }
                // C pointer interop: `MutPtr[T]` coerces to `Ptr[T]`; `CStr` <-> `Ptr[UInt8]`; `CVoid` ptr wildcard
                if en == "CStr" && (an == "Ptr" || an == "MutPtr") {
                    return true;
                }
                if (en == "Ptr" || en == "MutPtr") && an == "CStr" {
                    return true;
                }
                if en == "Ptr" && an == "MutPtr" {
                    if ea.is_empty() || aa.is_empty() {
                        return true;
                    }
                    if ea[0].display_name() == "CVoid" || aa[0].display_name() == "CVoid" {
                        return true;
                    }
                    return self.types_compatible(&ea[0], &aa[0]);
                }
                if (en == "Ptr" || en == "MutPtr") && en == an {
                    if ea.is_empty() || aa.is_empty() {
                        return true;
                    }
                    if ea[0].display_name() == "CVoid" || aa[0].display_name() == "CVoid" {
                        return true;
                    }
                    return self.types_compatible(&ea[0], &aa[0]);
                }
                if en != an {
                    return false;
                }
                if self.is_distinct_type_name(en) {
                    if ea.len() != aa.len() {
                        return false;
                    }
                    return ea
                        .iter()
                        .zip(aa.iter())
                        .all(|(x, y)| self.types_compatible(x, y));
                }
                if ea.is_empty() || aa.is_empty() {
                    return true;
                }
                if ea.len() != aa.len() {
                    return false;
                }
                ea.iter()
                    .zip(aa.iter())
                    .all(|(x, y)| self.types_compatible(x, y))
            }
            (TypeExpr::Tuple(es, _), TypeExpr::Tuple(as_, _)) => {
                es.len() == as_.len()
                    && es
                        .iter()
                        .zip(as_.iter())
                        .all(|(x, y)| self.types_compatible(x, y))
            }
            (
                TypeExpr::Fn { params: ep, ret: er, effects: ee, contract: ec, .. },
                TypeExpr::Fn { params: ap, ret: ar, effects: ae, contract: ac, .. },
            ) => {
                let inout_ok = (0..ep.len()).all(|i| {
                    let eio = ec.as_deref().and_then(|c| c.param_inout.get(i).copied()).unwrap_or(false);
                    let aio = ac.as_deref().and_then(|c| c.param_inout.get(i).copied()).unwrap_or(false);
                    eio == aio
                });
                ep.len() == ap.len()
                    && inout_ok
                    && ep
                        .iter()
                        .zip(ap.iter())
                        .all(|(x, y)| self.types_compatible(x, y))
                    && match (er, ar) {
                        (None, _) => true,
                        (Some(e), Some(a)) => self.types_compatible(e, a),
                        (Some(e), None) => e.display_name() == "Any",
                    }
                    && ae.iter().all(|eff| ee.contains(eff))
            }
            _ => false,
        }
    }

    #[inline(never)]
    fn infer_builtin_assoc_call_ty(
        &self,
        ename: &str,
        field: &str,
        args: &[CallArg],
        expected: Option<&TypeExpr>,
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> Option<TypeExpr> {
        if args.len() == 1 {
            if ename == "Option" && field == "Some" {
                let inner_exp = match expected.map(|t| self.resolve_base_type(t)) {
                    Some(TypeExpr::Named { name, args: ea, .. })
                        if name == "Option" && !ea.is_empty() =>
                    {
                        Some(ea[0].clone())
                    }
                    _ => None,
                };
                return Some(generic_ty(
                    "Option",
                    vec![self.infer_expr_type_expected(
                        &args[0].value,
                        inner_exp.as_ref(),
                        var_types,
                    )],
                ));
            }
            if ename == "Result" && matches!(field, "Ok" | "Err") {
                let is_ok = field == "Ok";
                let inner_exp = match expected.map(|t| self.resolve_base_type(t)) {
                    Some(TypeExpr::Named { name, args: ea, .. }) if name == "Result" => {
                        ea.get(if is_ok { 0 } else { 1 }).cloned()
                    }
                    _ => None,
                };
                let arg_ty =
                    self.infer_expr_type_expected(&args[0].value, inner_exp.as_ref(), var_types);
                return Some(generic_ty(
                    "Result",
                    if is_ok {
                        vec![arg_ty, named_ty("Any")]
                    } else {
                        vec![named_ty("Any"), arg_ty]
                    },
                ));
            }
        }
        if field == "empty"
            && args.is_empty()
            && matches!(
                ename,
                "GhostSeq" | "GhostMap" | "GhostSet" | "GhostMultiset"
            )
        {
            if let Some(exp) = expected {
                let eb = self.resolve_base_type(exp);
                if matches!(&eb, TypeExpr::Named { name, .. } if name == ename) {
                    return Some(eb);
                }
            }
            return Some(if ename == "GhostMap" {
                generic_ty(ename, vec![named_ty("Int"), named_ty("Int")])
            } else {
                generic_ty(ename, vec![named_ty("Int")])
            });
        }
        if ename == "List" && field == "filled" && args.len() == 2 {
            let exp_elem = match expected.map(|t| self.resolve_base_type(t)) {
                Some(TypeExpr::Named { name, args: ea, .. }) if name == "List" && ea.len() == 1 => {
                    Some(ea[0].clone())
                }
                _ => None,
            };
            return Some(generic_ty(
                "List",
                vec![self.infer_expr_type_expected(&args[1].value, exp_elem.as_ref(), var_types)],
            ));
        }
        if (ename == "Ptr" || ename == "MutPtr") && field == "of" && args.len() == 1 {
            let raw_inner = self.infer_expr_type(&args[0].value, var_types);
            let inner = match self.resolve_base_type(&raw_inner) {
                TypeExpr::Array { elem, .. } => *elem,
                _ => raw_inner,
            };
            return Some(generic_ty(ename, vec![inner]));
        }
        if (ename == "Ptr" || ename == "MutPtr") && field == "null" && args.is_empty() {
            if let Some(exp) = expected {
                if let TypeExpr::Named { name, args: ea, .. } = self.resolve_base_type(exp) {
                    if (name == "Ptr" || name == "MutPtr") && ea.len() == 1 {
                        return Some(generic_ty(ename, vec![ea[0].clone()]));
                    }
                }
            }
            return Some(generic_ty(ename, vec![named_ty("Any")]));
        }
        if ename == "Channel"
            && ((field == "new" && args.is_empty()) || (field == "bounded" && args.len() == 1))
        {
            if let Some(exp) = expected {
                if let TypeExpr::Named { name, args: ea, .. } = self.resolve_base_type(exp) {
                    if name == "Channel" && ea.len() == 1 {
                        return Some(generic_ty("Channel", vec![ea[0].clone()]));
                    }
                }
            }
            return Some(generic_ty("Channel", vec![named_ty("Any")]));
        }
        None
    }

    /// `DEF-140`: Import-order-invariant enum variant resolution.
    /// Precedence for unqualified variant `name`:
    /// 1. Matches `expected` enum type (if provided).
    /// 2. Defined in the exact same file or same package as `span`.
    /// 3. Uniquely visible unqualified in `span`'s file via `FileVisibility`.
    /// 4. Uniquely defined across the entire program.
    /// Otherwise returns `ResolvedVariant::Ambiguous` so callers fail closed instead of
    /// depending on arbitrary import/file load order.
    pub(super) fn resolve_enum_variant(
        &self,
        name: &str,
        expected: Option<&TypeExpr>,
        span: Span,
    ) -> ResolvedVariant<'_> {
        if name.contains('.') {
            return match self.defs.enum_variants.get(name) {
                Some(vi) => ResolvedVariant::Found(vi),
                None => ResolvedVariant::NotFound,
            };
        }
        let Some(cands) = self.defs.enum_variants_by_name.get(name) else {
            return ResolvedVariant::NotFound;
        };
        if cands.is_empty() {
            return ResolvedVariant::NotFound;
        }
        let use_fid = if span.file_id != 0 {
            span.file_id
        } else {
            self.fn_state.cur_file_id
        };

        // 1. Expected enum type disambiguates first.
        if let Some(exp) = expected {
            let exp_base = self.resolve_base_type(exp);
            if let TypeExpr::Named { name: exp_name, .. } = &exp_base
                && exp_name != "Any"
            {
                let exp_short = strip_pkg_prefix(exp_name);
                let mut exp_matches: Vec<&VariantInfo> = cands
                    .iter()
                    .filter(|c| {
                        c.enum_name == *exp_name || strip_pkg_prefix(&c.enum_name) == exp_short
                    })
                    .collect();
                if exp_matches.len() == 1 {
                    return ResolvedVariant::Found(exp_matches[0]);
                }
                if exp_matches.len() > 1 && use_fid != 0 {
                    let local: Vec<&VariantInfo> = exp_matches
                        .iter()
                        .copied()
                        .filter(|c| c.file_id == use_fid || self.same_package(use_fid, c.file_id))
                        .collect();
                    if local.len() == 1 {
                        return ResolvedVariant::Found(local[0]);
                    }
                    let vis: Vec<&VariantInfo> = exp_matches
                        .iter()
                        .copied()
                        .filter(|c| {
                            self.is_symbol_visible_quiet(&c.enum_name, c.file_id, span)
                                || self.is_symbol_visible_quiet(name, c.file_id, span)
                        })
                        .collect();
                    if vis.len() == 1 {
                        return ResolvedVariant::Found(vis[0]);
                    }
                    exp_matches.sort_by(|a, b| a.enum_name.cmp(&b.enum_name));
                    return ResolvedVariant::Ambiguous(exp_matches);
                }
            }
        }

        // 2. Same-file then same-package locality (import-order invariant).
        if use_fid != 0 {
            let same_file: Vec<&VariantInfo> =
                cands.iter().filter(|c| c.file_id == use_fid).collect();
            if same_file.len() == 1 {
                return ResolvedVariant::Found(same_file[0]);
            }
            if same_file.len() > 1 {
                let mut sorted = same_file;
                sorted.sort_by(|a, b| a.enum_name.cmp(&b.enum_name));
                return ResolvedVariant::Ambiguous(sorted);
            }
            let same_pkg: Vec<&VariantInfo> = cands
                .iter()
                .filter(|c| c.file_id != 0 && self.same_package(use_fid, c.file_id))
                .collect();
            if same_pkg.len() == 1 {
                return ResolvedVariant::Found(same_pkg[0]);
            }
            if same_pkg.len() > 1 {
                let mut sorted = same_pkg;
                sorted.sort_by(|a, b| a.enum_name.cmp(&b.enum_name));
                return ResolvedVariant::Ambiguous(sorted);
            }
            // 3. Unqualified visibility in current file (glob / direct imports).
            if !self.defs.file_visibility.is_empty() {
                let visible: Vec<&VariantInfo> = cands
                    .iter()
                    .filter(|c| {
                        self.is_symbol_visible_quiet(&c.enum_name, c.file_id, span)
                            || self.is_symbol_visible_quiet(name, c.file_id, span)
                    })
                    .collect();
                if visible.len() == 1 {
                    return ResolvedVariant::Found(visible[0]);
                }
                if visible.len() > 1 {
                    let mut sorted = visible;
                    sorted.sort_by(|a, b| a.enum_name.cmp(&b.enum_name));
                    return ResolvedVariant::Ambiguous(sorted);
                }
            }
        }

        // 4. Unique global definition.
        if cands.len() == 1 {
            return ResolvedVariant::Found(&cands[0]);
        }

        // 5. Genuinely ambiguous across multiple enums with no expected type.
        let mut all: Vec<&VariantInfo> = cands.iter().collect();
        all.sort_by(|a, b| a.enum_name.cmp(&b.enum_name));
        ResolvedVariant::Ambiguous(all)
    }

    pub(super) fn report_ambiguous_enum_variant(
        &mut self,
        name: &str,
        cand_enums: &[String],
        span: Span,
    ) {
        let mut qualified: Vec<String> = cand_enums
            .iter()
            .map(|en| format!("`{}.{}`", strip_pkg_prefix(en), name))
            .collect();
        qualified.sort();
        qualified.dedup();
        self.acc.diagnostics.push(Diagnostic {
            code: "E0205".into(),
            message: format!(
                "ambiguous unqualified enum variant `{}`: matches multiple enums ({})",
                name,
                qualified.join(", ")
            ),
            span,
            notes: vec![format!(
                "qualify the variant explicitly as {}",
                qualified.join(" or ")
            )],
            counterexample: BTreeMap::new(), counterexample_kind: None,
        });
    }

    /// Fails closed with `E0205` if `expr` references an unqualified enum variant that is
    /// ambiguous under `expected` and current module scope (`DEF-140`).
    pub(super) fn check_unqualified_variant_ambiguity(
        &mut self,
        expr: &Expr,
        expected: Option<&TypeExpr>,
        var_types: &BTreeMap<String, TypeExpr>,
    ) {
        match &expr.kind {
            ExprKind::Ident(s) => {
                if s == "None"
                    || var_types.contains_key(s)
                    || self.defs.consts.contains_key(s)
                    || self.defs.all_fns.contains_key(s)
                {
                    return;
                }
                if let ResolvedVariant::Ambiguous(cands) =
                    self.resolve_enum_variant(s, expected, expr.span)
                {
                    let enums: Vec<String> = cands.iter().map(|c| c.enum_name.clone()).collect();
                    self.report_ambiguous_enum_variant(s, &enums, expr.span);
                }
            }
            ExprKind::Call { callee, args } => {
                if let ExprKind::Ident(fname) = &callee.kind {
                    if fname == "Some"
                        && args.len() == 1
                        && !self.defs.all_fns.contains_key(fname)
                    {
                        let inner_exp = match expected.map(|t| self.resolve_base_type(t)) {
                            Some(TypeExpr::Named { name, args: ea, .. })
                                if name == "Option" && !ea.is_empty() =>
                            {
                                Some(ea[0].clone())
                            }
                            _ => None,
                        };
                        self.check_unqualified_variant_ambiguity(
                            &args[0].value,
                            inner_exp.as_ref(),
                            var_types,
                        );
                        return;
                    }
                    if (fname == "Ok" || fname == "Err")
                        && args.len() == 1
                        && !self.defs.all_fns.contains_key(fname)
                    {
                        let inner_exp = match expected.map(|t| self.resolve_base_type(t)) {
                            Some(TypeExpr::Named { name, args: ea, .. }) if name == "Result" => {
                                if fname == "Ok" {
                                    ea.first().cloned()
                                } else {
                                    ea.get(1).cloned()
                                }
                            }
                            _ => None,
                        };
                        self.check_unqualified_variant_ambiguity(
                            &args[0].value,
                            inner_exp.as_ref(),
                            var_types,
                        );
                        return;
                    }
                    if !var_types.contains_key(fname)
                        && !self.defs.all_fns.contains_key(fname)
                        && !self.defs.extern_fns.contains_key(fname)
                        && lookup_builtin(fname).is_none()
                    {
                        if let ResolvedVariant::Ambiguous(cands) =
                            self.resolve_enum_variant(fname, expected, expr.span)
                        {
                            let enums: Vec<String> =
                                cands.iter().map(|c| c.enum_name.clone()).collect();
                            self.report_ambiguous_enum_variant(fname, &enums, expr.span);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    pub(crate) fn infer_expr_type(
        &self,
        expr: &Expr,
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> TypeExpr {
        self.infer_expr_type_expected(expr, None, var_types)
    }

    pub(super) fn infer_expr_type_expected(
        &self,
        expr: &Expr,
        expected: Option<&TypeExpr>,
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> TypeExpr {
        if expected.is_none()
            && expr.id.is_valid()
            && let Some(cached) = self.fn_state.cur_expr_types.get(&expr.id)
        {
            return cached.clone();
        }
        match &expr.kind {
            ExprKind::Int(_) | ExprKind::UnitValue { .. } => {
                if let Some(exp) = expected {
                    if self.scalar_kind_of_ty(exp).is_some_and(|k| k.is_int()) {
                        return exp.clone();
                    }
                }
                named_ty("Int")
            }
            ExprKind::Float(_) => {
                if let Some(exp) = expected {
                    if self.scalar_kind_of_ty(exp).is_some_and(|k| k.is_float()) {
                        return exp.clone();
                    }
                }
                named_ty("Float")
            }
            ExprKind::Bool(_) | ExprKind::Quantifier { .. } => named_ty("Bool"),
            ExprKind::Str(_) => named_ty("Text"),
            ExprKind::CStr(_) => generic_ty("Ptr", vec![named_ty("UInt8")]),
            ExprKind::ByteStr(_) => generic_ty("Span", vec![named_ty("UInt8")]),
            ExprKind::Ident(s) => {
                if s.starts_with('.') {
                    return self
                        .infer_dot_variant_expr_type(expr, expected, var_types)
                        .unwrap_or_else(|| named_ty("Any"));
                }
                if s == "None" {
                    return generic_ty("Option", vec![named_ty("Any")]);
                }
                if let Some(ty) = var_types.get(s) {
                    return ty.clone();
                }
                if let Some((c, _, _)) = self.defs.consts.get(s) {
                    return c.ty.clone();
                }
                if let ResolvedVariant::Found(vi) =
                    self.resolve_enum_variant(s, expected, expr.span)
                {
                    if let Some(ed) = self.defs.enums.get(&vi.enum_name) {
                        if !ed.type_params.is_empty() {
                            return generic_ty(
                                &vi.enum_name,
                                vec![named_ty("Any"); ed.type_params.len()],
                            );
                        }
                    }
                    return named_ty(&vi.enum_name);
                }
                if let Some(f) = self.defs.all_fns.get(s)
                    && f.type_params.is_empty()
                    && self.defs.fn_overloads.get(s).is_none_or(|v| v.len() <= 1)
                {
                    let is_pure = f.is_pure || self.defs.inferred_pure_fns.contains(s);
                    let pnames: Vec<Option<String>> = f.params.iter().map(|p| Some(p.name.clone())).collect();
                    let pinout: Vec<bool> = f.params.iter().map(|p| p.is_inout).collect();
                    let fc = FnTypeContract {
                        is_pure,
                        param_names: pnames,
                        param_inout: pinout,
                        requires: f.requires.clone(),
                        ensures: f.ensures.clone(),
                    };
                    return TypeExpr::Fn {
                        params: f.params.iter().map(|p| p.ty.clone()).collect(),
                        ret: f.ret_ty.clone().map(Box::new),
                        effects: f.effects.clone(),
                        contract: if fc.is_empty() { None } else { Some(Box::new(fc)) },
                        span: expr.span,
                    };
                }
                named_ty("Any")
            }
            ExprKind::Unary { op, expr: inner } => match op {
                UnOp::Neg | UnOp::BitNot => {
                    let it = self.infer_expr_type_expected(inner, expected, var_types);
                    if matches!(op, UnOp::Neg) {
                        if let Some(m) = self.resolve_op_method(&it, "neg") {
                            return m.ret_ty.unwrap_or(it);
                        }
                    }
                    if self.scalar_kind_of_ty(&it).is_some() {
                        self.resolve_base_type(&it)
                    } else if matches!(op, UnOp::Neg) && self.is_float_ty(&it) {
                        named_ty("Float")
                    } else {
                        named_ty("Int")
                    }
                }
                UnOp::Not => named_ty("Bool"),
            },
            ExprKind::Block(b) => self.infer_block_type_expected(b, expected, var_types),
            ExprKind::Await(inner) => self.infer_expr_type(inner, var_types),
            _ => self.infer_expr_type_expected_complex(expr, expected, var_types),
        }
    }

    pub(super) fn infer_block_type_expected(
        &self,
        blk: &Block,
        expected: Option<&TypeExpr>,
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> TypeExpr {
        let Some(t) = &blk.tail else {
            return if block_always_diverges(blk) {
                named_ty("Any")
            } else {
                named_ty("Unit")
            };
        };
        let has_bindings = blk
            .stmts
            .iter()
            .any(|s| matches!(s, Stmt::Let { .. } | Stmt::LetTuple { .. } | Stmt::LetRecord { .. }));
        if !has_bindings {
            return self.infer_expr_type_expected(t, expected, var_types);
        }
        let mut local = var_types.clone();
        for s in &blk.stmts {
            match s {
                Stmt::Let { name, ty, value, .. } => {
                    let lt = if let Some(ann) = ty {
                        ann.clone()
                    } else {
                        self.infer_expr_type(value, &local)
                    };
                    local.insert(name.clone(), lt);
                }
                Stmt::LetTuple { names, ty, value, .. } => {
                    let lt = if let Some(ann) = ty {
                        ann.clone()
                    } else {
                        self.infer_expr_type(value, &local)
                    };
                    if let TypeExpr::Tuple(elems, _) = self.resolve_base_type(&lt) {
                        for (i, n) in names.iter().enumerate() {
                            if n != "_" {
                                let et = elems.get(i).cloned().unwrap_or_else(|| named_ty("Any"));
                                local.insert(n.clone(), et);
                            }
                        }
                    }
                }
                Stmt::LetRecord { ty, fields, value, .. } => {
                    let inferred = self.infer_expr_type(value, &local);
                    let resolved_pat = self.resolve_base_type(ty);
                    let resolved_inf = self.resolve_base_type(&inferred);
                    let (rname, rargs) = match (&resolved_pat, &resolved_inf) {
                        (TypeExpr::Named { name: pn, args: pa, .. }, TypeExpr::Named { args: ia, .. })
                            if pa.is_empty() && !ia.is_empty() =>
                        {
                            (pn.clone(), ia.clone())
                        }
                        (TypeExpr::Named { name: pn, args: pa, .. }, _) => (pn.clone(), pa.clone()),
                        _ => (resolved_pat.display_name(), Vec::new()),
                    };
                    if let Some(rec) = self.defs.records.get(&rname).or_else(|| {
                        self.defs.records.get(rname.rsplit('.').next().unwrap_or(&rname))
                    }) {
                        let mut tp_subst: BTreeMap<String, TypeExpr> = BTreeMap::new();
                        for (tp, arg) in rec.type_params.iter().zip(rargs.iter()) {
                            tp_subst.insert(tp.clone(), arg.clone());
                        }
                        for (fname, bname, _) in fields {
                            if bname != "_"
                                && let Some(fd) = rec.fields.iter().find(|f| f.name == *fname)
                            {
                                let fty = if tp_subst.is_empty() {
                                    fd.ty.clone()
                                } else {
                                    subst_type_expr(&fd.ty, &tp_subst)
                                };
                                local.insert(bname.clone(), fty);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        self.infer_expr_type_expected(t, expected, &local)
    }

    #[inline(never)]
    fn infer_expr_type_expected_complex(
        &self,
        expr: &Expr,
        expected: Option<&TypeExpr>,
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> TypeExpr {
        match &expr.kind {
            ExprKind::RecordLit { name, fields, .. } => {
                if name.starts_with('.') {
                    return self
                        .infer_dot_variant_expr_type(expr, expected, var_types)
                        .unwrap_or_else(|| named_ty("Any"));
                }
                if let Some((ed, vd, eargs)) =
                    self.resolve_enum_variant_for_lit(name, expected, expr.span)
                {
                    if !ed.type_params.is_empty() {
                        let mut subst = BTreeMap::new();
                        for (tp, ta) in ed.type_params.iter().zip(eargs.iter()) {
                            if ta.display_name() != "Any" {
                                subst.insert(tp.clone(), ta.clone());
                            }
                        }
                        for (fname, fval) in fields {
                            if let Some(fd) = vd.fields.iter().find(|f| f.name == *fname) {
                                let aty = self.infer_expr_type(fval, var_types);
                                self.unify_type_pattern(&fd.ty, &aty, &ed.type_params, &mut subst);
                            }
                        }
                        let targs: Vec<TypeExpr> = ed
                            .type_params
                            .iter()
                            .map(|tp| {
                                subst
                                    .get(tp)
                                    .cloned()
                                    .or_else(|| ed.type_param_defaults.get(tp).cloned())
                                    .unwrap_or_else(|| named_ty("Any"))
                            })
                            .collect();
                        return generic_ty(&ed.name, targs);
                    }
                    return named_ty(&ed.name);
                }
                if let Some(rec) = self.defs.records.get(name) {
                    if !rec.type_params.is_empty() {
                        let mut subst = BTreeMap::new();
                        if let Some(exp) = expected {
                            if let TypeExpr::Named { name: en, args: ea, .. } = self.resolve_base_type(exp) {
                                if en == *name {
                                    let (eb, _) = resolve_type_args(
                                        &rec.type_params,
                                        &rec.type_param_defaults,
                                        None,
                                        &ea,
                                    );
                                    for (k, v) in eb {
                                        if v.display_name() != "Any" {
                                            subst.insert(k, v);
                                        }
                                    }
                                }
                            }
                        }
                        for (fname, fval) in fields {
                            if let Some(fd) = rec.fields.iter().find(|f| f.name == *fname) {
                                let aty = self.infer_expr_type(fval, var_types);
                                self.unify_type_pattern(&fd.ty, &aty, &rec.type_params, &mut subst);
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
                }
                named_ty(name)
            }
            ExprKind::List(elems) => {
                if let Some(TypeExpr::Array { elem, len, .. }) =
                    expected.map(|t| self.resolve_base_type(t))
                {
                    if elems.len() == len {
                        return TypeExpr::Array {
                            elem,
                            len,
                            span: expr.span,
                        };
                    }
                }
                if let Some(first) = elems.first() {
                    generic_ty("List", vec![self.infer_expr_type(first, var_types)])
                } else {
                    generic_ty("List", vec![named_ty("Any")])
                }
            }
            ExprKind::ArrayRepeat { value, len } => {
                let exp_elem = match expected.map(|t| self.resolve_base_type(t)) {
                    Some(TypeExpr::Array { elem, .. }) => Some(*elem),
                    _ => None,
                };
                let ety = self.infer_expr_type_expected(value, exp_elem.as_ref(), var_types);
                TypeExpr::Array {
                    elem: Box::new(ety),
                    len: *len,
                    span: expr.span,
                }
            }
            ExprKind::Cast { ty, .. } => ty.clone(),
            ExprKind::TryCast { ty, .. } => generic_ty("Option", vec![ty.clone()]),
            ExprKind::MatchPred { .. } => named_ty("Bool"),
            ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
                self.infer_block_type_expected(b, expected, var_types)
            }
            ExprKind::ComptimeIf { then_block, else_branch, .. } => {
                if let Some(exp) = expected {
                    return exp.clone();
                }
                if then_block.tail.is_some() {
                    let tt = self.infer_block_type_expected(then_block, expected, var_types);
                    if tt.display_name() != "Any" {
                        return tt;
                    }
                }
                if let Some(eb) = else_branch {
                    return self.infer_expr_type_expected(eb, expected, var_types);
                }
                named_ty("Any")
            }
            ExprKind::ComptimeFor { .. } | ExprKind::MacroCall { .. } => {
                expected.cloned().unwrap_or_else(|| named_ty("Any"))
            }
            ExprKind::Tuple(elems) => TypeExpr::Tuple(
                elems.iter().map(|e| self.infer_expr_type(e, var_types)).collect(),
                expr.span,
            ),
            ExprKind::TupleIndex { target, index } => {
                let t = self.resolve_base_type(&self.infer_expr_type(target, var_types));
                if let TypeExpr::Tuple(elems, _) = t {
                    if let Some(et) = elems.get(*index) {
                        return et.clone();
                    }
                }
                named_ty("Any")
            }
            ExprKind::Range { .. } => generic_ty("Range", vec![named_ty("Int")]),
            ExprKind::Try(inner) => {
                let inner_ty = self.resolve_base_type(&self.infer_expr_type(inner, var_types));
                if let TypeExpr::Named { name, args, .. } = inner_ty {
                    if (name == "Result" || name == "Option") && !args.is_empty() {
                        return args[0].clone();
                    }
                }
                named_ty("Any")
            }
            ExprKind::Lambda { params, ret_ty, body } => {
                let (exp_params, exp_ret): (Vec<TypeExpr>, Option<TypeExpr>) = match expected
                    .map(|t| self.resolve_base_type(t))
                {
                    Some(TypeExpr::Fn { params: ep, ret: er, .. }) => {
                        (ep, er.map(|r| *r))
                    }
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
                    Some(Box::new(self.infer_expr_type_expected(
                        body,
                        exp_ret.as_ref(),
                        &lam_vars,
                    )))
                };
                let exp_c = match expected.map(|t| self.resolve_base_type(t)) {
                    Some(TypeExpr::Fn { contract, .. }) => contract,
                    _ => None,
                };
                let lam_inout: Vec<bool> = params
                    .iter()
                    .enumerate()
                    .map(|(i, p)| {
                        p.is_inout
                            || exp_c
                                .as_deref()
                                .and_then(|c| c.param_inout.get(i).copied())
                                .unwrap_or(false)
                    })
                    .collect();
                let lam_contract = if lam_inout.iter().any(|&b| b) {
                    Some(Box::new(FnTypeContract {
                        is_pure: false,
                        param_names: params.iter().map(|p| Some(p.name.clone())).collect(),
                        param_inout: lam_inout,
                        requires: Vec::new(),
                        ensures: Vec::new(),
                    }))
                } else {
                    None
                };
                TypeExpr::Fn {
                    params: resolved_params,
                    ret: inferred_ret,
                    effects: Vec::new(),
                    contract: lam_contract,
                    span: expr.span,
                }
            }
            ExprKind::Binary { op, left, right } => match op {
                BinOp::Concat => named_ty("Text"),
                BinOp::Add
                | BinOp::Sub
                | BinOp::Mul
                | BinOp::Div
                | BinOp::MatMul
                | BinOp::Mod
                | BinOp::BitAnd
                | BinOp::BitOr
                | BinOp::BitXor
                | BinOp::Shl
                | BinOp::Shr => {
                    let left_untyped_int = match &left.kind {
                        ExprKind::Int(_) => true,
                        ExprKind::Unary {
                            op: UnOp::Neg | UnOp::BitNot,
                            expr: inner,
                        } => matches!(inner.kind, ExprKind::Int(_)),
                        _ => false,
                    };
                    let left_untyped_float = match &left.kind {
                        ExprKind::Float(_) => true,
                        ExprKind::Unary {
                            op: UnOp::Neg,
                            expr: inner,
                        } => matches!(inner.kind, ExprKind::Float(_)),
                        _ => false,
                    };
                    if left_untyped_int || left_untyped_float {
                        let rt = self.infer_expr_type_expected(right, expected, var_types);
                        if (left_untyped_int && self.is_int_ty(&rt))
                            || (left_untyped_float && self.is_float_ty(&rt))
                        {
                            return self.resolve_base_type(&rt);
                        }
                    }
                    let lt = self.infer_expr_type_expected(left, expected, var_types);
                    let lbase = self.resolve_base_type(&lt);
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
                        if let Some(m) = self.resolve_op_method(&lt, mname) {
                            return m.ret_ty.unwrap_or(lt);
                        }
                    }
                    if matches!(op, BinOp::MatMul) {
                        return named_ty("Any");
                    }
                    let rt = self.infer_expr_type_expected(right, Some(&lt), var_types);
                    if let Some(dty) = self.infer_distinct_binary_type(op, &lt, &rt) {
                        return dty;
                    }
                    if (left_untyped_int && self.is_int_ty(&rt))
                        || (left_untyped_float && self.is_float_ty(&rt))
                    {
                        self.resolve_base_type(&rt)
                    } else if self.scalar_kind_of_ty(&lt).is_some() {
                        self.resolve_base_type(&lt)
                    } else if self.scalar_kind_of_ty(&rt).is_some() {
                        self.resolve_base_type(&rt)
                    } else {
                        named_ty("Int")
                    }
                }
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::And | BinOp::Or | BinOp::Implies => named_ty("Bool"),
            },
            ExprKind::Field { target, field } => {
                if let Some(ty) = self.infer_comptime_type_field(target, field) {
                    return ty;
                }
                if let ExprKind::Ident(ename) = &target.kind {
                    if let Some(vi) = self.defs.enum_variants.get(&format!("{}.{}", ename, field)) {
                        if let Some(ed) = self.defs.enums.get(&vi.enum_name) {
                            if !ed.type_params.is_empty() {
                                return generic_ty(
                                    &vi.enum_name,
                                    vec![named_ty("Any"); ed.type_params.len()],
                                );
                            }
                        }
                        return named_ty(&vi.enum_name);
                    }
                }
                let t = self.resolve_base_type(&self.infer_expr_type(target, var_types));
                if let TypeExpr::Named { name: rname, args: rargs, .. } = t {
                    if let Some(rec) = self.defs.records.get(&rname) {
                        if let Some(f) = rec.fields.iter().find(|f| f.name == *field) {
                            if !rec.type_params.is_empty() && !rargs.is_empty() {
                                let mut fsubst = BTreeMap::new();
                                for (tp, ra) in rec.type_params.iter().zip(rargs.iter()) {
                                    fsubst.insert(tp.clone(), ra.clone());
                                }
                                return subst_type_expr(&f.ty, &fsubst);
                            }
                            return f.ty.clone();
                        }
                    }
                    if let Some(bf) = self.defs.bitfields.get(&rname) {
                        if let Some(f) = bf.fields.iter().find(|f| f.name == *field) {
                            return f.ty.clone().unwrap_or_else(|| bf.backing_ty.clone());
                        }
                    }
                    if let Some(u) = self.defs.unions.get(&rname) {
                        if let Some(f) = u.fields.iter().find(|f| f.name == *field) {
                            return f.ty.clone();
                        }
                    }
                }
                named_ty("Any")
            }
            ExprKind::Index { target, index } => {
                let raw_t = self.infer_expr_type(target, var_types);
                let t = self.resolve_base_type(&raw_t);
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
                    TypeExpr::Named { name, args, .. } if name == "List" && !args.is_empty() => {
                        args[0].clone()
                    }
                    TypeExpr::Named { name, .. } if name == "Bytes" || name == "BytesSlice" => {
                        named_ty("UInt8")
                    }
                    TypeExpr::Named { name, args, .. }
                        if (name == "Span" || name == "MutSpan") && !args.is_empty() =>
                    {
                        args[0].clone()
                    }
                    _ => self
                        .resolve_op_method(&raw_t, "index")
                        .and_then(|m| m.ret_ty)
                        .unwrap_or_else(|| named_ty("Any")),
                }
            }
            ExprKind::Call { callee, args } => {
                if let Some(ty) = self.infer_comptime_type_call(callee) {
                    return ty;
                }
                match &callee.kind {
                ExprKind::Field { target, field }
                    if field == "parse"
                        && matches!(&target.kind, ExprKind::Ident(rname) if self.defs.records.contains_key(rname) && self.resolve_assoc_method_sig(rname, "parse").is_none()) =>
                {
                    if let ExprKind::Ident(rname) = &target.kind {
                        return generic_ty("Result", vec![named_ty(rname), named_ty("Int")]);
                    }
                    named_ty("Any")
                }
                ExprKind::Field { target, field } => {
                    if let Some((_, distinct_ty, _)) =
                        self.resolve_distinct_ctor_target(target, field, var_types)
                    {
                        return distinct_ty;
                    }
                    if let ExprKind::GenericInst { expr: inner, type_args } = &target.kind {
                        if let ExprKind::Ident(tname) = &inner.kind {
                            if !var_types.contains_key(tname) && self.is_known_type_name(tname) {
                                if field == "empty"
                                    && args.is_empty()
                                    && matches!(
                                        tname.as_str(),
                                        "GhostSeq" | "GhostMap" | "GhostSet" | "GhostMultiset"
                                    )
                                {
                                    return generic_ty(tname, type_args.clone());
                                }
                                let cands: Vec<FnDecl> = self
                                    .resolve_assoc_method_candidates(tname, field)
                                    .into_iter()
                                    .map(|m| self.instantiate_container_method(&m, tname, type_args))
                                    .collect();
                                if let Some(m) = (!cands.is_empty()).then(|| {
                                    self.select_overload(&format!("{}.{}", tname, field), &cands, false, &[], args, var_types, Span::default())
                                        .ok()
                                        .unwrap_or_else(|| cands[0].clone())
                                }) {
                                    let inst = self.instantiate_assoc_method_from_args(&m, args, var_types);
                                    return inst.ret_ty.unwrap_or_else(|| named_ty("Unit"));
                                }
                            }
                        }
                    }
                    if let ExprKind::Ident(ename) = &target.kind {
                        if let Some(vi) = self.defs.enum_variants.get(&format!("{}.{}", ename, field)) {
                            return self.infer_variant_ctor_type(vi, args, var_types);
                        }
                        if !var_types.contains_key(ename) && self.is_known_type_name(ename) {
                            if field == "from_raw" && self.defs.bitfields.contains_key(ename) {
                                return named_ty(ename);
                            }
                            if let Some(bty) = self.infer_builtin_assoc_call_ty(ename, field, args, expected, var_types) {
                                return bty;
                            }
                            if let Some(m) = self.resolve_assoc_method_overload_best(ename, field, &[], args, var_types) {
                                let inst = self.instantiate_assoc_method_from_args(&m, args, var_types);
                                return inst.ret_ty.unwrap_or_else(|| named_ty("Unit"));
                            }
                        }
                    }
                    let recv_ty = self.infer_expr_type(target, var_types);
                    if field == "raw" && args.is_empty() {
                        if let Some((_, base_ty)) = self.distinct_type_info(&recv_ty) {
                            return base_ty;
                        }
                        if let TypeExpr::Named { name: bn, .. } = self.resolve_base_type(&recv_ty) {
                            if let Some(bf) = self.defs.bitfields.get(&bn) {
                                return bf.backing_ty.clone();
                            }
                        }
                    }
                    if let Some(m) = self.resolve_method_overload_best(&recv_ty, field, &[], args, var_types) {
                        let inst = self.instantiate_method_from_args(&m, true, args, var_types);
                        return inst.ret_ty.unwrap_or_else(|| named_ty("Unit"));
                    }
                    if field == "into" && args.is_empty() {
                        if let Some(exp) = expected {
                            if self.has_from_impl(exp, &recv_ty) {
                                return exp.clone();
                            }
                            if recv_ty.display_name() != "Any" && !self.types_compatible(exp, &recv_ty) {
                                return recv_ty;
                            }
                        } else if let Some(dst) = self.unique_from_target_for_src(&recv_ty) {
                            return dst;
                        }
                    }
                    if let Some(bty) = self.builtin_structural_method_ret(&recv_ty, field, args.len()) {
                        return bty;
                    }
                    // Callable field on a record (e.g. `obj.callback(x)` or callable record field `self.head(x)`)
                    let raw_fty = self.infer_expr_type(callee, var_types);
                    let fty = self.resolve_base_type(&raw_fty);
                    if let TypeExpr::Fn { ret, .. } = fty {
                        return ret.map(|r| *r).unwrap_or_else(|| named_ty("Unit"));
                    }
                    if let Some(cm) = self.resolve_method_overload_best(&raw_fty, "call", &[], args, var_types) {
                        let inst = self.instantiate_method_from_args(&cm, true, args, var_types);
                        return inst.ret_ty.unwrap_or_else(|| named_ty("Unit"));
                    }
                    named_ty("Any")
                }
                ExprKind::GenericInst { expr: inner, type_args } => {
                    if let ExprKind::Ident(fname) = &inner.kind {
                        if fname == "size_of" || fname == "align_of" || fname == "offset_of" {
                            return named_ty("USize");
                        }
                        if fname == "null_ptr" {
                            return generic_ty(
                                "MutPtr",
                                vec![type_args.first().cloned().unwrap_or_else(|| named_ty("CVoid"))],
                            );
                        }
                        if fname == "chan_new" || fname == "chan_bounded" {
                            return generic_ty(
                                "Channel",
                                vec![type_args.first().cloned().unwrap_or_else(|| named_ty("Any"))],
                            );
                        }
                        if fname == "refine_cast" && args.len() == 1 {
                            if let Some(cached) = self.acc.refine_cast_types.get(&expr.id) {
                                return cached.clone();
                            }
                            let dst_ty = type_args.first().cloned().unwrap_or_else(|| named_ty("Any"));
                            let src_ty = self.infer_expr_type(&args[0].value, var_types);
                            return match self.eval_type_subsumption(&src_ty, &dst_ty) {
                                CastVerdict::Infallible => dst_ty,
                                CastVerdict::Fallible | CastVerdict::Disjoint(_) => {
                                    generic_ty("Result", vec![dst_ty, named_ty("Text")])
                                }
                            };
                        }
                        if let Some(fdecl) = self.resolve_fn_overload_best(fname, type_args, args, var_types, inner.span) {
                            if let Some(rt) = &fdecl.ret_ty {
                                let mut subst = BTreeMap::new();
                                for (tp, ta) in fdecl.type_params.iter().zip(type_args.iter()) {
                                    subst.insert(tp.clone(), ta.clone());
                                }
                                return subst_type_expr(rt, &subst);
                            }
                        } else if !var_types.contains_key(fname) && self.is_known_type_name(fname) {
                            let cands: Vec<FnDecl> = self
                                .resolve_assoc_method_candidates(fname, "new")
                                .into_iter()
                                .map(|m| self.instantiate_container_method(&m, fname, type_args))
                                .collect();
                            if !cands.is_empty() {
                                let m = self
                                    .select_overload(&format!("{}.new", fname), &cands, false, &[], args, var_types, Span::default())
                                    .ok()
                                    .unwrap_or_else(|| cands[0].clone());
                                let inst = self.instantiate_assoc_method_from_args(&m, args, var_types);
                                return inst.ret_ty.unwrap_or_else(|| generic_ty(fname, type_args.clone()));
                            }
                        }
                    } else if let ExprKind::Field { target, field } = &inner.kind {
                        if let ExprKind::Ident(tname) = &target.kind {
                            if !var_types.contains_key(tname) {
                                if let Some(m) = self.resolve_assoc_method_overload_best(tname, field, type_args, args, var_types) {
                                    let mut subst = BTreeMap::new();
                                    for (tp, ta) in m.type_params.iter().zip(type_args.iter()) {
                                        subst.insert(tp.clone(), ta.clone());
                                    }
                                    let mut pre = m.clone();
                                    for p in &mut pre.params {
                                        p.ty = subst_type_expr(&p.ty, &subst);
                                    }
                                    if let Some(rt) = &pre.ret_ty {
                                        pre.ret_ty = Some(subst_type_expr(rt, &subst));
                                    }
                                    pre.type_params.retain(|tp| !subst.contains_key(tp));
                                    let inst = self.instantiate_assoc_method_from_args(&pre, args, var_types);
                                    return inst.ret_ty.unwrap_or_else(|| named_ty("Unit"));
                                }
                            }
                        }
                        let recv_ty = self.infer_expr_type(target, var_types);
                        if let Some(m) = self.resolve_method_overload_best(&recv_ty, field, type_args, args, var_types) {
                            let mut subst = BTreeMap::new();
                            for (tp, ta) in m.type_params.iter().zip(type_args.iter()) {
                                subst.insert(tp.clone(), ta.clone());
                            }
                            let mut pre = m.clone();
                            for p in &mut pre.params {
                                p.ty = subst_type_expr(&p.ty, &subst);
                            }
                            if let Some(rt) = &pre.ret_ty {
                                pre.ret_ty = Some(subst_type_expr(rt, &subst));
                            }
                            pre.type_params.retain(|tp| !subst.contains_key(tp));
                            let inst = self.instantiate_method_from_args(&pre, true, args, var_types);
                            return inst.ret_ty.unwrap_or_else(|| named_ty("Unit"));
                        }
                    }
                    named_ty("Any")
                }
                ExprKind::Ident(fname) => {
                    if let Some(vty) = var_types.get(fname) {
                        if let TypeExpr::Fn { ret, .. } = self.resolve_base_type(vty) {
                            return ret.map(|r| *r).unwrap_or_else(|| named_ty("Unit"));
                        }
                        if let Some(cm) = self.resolve_method_overload_best(vty, "call", &[], args, var_types) {
                            let inst = self.instantiate_method_from_args(&cm, true, args, var_types);
                            return inst.ret_ty.unwrap_or_else(|| named_ty("Unit"));
                        }
                    }
                    if (fname == "ptr_of" || fname == "mut_ptr_of") && args.len() == 1 {
                        let raw_inner = self.infer_expr_type(&args[0].value, var_types);
                        let inner = match self.resolve_base_type(&raw_inner) {
                            TypeExpr::Array { elem, .. } => *elem,
                            _ => raw_inner,
                        };
                        let pname = if fname == "mut_ptr_of" { "MutPtr" } else { "Ptr" };
                        return generic_ty(pname, vec![inner]);
                    }
                    if matches!(
                        fname.as_str(),
                        "wrapping_add"
                            | "wrapping_sub"
                            | "wrapping_mul"
                            | "saturating_add"
                            | "saturating_sub"
                            | "saturating_mul"
                    ) && !args.is_empty()
                    {
                        return self.infer_expr_type(&args[0].value, var_types);
                    }
                    if fname == "ptr_add" && args.len() == 2 {
                        return self.infer_expr_type(&args[0].value, var_types);
                    }
                    if (fname == "ptr_read" || fname == "volatile_read") && args.len() == 1 {
                        let pt = self.resolve_base_type(&self.infer_expr_type(&args[0].value, var_types));
                        if let TypeExpr::Named { name, args: pa, .. } = pt {
                            if (name == "Ptr" || name == "MutPtr") && !pa.is_empty() {
                                return pa[0].clone();
                            }
                        }
                        return named_ty("Any");
                    }
                    if fname == "c_call_ptr" {
                        return named_ty("Int");
                    }
                    if fname == "c_call_ptr_pair" {
                        return TypeExpr::Tuple(
                            vec![named_ty("Int"), named_ty("Int")],
                            Span::default(),
                        );
                    }
                    if fname == "static_addr" && args.len() == 1 {
                        if let ExprKind::Ident(sn) = &args[0].value.kind
                            && let Some((cdecl, _, _)) = self.defs.consts.get(sn)
                        {
                            return generic_ty("MutPtr", vec![cdecl.ty.clone()]);
                        }
                        return generic_ty("MutPtr", vec![named_ty("Int")]);
                    }
                    if fname == "mutex_new" && args.len() == 1 {
                        return generic_ty("Mutex", vec![self.infer_expr_type(&args[0].value, var_types)]);
                    }
                    if fname == "weak_new" && args.len() == 1 {
                        return generic_ty("Weak", vec![self.infer_expr_type(&args[0].value, var_types)]);
                    }
                    if fname == "weak_upgrade" && args.len() == 1 {
                        let wt = self.resolve_base_type(&self.infer_expr_type(&args[0].value, var_types));
                        if let TypeExpr::Named { name, args: wa, .. } = wt {
                            if name == "Weak" && !wa.is_empty() {
                                return generic_ty("Option", vec![wa[0].clone()]);
                            }
                        }
                        return generic_ty("Option", vec![named_ty("Any")]);
                    }
                    if fname == "weak_is_alive" && args.len() == 1 {
                        return named_ty("Bool");
                    }
                    if fname == "rc_freeze_immortal" && args.len() == 1 {
                        return self.infer_expr_type(&args[0].value, var_types);
                    }
                    if fname == "rc_is_immortal" && args.len() == 1 {
                        return named_ty("Bool");
                    }
                    if fname == "async_task" && args.len() == 1 {
                        return generic_ty("Future", vec![self.infer_expr_type(&args[0].value, var_types)]);
                    }
                    if fname == "future_poll" && args.len() == 1 {
                        return named_ty("Bool");
                    }
                    if fname == "future_wait_hint" && args.len() == 1 {
                        return named_ty("Int");
                    }
                    if fname == "future_result" && args.len() == 1 {
                        let ft = self.resolve_base_type(&self.infer_expr_type(&args[0].value, var_types));
                        if let TypeExpr::Named { name, args: fa, .. } = ft {
                            if name == "Future" && !fa.is_empty() {
                                return fa[0].clone();
                            }
                        }
                        return named_ty("Any");
                    }
                    if fname == "mutex_get" && args.len() == 1 {
                        let mt = self.resolve_base_type(&self.infer_expr_type(&args[0].value, var_types));
                        if let TypeExpr::Named { name, args: ma, .. } = mt {
                            if name == "Mutex" && !ma.is_empty() {
                                return ma[0].clone();
                            }
                        }
                        return named_ty("Any");
                    }
                    if (fname == "chan_recv" || fname == "chan_try_recv") && args.len() == 1 {
                        let ct = self.resolve_base_type(&self.infer_expr_type(&args[0].value, var_types));
                        if let TypeExpr::Named { name, args: ca, .. } = ct {
                            if name == "Channel" && !ca.is_empty() {
                                return generic_ty("Option", vec![ca[0].clone()]);
                            }
                        }
                        return generic_ty("Option", vec![named_ty("Any")]);
                    }
                    if let Some(ef) = self.defs.extern_fns.get(fname) {
                        return ef.ret_ty.clone().unwrap_or_else(|| named_ty("Unit"));
                    }
                    if fname == "reveal" {
                        return named_ty("Unit");
                    }
                    if fname == "__opt_chain_wrap" {
                        return self.infer_opt_chain_wrap_type(args, var_types);
                    }
                    if fname.starts_with('.') {
                        return self
                            .infer_dot_variant_expr_type(expr, expected, var_types)
                            .unwrap_or_else(|| named_ty("Any"));
                    }
                    if fname == "Ok" && args.len() == 1 && !self.defs.all_fns.contains_key(fname) {
                        let exp_ok = match expected.map(|t| self.resolve_base_type(t)) {
                            Some(TypeExpr::Named { name, args: ea, .. })
                                if name == "Result"
                                    && !ea.is_empty()
                                    && matches!(
                                        self.resolve_base_type(&ea[0]),
                                        TypeExpr::Named { name: ref en, .. }
                                            if self.defs.enums.contains_key(en)
                                                || matches!(en.as_str(), "Option" | "Result")
                                    ) =>
                            {
                                Some(ea[0].clone())
                            }
                            _ => None,
                        };
                        return generic_ty(
                            "Result",
                            vec![
                                self.infer_expr_type_expected(
                                    &args[0].value,
                                    exp_ok.as_ref(),
                                    var_types,
                                ),
                                named_ty("Any"),
                            ],
                        );
                    }
                    if fname == "Err" && args.len() == 1 && !self.defs.all_fns.contains_key(fname) {
                        let exp_err = match expected.map(|t| self.resolve_base_type(t)) {
                            Some(TypeExpr::Named { name, args: ea, .. })
                                if name == "Result"
                                    && ea.len() >= 2
                                    && matches!(
                                        self.resolve_base_type(&ea[1]),
                                        TypeExpr::Named { name: ref en, .. }
                                            if self.defs.enums.contains_key(en)
                                                || matches!(en.as_str(), "Option" | "Result")
                                    ) =>
                            {
                                Some(ea[1].clone())
                            }
                            _ => None,
                        };
                        return generic_ty(
                            "Result",
                            vec![
                                named_ty("Any"),
                                self.infer_expr_type_expected(
                                    &args[0].value,
                                    exp_err.as_ref(),
                                    var_types,
                                ),
                            ],
                        );
                    }
                    if fname == "Some" && args.len() == 1 && !self.defs.all_fns.contains_key(fname) {
                        let exp_elem = match expected.map(|t| self.resolve_base_type(t)) {
                            Some(TypeExpr::Named { name, args: ea, .. })
                                if name == "Option"
                                    && !ea.is_empty()
                                    && matches!(
                                        self.resolve_base_type(&ea[0]),
                                        TypeExpr::Named { name: ref en, .. }
                                            if self.defs.enums.contains_key(en)
                                                || matches!(en.as_str(), "Option" | "Result")
                                    ) =>
                            {
                                Some(ea[0].clone())
                            }
                            _ => None,
                        };
                        return generic_ty(
                            "Option",
                            vec![self.infer_expr_type_expected(
                                &args[0].value,
                                exp_elem.as_ref(),
                                var_types,
                            )],
                        );
                    }
                    if fname == "push" && args.len() == 2 {
                        let lt = self.infer_expr_type(&args[0].value, var_types);
                        if matches!(&lt, TypeExpr::Named { name, args: la, .. } if name == "List" && la.first().is_some_and(|x| x.display_name() != "Any")) {
                            return lt;
                        }
                        return generic_ty("List", vec![self.infer_expr_type(&args[1].value, var_types)]);
                    }
                    if fname == "list_filled" && args.len() == 2 {
                        let exp_elem = match expected.map(|t| self.resolve_base_type(t)) {
                            Some(TypeExpr::Named { name, args: ea, .. })
                                if name == "List" && ea.len() == 1 =>
                            {
                                Some(ea[0].clone())
                            }
                            _ => None,
                        };
                        return generic_ty(
                            "List",
                            vec![self.infer_expr_type_expected(
                                &args[1].value,
                                exp_elem.as_ref(),
                                var_types,
                            )],
                        );
                    }
                    if (fname == "list_pop_shrink" || fname == "list_clear") && args.len() == 1 {
                        return self.infer_expr_type(&args[0].value, var_types);
                    }
                    if fname == "list_slice" && args.len() == 3 {
                        return self.infer_expr_type(&args[0].value, var_types);
                    }
                    if fname == "list_extend" && args.len() == 2 {
                        let lt = self.infer_expr_type(&args[0].value, var_types);
                        if matches!(&lt, TypeExpr::Named { name, args: la, .. } if name == "List" && la.first().is_some_and(|x| x.display_name() != "Any")) {
                            return lt;
                        }
                        return self.infer_expr_type(&args[1].value, var_types);
                    }
                    if fname == "block_on" && args.len() == 1 {
                        let inner_ty = self.infer_expr_type(&args[0].value, var_types);
                        if let TypeExpr::Named { name, args: fa, .. } = &inner_ty {
                            if name == "Future" && !fa.is_empty() {
                                return fa[0].clone();
                            }
                        }
                        return inner_ty;
                    }
                    if let Some(fdecl) = self.resolve_fn_overload_best(fname, &[], args, var_types, callee.span) {
                        let inst = self.instantiate_method_from_args(&fdecl, false, args, var_types);
                        return inst.ret_ty.unwrap_or_else(|| named_ty("Unit"));
                    }
                    if let ResolvedVariant::Found(vi) =
                        self.resolve_enum_variant(fname, expected, expr.span)
                    {
                        return self.infer_variant_ctor_type(vi, args, var_types);
                    }
                    if let Some(b) = lookup_builtin(fname) {
                        fn parse_builtin_ret_ty(spec: &str) -> TypeExpr {
                            if let Some((head, rest)) = spec.split_once('[') {
                                if let Some(inner) = rest.strip_suffix(']') {
                                    let args = inner
                                        .split(',')
                                        .map(|a| parse_builtin_ret_ty(a.trim()))
                                        .collect();
                                    return generic_ty(head.trim(), args);
                                }
                            }
                            named_ty(spec)
                        }
                        return parse_builtin_ret_ty(b.ret_type);
                    }
                    if !var_types.contains_key(fname) && self.is_known_type_name(fname) {
                        if let Some(m) = self.resolve_assoc_method_overload_best(fname, "new", &[], args, var_types) {
                            let inst = self.instantiate_assoc_method_from_args(&m, args, var_types);
                            return inst.ret_ty.unwrap_or_else(|| named_ty(fname));
                        }
                    }
                    named_ty("Any")
                }
                _ => {
                    let raw_cty = self.infer_expr_type(callee, var_types);
                    let cty = self.resolve_base_type(&raw_cty);
                    if let TypeExpr::Fn { ret, .. } = cty {
                        ret.map(|r| *r).unwrap_or_else(|| named_ty("Unit"))
                    } else if let Some(cm) = self.resolve_method_sig(&raw_cty, "call") {
                        let inst = self.instantiate_method_from_args(&cm, true, args, var_types);
                        inst.ret_ty.unwrap_or_else(|| named_ty("Unit"))
                    } else {
                        named_ty("Any")
                    }
                }
            }
            }
            ExprKind::If { then_block, else_branch, .. } => {
                if let Some(eb) = else_branch {
                    let then_div = block_always_diverges(then_block);
                    let else_div = expr_always_diverges(eb);
                    if then_div && !else_div {
                        return self.infer_expr_type_expected(eb, expected, var_types);
                    }
                    if !then_div && else_div {
                        return self.infer_block_type_expected(then_block, expected, var_types);
                    }
                    if then_div && else_div {
                        return expected.cloned().unwrap_or_else(|| named_ty("Unit"));
                    }
                    let then_untyped_int = then_block
                        .tail
                        .as_deref()
                        .is_some_and(Self::is_untyped_int_branch_expr);
                    let then_untyped_float = then_block
                        .tail
                        .as_deref()
                        .is_some_and(Self::is_untyped_float_branch_expr);
                    let else_untyped_int = Self::is_untyped_int_branch_expr(eb);
                    let else_untyped_float = Self::is_untyped_float_branch_expr(eb);
                    let then_ty = self.infer_block_type_expected(then_block, expected, var_types);
                    let else_ty = self.infer_expr_type_expected(eb, expected, var_types);
                    if expected.is_none() {
                        // Untyped literal arm adopts the other arm's concrete scalar width,
                        // stripping any `alias ... where` refinement predicate (`DEF-178`: never
                        // unsoundly inherit a stricter refinement onto an unproved literal) while
                        // preserving unrefined transparent aliases for 4-way backend parity.
                        if (then_untyped_int && !else_untyped_int && self.is_int_ty(&else_ty))
                            || (then_untyped_float
                                && !else_untyped_float
                                && self.is_float_ty(&else_ty))
                        {
                            return if self.type_has_refined_alias(&else_ty) {
                                self.resolve_base_type(&else_ty)
                            } else {
                                else_ty
                            };
                        }
                        if (else_untyped_int && !then_untyped_int && self.is_int_ty(&then_ty))
                            || (else_untyped_float
                                && !then_untyped_float
                                && self.is_float_ty(&then_ty))
                        {
                            return if self.type_has_refined_alias(&then_ty) {
                                self.resolve_base_type(&then_ty)
                            } else {
                                then_ty
                            };
                        }
                    }
                    return self.join_branch_types(&then_ty, &else_ty);
                }
                if then_block.tail.is_some() {
                    let ty = self.infer_block_type_expected(then_block, expected, var_types);
                    if ty.display_name() != "Any" {
                        return ty;
                    }
                }
                named_ty("Unit")
            }
            ExprKind::Match { scrutinee, arms } => {
                let st = self.infer_expr_type(scrutinee, var_types);
                let mut surviving: Vec<(TypeExpr, bool, bool)> = Vec::new();
                for arm in arms {
                    if expr_always_diverges(&arm.body) {
                        continue;
                    }
                    let mut arm_vars = var_types.clone();
                    self.bind_match_arm_types(&st, arm, &mut arm_vars);
                    let aty = self.infer_expr_type_expected(&arm.body, expected, &arm_vars);
                    surviving.push((
                        aty,
                        Self::is_untyped_int_branch_expr(&arm.body),
                        Self::is_untyped_float_branch_expr(&arm.body),
                    ));
                }
                if surviving.is_empty() {
                    for arm in arms {
                        let mut arm_vars = var_types.clone();
                        self.bind_match_arm_types(&st, arm, &mut arm_vars);
                        let aty = self.infer_expr_type_expected(&arm.body, expected, &arm_vars);
                        if aty.display_name() != "Any" {
                            return aty;
                        }
                    }
                    return expected.cloned().unwrap_or_else(|| named_ty("Any"));
                }
                let typed_int_base = if expected.is_none() {
                    surviving.iter().find_map(|(t, ui, _)| {
                        (!ui && self.is_int_ty(t)).then(|| {
                            if self.type_has_refined_alias(t) {
                                self.resolve_base_type(t)
                            } else {
                                t.clone()
                            }
                        })
                    })
                } else {
                    None
                };
                let typed_float_base = if expected.is_none() {
                    surviving.iter().find_map(|(t, _, uf)| {
                        (!uf && self.is_float_ty(t)).then(|| {
                            if self.type_has_refined_alias(t) {
                                self.resolve_base_type(t)
                            } else {
                                t.clone()
                            }
                        })
                    })
                } else {
                    None
                };
                let mut acc: Option<TypeExpr> = None;
                for (aty, is_ui, is_uf) in surviving {
                    let eff = if is_ui
                        && let Some(ref b) = typed_int_base
                    {
                        b.clone()
                    } else if is_uf
                        && let Some(ref b) = typed_float_base
                    {
                        b.clone()
                    } else {
                        aty
                    };
                    acc = Some(match acc {
                        None => eff,
                        Some(prev) => self.join_branch_types(&prev, &eff),
                    });
                }
                acc.unwrap_or_else(|| named_ty("Any"))
            }
            _ => named_ty("Any"),
        }
    }

    fn is_untyped_int_branch_expr(expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Block(b) if b.stmts.is_empty() => {
                b.tail.as_deref().is_some_and(Self::is_untyped_int_branch_expr)
            }
            _ => is_untyped_int_expr(expr),
        }
    }

    fn is_untyped_float_branch_expr(expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Block(b) if b.stmts.is_empty() => b
                .tail
                .as_deref()
                .is_some_and(Self::is_untyped_float_branch_expr),
            _ => is_untyped_float_expr(expr),
        }
    }

    /// Walks the chain of transparent (non-`@distinct`) `type` aliases from `ty` down to its
    /// underlying base type, preserving each refinement alias hop (`[Pow2Align, Int]`).
    fn transparent_alias_chain(&self, ty: &TypeExpr) -> Vec<TypeExpr> {
        let mut chain = vec![ty.clone()];
        let mut cur = ty.clone();
        for _ in 0..16 {
            let TypeExpr::Named { name, args, .. } = &cur else {
                break;
            };
            let Some(alias) = self.defs.type_aliases.get(name) else {
                break;
            };
            if alias.is_distinct {
                break;
            }
            let next = instantiate_alias_base(alias, args);
            if next.display_name() == cur.display_name() {
                break;
            }
            chain.push(next.clone());
            cur = next;
        }
        chain
    }

    /// Returns `true` iff `ty` itself (along its transparent alias chain) or any nested type
    /// argument/element carries a transparent refinement alias (`where` predicate).
    fn type_has_refined_alias(&self, ty: &TypeExpr) -> bool {
        let mut cur = ty.clone();
        for _ in 0..16 {
            match &cur {
                TypeExpr::Named { name, args, .. } => {
                    if let Some(alias) = self.defs.type_aliases.get(name)
                        && !alias.is_distinct
                    {
                        if alias.predicate.is_some() {
                            return true;
                        }
                        let next = instantiate_alias_base(alias, args);
                        if next.display_name() == cur.display_name() {
                            return args.iter().any(|a| self.type_has_refined_alias(a));
                        }
                        cur = next;
                        continue;
                    }
                    return args.iter().any(|a| self.type_has_refined_alias(a));
                }
                TypeExpr::Tuple(es, _) => return es.iter().any(|e| self.type_has_refined_alias(e)),
                TypeExpr::Array { elem, .. } => return self.type_has_refined_alias(elem),
                _ => return false,
            }
        }
        false
    }

    /// Soundly joins two surviving branch types (`DEF-178`):
    /// - Identical types stay identical (`Pow2Align` ⊔ `Pow2Align` = `Pow2Align`);
    /// - Different transparent *refinement* aliases (`where` predicate) of a common base widen to
    ///   their lowest common ancestor (`Pow2Align` ⊔ `Int` = `Int`, `Pow2Align` ⊔ `PosInt` = `Int`),
    ///   NEVER keeping arm 0's stricter refinement predicate;
    /// - Non-refined types (unrefined aliases like `alias RR = R`, `Result[Int, Any]` vs
    ///   `Result[Int, Int64]`, etc.) keep exact first-non-`Any`-arm parity with Cranelift JIT,
    ///   LLVM AOT, and MIR (`evolve_round7..16`).
    pub(super) fn join_branch_types(&self, t1: &TypeExpr, t2: &TypeExpr) -> TypeExpr {
        let d1 = t1.display_name();
        let d2 = t2.display_name();
        if d1 == "Any" {
            return t2.clone();
        }
        if d2 == "Any" {
            return t1.clone();
        }
        if d1 == d2 {
            return t1.clone();
        }
        if !self.type_has_refined_alias(t1) && !self.type_has_refined_alias(t2) {
            return t1.clone();
        }
        let c1 = self.transparent_alias_chain(t1);
        let c2 = self.transparent_alias_chain(t2);
        let c2_names: Vec<String> = c2.iter().map(|t| t.display_name()).collect();
        for cand in &c1 {
            let cn = cand.display_name();
            if c2_names.iter().any(|n| n == &cn) {
                return cand.clone();
            }
        }
        let b1 = c1.last().unwrap_or(t1);
        let b2 = c2.last().unwrap_or(t2);
        match (b1, b2) {
            (
                TypeExpr::Named {
                    name: n1,
                    version: v1,
                    args: a1,
                    span: s1,
                },
                TypeExpr::Named {
                    name: n2,
                    args: a2,
                    ..
                },
            ) if n1 == n2 && a1.len() == a2.len() && !a1.is_empty() => TypeExpr::Named {
                name: n1.clone(),
                version: v1.clone(),
                args: a1
                    .iter()
                    .zip(a2.iter())
                    .map(|(x, y)| self.join_branch_types(x, y))
                    .collect(),
                span: *s1,
            },
            (TypeExpr::Tuple(e1, s1), TypeExpr::Tuple(e2, _)) if e1.len() == e2.len() => {
                TypeExpr::Tuple(
                    e1.iter()
                        .zip(e2.iter())
                        .map(|(x, y)| self.join_branch_types(x, y))
                        .collect(),
                    *s1,
                )
            }
            (
                TypeExpr::Array {
                    elem: e1,
                    len: l1,
                    span: s1,
                },
                TypeExpr::Array {
                    elem: e2,
                    len: l2,
                    ..
                },
            ) if l1 == l2 => TypeExpr::Array {
                elem: Box::new(self.join_branch_types(e1, e2)),
                len: *l1,
                span: *s1,
            },
            _ => t1.clone(),
        }
    }

    pub(super) fn infer_variant_ctor_type(
        &self,
        vi: &VariantInfo,
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> TypeExpr {
        if let Some(ed) = self.defs.enums.get(&vi.enum_name) {
            if !ed.type_params.is_empty() {
                let mut subst = BTreeMap::new();
                for (pty, a) in vi.payload_tys.iter().zip(args.iter()) {
                    let aty = self.infer_expr_type(&a.value, var_types);
                    self.unify_type_pattern(pty, &aty, &ed.type_params, &mut subst);
                }
                let targs: Vec<TypeExpr> = ed
                    .type_params
                    .iter()
                    .map(|tp| subst.get(tp).cloned().unwrap_or_else(|| named_ty("Any")))
                    .collect();
                return generic_ty(&vi.enum_name, targs);
            }
        }
        named_ty(&vi.enum_name)
    }

    pub(super) fn resolve_variant_payload_tys(&self, scrutinee_base: &TypeExpr, variant_name: &str) -> Vec<TypeExpr> {
        let short = variant_name.rsplit('.').next().unwrap_or(variant_name);
        if short == "Some" {
            if let TypeExpr::Named { name: tn, args, .. } = scrutinee_base {
                if tn == "Option" && !args.is_empty() {
                    return vec![args[0].clone()];
                }
            }
            return vec![named_ty("Any")];
        }
        if short == "Ok" {
            if let TypeExpr::Named { name: tn, args, .. } = scrutinee_base {
                if tn == "Result" && !args.is_empty() {
                    return vec![args[0].clone()];
                }
            }
            return vec![named_ty("Any")];
        }
        if short == "Err" {
            if let TypeExpr::Named { name: tn, args, .. } = scrutinee_base {
                if tn == "Result" && args.len() >= 2 {
                    return vec![args[1].clone()];
                }
            }
            return vec![named_ty("Any")];
        }
        let scrutinee_vi = if let TypeExpr::Named { name: tn, .. } = scrutinee_base {
            let qualified = format!("{}.{}", tn, short);
            self.defs.enum_variants.get(&qualified).or_else(|| {
                let tn_short = strip_pkg_prefix(tn);
                self.defs.enum_variants_by_name.get(short).and_then(|cands| {
                    cands.iter().find(|c| {
                        c.enum_name == *tn || strip_pkg_prefix(&c.enum_name) == tn_short
                    })
                })
            })
        } else {
            None
        };
        if let Some(vi) = scrutinee_vi
            .or_else(|| self.defs.enum_variants.get(variant_name))
            .or_else(|| {
                match self.resolve_enum_variant(short, Some(scrutinee_base), Span::new(0, 0, 0, 0)) {
                    ResolvedVariant::Found(v) => Some(v),
                    _ => self.defs.enum_variants.get(short),
                }
            })
        {
            if let Some(ed) = self.defs.enums.get(&vi.enum_name) {
                if !ed.type_params.is_empty() {
                    if let TypeExpr::Named { args, .. } = scrutinee_base {
                        if !args.is_empty() {
                            let mut subst = BTreeMap::new();
                            for (tp, ta) in ed.type_params.iter().zip(args.iter()) {
                                subst.insert(tp.clone(), ta.clone());
                            }
                            return vi
                                .payload_tys
                                .iter()
                                .map(|pty| subst_type_expr(pty, &subst))
                                .collect();
                        }
                    }
                }
            }
            return vi.payload_tys.clone();
        }
        Vec::new()
    }

    pub(super) fn bind_pattern_types(
        &self,
        scrutinee_ty: &TypeExpr,
        pat: &Pattern,
        arm_vars: &mut BTreeMap<String, TypeExpr>,
    ) {
        let base = self.resolve_base_type(scrutinee_ty);
        match pat {
            Pattern::Ident(name, _) => {
                if name != "_" {
                    arm_vars.insert(name.clone(), scrutinee_ty.clone());
                }
            }
            Pattern::Tuple(pats, _) => {
                if let TypeExpr::Tuple(elems, _) = &base {
                    for (i, sp) in pats.iter().enumerate() {
                        let ety = elems.get(i).cloned().unwrap_or_else(|| named_ty("Any"));
                        self.bind_pattern_types(&ety, sp, arm_vars);
                    }
                } else {
                    for sp in pats {
                        self.bind_pattern_types(&named_ty("Any"), sp, arm_vars);
                    }
                }
            }
            Pattern::Variant { name, binding: Some(bname), .. } => {
                if bname != "_" {
                    let ptys = self.resolve_variant_payload_tys(&base, name);
                    let ty = ptys.into_iter().next().unwrap_or_else(|| named_ty("Any"));
                    arm_vars.insert(bname.clone(), ty);
                }
            }
            Pattern::VariantMulti { name, patterns, .. } => {
                let ptys = self.resolve_variant_payload_tys(&base, name);
                for (i, sp) in patterns.iter().enumerate() {
                    let pty = ptys.get(i).cloned().unwrap_or_else(|| named_ty("Any"));
                    self.bind_pattern_types(&pty, sp, arm_vars);
                }
            }
            Pattern::Record { name, fields, .. } => {
                if let Some((ed, vd, scrut_args)) =
                    self.resolve_enum_variant_in_pattern(&base, name)
                {
                    let mut subst = BTreeMap::new();
                    for (tp, arg) in ed.type_params.iter().zip(scrut_args.iter()) {
                        subst.insert(tp.clone(), arg.clone());
                    }
                    for (fname, sp) in fields {
                        let fty = vd
                            .fields
                            .iter()
                            .find(|f| f.name == *fname)
                            .map(|f| {
                                if subst.is_empty() {
                                    f.ty.clone()
                                } else {
                                    subst_type_expr(&f.ty, &subst)
                                }
                            })
                            .unwrap_or_else(|| named_ty("Any"));
                        self.bind_pattern_types(&fty, sp, arm_vars);
                    }
                    return;
                }
                let leaf = name.rsplit('.').next().unwrap_or(name);
                let rec_decl = self
                    .defs.records
                    .get(name)
                    .or_else(|| self.defs.records.get(leaf))
                    .cloned();
                let mut subst = BTreeMap::new();
                if let (Some(rd), TypeExpr::Named { args, .. }) = (&rec_decl, &base) {
                    for (tp, arg) in rd.type_params.iter().zip(args.iter()) {
                        subst.insert(tp.clone(), arg.clone());
                    }
                }
                for (fname, sp) in fields {
                    let fty = rec_decl
                        .as_ref()
                        .and_then(|rd| rd.fields.iter().find(|f| f.name == *fname))
                        .map(|f| {
                            if subst.is_empty() {
                                f.ty.clone()
                            } else {
                                subst_type_expr(&f.ty, &subst)
                            }
                        })
                        .unwrap_or_else(|| named_ty("Any"));
                    self.bind_pattern_types(&fty, sp, arm_vars);
                }
            }
            Pattern::Range { .. } => {}
            Pattern::Bind { name, pat, .. } => {
                if name != "_" {
                    arm_vars.insert(name.clone(), scrutinee_ty.clone());
                }
                self.bind_pattern_types(scrutinee_ty, pat, arm_vars);
            }
            _ => {}
        }
    }

    pub(super) fn bind_match_arm_types(
        &self,
        scrutinee_ty: &TypeExpr,
        arm: &MatchArm,
        arm_vars: &mut BTreeMap<String, TypeExpr>,
    ) {
        for p in &arm.patterns {
            self.bind_pattern_types(scrutinee_ty, p, arm_vars);
        }
    }

}
