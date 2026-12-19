use super::*;

pub(crate) fn raw_smt_field_path(expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::Ident(base) => Some(base.clone()),
        ExprKind::Field { target, field } => {
            Some(format!("{}.{}", raw_smt_field_path(target)?, field))
        }
        ExprKind::TupleIndex { target, index } => {
            Some(format!("{}.{}", raw_smt_field_path(target)?, index))
        }
        _ => None,
    }
}

pub(crate) fn resolve_smt_field_path(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
) -> Option<(String, bool)> {
    if let Some(raw) = raw_smt_field_path(expr) {
        if let Some(rep) = subst.get(&raw) {
            return Some((rep.clone(), true));
        }
    }
    match &expr.kind {
        ExprKind::Ident(base) => {
            if let Some(rep) = subst.get(base) {
                Some((rep.clone(), true))
            } else {
                Some((base.clone(), false))
            }
        }
        ExprKind::Field { target, field } => {
            let (prefix, _) = resolve_smt_field_path(target, subst)?;
            let full = format!("{}.{}", prefix, field);
            if let Some(rep) = subst.get(&full) {
                Some((rep.clone(), true))
            } else {
                Some((full, false))
            }
        }
        ExprKind::TupleIndex { target, index } => {
            let (prefix, _) = resolve_smt_field_path(target, subst)?;
            let full = format!("{}.{}", prefix, index);
            if let Some(rep) = subst.get(&full) {
                Some((rep.clone(), true))
            } else {
                Some((full, false))
            }
        }
        _ => None,
    }
}

pub fn smt_ident(name: &str) -> String {
    if name == "_" {
        return "__tn_discard".into();
    }
    let flat = name.replace('.', "__");
    if matches!(
        flat.as_str(),
        "is" | "as"
            | "let"
            | "match"
            | "forall"
            | "exists"
            | "select"
            | "store"
            | "ite"
            | "par"
            | "assert"
            | "div"
            | "mod"
            | "abs"
            | "not"
            | "and"
            | "or"
            | "xor"
    ) {
        return format!("__tn_kw_{}", flat);
    }
    flat
}

/// Normalizes a substitution value to its canonical SMT token form (`smt_ident` for bare names,
/// verbatim for compound S-expressions `(...)`), matching `ExprKind::Ident` encoding so capture
/// detection and freshness checks never desynchronize on reserved SMT keywords like `select`!
pub(in crate::smt) fn subst_val_to_smt(val: &str) -> String {
    if val.starts_with('(') {
        val.to_string()
    } else {
        smt_ident(val)
    }
}

pub(in crate::smt) fn order_pure_fns(fns: &BTreeMap<String, FnDecl>) -> Vec<FnDecl> {
    let mut visited = std::collections::BTreeSet::new();
    let mut out = Vec::new();
    pub(in crate::smt) fn visit(
        name: &str,
        fns: &BTreeMap<String, FnDecl>,
        visited: &mut std::collections::BTreeSet<String>,
        out: &mut Vec<FnDecl>,
    ) {
        if visited.contains(name) {
            return;
        }
        visited.insert(name.to_string());
        if let Some(f) = fns.get(name) {
            let mut deps = Vec::new();
            collect_calls_in_block(&f.body, &mut deps);
            for d in deps {
                if fns.contains_key(&d) {
                    visit(&d, fns, visited, out);
                }
            }
            out.push(f.clone());
        }
    }
    for name in fns.keys() {
        visit(name, fns, &mut visited, &mut out);
    }
    out
}

struct CallNameCollector<'a>(&'a mut Vec<String>);

impl<'ast> AstVisitor<'ast> for CallNameCollector<'_> {
    fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
    fn visit_pattern(&mut self, _: &'ast Pattern) {}
    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        match stmt {
            Stmt::Let { .. }
            | Stmt::LetTuple { .. }
            | Stmt::LetRecord { .. }
            | Stmt::Return { .. }
            | Stmt::Expr { .. }
            | Stmt::Assign { .. } => walk_stmt(self, stmt),
            _ => {}
        }
    }
    fn visit_expr(&mut self, expr: &'ast Expr) {
        if let ExprKind::Call { callee, args } = &expr.kind {
            if let ExprKind::Ident(s) = &callee.kind {
                self.0.push(s.clone());
            }
            for a in args {
                self.visit_expr(&a.value);
            }
            return;
        }
        walk_expr(self, expr);
    }
}

pub(crate) fn collect_calls_in_block(blk: &Block, out: &mut Vec<String>) {
    CallNameCollector(out).visit_block(blk);
}

/// Resolves `ty` through any chain of `type_aliases` (instantiating generic aliases) to its base named type identifier.
pub fn resolve_alias_base_name(
    ty: &TypeExpr,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
) -> Option<String> {
    let mut cur = ty.clone();
    for _ in 0..16 {
        match cur {
            TypeExpr::Named { name, args, .. } => {
                if let Some(alias) = type_aliases.get(&name) {
                    cur = taut_syntax::instantiate_alias_base(alias, &args);
                    continue;
                }
                if args.is_empty() {
                    return Some(name);
                }
                return None;
            }
            _ => return None,
        }
    }
    None
}

fn is_smt_int_base_name(name: &str) -> bool {
    matches!(
        name,
        "Int"
            | "Int8"
            | "Int16"
            | "Int32"
            | "Int64"
            | "UInt8"
            | "UInt16"
            | "UInt32"
            | "UInt64"
            | "Byte"
            | "Char"
    )
}

fn name_mentions_any(name: &str, names: &BTreeSet<&str>) -> bool {
    names.contains(name)
        || name
            .split(['.', ':'])
            .any(|seg| !seg.is_empty() && names.contains(seg))
}

fn any_type_expr_name(ty: &TypeExpr, pred: impl FnMut(&str) -> bool) -> bool {
    struct Finder<F> {
        pred: F,
        found: bool,
    }
    impl<'ast, F: FnMut(&str) -> bool> AstVisitor<'ast> for Finder<F> {
        fn visit_expr(&mut self, _: &'ast Expr) {}
        fn visit_type_expr(&mut self, ty: &'ast TypeExpr) {
            if self.found {
                return;
            }
            if let Some((_, val)) = ty.as_named_arg() {
                self.visit_type_expr(val);
                return;
            }
            match ty {
                TypeExpr::Named { name, .. } | TypeExpr::Dyn { interface: name, .. }
                    if (self.pred)(name) =>
                {
                    self.found = true;
                    return;
                }
                _ => {}
            }
            walk_type_expr(self, ty);
        }
    }
    let mut v = Finder { pred, found: false };
    v.visit_type_expr(ty);
    v.found
}

fn type_expr_mentions_any(ty: &TypeExpr, names: &BTreeSet<&str>) -> bool {
    any_type_expr_name(ty, |n| name_mentions_any(n, names))
}

fn type_expr_has_dotted_mention(ty: &TypeExpr, names: &BTreeSet<&str>) -> bool {
    any_type_expr_name(ty, |n| {
        (n.contains('.') || n.contains(':')) && name_mentions_any(n, names)
    })
}

fn type_expr_has_dotted_name(ty: &TypeExpr) -> bool {
    any_type_expr_name(ty, |n| n.contains('.') || n.contains(':'))
}

fn expr_contains_inner_binder(expr: &Expr) -> bool {
    struct InnerBinderFinder(bool);
    impl<'ast> AstVisitor<'ast> for InnerBinderFinder {
        fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
        fn visit_pattern(&mut self, _: &'ast Pattern) {}
        fn visit_stmt(&mut self, stmt: &'ast Stmt) {
            if self.0 {
                return;
            }
            if matches!(
                stmt,
                Stmt::Let { .. }
                    | Stmt::LetTuple { .. }
                    | Stmt::LetRecord { .. }
                    | Stmt::For { .. }
                    | Stmt::While { .. }
            ) {
                self.0 = true;
                return;
            }
            walk_stmt(self, stmt);
        }
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if self.0 {
                return;
            }
            if matches!(
                expr.kind,
                ExprKind::Quantifier { .. }
                    | ExprKind::Lambda { .. }
                    | ExprKind::Match { .. }
                    | ExprKind::ComptimeFor { .. }
                    | ExprKind::QuoteExpr(_)
                    | ExprKind::QuoteItems(_)
                    | ExprKind::QuoteMatchArms(_)
            ) {
                self.0 = true;
                return;
            }
            walk_expr(self, expr);
        }
    }
    let mut v = InnerBinderFinder(false);
    v.visit_expr(expr);
    v.0
}

fn expr_has_no_residual_params(
    expr: &Expr,
    replaced_tps: &BTreeSet<&str>,
    all_tps: &BTreeSet<&str>,
) -> bool {
    if replaced_tps.is_empty() && all_tps.is_empty() {
        return true;
    }
    struct NoResidualParams<'a> {
        replaced_tps: &'a BTreeSet<&'a str>,
        all_tps: &'a BTreeSet<&'a str>,
        ok: bool,
    }
    impl<'ast> AstVisitor<'ast> for NoResidualParams<'_> {
        fn visit_pattern(&mut self, _: &'ast Pattern) {}
        fn visit_stmt(&mut self, _: &'ast Stmt) {
            self.ok = false;
        }
        fn visit_type_expr(&mut self, ty: &'ast TypeExpr) {
            if self.ok && type_expr_mentions_any(ty, self.all_tps) {
                self.ok = false;
            }
        }
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if !self.ok {
                return;
            }
            match &expr.kind {
                ExprKind::Ident(s) => {
                    if name_mentions_any(s, self.replaced_tps) {
                        self.ok = false;
                    }
                }
                ExprKind::RecordLit { name, .. } => {
                    if name_mentions_any(name, self.all_tps) {
                        self.ok = false;
                        return;
                    }
                    walk_expr(self, expr);
                }
                ExprKind::Lambda { .. }
                | ExprKind::RecordUpdate { .. }
                | ExprKind::ArrayRepeat { .. }
                | ExprKind::Comptime(_)
                | ExprKind::ComptimeIf { .. }
                | ExprKind::ComptimeFor { .. }
                | ExprKind::MacroCall { .. }
                | ExprKind::QuoteExpr(_)
                | ExprKind::QuoteItems(_)
                | ExprKind::QuoteMatchArms(_)
                | ExprKind::Match { .. }
                | ExprKind::Quantifier { .. } => self.ok = false,
                _ => walk_expr(self, expr),
            }
        }
    }
    let mut v = NoResidualParams {
        replaced_tps,
        all_tps,
        ok: true,
    };
    v.visit_expr(expr);
    v.ok
}

/// Unwraps up to 16 generic or non-generic `type_aliases` hops, instantiating generic type
/// arguments and collecting every encountered `(alias_name, where_predicate)` along the chain.
/// Fails closed (`Err`) on cycles, alias chains exceeding 16 hops, incomplete/duplicate/undeclared
/// generic arguments, residual unsubstituted type parameters, or capture-prone generic predicates.
pub(in crate::smt) fn unwrap_smt_type_aliases(
    ty: &TypeExpr,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
) -> Result<(TypeExpr, Vec<(String, Expr)>), String> {
    let mut cur = ty.clone();
    let mut predicates = Vec::new();
    let mut accum_all_tps: BTreeSet<String> = BTreeSet::new();
    let mut accum_replaced_tps: BTreeSet<String> = BTreeSet::new();
    for _ in 0..16 {
        if let TypeExpr::Named { name, args, .. } = &cur
            && let Some(alias) = type_aliases.get(name)
        {
            if alias.type_params.is_empty() && !args.is_empty() {
                return Err(format!(
                    "unexpected generic arguments for non-generic type alias `{}` in SMT",
                    name
                ));
            }
            let tp_set: BTreeSet<&str> = alias.type_params.iter().map(String::as_str).collect();
            for tp in &alias.type_params {
                accum_all_tps.insert(tp.clone());
            }
            if !alias.type_params.is_empty() {
                if alias.type_params.iter().any(|tp| tp == "self") {
                    return Err(format!(
                        "type alias `{}` cannot declare generic parameter named `self` in SMT",
                        name
                    ));
                }
                if alias.variadic_param.is_some() {
                    return Err(format!(
                        "variadic type alias `{}` unsupported in SMT",
                        name
                    ));
                }
                if alias.variadic_param.is_none() && args.len() > alias.type_params.len() {
                    return Err(format!(
                        "too many generic arguments for type alias `{}` in SMT",
                        name
                    ));
                }
                let mut seen_named_args: BTreeSet<&str> = BTreeSet::new();
                let mut positional_count = 0usize;
                for arg in args {
                    if let Some((k, _)) = arg.as_named_arg() {
                        if k == "self" || !tp_set.contains(k) || !seen_named_args.insert(k) {
                            return Err(format!(
                                "invalid or duplicate named generic argument `{}` for type alias `{}` in SMT",
                                k, name
                            ));
                        }
                    } else {
                        positional_count += 1;
                    }
                }
                for (idx, tp) in alias.type_params.iter().enumerate() {
                    if alias.variadic_param.as_deref() == Some(tp.as_str()) {
                        break;
                    }
                    if idx < positional_count && seen_named_args.contains(tp.as_str()) {
                        return Err(format!(
                            "duplicate positional and named generic argument `{}` for type alias `{}` in SMT",
                            tp, name
                        ));
                    }
                }
                let (bindings, _) = taut_syntax::resolve_type_args(
                    &alias.type_params,
                    &alias.type_param_defaults,
                    alias.variadic_param.as_deref(),
                    args,
                );
                for tp in &alias.type_params {
                    if alias.variadic_param.as_deref() == Some(tp.as_str()) {
                        continue;
                    }
                    let Some(bound_ty) = bindings.get(tp) else {
                        return Err(format!(
                            "incomplete generic arguments for type alias `{}` (missing `{}`) in SMT",
                            name, tp
                        ));
                    };
                    // Reject uninstantiated default type expressions referencing another parameter.
                    if alias.type_param_defaults.get(tp) == Some(bound_ty)
                        && !args.iter().any(|a| a == bound_ty)
                        && type_expr_mentions_any(bound_ty, &tp_set)
                    {
                        return Err(format!(
                            "unresolved dependent default for `{}` on type alias `{}` in SMT",
                            tp, name
                        ));
                    }
                    let is_identity = matches!(
                        bound_ty,
                        TypeExpr::Named { name: bn, args: ba, .. } if ba.is_empty() && bn == tp
                    );
                    if !is_identity {
                        accum_replaced_tps.insert(tp.clone());
                    }
                }
                if let Some(raw_pred) = &alias.predicate {
                    let self_set: BTreeSet<&str> = ["self"].into_iter().collect();
                    for bound_ty in bindings.values() {
                        if type_expr_mentions_any(bound_ty, &self_set) {
                            return Err(format!(
                                "generic argument referencing `self` in refined type alias `{}` unsupported in SMT",
                                name
                            ));
                        }
                        if type_expr_has_dotted_name(bound_ty) {
                            return Err(format!(
                                "dotted/projected generic argument `{:?}` in refined type alias `{}` unsupported in SMT",
                                bound_ty, name
                            ));
                        }
                    }
                    if expr_contains_inner_binder(raw_pred) {
                        return Err(format!(
                            "generic type alias `{}` refinement predicate with inner binders unsupported in SMT",
                            name
                        ));
                    }
                    let mut raw_idents = BTreeSet::new();
                    collect_smt_idents_expr(raw_pred, &mut raw_idents);
                    for tp in &alias.type_params {
                        if raw_idents.contains(tp) {
                            let valid_const_arg = matches!(
                                bindings.get(tp),
                                Some(TypeExpr::Named { name: arg_n, args: arg_a, .. })
                                    if arg_a.is_empty() && !arg_n.is_empty()
                            );
                            if !valid_const_arg {
                                return Err(format!(
                                    "non-scalar generic argument for `{}` in refinement predicate of `{}`",
                                    tp, name
                                ));
                            }
                        }
                    }
                }
            }
            let all_tps_refs: BTreeSet<&str> = accum_all_tps.iter().map(String::as_str).collect();
            let replaced_tps_refs: BTreeSet<&str> =
                accum_replaced_tps.iter().map(String::as_str).collect();
            if let Some(raw_pred) = &alias.predicate {
                let empty_tps: BTreeSet<&str> = BTreeSet::new();
                if !all_tps_refs.is_empty()
                    && !expr_has_no_residual_params(raw_pred, &empty_tps, &all_tps_refs)
                {
                    return Err(format!(
                        "type-parameterized cast/generic-inst/record or unsupported shape in refinement predicate on type alias `{}`",
                        name
                    ));
                }
                let Some(pred) = taut_syntax::instantiate_alias_predicate(alias, args) else {
                    return Err(format!(
                        "failed to instantiate refinement predicate on type alias `{}`",
                        name
                    ));
                };
                if !expr_has_no_residual_params(&pred, &replaced_tps_refs, &all_tps_refs) {
                    return Err(format!(
                        "unsubstituted generic parameter in refinement predicate on type alias `{}`",
                        name
                    ));
                }
                predicates.push((name.clone(), pred));
            }
            let next_cur = taut_syntax::instantiate_alias_base(alias, args);
            if (!replaced_tps_refs.is_empty()
                && type_expr_mentions_any(&next_cur, &replaced_tps_refs))
                || (!all_tps_refs.is_empty()
                    && type_expr_has_dotted_mention(&next_cur, &all_tps_refs))
            {
                return Err(format!(
                    "unsubstituted or projected generic parameter in base type of alias `{}` in SMT",
                    name
                ));
            }
            cur = next_cur;
            continue;
        }
        return Ok((cur, predicates));
    }
    if let TypeExpr::Named { name, .. } = &cur
        && type_aliases.contains_key(name)
    {
        return Err(format!(
            "type alias chain starting at `{:?}` exceeds 16-hop SMT resolution limit",
            ty
        ));
    }
    Ok((cur, predicates))
}

pub fn type_to_smt_sort_enum_with_aliases(
    ty: &TypeExpr,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
) -> Result<SmtSort, String> {
    let (base_ty, _) = unwrap_smt_type_aliases(ty, type_aliases)?;
    let TypeExpr::Named { name, args, .. } = &base_ty else {
        return Err(format!("unsupported SMT sort {:?}", ty));
    };
    if name == "Option" && args.len() == 1 {
        let (inner, _) = unwrap_smt_type_aliases(&args[0], type_aliases)?;
        if matches!(
            &inner,
            TypeExpr::Named { name, args, .. } if args.is_empty() && is_smt_int_base_name(name)
        ) {
            return Ok(SmtSort::OptionInt);
        }
        return Err(format!("unsupported SMT sort {:?}", ty));
    }
    if name == "Result" && args.len() == 2 {
        let (ok_ty, _) = unwrap_smt_type_aliases(&args[0], type_aliases)?;
        let (err_ty, _) = unwrap_smt_type_aliases(&args[1], type_aliases)?;
        if matches!(
            &ok_ty,
            TypeExpr::Named { name, args, .. } if args.is_empty() && is_smt_int_base_name(name)
        ) && matches!(
            &err_ty,
            TypeExpr::Named { name, args, .. } if args.is_empty() && is_smt_int_base_name(name)
        ) {
            return Ok(SmtSort::ResultInt);
        }
        return Err(format!("unsupported SMT sort {:?}", ty));
    }
    if matches!(name.as_str(), "GhostSeq" | "GhostSet" | "GhostMultiset") && args.len() == 1 {
        let (inner, _) = unwrap_smt_type_aliases(&args[0], type_aliases)?;
        if matches!(
            &inner,
            TypeExpr::Named { name, args, .. } if args.is_empty() && is_smt_int_base_name(name)
        ) {
            return Ok(match name.as_str() {
                "GhostSeq" => SmtSort::IntSeq,
                "GhostSet" => SmtSort::IntSet,
                _ => SmtSort::IntMultiset,
            });
        }
        return Err(format!("unsupported SMT sort {:?}", ty));
    }
    if name == "GhostMap" && args.len() == 2 {
        let (k_ty, _) = unwrap_smt_type_aliases(&args[0], type_aliases)?;
        let (v_ty, _) = unwrap_smt_type_aliases(&args[1], type_aliases)?;
        if matches!(
            &k_ty,
            TypeExpr::Named { name, args, .. } if args.is_empty() && is_smt_int_base_name(name)
        ) && matches!(
            &v_ty,
            TypeExpr::Named { name, args, .. } if args.is_empty() && is_smt_int_base_name(name)
        ) {
            return Ok(SmtSort::IntArray);
        }
        return Err(format!("unsupported SMT sort {:?}", ty));
    }
    if !args.is_empty() {
        return Err(format!("unsupported SMT sort {:?}", ty));
    }
    match name.as_str() {
        "Bool" => Ok(SmtSort::Bool),
        "Float" | "Float64" => Ok(SmtSort::Float64),
        "Float32" => Ok(SmtSort::Float32),
        "Option" | "Result" | "GhostSeq" | "GhostMap" | "GhostSet" | "GhostMultiset" => {
            Err(format!("container type `{}` missing required type arguments in SMT", name))
        }
        "Float16" | "BFloat16" | "Text" | "String" | "Any" => {
            Err(format!("unsupported SMT sort `{}`", name))
        }
        _ => Ok(SmtSort::Int),
    }
}

pub fn fn_param_sorts_for_decl_with_aliases(
    f: &FnDecl,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
) -> Option<Vec<SmtSort>> {
    let mut ps = Vec::with_capacity(f.params.len());
    for p in &f.params {
        ps.push(type_to_smt_sort_enum_with_aliases(&p.ty, type_aliases).ok()?);
    }
    Some(ps)
}

pub fn fn_param_sorts_from_map_with_aliases(
    pure_fns: &BTreeMap<String, FnDecl>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
) -> BTreeMap<String, Vec<SmtSort>> {
    pure_fns
        .iter()
        .filter_map(|(name, f)| {
            Some((
                name.clone(),
                fn_param_sorts_for_decl_with_aliases(f, type_aliases)?,
            ))
        })
        .collect()
}

pub fn fn_param_sorts_for_decl(f: &FnDecl) -> Option<Vec<SmtSort>> {
    fn_param_sorts_for_decl_with_aliases(f, &BTreeMap::new())
}

pub fn fn_param_sorts_from_map(
    pure_fns: &BTreeMap<String, FnDecl>,
) -> BTreeMap<String, Vec<SmtSort>> {
    fn_param_sorts_from_map_with_aliases(pure_fns, &BTreeMap::new())
}

pub fn can_encode_pure_fn(f: &FnDecl) -> bool {
    can_encode_pure_fn_with_env(f, &BTreeMap::new(), &BTreeMap::new())
}

pub fn can_encode_pure_fn_with_real_fns(f: &FnDecl, real_fns: &BTreeSet<String>) -> bool {
    let fns: BTreeMap<String, SmtSort> = real_fns
        .iter()
        .map(|n| (n.clone(), SmtSort::Float64))
        .collect();
    encode_pure_fn_with_aliases(f, &fns, &BTreeMap::new(), &BTreeMap::new()).is_ok()
}

pub fn can_encode_pure_fn_with_float_fns(
    f: &FnDecl,
    float_fns: &BTreeMap<String, SmtSort>,
) -> bool {
    encode_pure_fn_with_aliases(f, float_fns, &BTreeMap::new(), &BTreeMap::new()).is_ok()
}

pub fn can_encode_pure_fn_with_env(
    f: &FnDecl,
    float_fns: &BTreeMap<String, SmtSort>,
    fn_param_sorts: &BTreeMap<String, Vec<SmtSort>>,
) -> bool {
    encode_pure_fn_with_aliases(f, float_fns, fn_param_sorts, &BTreeMap::new()).is_ok()
}

pub fn can_encode_pure_fn_with_aliases(
    f: &FnDecl,
    float_fns: &BTreeMap<String, SmtSort>,
    fn_param_sorts: &BTreeMap<String, Vec<SmtSort>>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
) -> bool {
    encode_pure_fn_with_aliases(f, float_fns, fn_param_sorts, type_aliases).is_ok()
}

pub fn pure_fn_callees(f: &FnDecl) -> Vec<String> {
    let mut deps = Vec::new();
    collect_calls_in_block(&f.body, &mut deps);
    deps
}

pub(in crate::smt) fn collect_prefixed_symbols(s: &str, prefix: &str, out: &mut BTreeSet<String>) {
    let bytes = s.as_bytes();
    let needle = prefix.as_bytes();
    let mut i = 0;
    while i + needle.len() <= bytes.len() {
        let at_word_start =
            i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
        if at_word_start && &bytes[i..i + needle.len()] == needle {
            let mut end = i + needle.len();
            while end < bytes.len()
                && (bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_')
            {
                end += 1;
            }
            if end > i + needle.len() {
                if let Ok(tok) = std::str::from_utf8(&bytes[i..end]) {
                    out.insert(tok.to_string());
                }
            }
            i = end;
        } else {
            i += 1;
        }
    }
}

pub(in crate::smt) fn is_fn_opaque(f: &FnDecl) -> bool {
    f.attrs.iter().any(|a| {
        let n = a.name.as_str();
        n == "verify.opaque" || n == "opaque" || n.ends_with(".opaque")
    })
}

pub(in crate::smt) fn encode_opaque_pure_fn_decl(
    f: &FnDecl,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
) -> Result<String, String> {
    if !f.is_pure {
        return Err("non-pure function".into());
    }
    let ret_sort_enum = match &f.ret_ty {
        Some(t) => type_to_smt_sort_enum_with_aliases(t, type_aliases)?,
        None => return Err("unit function".into()),
    };
    let mut param_sorts = Vec::with_capacity(f.params.len());
    for p in &f.params {
        let s_enum = type_to_smt_sort_enum_with_aliases(&p.ty, type_aliases)?;
        param_sorts.push(s_enum.as_str());
    }
    Ok(format!(
        "(declare-fun {} ({}) {})",
        smt_ident(&f.name),
        param_sorts.join(" "),
        ret_sort_enum.as_str()
    ))
}

pub(in crate::smt) fn is_ghost_view_ctor_target(target: &Expr, field: &str, arg_len: usize) -> bool {
    if field != "empty" || arg_len != 0 {
        return false;
    }
    ghost_view_kind_of_type_expr(target).is_some()
}

pub(in crate::smt) fn ghost_view_kind_of_type_expr(target: &Expr) -> Option<SmtSort> {
    let name = match &target.kind {
        ExprKind::Ident(n) => n.as_str(),
        ExprKind::GenericInst { expr, .. } => match &expr.kind {
            ExprKind::Ident(n) => n.as_str(),
            _ => return None,
        },
        _ => return None,
    };
    match name {
        "GhostSeq" => Some(SmtSort::IntSeq),
        "GhostMap" => Some(SmtSort::IntArray),
        "GhostSet" => Some(SmtSort::IntSet),
        "GhostMultiset" => Some(SmtSort::IntMultiset),
        _ => None,
    }
}

pub(in crate::smt) fn is_ghost_view_method_name(field: &str, arg_len: usize) -> bool {
    matches!(
        (field, arg_len),
        ("push", 1)
            | ("get", 1)
            | ("set", 2)
            | ("concat", 1)
            | ("slice", 2)
            | ("insert", 1 | 2)
            | ("remove", 1)
            | ("contains", 1)
            | ("union", 1)
            | ("intersect", 1)
            | ("subset", 1)
            | ("count", 1)
    )
}

pub(in crate::smt) fn infer_ghost_view_sort(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
    var_sorts: &BTreeMap<String, SmtSort>,
) -> Option<SmtSort> {
    match &expr.kind {
        ExprKind::Ident(s) => {
            if let Some(rep) = subst.get(s) {
                if let Some(&sr) = var_sorts.get(rep).or_else(|| var_sorts.get(&smt_ident(rep))) {
                    if sr.is_ghost_view() {
                        return Some(sr);
                    }
                }
            }
            var_sorts
                .get(s)
                .or_else(|| var_sorts.get(&smt_ident(s)))
                .copied()
                .filter(|sr| sr.is_ghost_view())
        }
        ExprKind::Field { target, field } => {
            if let Some((full, _)) = resolve_smt_field_path(expr, subst) {
                if let Some(&sr) = var_sorts.get(&full).or_else(|| var_sorts.get(&smt_ident(&full))) {
                    if sr.is_ghost_view() {
                        return Some(sr);
                    }
                }
            }
            if let ExprKind::Ident(b) = &target.kind {
                let raw = format!("{}.{}", b, field);
                if let Some(&sr) = var_sorts.get(&raw).or_else(|| var_sorts.get(&smt_ident(&raw))) {
                    if sr.is_ghost_view() {
                        return Some(sr);
                    }
                }
            }
            None
        }
        ExprKind::Old(inner) => {
            if let Ok(rewritten) = rewrite_old_inner_expr(inner, subst, &BTreeMap::new()) {
                if let Some(sr) = infer_ghost_view_sort(&rewritten, subst, var_sorts) {
                    return Some(sr);
                }
            }
            match &inner.kind {
                ExprKind::Ident(s) => {
                    let old_k = format!("old__{}", s);
                    var_sorts
                        .get(&old_k)
                        .copied()
                        .filter(|sr| sr.is_ghost_view())
                        .or_else(|| infer_ghost_view_sort(inner, subst, var_sorts))
                }
                ExprKind::Field { target, field } => {
                    if let ExprKind::Ident(b) = &target.kind {
                        let old_k = format!("old__{}__{}", b, field);
                        if let Some(&sr) = var_sorts.get(&old_k) {
                            if sr.is_ghost_view() {
                                return Some(sr);
                            }
                        }
                    }
                    infer_ghost_view_sort(inner, subst, var_sorts)
                }
                _ => infer_ghost_view_sort(inner, subst, var_sorts),
            }
        }
        ExprKind::Call { callee, args } => {
            if is_list_view_call(callee, args.len()) {
                return Some(SmtSort::IntSeq);
            }
            if let ExprKind::Field { target, field } = &callee.kind {
                if field == "empty" && args.is_empty() {
                    return ghost_view_kind_of_type_expr(target);
                }
                match (field.as_str(), args.len()) {
                    ("push" | "set" | "concat" | "slice", _) => {
                        infer_ghost_view_sort(target, subst, var_sorts)
                            .filter(|s| *s == SmtSort::IntSeq)
                    }
                    ("insert", 2) => infer_ghost_view_sort(target, subst, var_sorts)
                        .filter(|s| *s == SmtSort::IntArray),
                    ("insert" | "remove" | "union" | "intersect", 1) => {
                        infer_ghost_view_sort(target, subst, var_sorts)
                    }
                    _ => None,
                }
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(in crate::smt) fn encode_pure_fn_with_aliases(
    f: &FnDecl,
    float_fns: &BTreeMap<String, SmtSort>,
    fn_param_sorts: &BTreeMap<String, Vec<SmtSort>>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
) -> Result<String, String> {
    if !f.is_pure {
        return Err("non-pure function".into());
    }
    let ret_sort_enum = match &f.ret_ty {
        Some(t) => type_to_smt_sort_enum_with_aliases(t, type_aliases)?,
        None => return Err("unit function".into()),
    };
    let ret_sort = ret_sort_enum.as_str();
    let mut params_str = String::new();
    let mut float_vars = BTreeMap::new();
    let mut param_bool_vars = BTreeSet::new();
    let mut fn_int_kinds = clone_active_int_var_kinds();
    let mut fn_elem_kinds = BTreeMap::new();
    for p in &f.params {
        let s_enum = type_to_smt_sort_enum_with_aliases(&p.ty, type_aliases)?;
        if s_enum.is_float_like() || s_enum.is_ghost_view() {
            float_vars.insert(p.name.clone(), s_enum);
        }
        if s_enum == SmtSort::Bool {
            param_bool_vars.insert(p.name.clone());
        }
        let p_smt = smt_ident(&p.name);
        fn_int_kinds.retain(|k, _| !smt_key_matches_var_or_ident(k, &p.name, &p_smt));
        if let Some(sk) = resolve_smt_scalar_kind(&p.ty, type_aliases).filter(|sk| sk.is_int()) {
            fn_int_kinds.insert(p.name.clone(), sk);
            fn_int_kinds.insert(p_smt.clone(), sk);
        }
        if let Some(esk) = resolve_smt_elem_scalar_kind(&p.ty, type_aliases) {
            fn_elem_kinds.insert(p.name.clone(), esk);
            fn_elem_kinds.insert(p_smt, esk);
        }
        params_str.push_str(&format!("({} {}) ", smt_ident(&p.name), s_enum.as_str()));
    }
    let default_fp = if ret_sort_enum.is_fp() {
        Some(ret_sort_enum)
    } else {
        float_vars
            .values()
            .copied()
            .find(|s| s.is_fp())
            .or(Some(SmtSort::Float64))
    };
    let subst = BTreeMap::new();
    let body = with_active_bool_vars(&param_bool_vars, || {
        with_active_int_var_kinds(&fn_int_kinds, || {
            with_active_elem_int_kinds(&fn_elem_kinds, || {
                encode_block_with_float_env_and_aliases(
                    &f.body,
                    &subst,
                    &float_vars,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                    default_fp,
                )
            })
        })
    })?;
    Ok(format!(
        "(define-fun {} ({}) {} {})",
        smt_ident(&f.name),
        params_str.trim(),
        ret_sort,
        body
    ))
}

pub(in crate::smt) fn encode_recursive_pure_fn_with_aliases(
    f: &FnDecl,
    fuel: usize,
    float_fns: &BTreeMap<String, SmtSort>,
    fn_param_sorts: &BTreeMap<String, Vec<SmtSort>>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
) -> Result<String, String> {
    if !f.is_pure {
        return Err("non-pure function".into());
    }
    let ret_sort_enum = match &f.ret_ty {
        Some(t) => type_to_smt_sort_enum_with_aliases(t, type_aliases)?,
        None => return Err("unit function".into()),
    };
    let ret_sort = ret_sort_enum.as_str();
    let mut param_sorts = Vec::new();
    let mut param_decls = Vec::new();
    let mut param_names = Vec::new();
    let mut float_vars = BTreeMap::new();
    let mut param_bool_vars = BTreeSet::new();
    let mut fn_int_kinds = clone_active_int_var_kinds();
    let mut fn_elem_kinds = BTreeMap::new();
    for p in &f.params {
        let s_enum = type_to_smt_sort_enum_with_aliases(&p.ty, type_aliases)?;
        if s_enum.is_float_like() || s_enum.is_ghost_view() {
            float_vars.insert(p.name.clone(), s_enum);
        }
        if s_enum == SmtSort::Bool {
            param_bool_vars.insert(p.name.clone());
        }
        let p_smt = smt_ident(&p.name);
        fn_int_kinds.retain(|k, _| !smt_key_matches_var_or_ident(k, &p.name, &p_smt));
        if let Some(sk) = resolve_smt_scalar_kind(&p.ty, type_aliases).filter(|sk| sk.is_int()) {
            fn_int_kinds.insert(p.name.clone(), sk);
            fn_int_kinds.insert(p_smt.clone(), sk);
        }
        if let Some(esk) = resolve_smt_elem_scalar_kind(&p.ty, type_aliases) {
            fn_elem_kinds.insert(p.name.clone(), esk);
            fn_elem_kinds.insert(p_smt, esk);
        }
        param_sorts.push(s_enum.as_str().to_string());
        param_decls.push(format!("({} {})", smt_ident(&p.name), s_enum.as_str()));
        param_names.push(smt_ident(&p.name));
    }
    let default_fp = if ret_sort_enum.is_fp() {
        Some(ret_sort_enum)
    } else {
        float_vars
            .values()
            .copied()
            .find(|s| s.is_fp())
            .or(Some(SmtSort::Float64))
    };
    let fname = smt_ident(&f.name);
    let mut out = String::new();
    out.push_str(&format!(
        "(declare-fun {}__0 ({}) {})\n",
        fname,
        param_sorts.join(" "),
        ret_sort
    ));
    for k in 1..=fuel {
        let mut subst = BTreeMap::new();
        subst.insert(format!("__fn__{}", f.name), format!("{}__{}", fname, k - 1));
        let body = with_active_bool_vars(&param_bool_vars, || {
            with_active_int_var_kinds(&fn_int_kinds, || {
                with_active_elem_int_kinds(&fn_elem_kinds, || {
                    encode_block_with_float_env_and_aliases(
                        &f.body,
                        &subst,
                        &float_vars,
                        float_fns,
                        fn_param_sorts,
                        type_aliases,
                        default_fp,
                    )
                })
            })
        })?;
        out.push_str(&format!(
            "(define-fun {}__{} ({}) {} {})\n",
            fname,
            k,
            param_decls.join(" "),
            ret_sort,
            body
        ));
    }
    let call_top = if param_names.is_empty() {
        format!("{}__{}", fname, fuel)
    } else {
        format!("({}__{} {})", fname, fuel, param_names.join(" "))
    };
    out.push_str(&format!(
        "(define-fun {} ({}) {} {})",
        fname,
        param_decls.join(" "),
        ret_sort,
        call_top
    ));
    Ok(out)
}

pub fn encode_block(blk: &Block, subst: &BTreeMap<String, String>) -> Result<String, String> {
    encode_block_with_float_env(blk, subst, &BTreeMap::new(), &BTreeMap::new(), None)
}

pub fn encode_block_with_reals(
    blk: &Block,
    subst: &BTreeMap<String, String>,
    real_vars: &BTreeSet<String>,
) -> Result<String, String> {
    let fvars: BTreeMap<String, SmtSort> = real_vars
        .iter()
        .map(|v| (v.clone(), SmtSort::Real))
        .collect();
    encode_block_with_float_env(blk, subst, &fvars, &BTreeMap::new(), None)
}

pub fn encode_block_with_real_env(
    blk: &Block,
    subst: &BTreeMap<String, String>,
    real_vars: &BTreeSet<String>,
    real_fns: &BTreeSet<String>,
) -> Result<String, String> {
    let fvars: BTreeMap<String, SmtSort> = real_vars
        .iter()
        .map(|v| (v.clone(), SmtSort::Real))
        .collect();
    let ffns: BTreeMap<String, SmtSort> = real_fns
        .iter()
        .map(|v| (v.clone(), SmtSort::Real))
        .collect();
    encode_block_with_float_env(blk, subst, &fvars, &ffns, None)
}

pub fn encode_block_with_float_env(
    blk: &Block,
    subst: &BTreeMap<String, String>,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
    default_fp: Option<SmtSort>,
) -> Result<String, String> {
    let empty_params = BTreeMap::new();
    encode_block_with_float_env_and_params(
        blk,
        subst,
        float_vars,
        float_fns,
        &empty_params,
        default_fp,
    )
}

pub fn encode_block_with_float_env_and_params(
    blk: &Block,
    subst: &BTreeMap<String, String>,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
    fn_param_sorts: &BTreeMap<String, Vec<SmtSort>>,
    default_fp: Option<SmtSort>,
) -> Result<String, String> {
    encode_block_with_float_env_and_aliases(
        blk,
        subst,
        float_vars,
        float_fns,
        fn_param_sorts,
        &BTreeMap::new(),
        default_fp,
    )
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::smt) enum BlockMode {
    /// Inside a normal value subexpression (`let` RHS, arithmetic operand, `if` cond, etc.):
    /// `Stmt::Return` and statement-position `if` are forbidden so early returns cannot be
    /// conflated with ordinary subexpression values.
    ValueExpr,
    /// Top-level / tail return position of a pure function body:
    /// both explicit `Stmt::Return` and tail expressions produce the function return value,
    /// while statement-position `if` branches MUST explicitly `return` (`MustReturn`).
    FnReturn,
    /// Inside a statement-position branch (`if cond { ... }` followed by more statements):
    /// EVERY path MUST terminate in an explicit `Stmt::Return`; a plain tail value is
    /// discarded at runtime and MUST NOT be encoded as the function return value!
    MustReturn,
}

pub fn encode_block_with_float_env_and_aliases(
    blk: &Block,
    subst: &BTreeMap<String, String>,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
    fn_param_sorts: &BTreeMap<String, Vec<SmtSort>>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
    default_fp: Option<SmtSort>,
) -> Result<String, String> {
    encode_stmts(
        &blk.stmts,
        blk.tail.as_deref(),
        subst,
        float_vars,
        float_fns,
        fn_param_sorts,
        type_aliases,
        default_fp,
        BlockMode::FnReturn,
    )
}

pub(in crate::smt) fn smt_key_matches_var(key: &str, name: &str) -> bool {
    key == name
        || key
            .strip_prefix(name)
            .is_some_and(|rest| rest.starts_with('.'))
}

pub(in crate::smt) fn smt_key_matches_var_or_ident(key: &str, raw: &str, smt: &str) -> bool {
    smt_key_matches_var(key, raw) || (smt != raw && smt_key_matches_var(key, smt))
}

std::thread_local! {
    static ACTIVE_SMT_ELEM_INT_KINDS: std::cell::RefCell<
        Option<*const BTreeMap<String, taut_syntax::ScalarKind>>,
    > = const { std::cell::RefCell::new(None) };
}

pub(in crate::smt) fn with_active_elem_int_kinds<R>(
    kinds: &BTreeMap<String, taut_syntax::ScalarKind>,
    f: impl FnOnce() -> R,
) -> R {
    let ptr: *const BTreeMap<String, taut_syntax::ScalarKind> = kinds;
    ACTIVE_SMT_ELEM_INT_KINDS.with(|cell| {
        let prev = cell.replace(Some(ptr));
        struct Reset<'a>(
            &'a std::cell::RefCell<Option<*const BTreeMap<String, taut_syntax::ScalarKind>>>,
            Option<*const BTreeMap<String, taut_syntax::ScalarKind>>,
        );
        impl Drop for Reset<'_> {
            fn drop(&mut self) {
                self.0.replace(self.1);
            }
        }
        let _guard = Reset(cell, prev);
        f()
    })
}

pub(in crate::smt) fn clone_active_elem_int_kinds() -> BTreeMap<String, taut_syntax::ScalarKind> {
    ACTIVE_SMT_ELEM_INT_KINDS.with(|cell| {
        cell.borrow()
            .map(|ptr| {
                // SAFETY: `with_active_elem_int_kinds` restores the previous pointer via RAII guard before returning.
                unsafe { (&*ptr).clone() }
            })
            .unwrap_or_default()
    })
}

pub(in crate::smt) fn active_elem_int_kind(name: &str) -> Option<taut_syntax::ScalarKind> {
    ACTIVE_SMT_ELEM_INT_KINDS.with(|cell| {
        cell.borrow().and_then(|ptr| {
            // SAFETY: `with_active_elem_int_kinds` restores the previous pointer via RAII guard before returning.
            let map = unsafe { &*ptr };
            map.get(name).copied()
        })
    })
}

pub(in crate::smt) fn resolve_smt_elem_scalar_kind(
    ty: &TypeExpr,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
) -> Option<taut_syntax::ScalarKind> {
    let (base_ty, _) = unwrap_smt_type_aliases(ty, type_aliases).ok()?;
    match &base_ty {
        TypeExpr::Array { elem, .. } => {
            resolve_smt_scalar_kind(elem, type_aliases).filter(|sk| sk.is_int())
        }
        TypeExpr::Named { name, args, .. } => {
            if matches!(name.as_str(), "List" | "Span" | "MutSpan") && args.len() == 1 {
                return resolve_smt_scalar_kind(&args[0], type_aliases).filter(|sk| sk.is_int());
            }
            if matches!(name.as_str(), "Bytes" | "BytesSlice") && args.is_empty() {
                return Some(taut_syntax::ScalarKind::U8);
            }
            None
        }
        _ => None,
    }
}

pub(in crate::smt) fn infer_smt_container_elem_kind(
    target: &Expr,
    subst: &BTreeMap<String, String>,
) -> Option<taut_syntax::ScalarKind> {
    match &target.kind {
        ExprKind::Ident(v) if v.starts_with("__arr__") => {
            let arr_res = subst.get(v).map(|s| s.as_str()).unwrap_or(v.as_str());
            active_elem_int_kind(arr_res)
                .or_else(|| active_elem_int_kind(&subst_val_to_smt(arr_res)))
        }
        ExprKind::Ident(v) => {
            let v_res = subst.get(v).map(|s| s.as_str()).unwrap_or(v.as_str());
            let ak = format!("__arr__{}", v_res.replace('.', "__"));
            if let Some(mapped_ak) = subst.get(&ak) {
                active_elem_int_kind(mapped_ak)
                    .or_else(|| active_elem_int_kind(&subst_val_to_smt(mapped_ak)))
            } else {
                active_elem_int_kind(v_res)
                    .or_else(|| active_elem_int_kind(&subst_val_to_smt(v_res)))
            }
        }
        ExprKind::Field { .. } | ExprKind::TupleIndex { .. } => {
            let (path, _) = resolve_smt_field_path(target, subst)?;
            let ak = format!("__arr__{}", path.replace('.', "__"));
            if let Some(mapped_ak) = subst.get(&ak) {
                active_elem_int_kind(mapped_ak)
                    .or_else(|| active_elem_int_kind(&subst_val_to_smt(mapped_ak)))
            } else {
                active_elem_int_kind(&path)
            }
        }
        _ => None,
    }
}

pub(in crate::smt) fn infer_smt_index_elem_scalar_kind(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
) -> Option<taut_syntax::ScalarKind> {
    match &expr.kind {
        ExprKind::Index { target, index } if !matches!(&index.kind, ExprKind::Range { .. }) => {
            infer_smt_container_elem_kind(target, subst)
        }
        ExprKind::Call { callee, args }
            if matches!(&callee.kind, ExprKind::Ident(f) if f == "__smt_list_get")
                && args.len() == 3 =>
        {
            if let ExprKind::Ident(arr_ident) = &args[0].value.kind {
                let arr_res = subst
                    .get(arr_ident)
                    .map(|s| s.as_str())
                    .unwrap_or(arr_ident.as_str());
                active_elem_int_kind(arr_res)
                    .or_else(|| active_elem_int_kind(&subst_val_to_smt(arr_res)))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Runtime-exact bounds-guarded list read: returns `(select arr idx)` when `0 <= idx < len`, else `0`.
/// Avoids wrapping atomic indices (e.g. quantifier variable `k`) in `(let ((__tn_idx k)) ...)` so Z3
/// E-matching triggers on `(select arr k)` fire immediately inside `forall` invariants!
pub(in crate::smt) fn encode_list_get_guarded(arr_s: &str, len_s: &str, idx_s: &str) -> String {
    encode_list_get_guarded_with_fallback(arr_s, len_s, idx_s, "0")
}

pub(in crate::smt) fn encode_list_get_guarded_with_fallback(
    arr_s: &str,
    len_s: &str,
    idx_s: &str,
    oob_fallback: &str,
) -> String {
    if !idx_s.starts_with('(') {
        format!(
            "(ite (and (>= {i} 0) (< {i} {l})) (select {a} {i}) {d})",
            i = idx_s,
            l = len_s,
            a = arr_s,
            d = oob_fallback
        )
    } else {
        format!(
            "(let ((__tn_idx {i})) (ite (and (>= __tn_idx 0) (< __tn_idx {l})) (select {a} __tn_idx) {d}))",
            i = idx_s,
            l = len_s,
            a = arr_s,
            d = oob_fallback
        )
    }
}

/// Exact sort-typed bounds-guarded array read for `Int`, `Bool`, and ADT-sorted arrays,
/// failing closed on `SmtArrayElemSort::Unsupported` or unregistered ADT enum names.
pub(in crate::smt) fn encode_list_get_guarded_with_sort(
    arr_s: &str,
    len_s: &str,
    idx_s: &str,
    elem_sort: Option<&SmtArrayElemSort>,
) -> Result<String, String> {
    match elem_sort {
        None | Some(SmtArrayElemSort::Int) => {
            Ok(encode_list_get_guarded_with_fallback(arr_s, len_s, idx_s, "0"))
        }
        Some(SmtArrayElemSort::Bool) => Ok(encode_list_get_guarded_with_fallback(
            arr_s, len_s, idx_s, "false",
        )),
        Some(SmtArrayElemSort::Adt(ename)) => {
            let Some(reg) = super::adt::active_adt_registry() else {
                return Err(format!("missing ADT registry for array sort `{}`", ename));
            };
            let Some(decl) = reg.enums.get(ename) else {
                return Err(format!("unregistered ADT enum `{}` in array read", ename));
            };
            let oob_sym = format!("__tn_oob_{}", decl.sort_sym);
            Ok(encode_list_get_guarded_with_fallback(
                arr_s, len_s, idx_s, &oob_sym,
            ))
        }
        Some(SmtArrayElemSort::Unsupported) => {
            Err(format!("unsupported array element sort for `{}` (Fail-Closed)", arr_s))
        }
    }
}

fn is_positive_smt_int_literal(s: &str) -> bool {
    let t = s.trim();
    !t.is_empty() && t.bytes().all(|b| b.is_ascii_digit()) && t.bytes().any(|b| b != b'0')
}

/// Encodes signed integer division truncating toward zero (matching Cranelift/LLVM `sdiv` & CTFE `/`).
/// When `r` is a strictly positive integer literal (`> 0`), emits a direct `QF_LIA`-compatible
/// expression using literal `(div ... r)` instead of a `let`-bound symbolic divisor.
pub fn encode_smt_tdiv(l: &str, r: &str) -> String {
    let rt = r.trim();
    if is_positive_smt_int_literal(rt) {
        return format!(
            "(let ((__tn_da {})) (ite (>= __tn_da 0) (div __tn_da {}) (- (div (- __tn_da) {}))))",
            l, rt, rt
        );
    }
    format!(
        "(let ((__tn_da {}) (__tn_db {})) (ite (>= __tn_da 0) (ite (>= __tn_db 0) (div __tn_da __tn_db) (- (div __tn_da (- __tn_db)))) (ite (>= __tn_db 0) (- (div (- __tn_da) __tn_db)) (div (- __tn_da) (- __tn_db)))))",
        l, r
    )
}

/// Encodes signed integer remainder truncating toward zero (matching Cranelift/LLVM `srem` & CTFE `%`).
/// When `r` is a strictly positive integer literal (`> 0`), emits a direct `QF_LIA`-compatible
/// expression using literal `(mod ... r)`.
pub fn encode_smt_tmod(l: &str, r: &str) -> String {
    let rt = r.trim();
    if is_positive_smt_int_literal(rt) {
        return format!(
            "(let ((__tn_ma {})) (ite (>= __tn_ma 0) (mod __tn_ma {}) (- (mod (- __tn_ma) {}))))",
            l, rt, rt
        );
    }
    format!(
        "(let ((__tn_ma {}) (__tn_mb {})) (let ((__tn_ab (ite (>= __tn_mb 0) __tn_mb (- __tn_mb)))) (ite (>= __tn_ma 0) (mod __tn_ma __tn_ab) (- (mod (- __tn_ma) __tn_ab)))))",
        l, r
    )
}


pub(super) fn expr_mentions_non_reflexive_eq_var(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
) -> bool {
    match &expr.kind {
        ExprKind::Ident(name) => {
            let resolved = subst.get(name).map(String::as_str).unwrap_or(name.as_str());
            is_active_non_reflexive_eq_var(name) || is_active_non_reflexive_eq_var(resolved)
        }
        ExprKind::Unary { expr: inner, .. } | ExprKind::Old(inner) => {
            expr_mentions_non_reflexive_eq_var(inner, subst)
        }
        ExprKind::Binary { left, right, .. } => {
            expr_mentions_non_reflexive_eq_var(left, subst)
                || expr_mentions_non_reflexive_eq_var(right, subst)
        }
        ExprKind::Block(b) if b.stmts.is_empty() => b
            .tail
            .as_deref()
            .is_some_and(|t| expr_mentions_non_reflexive_eq_var(t, subst)),
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn try_encode_d80_typeclass_call(
    callee: &Expr,
    args: &[CallArg],
    subst: &BTreeMap<String, String>,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
    fn_param_sorts: &BTreeMap<String, Vec<SmtSort>>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
    default_fp: Option<SmtSort>,
) -> Option<Result<String, String>> {
    if args.is_empty()
        && let ExprKind::Field { target, field } = &callee.kind
    {
        if let ExprKind::Ident(tname) = &target.kind {
            if let Some(ir) = crate::IntRangeDomain::from_scalar_name(
                tname,
                active_smt_ptr_width_bits(),
            ) {
                match field.as_str() {
                    "min_value" => {
                        return Some(Ok(if ir.min < 0 {
                            format!("(- {})", ir.min.unsigned_abs())
                        } else {
                            ir.min.to_string()
                        }));
                    }
                    "max_value" => return Some(Ok(ir.max.to_string())),
                    "shift_mask" => return Some(Ok((ir.bits - 1).to_string())),
                    "zero" => return Some(Ok("0".into())),
                    "one" => return Some(Ok("1".into())),
                    _ => {}
                }
            } else if matches!(field.as_str(), "min_value" | "max_value") {
                return Some(Ok(format!("__taut_{}__{}", field, tname)));
            } else if field == "zero" {
                return Some(Ok("0".into()));
            } else if field == "one" {
                return Some(Ok("1".into()));
            }
        }
        if matches!(field.as_str(), "is_finite" | "is_nan" | "is_infinite") {
            let arg_sort = expr_float_sort_with_aliases(
                target,
                subst,
                float_vars,
                float_fns,
                type_aliases,
                default_fp,
            );
            if matches!(arg_sort, Some(SmtSort::Float64 | SmtSort::Float32)) {
                let arg_s = match encode_expr_with_float_env_and_aliases(
                    target,
                    subst,
                    float_vars,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                    default_fp,
                ) {
                    Ok(s) => s,
                    Err(e) => return Some(Err(e)),
                };
                return Some(match field.as_str() {
                    "is_finite" => Ok(format!(
                        "(and (not (fp.isNaN {})) (not (fp.isInfinite {})))",
                        arg_s, arg_s
                    )),
                    "is_nan" => Ok(format!("(fp.isNaN {})", arg_s)),
                    "is_infinite" => Ok(format!("(fp.isInfinite {})", arg_s)),
                    _ => unreachable!(),
                });
            }
        }
    }
    if let ExprKind::Ident(fname) = &callee.kind
        && (fname == "float_is_nan" || fname == "is_nan")
        && args.len() == 1
    {
        let arg_sort = expr_float_sort_with_aliases(
            &args[0].value,
            subst,
            float_vars,
            float_fns,
            type_aliases,
            default_fp,
        );
        let arg_s = match encode_expr_with_float_env_and_aliases(
            &args[0].value,
            subst,
            float_vars,
            float_fns,
            fn_param_sorts,
            type_aliases,
            default_fp,
        ) {
            Ok(s) => s,
            Err(e) => return Some(Err(e)),
        };
        return Some(match arg_sort {
            Some(SmtSort::Float64 | SmtSort::Float32) => Ok(format!("(fp.isNaN {})", arg_s)),
            Some(SmtSort::Real) => Ok("false".into()),
            _ => Err("float_is_nan argument has unresolved/non-FP SMT sort (Fail-Closed)".into()),
        });
    }
    None
}

mod bytes;
mod collections;
mod exprs;
mod old_expr;
mod sorts_and_blocks;
mod triggers;

pub(in crate::smt) use bytes::*;
pub(in crate::smt) use collections::*;
pub use exprs::*;
pub(in crate::smt) use old_expr::*;
pub use sorts_and_blocks::*;
use triggers::encode_quantifier_with_auto_triggers;
