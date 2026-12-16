//! Call & inherent pure method canonicalization for `SmtQuery`.
//!
//! Resolves overloaded pure functions (`abs__ov__Int`), named/default arguments, and
//! inherent pure methods (`self.is_cxx()`, `Type.m(self, ...)`, `Type.static_fn(...)`)
//! into canonical direct `ExprKind::Call { callee: Ident(smt_key), args }` forms before
//! SMT-LIB2 encoding, COI slicing, auto-opaque axiom emission, and BV translation.

use super::*;

fn dotted_path_of_expr(expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::Ident(s) => Some(s.clone()),
        ExprKind::Field { target, field } => {
            let base = dotted_path_of_expr(target)?;
            Some(format!("{}.{}", base, field))
        }
        _ => None,
    }
}

fn named_type_head(ty: &TypeExpr) -> Option<String> {
    match ty {
        TypeExpr::Named { name, args, .. } if args.is_empty() => Some(name.clone()),
        _ => None,
    }
}

fn collect_pattern_type_names(
    pat: &Pattern,
    scrut_ty: Option<&str>,
    adt_registry: &SmtAdtRegistry,
    out: &mut BTreeMap<String, String>,
) {
    match pat {
        Pattern::Ident(v, _) if v != "_" => {
            if let Some(st) = scrut_ty
                && adt_registry.lookup_variant(v).is_none()
            {
                out.insert(v.clone(), st.to_string());
            }
        }
        Pattern::Bind { name, pat: inner, .. } => {
            if name != "_"
                && let Some(st) = scrut_ty
            {
                out.insert(name.clone(), st.to_string());
            }
            collect_pattern_type_names(inner, scrut_ty, adt_registry, out);
        }
        Pattern::Variant { name, binding: Some(b), .. } if b != "_" => {
            let vi = scrut_ty
                .and_then(|st| adt_registry.lookup_qualified(st, name))
                .or_else(|| adt_registry.lookup_variant(name));
            if let Some(vi) = vi
                && let Some(Some(f_en)) = vi.field_enum_refs.first()
            {
                out.insert(b.clone(), f_en.clone());
            }
        }
        Pattern::VariantMulti { name, patterns, .. } => {
            let vi = scrut_ty
                .and_then(|st| adt_registry.lookup_qualified(st, name))
                .or_else(|| adt_registry.lookup_variant(name));
            if let Some(vi) = vi {
                for (idx, sub_p) in patterns.iter().enumerate() {
                    let f_ty = vi.field_enum_refs.get(idx).and_then(|o| o.as_deref());
                    collect_pattern_type_names(sub_p, f_ty, adt_registry, out);
                }
            }
        }
        _ => {}
    }
}

impl SmtQuery {
    pub(super) fn infer_expr_type_name(
        &self,
        expr: &Expr,
        subst: &BTreeMap<String, String>,
        local_type_names: &BTreeMap<String, String>,
    ) -> Option<String> {
        match &expr.kind {
            ExprKind::Ident(v) => {
                if let Some(t) = local_type_names.get(v) {
                    return Some(t.clone());
                }
                if let Some(s) = subst.get(v) {
                    if let Some(t) = self
                        .var_type_names
                        .get(s)
                        .or_else(|| self.adt_vars.get(s))
                    {
                        return Some(t.clone());
                    }
                }
                if let Some(t) = self
                    .var_type_names
                    .get(v)
                    .or_else(|| self.adt_vars.get(v))
                {
                    return Some(t.clone());
                }
                if let Some(vi) = self.adt_registry.lookup_variant(v) {
                    return Some(vi.enum_name.clone());
                }
                None
            }
            ExprKind::Old(inner) => self.infer_expr_type_name(inner, subst, local_type_names),
            ExprKind::Cast { ty, .. } => named_type_head(ty),
            ExprKind::Field { target, field } => {
                if let ExprKind::Ident(base) = &target.kind {
                    if let Some(mapped) = subst.get(base) {
                        let mapped_path = format!("{}.{}", mapped, field);
                        if let Some(t) = self
                            .var_type_names
                            .get(&mapped_path)
                            .or_else(|| self.adt_vars.get(&mapped_path))
                        {
                            return Some(t.clone());
                        }
                    }
                }
                if let Some(path) = dotted_path_of_expr(expr) {
                    if let Some(t) = local_type_names
                        .get(&path)
                        .or_else(|| self.var_type_names.get(&path))
                        .or_else(|| self.adt_vars.get(&path))
                    {
                        return Some(t.clone());
                    }
                }
                if let ExprKind::Ident(ename) = &target.kind
                    && let Some(vi) = self.adt_registry.lookup_qualified(ename, field)
                {
                    return Some(vi.enum_name.clone());
                }
                None
            }
            ExprKind::Call { callee, .. } => match &callee.kind {
                ExprKind::Ident(fnm) => {
                    if let Some(fdecl) = self.pure_fns.get(fnm)
                        && let Some(rt) = &fdecl.ret_ty
                    {
                        return named_type_head(rt);
                    }
                    if let Some(vi) = self.adt_registry.lookup_variant(fnm) {
                        return Some(vi.enum_name.clone());
                    }
                    None
                }
                ExprKind::Field { target, field } => {
                    if matches!(field.as_str(), "from" | "new")
                        && let Some(tname) = dotted_path_of_expr(target)
                        && self.type_aliases.contains_key(&tname)
                    {
                        return Some(tname);
                    }
                    if let ExprKind::Ident(ename) = &target.kind
                        && let Some(vi) = self.adt_registry.lookup_qualified(ename, field)
                    {
                        return Some(vi.enum_name.clone());
                    }
                    None
                }
                _ => None,
            },
            ExprKind::If {
                then_block,
                else_branch,
                ..
            } => then_block
                .tail
                .as_deref()
                .and_then(|e| self.infer_expr_type_name(e, subst, local_type_names))
                .or_else(|| {
                    else_branch
                        .as_deref()
                        .and_then(|e| self.infer_expr_type_name(e, subst, local_type_names))
                }),
            ExprKind::Block(b) | ExprKind::Wrapping(b) => b
                .tail
                .as_deref()
                .and_then(|e| self.infer_expr_type_name(e, subst, local_type_names)),
            _ => None,
        }
    }

    fn lookup_pure_method_cands(&self, type_name: &str, method: &str) -> Option<&[String]> {
        if let Some(v) = self
            .pure_methods
            .get(&(type_name.to_string(), method.to_string()))
        {
            return Some(v.as_slice());
        }
        if let Some(short) = type_name.rsplit('.').next()
            && short != type_name
            && let Some(v) = self
                .pure_methods
                .get(&(short.to_string(), method.to_string()))
        {
            return Some(v.as_slice());
        }
        None
    }

    fn param_arg_compatible(
        &self,
        param_ty: &TypeExpr,
        arg_expr: &Expr,
        subst: &BTreeMap<String, String>,
        local_sorts: &BTreeMap<String, SmtSort>,
        local_type_names: &BTreeMap<String, String>,
    ) -> bool {
        if let Some(p_adt) = self.adt_registry.adt_name_for_type(param_ty, &self.type_aliases) {
            if let Some(a_ty) = self.infer_expr_type_name(arg_expr, subst, local_type_names) {
                let a_named = TypeExpr::Named {
                    name: a_ty.clone(),
                    version: None,
                    args: Vec::new(),
                    span: arg_expr.span,
                };
                if let Some(a_adt) = self
                    .adt_registry
                    .adt_name_for_type(&a_named, &self.type_aliases)
                {
                    return a_adt == p_adt;
                }
                return a_ty == p_adt;
            }
            return true;
        }
        let Ok(psort) = type_to_smt_sort_enum_with_aliases(param_ty, &self.type_aliases) else {
            return false;
        };
        if let Some(asort) = self.guess_expr_smt_sort(arg_expr, subst, local_sorts) {
            (psort == SmtSort::Int && asort == SmtSort::Int)
                || (psort == SmtSort::Bool && asort == SmtSort::Bool)
                || (psort.is_float_like() && asort.is_float_like())
        } else {
            true
        }
    }

    fn resolve_smt_pure_method_call(
        &self,
        c_target: &Expr,
        method: &str,
        raw_args: &[CallArg],
        subst: &BTreeMap<String, String>,
        local_sorts: &BTreeMap<String, SmtSort>,
        local_type_names: &BTreeMap<String, String>,
        sp: Span,
    ) -> Option<(String, Vec<CallArg>)> {
        if self.pure_methods.is_empty() {
            return None;
        }
        // 1. Type-qualified static / UFCS call: `Type.m(args...)` or `Type.m(self_arg, args...)`
        if let Some(tpath) = dotted_path_of_expr(c_target) {
            let is_value_var = local_type_names.contains_key(&tpath)
                || local_sorts.contains_key(&tpath)
                || subst.contains_key(&tpath)
                || self.var_type_names.contains_key(&tpath)
                || self.vars.contains_key(&tpath)
                || self.adt_vars.contains_key(&tpath);
            if !is_value_var
                && let Some(cands) = self.lookup_pure_method_cands(&tpath, method)
            {
                let mut matched: Option<(String, Vec<CallArg>)> = None;
                for mangled in cands {
                    let Some(fdecl) = self.pure_fns.get(mangled) else {
                        continue;
                    };
                    let Ok(resolved) = resolve_call_args(&fdecl.params, raw_args, sp) else {
                        continue;
                    };
                    let ok = fdecl.params.iter().zip(resolved.iter()).all(|(p, r)| {
                        r.is_default
                            || self.param_arg_compatible(
                                &p.ty,
                                &r.arg.value,
                                subst,
                                local_sorts,
                                local_type_names,
                            )
                    });
                    if ok {
                        if matched.is_some() {
                            return None;
                        }
                        let final_args = resolved
                            .into_iter()
                            .map(|r| CallArg {
                                name: None,
                                value: if r.is_default {
                                    self.canonicalize_expr_calls_inner(
                                        &r.arg.value,
                                        subst,
                                        local_sorts,
                                        local_type_names,
                                    )
                                } else {
                                    r.arg.value
                                },
                            })
                            .collect();
                        matched = Some((mangled.clone(), final_args));
                    }
                }
                if matched.is_some() {
                    return matched;
                }
            }
        }

        // 2. Instance receiver method call: `recv.m(args...)` -> `Type__m(recv, args...)`
        let recv_ty = self.infer_expr_type_name(c_target, subst, local_type_names)?;
        let mut cur_ty = recv_ty;
        for _ in 0..8 {
            if let Some(cands) = self.lookup_pure_method_cands(&cur_ty, method) {
                let mut matched: Option<(String, Vec<CallArg>)> = None;
                for mangled in cands {
                    let Some(fdecl) = self.pure_fns.get(mangled) else {
                        continue;
                    };
                    if fdecl.params.first().is_none_or(|p| p.name != "self") {
                        continue;
                    }
                    let Ok(resolved) = resolve_call_args(&fdecl.params[1..], raw_args, sp) else {
                        continue;
                    };
                    let ok = fdecl.params[1..].iter().zip(resolved.iter()).all(|(p, r)| {
                        r.is_default
                            || self.param_arg_compatible(
                                &p.ty,
                                &r.arg.value,
                                subst,
                                local_sorts,
                                local_type_names,
                            )
                    });
                    if ok {
                        if matched.is_some() {
                            return None;
                        }
                        let mut final_args = Vec::with_capacity(1 + resolved.len());
                        final_args.push(CallArg {
                            name: None,
                            value: c_target.clone(),
                        });
                        for r in resolved {
                            final_args.push(CallArg {
                                name: None,
                                value: if r.is_default {
                                    self.canonicalize_expr_calls_inner(
                                        &r.arg.value,
                                        subst,
                                        local_sorts,
                                        local_type_names,
                                    )
                                } else {
                                    r.arg.value
                                },
                            });
                        }
                        matched = Some((mangled.clone(), final_args));
                    }
                }
                if matched.is_some() {
                    return matched;
                }
            }
            if let Some(alias) = self.type_aliases.get(&cur_ty)
                && !alias.is_distinct
                && let Some(next) = named_type_head(&alias.base)
            {
                cur_ty = next;
                continue;
            }
            break;
        }
        None
    }

    pub(super) fn resolve_smt_overload(
        &self,
        fname: &str,
        raw_args: &[CallArg],
        subst: &BTreeMap<String, String>,
        local_sorts: &BTreeMap<String, SmtSort>,
        local_type_names: &BTreeMap<String, String>,
        sp: Span,
    ) -> Option<(String, Vec<ResolvedCallArg>)> {
        let cands = self.pure_fn_overloads.get(fname)?;
        let mut matched: Option<(String, Vec<ResolvedCallArg>)> = None;
        for mangled in cands {
            let Some(fdecl) = self.pure_fns.get(mangled) else {
                continue;
            };
            let Ok(resolved) = resolve_call_args(&fdecl.params, raw_args, sp) else {
                continue;
            };
            let ok = fdecl.params.iter().zip(resolved.iter()).all(|(p, r)| {
                r.is_default
                    || self.param_arg_compatible(
                        &p.ty,
                        &r.arg.value,
                        subst,
                        local_sorts,
                        local_type_names,
                    )
            });
            if ok {
                if matched.is_some() {
                    return None;
                }
                matched = Some((mangled.clone(), resolved));
            }
        }
        matched
    }

    pub fn canonicalize_expr_calls_with_subst(
        &self,
        expr: &Expr,
        subst: &BTreeMap<String, String>,
    ) -> Expr {
        let locals = BTreeMap::new();
        let local_tys = BTreeMap::new();
        self.canonicalize_expr_calls_inner(expr, subst, &locals, &local_tys)
    }

    pub(super) fn canonicalize_expr_calls_inner(
        &self,
        expr: &Expr,
        subst: &BTreeMap<String, String>,
        local_sorts: &BTreeMap<String, SmtSort>,
        local_type_names: &BTreeMap<String, String>,
    ) -> Expr {
        let sp = expr.span;
        let kind = match &expr.kind {
            ExprKind::Call { callee, args } => {
                let raw_args: Vec<CallArg> = args
                    .iter()
                    .map(|a| CallArg {
                        name: a.name.clone(),
                        value: self.canonicalize_expr_calls_inner(
                            &a.value,
                            subst,
                            local_sorts,
                            local_type_names,
                        ),
                    })
                    .collect();
                if let ExprKind::Field { target, field } = &callee.kind {
                    let c_target = self.canonicalize_expr_calls_inner(
                        target,
                        subst,
                        local_sorts,
                        local_type_names,
                    );
                    if let Some((mangled, m_args)) = self.resolve_smt_pure_method_call(
                        &c_target,
                        field,
                        &raw_args,
                        subst,
                        local_sorts,
                        local_type_names,
                        sp,
                    ) {
                        return Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr {
                                    kind: ExprKind::Ident(mangled),
                                    span: callee.span,
                                    id: Default::default(),
                                }),
                                args: m_args,
                            },
                            span: sp,
                            id: Default::default(),
                        };
                    }
                    ExprKind::Call {
                        callee: Box::new(Expr {
                            kind: ExprKind::Field {
                                target: Box::new(c_target),
                                field: field.clone(),
                            },
                            span: callee.span,
                            id: Default::default(),
                        }),
                        args: raw_args,
                    }
                } else {
                    let mut nc = self.canonicalize_expr_calls_inner(
                        callee,
                        subst,
                        local_sorts,
                        local_type_names,
                    );
                    let final_args = if let ExprKind::Ident(fname) = nc.kind.clone() {
                        if let Some(fdecl) = self.pure_fns.get(&fname) {
                            if let Ok(resolved) = resolve_call_args(&fdecl.params, &raw_args, sp) {
                                resolved
                                    .into_iter()
                                    .map(|r| CallArg {
                                        name: None,
                                        value: self.canonicalize_expr_calls_inner(
                                            &r.arg.value,
                                            subst,
                                            local_sorts,
                                            local_type_names,
                                        ),
                                    })
                                    .collect()
                            } else {
                                raw_args
                            }
                        } else if let Some((mangled, resolved)) = self.resolve_smt_overload(
                            &fname,
                            &raw_args,
                            subst,
                            local_sorts,
                            local_type_names,
                            sp,
                        ) {
                            nc = Expr {
                                kind: ExprKind::Ident(mangled),
                                span: nc.span,
                                id: Default::default(),
                            };
                            resolved
                                .into_iter()
                                .map(|r| CallArg {
                                    name: None,
                                    value: self.canonicalize_expr_calls_inner(
                                        &r.arg.value,
                                        subst,
                                        local_sorts,
                                        local_type_names,
                                    ),
                                })
                                .collect()
                        } else {
                            raw_args
                        }
                    } else {
                        raw_args
                    };
                    ExprKind::Call {
                        callee: Box::new(nc),
                        args: final_args,
                    }
                }
            }
            ExprKind::Binary { op, left, right } => ExprKind::Binary {
                op: *op,
                left: Box::new(self.canonicalize_expr_calls_inner(
                    left,
                    subst,
                    local_sorts,
                    local_type_names,
                )),
                right: Box::new(self.canonicalize_expr_calls_inner(
                    right,
                    subst,
                    local_sorts,
                    local_type_names,
                )),
            },
            ExprKind::Unary { op, expr: inner } => ExprKind::Unary {
                op: *op,
                expr: Box::new(self.canonicalize_expr_calls_inner(
                    inner,
                    subst,
                    local_sorts,
                    local_type_names,
                )),
            },
            ExprKind::Cast { expr: inner, ty, mode } => ExprKind::Cast {
                expr: Box::new(self.canonicalize_expr_calls_inner(
                    inner,
                    subst,
                    local_sorts,
                    local_type_names,
                )),
                ty: ty.clone(),
                mode: *mode,
            },
            ExprKind::MatchPred { scrutinee, patterns } => ExprKind::MatchPred {
                scrutinee: Box::new(self.canonicalize_expr_calls_inner(
                    scrutinee,
                    subst,
                    local_sorts,
                    local_type_names,
                )),
                patterns: patterns.clone(),
            },
            ExprKind::Old(inner) => ExprKind::Old(Box::new(self.canonicalize_expr_calls_inner(
                inner,
                subst,
                local_sorts,
                local_type_names,
            ))),
            ExprKind::Field { target, field } => ExprKind::Field {
                target: Box::new(self.canonicalize_expr_calls_inner(
                    target,
                    subst,
                    local_sorts,
                    local_type_names,
                )),
                field: field.clone(),
            },
            ExprKind::Index { target, index } => ExprKind::Index {
                target: Box::new(self.canonicalize_expr_calls_inner(
                    target,
                    subst,
                    local_sorts,
                    local_type_names,
                )),
                index: Box::new(self.canonicalize_expr_calls_inner(
                    index,
                    subst,
                    local_sorts,
                    local_type_names,
                )),
            },
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => ExprKind::If {
                cond: Box::new(self.canonicalize_expr_calls_inner(
                    cond,
                    subst,
                    local_sorts,
                    local_type_names,
                )),
                then_block: self.canonicalize_block_calls_inner(
                    then_block,
                    subst,
                    local_sorts,
                    local_type_names,
                ),
                else_branch: else_branch.as_deref().map(|e| {
                    Box::new(self.canonicalize_expr_calls_inner(
                        e,
                        subst,
                        local_sorts,
                        local_type_names,
                    ))
                }),
            },
            ExprKind::Match { scrutinee, arms } => {
                let c_scrut = self.canonicalize_expr_calls_inner(
                    scrutinee,
                    subst,
                    local_sorts,
                    local_type_names,
                );
                let scrut_ty = self.infer_expr_type_name(&c_scrut, subst, local_type_names);
                ExprKind::Match {
                    scrutinee: Box::new(c_scrut),
                    arms: arms
                        .iter()
                        .map(|a| {
                            let mut arm_tys = local_type_names.clone();
                            for p in &a.patterns {
                                collect_pattern_type_names(
                                    p,
                                    scrut_ty.as_deref(),
                                    &self.adt_registry,
                                    &mut arm_tys,
                                );
                            }
                            MatchArm {
                                patterns: a.patterns.clone(),
                                guard: a.guard.as_ref().map(|g| {
                                    self.canonicalize_expr_calls_inner(
                                        g,
                                        subst,
                                        local_sorts,
                                        &arm_tys,
                                    )
                                }),
                                body: self.canonicalize_expr_calls_inner(
                                    &a.body,
                                    subst,
                                    local_sorts,
                                    &arm_tys,
                                ),
                                span: a.span,
                            }
                        })
                        .collect(),
                }
            }
            ExprKind::Block(blk) => ExprKind::Block(self.canonicalize_block_calls_inner(
                blk,
                subst,
                local_sorts,
                local_type_names,
            )),
            ExprKind::Wrapping(blk) => ExprKind::Wrapping(self.canonicalize_block_calls_inner(
                blk,
                subst,
                local_sorts,
                local_type_names,
            )),
            ExprKind::Quantifier {
                is_forall,
                var,
                var_ty,
                triggers,
                lo,
                hi,
                body,
            } => {
                let mut q_locals = local_sorts.clone();
                let mut q_tys = local_type_names.clone();
                let qsort = var_ty
                    .as_deref()
                    .and_then(|t| type_to_smt_sort_enum_with_aliases(t, &self.type_aliases).ok())
                    .unwrap_or(SmtSort::Int);
                q_locals.insert(var.clone(), qsort);
                if let Some(t) = var_ty.as_deref().and_then(named_type_head) {
                    q_tys.insert(var.clone(), t);
                }
                ExprKind::Quantifier {
                    is_forall: *is_forall,
                    var: var.clone(),
                    var_ty: var_ty.clone(),
                    triggers: triggers
                        .iter()
                        .map(|t| {
                            self.canonicalize_expr_calls_inner(t, subst, &q_locals, &q_tys)
                        })
                        .collect(),
                    lo: Box::new(self.canonicalize_expr_calls_inner(
                        lo,
                        subst,
                        local_sorts,
                        local_type_names,
                    )),
                    hi: Box::new(self.canonicalize_expr_calls_inner(
                        hi,
                        subst,
                        local_sorts,
                        local_type_names,
                    )),
                    body: Box::new(self.canonicalize_expr_calls_inner(
                        body,
                        subst,
                        &q_locals,
                        &q_tys,
                    )),
                }
            }
            other => other.clone(),
        };
        Expr {
            kind,
            span: sp,
            id: Default::default(),
        }
    }

    pub fn canonicalize_block_calls_with_subst(
        &self,
        blk: &Block,
        subst: &BTreeMap<String, String>,
    ) -> Block {
        let locals = BTreeMap::new();
        let local_tys = BTreeMap::new();
        self.canonicalize_block_calls_inner(blk, subst, &locals, &local_tys)
    }

    pub(super) fn canonicalize_block_calls_inner(
        &self,
        blk: &Block,
        subst: &BTreeMap<String, String>,
        outer_locals: &BTreeMap<String, SmtSort>,
        outer_type_names: &BTreeMap<String, String>,
    ) -> Block {
        let mut locals = outer_locals.clone();
        let mut local_tys = outer_type_names.clone();
        let mut stmts = Vec::with_capacity(blk.stmts.len());
        for s in &blk.stmts {
            match s {
                Stmt::Let {
                    name,
                    ty,
                    value,
                    is_mut,
                    span,
                } => {
                    let cval =
                        self.canonicalize_expr_calls_inner(value, subst, &locals, &local_tys);
                    let lsort = ty
                        .as_ref()
                        .and_then(|t| type_to_smt_sort_enum_with_aliases(t, &self.type_aliases).ok())
                        .or_else(|| self.guess_expr_smt_sort(&cval, subst, &locals));
                    if let Some(sr) = lsort {
                        locals.insert(name.clone(), sr);
                    }
                    let lty = ty
                        .as_ref()
                        .and_then(named_type_head)
                        .or_else(|| self.infer_expr_type_name(&cval, subst, &local_tys));
                    if let Some(tn) = lty {
                        local_tys.insert(name.clone(), tn);
                    } else {
                        local_tys.remove(name);
                    }
                    stmts.push(Stmt::Let {
                        name: name.clone(),
                        ty: ty.clone(),
                        value: cval,
                        is_mut: *is_mut,
                        span: *span,
                    });
                }
                Stmt::LetRecord {
                    ty,
                    fields,
                    has_rest,
                    value,
                    is_mut,
                    span,
                } => {
                    let cval =
                        self.canonicalize_expr_calls_inner(value, subst, &locals, &local_tys);
                    stmts.push(Stmt::LetRecord {
                        ty: ty.clone(),
                        fields: fields.clone(),
                        has_rest: *has_rest,
                        value: cval,
                        is_mut: *is_mut,
                        span: *span,
                    });
                }
                Stmt::Return { value, span } => stmts.push(Stmt::Return {
                    value: value
                        .as_ref()
                        .map(|v| self.canonicalize_expr_calls_inner(v, subst, &locals, &local_tys)),
                    span: *span,
                }),
                Stmt::Expr {
                    expr,
                    is_discard,
                    span,
                } => stmts.push(Stmt::Expr {
                    expr: self.canonicalize_expr_calls_inner(expr, subst, &locals, &local_tys),
                    is_discard: *is_discard,
                    span: *span,
                }),
                Stmt::Assert { cond, proof, span } => stmts.push(Stmt::Assert {
                    cond: self.canonicalize_expr_calls_inner(cond, subst, &locals, &local_tys),
                    proof: proof.as_ref().map(|b| {
                        self.canonicalize_block_calls_inner(b, subst, &locals, &local_tys)
                    }),
                    span: *span,
                }),
                other => stmts.push(other.clone()),
            }
        }
        Block {
            stmts,
            tail: blk.tail.as_deref().map(|t| {
                Box::new(self.canonicalize_expr_calls_inner(t, subst, &locals, &local_tys))
            }),
            span: blk.span,
        }
    }
}
