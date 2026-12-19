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

fn leftmost_ident(expr: &Expr) -> Option<&str> {
    match &expr.kind {
        ExprKind::Ident(s) => Some(s.as_str()),
        ExprKind::Field { target, .. } => leftmost_ident(target),
        _ => None,
    }
}

pub(super) fn named_type_head(ty: &TypeExpr) -> Option<String> {
    match ty {
        TypeExpr::Named { name, args, .. } if args.is_empty() => Some(name.clone()),
        _ => None,
    }
}

fn collect_pattern_type_names(
    pat: &Pattern,
    scrut_ty: Option<&str>,
    adt_registry: &SmtAdtRegistry,
    out: &mut BTreeMap<String, Option<String>>,
) {
    match pat {
        Pattern::Ident(v, _) if v != "_" => {
            if adt_registry.lookup_variant(v).is_none() {
                out.insert(v.clone(), scrut_ty.map(|st| st.to_string()));
            }
        }
        Pattern::Bind {
            name,
            pat: inner,
            ..
        } => {
            if name != "_" {
                out.insert(name.clone(), scrut_ty.map(|st| st.to_string()));
            }
            collect_pattern_type_names(inner, scrut_ty, adt_registry, out);
        }
        Pattern::Variant {
            name,
            binding: Some(b),
            ..
        } if b != "_" => {
            let vi = scrut_ty
                .and_then(|st| adt_registry.lookup_qualified(st, name))
                .or_else(|| adt_registry.lookup_variant(name));
            let f_ty = vi
                .and_then(|vi| vi.field_type_names.first())
                .and_then(|o| o.as_ref())
                .cloned();
            out.insert(b.clone(), f_ty);
        }
        Pattern::VariantMulti { name, patterns, .. } => {
            let vi = scrut_ty
                .and_then(|st| adt_registry.lookup_qualified(st, name))
                .or_else(|| adt_registry.lookup_variant(name));
            if let Some(vi) = vi {
                for (idx, sub_p) in patterns.iter().enumerate() {
                    let f_ty = vi.field_type_names.get(idx).and_then(|o| o.as_deref());
                    collect_pattern_type_names(sub_p, f_ty, adt_registry, out);
                }
            }
        }
        _ => {}
    }
}

impl SmtQuery {
    fn is_known_type_name(&self, name: &str) -> bool {
        if self.adt_registry.enums.contains_key(name)
            || self.type_aliases.contains_key(name)
            || taut_syntax::ScalarKind::from_name(name).is_some()
            || matches!(name, "Int" | "Bool" | "Float" | "Text" | "Bytes")
            || self.pure_methods.keys().any(|(ty, _)| ty == name)
        {
            return true;
        }
        if let Some(short) = name.rsplit('.').next()
            && short != name
        {
            return self.adt_registry.enums.contains_key(short)
                || self.type_aliases.contains_key(short)
                || self.pure_methods.keys().any(|(ty, _)| ty == short);
        }
        false
    }

    pub(super) fn infer_expr_type_name(
        &self,
        expr: &Expr,
        subst: &BTreeMap<String, String>,
        local_type_names: &BTreeMap<String, Option<String>>,
        inherit_outer_vars: bool,
    ) -> Option<String> {
        match &expr.kind {
            ExprKind::Ident(v) => {
                if let Some(opt_t) = local_type_names.get(v) {
                    return opt_t.clone();
                }
                if let Some(s) = subst.get(v) {
                    if let Some(opt_t) = local_type_names.get(s) {
                        return opt_t.clone();
                    }
                    if inherit_outer_vars
                        && let Some(t) = self
                            .var_type_names
                            .get(s)
                            .or_else(|| self.adt_vars.get(s))
                    {
                        return Some(t.clone());
                    }
                }
                if inherit_outer_vars
                    && let Some(t) = self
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
            ExprKind::Old(inner) => {
                self.infer_expr_type_name(inner, subst, local_type_names, inherit_outer_vars)
            }
            ExprKind::Cast { ty, .. } => named_type_head(ty),
            ExprKind::Field { target, field } => {
                if let ExprKind::Ident(base) = &target.kind
                    && let Some(mapped) = subst.get(base)
                {
                    let mapped_path = format!("{}.{}", mapped, field);
                    if let Some(opt_t) = local_type_names.get(&mapped_path) {
                        return opt_t.clone();
                    }
                    if inherit_outer_vars
                        && let Some(t) = self
                            .var_type_names
                            .get(&mapped_path)
                            .or_else(|| self.adt_vars.get(&mapped_path))
                    {
                        return Some(t.clone());
                    }
                }
                if let Some(path) = dotted_path_of_expr(expr) {
                    if let Some(opt_t) = local_type_names.get(&path) {
                        return opt_t.clone();
                    }
                    if inherit_outer_vars
                        && let Some(t) = self
                            .var_type_names
                            .get(&path)
                            .or_else(|| self.adt_vars.get(&path))
                    {
                        return Some(t.clone());
                    }
                }
                if let Some(tname) = dotted_path_of_expr(target) {
                    if let Some(vi) = self.adt_registry.lookup_qualified(&tname, field) {
                        return Some(vi.enum_name.clone());
                    }
                    if let Some(short) = tname.rsplit('.').next()
                        && short != tname
                        && let Some(vi) = self.adt_registry.lookup_qualified(short, field)
                    {
                        return Some(vi.enum_name.clone());
                    }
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
                    if let Some(tname) = dotted_path_of_expr(target) {
                        if let Some(vi) = self.adt_registry.lookup_qualified(&tname, field) {
                            return Some(vi.enum_name.clone());
                        }
                        if let Some(short) = tname.rsplit('.').next()
                            && short != tname
                            && let Some(vi) = self.adt_registry.lookup_qualified(short, field)
                        {
                            return Some(vi.enum_name.clone());
                        }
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
                .and_then(|e| {
                    self.infer_expr_type_name(e, subst, local_type_names, inherit_outer_vars)
                })
                .or_else(|| {
                    else_branch.as_deref().and_then(|e| {
                        self.infer_expr_type_name(e, subst, local_type_names, inherit_outer_vars)
                    })
                }),
            ExprKind::Block(b) | ExprKind::Wrapping(b) => b.tail.as_deref().and_then(|e| {
                self.infer_expr_type_name(e, subst, local_type_names, inherit_outer_vars)
            }),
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
        // Only allow short-name stripping for lowercase module-qualified paths (`mod.Type`),
        // NEVER stripping a type/enum prefix (e.g., `State.Ready` is a value of enum `State`,
        // not a module-qualified type `Ready`).
        if let Some((prefix, short)) = type_name.rsplit_once('.') {
            let prefix_is_type_or_upper = self.is_known_type_name(prefix)
                || self.adt_registry.lookup_qualified(prefix, short).is_some()
                || prefix
                    .split('.')
                    .any(|seg| seg.starts_with(|c: char| c.is_ascii_uppercase()));
            if !prefix_is_type_or_upper
                && let Some(v) = self
                    .pure_methods
                    .get(&(short.to_string(), method.to_string()))
            {
                return Some(v.as_slice());
            }
        }
        None
    }

    fn param_arg_compatible(
        &self,
        param_ty: &TypeExpr,
        arg_expr: &Expr,
        subst: &BTreeMap<String, String>,
        local_sorts: &BTreeMap<String, SmtSort>,
        local_type_names: &BTreeMap<String, Option<String>>,
        inherit_outer_vars: bool,
    ) -> bool {
        if let Some(p_adt) = self.adt_registry.adt_name_for_type(param_ty, &self.type_aliases) {
            if let Some(a_ty) =
                self.infer_expr_type_name(arg_expr, subst, local_type_names, inherit_outer_vars)
            {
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
        if let Some(asort) = self.guess_expr_smt_sort_with_scope(
            arg_expr,
            subst,
            local_sorts,
            inherit_outer_vars,
        ) {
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
        local_type_names: &BTreeMap<String, Option<String>>,
        inherit_outer_vars: bool,
        sp: Span,
    ) -> Option<(String, Vec<CallArg>)> {
        if self.pure_methods.is_empty() {
            return None;
        }
        // 1. Type-qualified static / UFCS call: `Type.m(args...)` or `Type.m(self_arg, args...)`
        if let Some(tpath) = dotted_path_of_expr(c_target) {
            let root = leftmost_ident(c_target);
            let is_local_or_subst = |k: &str| {
                local_type_names.contains_key(k)
                    || local_sorts.contains_key(k)
                    || subst.contains_key(k)
                    || (inherit_outer_vars
                        && (self.var_type_names.contains_key(k)
                            || self.vars.contains_key(k)
                            || self.adt_vars.contains_key(k)))
            };
            let is_value_var = is_local_or_subst(&tpath) || root.is_some_and(is_local_or_subst);
            let target_has_value_type = self
                .infer_expr_type_name(c_target, subst, local_type_names, inherit_outer_vars)
                .is_some();
            // Reject qualified enum/value paths like `State.Ready.m()` from static type dispatch:
            // if the prefix before `.` is a known type/enum or uppercase-initial, `c_target` is a
            // value (enum variant / associated constant), NOT a module-qualified type name.
            let prefix_is_type = matches!(
                &c_target.kind,
                ExprKind::Field { target, .. }
                    if dotted_path_of_expr(target).is_some_and(|p| {
                        self.is_known_type_name(&p)
                            || p.split('.')
                                .any(|seg| seg.starts_with(|c: char| c.is_ascii_uppercase()))
                    })
            );
            if !is_value_var
                && !target_has_value_type
                && !prefix_is_type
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
                                inherit_outer_vars,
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
                                        inherit_outer_vars,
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
        let recv_ty =
            self.infer_expr_type_name(c_target, subst, local_type_names, inherit_outer_vars)?;
        let mut cur_ty = recv_ty;
        for _ in 0..8 {
            if let Some(cands) = self.lookup_pure_method_cands(&cur_ty, method) {
                let mut matched: Option<(String, Vec<CallArg>)> = None;
                for mangled in cands {
                    let Some(fdecl) = self.pure_fns.get(mangled) else {
                        continue;
                    };
                    if fdecl
                        .params
                        .first()
                        .is_none_or(|p| p.name != "self" || p.is_inout)
                    {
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
                                inherit_outer_vars,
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
                                        inherit_outer_vars,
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
        local_type_names: &BTreeMap<String, Option<String>>,
        inherit_outer_vars: bool,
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
                        inherit_outer_vars,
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
        self.canonicalize_expr_calls_inner(expr, subst, &locals, &local_tys, true)
    }

    /// Canonicalizes calls inside a callee contract/body using ONLY the callee's own parameter
    /// sorts & nominal type names (never inheriting the caller's `var_type_names`/`vars`/`adt_vars`).
    pub(super) fn canonicalize_expr_calls_scoped(
        &self,
        expr: &Expr,
        subst: &BTreeMap<String, String>,
        scoped_sorts: &BTreeMap<String, SmtSort>,
        scoped_type_names: &BTreeMap<String, Option<String>>,
    ) -> Expr {
        self.canonicalize_expr_calls_inner(expr, subst, scoped_sorts, scoped_type_names, false)
    }

    pub(super) fn canonicalize_expr_calls_inner(
        &self,
        expr: &Expr,
        subst: &BTreeMap<String, String>,
        local_sorts: &BTreeMap<String, SmtSort>,
        local_type_names: &BTreeMap<String, Option<String>>,
        inherit_outer_vars: bool,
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
                            inherit_outer_vars,
                        ),
                    })
                    .collect();
                if let ExprKind::Field { target, field } = &callee.kind {
                    let c_target = self.canonicalize_expr_calls_inner(
                        target,
                        subst,
                        local_sorts,
                        local_type_names,
                        inherit_outer_vars,
                    );
                    // Generic & compositional component trait-method UF canonicalization for `@verify.law`:
                    // 1) Static call `T.m(args...)` / `ComponentType.m(args...)`
                    if let ExprKind::Ident(tp) = &c_target.kind
                        && let Some((uf_sym, has_self)) =
                            self.trait_method_uf_map.get(&(tp.clone(), field.clone()))
                        && !*has_self
                    {
                        return Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr {
                                    kind: ExprKind::Ident(uf_sym.clone()),
                                    span: callee.span,
                                    id: Default::default(),
                                }),
                                args: raw_args,
                            },
                            span: sp,
                            id: Default::default(),
                        };
                    }
                    // 2) Receiver method call `x.m(args...)` where `x: T` or `x.f: ComponentType`
                    if !self.trait_method_uf_map.is_empty()
                        && let Some(recv_ty) = self.infer_expr_type_name(
                            &c_target,
                            subst,
                            local_type_names,
                            inherit_outer_vars,
                        )
                        && let Some((uf_sym, has_self)) =
                            self.trait_method_uf_map.get(&(recv_ty, field.clone()))
                        && *has_self
                    {
                        let mut uf_args = Vec::with_capacity(raw_args.len() + 1);
                        uf_args.push(CallArg {
                            name: None,
                            value: c_target,
                        });
                        uf_args.extend(raw_args);
                        return Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr {
                                    kind: ExprKind::Ident(uf_sym.clone()),
                                    span: callee.span,
                                    id: Default::default(),
                                }),
                                args: uf_args,
                            },
                            span: sp,
                            id: Default::default(),
                        };
                    }
                    if let Some((mangled, m_args)) = self.resolve_smt_pure_method_call(
                        &c_target,
                        field,
                        &raw_args,
                        subst,
                        local_sorts,
                        local_type_names,
                        inherit_outer_vars,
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
                        inherit_outer_vars,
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
                                            inherit_outer_vars,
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
                            inherit_outer_vars,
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
                                        inherit_outer_vars,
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
                    inherit_outer_vars,
                )),
                right: Box::new(self.canonicalize_expr_calls_inner(
                    right,
                    subst,
                    local_sorts,
                    local_type_names,
                    inherit_outer_vars,
                )),
            },
            ExprKind::Unary { op, expr: inner } => ExprKind::Unary {
                op: *op,
                expr: Box::new(self.canonicalize_expr_calls_inner(
                    inner,
                    subst,
                    local_sorts,
                    local_type_names,
                    inherit_outer_vars,
                )),
            },
            ExprKind::Cast {
                expr: inner,
                ty,
                mode,
            } => ExprKind::Cast {
                expr: Box::new(self.canonicalize_expr_calls_inner(
                    inner,
                    subst,
                    local_sorts,
                    local_type_names,
                    inherit_outer_vars,
                )),
                ty: ty.clone(),
                mode: *mode,
            },
            ExprKind::MatchPred {
                scrutinee,
                patterns,
            } => ExprKind::MatchPred {
                scrutinee: Box::new(self.canonicalize_expr_calls_inner(
                    scrutinee,
                    subst,
                    local_sorts,
                    local_type_names,
                    inherit_outer_vars,
                )),
                patterns: patterns.clone(),
            },
            ExprKind::Old(inner) => ExprKind::Old(Box::new(self.canonicalize_expr_calls_inner(
                inner,
                subst,
                local_sorts,
                local_type_names,
                inherit_outer_vars,
            ))),
            ExprKind::Field { target, field } => ExprKind::Field {
                target: Box::new(self.canonicalize_expr_calls_inner(
                    target,
                    subst,
                    local_sorts,
                    local_type_names,
                    inherit_outer_vars,
                )),
                field: field.clone(),
            },
            ExprKind::Index { target, index } => ExprKind::Index {
                target: Box::new(self.canonicalize_expr_calls_inner(
                    target,
                    subst,
                    local_sorts,
                    local_type_names,
                    inherit_outer_vars,
                )),
                index: Box::new(self.canonicalize_expr_calls_inner(
                    index,
                    subst,
                    local_sorts,
                    local_type_names,
                    inherit_outer_vars,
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
                    inherit_outer_vars,
                )),
                then_block: self.canonicalize_block_calls_inner(
                    then_block,
                    subst,
                    local_sorts,
                    local_type_names,
                    inherit_outer_vars,
                ),
                else_branch: else_branch.as_deref().map(|e| {
                    Box::new(self.canonicalize_expr_calls_inner(
                        e,
                        subst,
                        local_sorts,
                        local_type_names,
                        inherit_outer_vars,
                    ))
                }),
            },
            ExprKind::Match { scrutinee, arms } => {
                let c_scrut = self.canonicalize_expr_calls_inner(
                    scrutinee,
                    subst,
                    local_sorts,
                    local_type_names,
                    inherit_outer_vars,
                );
                let scrut_ty = self.infer_expr_type_name(
                    &c_scrut,
                    subst,
                    local_type_names,
                    inherit_outer_vars,
                );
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
                                        inherit_outer_vars,
                                    )
                                }),
                                body: self.canonicalize_expr_calls_inner(
                                    &a.body,
                                    subst,
                                    local_sorts,
                                    &arm_tys,
                                    inherit_outer_vars,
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
                inherit_outer_vars,
            )),
            ExprKind::Wrapping(blk) => ExprKind::Wrapping(self.canonicalize_block_calls_inner(
                blk,
                subst,
                local_sorts,
                local_type_names,
                inherit_outer_vars,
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
                q_tys.insert(var.clone(), var_ty.as_deref().and_then(named_type_head));
                ExprKind::Quantifier {
                    is_forall: *is_forall,
                    var: var.clone(),
                    var_ty: var_ty.clone(),
                    triggers: triggers
                        .iter()
                        .map(|t| {
                            self.canonicalize_expr_calls_inner(
                                t,
                                subst,
                                &q_locals,
                                &q_tys,
                                inherit_outer_vars,
                            )
                        })
                        .collect(),
                    lo: Box::new(self.canonicalize_expr_calls_inner(
                        lo,
                        subst,
                        local_sorts,
                        local_type_names,
                        inherit_outer_vars,
                    )),
                    hi: Box::new(self.canonicalize_expr_calls_inner(
                        hi,
                        subst,
                        local_sorts,
                        local_type_names,
                        inherit_outer_vars,
                    )),
                    body: Box::new(self.canonicalize_expr_calls_inner(
                        body,
                        subst,
                        &q_locals,
                        &q_tys,
                        inherit_outer_vars,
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
        self.canonicalize_block_calls_inner(blk, subst, &locals, &local_tys, true)
    }

    /// Canonicalizes calls inside a callee body using ONLY the callee's own parameter sorts &
    /// nominal type names (never inheriting the caller's `var_type_names`/`vars`/`adt_vars`).
    pub(super) fn canonicalize_block_calls_scoped(
        &self,
        blk: &Block,
        subst: &BTreeMap<String, String>,
        scoped_sorts: &BTreeMap<String, SmtSort>,
        scoped_type_names: &BTreeMap<String, Option<String>>,
    ) -> Block {
        self.canonicalize_block_calls_inner(blk, subst, scoped_sorts, scoped_type_names, false)
    }

    pub(super) fn canonicalize_block_calls_inner(
        &self,
        blk: &Block,
        subst: &BTreeMap<String, String>,
        outer_locals: &BTreeMap<String, SmtSort>,
        outer_type_names: &BTreeMap<String, Option<String>>,
        inherit_outer_vars: bool,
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
                    let cval = self.canonicalize_expr_calls_inner(
                        value,
                        subst,
                        &locals,
                        &local_tys,
                        inherit_outer_vars,
                    );
                    let lsort = ty
                        .as_ref()
                        .and_then(|t| type_to_smt_sort_enum_with_aliases(t, &self.type_aliases).ok())
                        .or_else(|| {
                            self.guess_expr_smt_sort_with_scope(
                                &cval,
                                subst,
                                &locals,
                                inherit_outer_vars,
                            )
                        });
                    if let Some(sr) = lsort {
                        locals.insert(name.clone(), sr);
                    } else {
                        locals.remove(name);
                    }
                    let lty = ty.as_ref().and_then(named_type_head).or_else(|| {
                        self.infer_expr_type_name(&cval, subst, &local_tys, inherit_outer_vars)
                    });
                    // Insert `Option<String>` (even `None`) so shadowed locals never fall through
                    // to an outer caller variable of the same name.
                    local_tys.insert(name.clone(), lty);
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
                    let cval = self.canonicalize_expr_calls_inner(
                        value,
                        subst,
                        &locals,
                        &local_tys,
                        inherit_outer_vars,
                    );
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
                    value: value.as_ref().map(|v| {
                        self.canonicalize_expr_calls_inner(
                            v,
                            subst,
                            &locals,
                            &local_tys,
                            inherit_outer_vars,
                        )
                    }),
                    span: *span,
                }),
                Stmt::Expr {
                    expr,
                    is_discard,
                    span,
                } => stmts.push(Stmt::Expr {
                    expr: self.canonicalize_expr_calls_inner(
                        expr,
                        subst,
                        &locals,
                        &local_tys,
                        inherit_outer_vars,
                    ),
                    is_discard: *is_discard,
                    span: *span,
                }),
                Stmt::Assert { cond, proof, span } => stmts.push(Stmt::Assert {
                    cond: self.canonicalize_expr_calls_inner(
                        cond,
                        subst,
                        &locals,
                        &local_tys,
                        inherit_outer_vars,
                    ),
                    proof: proof.as_ref().map(|b| {
                        self.canonicalize_block_calls_inner(
                            b,
                            subst,
                            &locals,
                            &local_tys,
                            inherit_outer_vars,
                        )
                    }),
                    span: *span,
                }),
                other => stmts.push(other.clone()),
            }
        }
        Block {
            stmts,
            tail: blk.tail.as_deref().map(|t| {
                Box::new(self.canonicalize_expr_calls_inner(
                    t,
                    subst,
                    &locals,
                    &local_tys,
                    inherit_outer_vars,
                ))
            }),
            span: blk.span,
        }
    }

    /// Registers an uninterpreted SMT function symbol for a generic type parameter's trait method
    /// (`T.m(...)` or `x.m(...)` where `x: T`) so generic callers consume `@verify.law` axioms
    /// uniformly without hardcoded trait-name whitelists.
    pub fn register_trait_method_uf(
        &mut self,
        type_param: String,
        method_name: String,
        uf_sym: String,
        has_self: bool,
        param_sorts: Vec<String>,
        ret_sort: SmtSort,
    ) {
        self.trait_method_uf_map
            .entry((type_param, method_name))
            .or_insert_with(|| {
                self.trait_uf_decls
                    .insert(uf_sym.clone(), (param_sorts, ret_sort));
                (uf_sym, has_self)
            });
    }

    pub fn add_trait_law_axiom(&mut self, required_uf_syms: Vec<String>, smt2_assert: String) {
        self.trait_law_axioms.push((required_uf_syms, smt2_assert));
    }

    pub(super) fn emit_trait_uf_and_bytes_eq_decls(
        &self,
        used_tokens: &BTreeSet<String>,
        body: &mut String,
    ) {
        let mut emitted_ufs: BTreeSet<String> = BTreeSet::new();
        for (uf_sym, (psorts, rsort)) in &self.trait_uf_decls {
            let sym = smt_ident(uf_sym);
            if !used_tokens.contains(&sym) {
                continue;
            }
            emitted_ufs.insert(sym.clone());
            if psorts.is_empty() {
                body.push_str(&format!("(declare-const {} {})\n", sym, rsort.as_str()));
            } else {
                body.push_str(&format!(
                    "(declare-fun {} ({}) {})\n",
                    sym,
                    psorts.join(" "),
                    rsort.as_str()
                ));
            }
        }
        for (req_ufs, ax) in &self.trait_law_axioms {
            if !req_ufs.is_empty() && req_ufs.iter().all(|u| emitted_ufs.contains(&smt_ident(u))) {
                body.push_str(ax);
                body.push('\n');
            }
        }
        if used_tokens.contains("bytes_eq_range") {
            body.push_str("(declare-fun bytes_eq_range (Int Int Int Int Int) Bool)\n");
            body.push_str("(assert (forall ((__be_a Int) (__be_o Int) (__be_n Int)) (bytes_eq_range __be_a __be_o __be_a __be_o __be_n)))\n");
            body.push_str("(assert (forall ((__be_a Int) (__be_oa Int) (__be_b Int) (__be_ob Int) (__be_n Int)) (= (bytes_eq_range __be_a __be_oa __be_b __be_ob __be_n) (bytes_eq_range __be_b __be_ob __be_a __be_oa __be_n))))\n");
        }
        if used_tokens.contains("f64_to_bits") {
            body.push_str("(declare-fun f64_to_bits (Float64) Int)\n");
        }
        if used_tokens.contains("f32_to_bits") {
            body.push_str("(declare-fun f32_to_bits (Float32) Int)\n");
        }
    }

    pub(super) fn is_builtin_smt_fn(fname: &str) -> bool {
        matches!(
            fname,
            "len"
                | "bytes_len"
                | "is_finite"
                | "__smt_bind_eq"
                | "__smt_const_array"
                | "__smt_store"
                | "__smt_list_get"
                | "__smt_const_set"
                | "__smt_set_store"
                | "__smt_set_contains"
                | "__smt_map_get"
                | "__smt_map_get_or"
                | "__smt_bytes_read_u16_le"
                | "__smt_bytes_read_u16_be"
                | "__smt_bytes_read_u32_le"
                | "__smt_bytes_read_u32_be"
                | "__smt_bytes_read_u64_le"
                | "__smt_bytes_read_u64_be"
                | "__smt_bytes_write_u16_le"
                | "__smt_bytes_write_u16_be"
                | "__smt_bytes_write_u32_le"
                | "__smt_bytes_write_u32_be"
                | "__smt_bytes_write_u64_le"
                | "__smt_bytes_write_u64_be"
                | "__smt_bytes_push_u8"
                | "__smt_bytes_push_u16_le"
                | "__smt_bytes_push_u16_be"
                | "__smt_bytes_push_u32_le"
                | "__smt_bytes_push_u32_be"
                | "__smt_bytes_push_u64_le"
                | "__smt_bytes_push_u64_be"
                | "__smt_bytes_set_guarded"
                | "bytes_read_u16_le"
                | "bytes_read_u16_be"
                | "bytes_read_u32_le"
                | "bytes_read_u32_be"
                | "bytes_read_u64_le"
                | "bytes_read_u64_be"
                | "bytes_write_u16_le"
                | "bytes_write_u16_be"
                | "bytes_write_u32_le"
                | "bytes_write_u32_be"
                | "bytes_write_u64_le"
                | "bytes_write_u64_be"
                | "bytes_get"
                | "bytes_set"
                | "bytes_filled"
                | "Some"
                | "Ok"
                | "Err"
                | "set_contains"
                | "set_insert"
                | "set_remove"
                | "map_get"
                | "map_contains"
                | "bytes_eq_range"
                | "f64_to_bits"
                | "f32_to_bits"
        )
    }
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use super::*;
    use taut_syntax::parse;

    #[test]
    fn r1_p1_scoped_callee_param_types_ignore_caller_shadowing() {
        // Two distinct nominal types sharing the same SMT sort (`Int`) with conflicting `m()` methods:
        //   TypeA.m(self) == 1, TypeB.m(self) == 2
        // Callee `f(x TypeB) Int ensures result == x.m()` has param `x: TypeB` (un-canonicalized).
        // Caller has `x: TypeA` in `q.var_type_names`. Encoding `f`'s contract axioms MUST resolve
        // `x.m()` to `TypeB__m(x)` (== 2), NEVER hijacking caller's `x: TypeA` (`TypeA__m(x) == 1`)!
        let src = r#"
pub type TypeA = Int
pub type TypeB = Int

pub pure fn TypeA__m(self TypeA) Int { 1 }
pub pure fn TypeB__m(self TypeB) Int { 2 }

pub pure fn f(x TypeB) Int
    ensures result == x.m()
{
    2
}
"#;
        let prog = parse(src).expect("parse shadowed nominal param test");
        let mut pure_fns: BTreeMap<String, FnDecl> = BTreeMap::new();
        let mut aliases: BTreeMap<String, TypeAliasDecl> = BTreeMap::new();
        for it in prog.items {
            match it {
                Item::Fn(f) => {
                    pure_fns.insert(f.name.clone(), f);
                }
                Item::TypeAlias(ta) => {
                    aliases.insert(ta.name.clone(), ta);
                }
                _ => {}
            }
        }
        let mut pure_methods: BTreeMap<(String, String), Vec<String>> = BTreeMap::new();
        pure_methods.insert(("TypeA".into(), "m".into()), vec!["TypeA__m".into()]);
        pure_methods.insert(("TypeB".into(), "m".into()), vec!["TypeB__m".into()]);

        let mut base = SmtQuery::new(pure_fns)
            .with_type_aliases(aliases)
            .with_pure_methods(pure_methods);
        base.declare_int("x");
        base.declare_var_type_name("x", "TypeA");
        base.declare_int("y");
        base.declare_var_type_name("y", "TypeB");
        base.premises.push("(= (TypeA__m x) 1)".into());
        base.premises.push("(= (TypeB__m y) 2)".into());
        base.premises.push("(and (>= y 0) (<= y 100))".into());
        base.auto_opaque_fns.insert("f".into());

        // Inspect emitted auto-opaque contract axiom directly: MUST reference `TypeB__m`, NEVER `TypeA__m`.
        let emitted: BTreeSet<String> = ["TypeA__m", "TypeB__m", "f"]
            .into_iter()
            .map(String::from)
            .collect();
        let f_decl = base.pure_fns.get("f").unwrap().clone();
        let axioms = base.encode_auto_opaque_contract_axioms(&f_decl, &emitted);
        assert!(
            axioms.iter().any(|ax| ax.contains("TypeB__m"))
                && axioms.iter().all(|ax| !ax.contains("TypeA__m")),
            "R1 P1: auto-opaque axiom for `f(x: TypeB)` must resolve `x.m()` to `TypeB__m`, never `TypeA__m`; got {:?}",
            axioms
        );

        // Fault-injection negative: `f(y) == 1` MUST NOT prove (would falsely prove if `x: TypeA` leaked!).
        let mut q_bad = base.clone();
        q_bad.goal = "(= (f y) 1)".into();
        let bad_out = q_bad.solve();
        assert!(
            !matches!(bad_out, SmtOutcome::Proved),
            "R1 P1: caller `x: TypeA` MUST NOT hijack callee `f(x: TypeB)` contract `x.m()`; got {:?}",
            bad_out
        );

        // Positive: `f(y) == 2` MUST prove via `TypeB__m`.
        let mut q_ok = base;
        q_ok.goal = "(= (f y) 2)".into();
        assert_eq!(
            q_ok.solve(),
            SmtOutcome::Proved,
            "R1 P1: callee `f(x: TypeB)` contract `x.m()` must resolve to `TypeB__m`"
        );
    }

    #[test]
    fn r1_p1_qualified_enum_variant_never_dispatches_to_unrelated_type_method() {
        // `enum State { Ready, Busy }` vs unrelated `type Ready = Int` with static `Ready.m() == 99`.
        // `State.Ready.m()` MUST NEVER strip `State.` and call `Ready__m()`!
        let src = r#"
pub enum State {
    Ready,
    Busy,
}

pub type Ready = Int

pub pure fn Ready__m() Int { 99 }
pub pure fn State__tag_val(self State) Int {
    match self {
        State.Ready => 10
        State.Busy => 20
    }
}

pub pure fn probe_bad() Bool { State.Ready.m() == 99 }
pub pure fn probe_ok() Bool { State.Ready.tag_val() == 10 }
"#;
        let prog = parse(src).expect("parse enum variant vs type static test");
        let mut pure_fns: BTreeMap<String, FnDecl> = BTreeMap::new();
        let mut aliases: BTreeMap<String, TypeAliasDecl> = BTreeMap::new();
        let mut enums: BTreeMap<String, EnumDecl> = BTreeMap::new();
        let mut bad_expr = None;
        let mut ok_expr = None;
        for it in prog.items {
            match it {
                Item::Fn(f) if f.name == "probe_bad" => bad_expr = f.body.tail.map(|e| *e),
                Item::Fn(f) if f.name == "probe_ok" => ok_expr = f.body.tail.map(|e| *e),
                Item::Fn(f) => {
                    pure_fns.insert(f.name.clone(), f);
                }
                Item::TypeAlias(ta) => {
                    aliases.insert(ta.name.clone(), ta);
                }
                Item::Enum(ed) => {
                    enums.insert(ed.name.clone(), ed);
                }
                _ => {}
            }
        }
        let adt_reg = SmtAdtRegistry::from_enums(&enums, &aliases);
        let mut pure_methods: BTreeMap<(String, String), Vec<String>> = BTreeMap::new();
        pure_methods.insert(("Ready".into(), "m".into()), vec!["Ready__m".into()]);
        pure_methods.insert(("State".into(), "tag_val".into()), vec!["State__tag_val".into()]);

        let q = SmtQuery::new(pure_fns)
            .with_type_aliases(aliases)
            .with_adt_registry(adt_reg)
            .with_pure_methods(pure_methods);

        // Negative: `State.Ready.m()` MUST NOT canonicalize to `Ready__m()`!
        let canon_bad = q.canonicalize_expr_calls_with_subst(&bad_expr.unwrap(), &BTreeMap::new());
        let bad_dbg = format!("{:?}", canon_bad);
        assert!(
            !bad_dbg.contains("Ready__m"),
            "R1 P1: `State.Ready.m()` MUST NOT strip enum prefix and dispatch to `Ready__m()`, got: {}",
            bad_dbg
        );

        // Positive: `State.Ready.tag_val()` MUST dispatch as instance call `State__tag_val(State.Ready)`!
        let mut q_ok = q;
        q_ok.set_goal_expr(&ok_expr.unwrap(), &BTreeMap::new())
            .expect("encode State.Ready.tag_val() == 10");
        assert_eq!(
            q_ok.solve(),
            SmtOutcome::Proved,
            "R1 P1: `State.Ready.tag_val()` must dispatch to `State__tag_val(State.Ready)`"
        );
    }
}
