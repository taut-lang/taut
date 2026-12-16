//! Wave L-2a lowering helpers (pure front-end desugaring — 0 new MIR/backend instructions):
//! 1. Target-typed `.Variant` / `.Variant(args)` / `.Variant { ... }` -> explicit `Enum.Variant(...)` / `Some(...)` / `None`.
//! 2. Named-field enum variant construction `Enum.Var { f = v, ... }` -> positional `Enum.Var(v0, v1, ...)`
//!    in `VariantDecl.fields` declaration order, and named-field enum `Pattern::Record` -> `Pattern::VariantMulti` / `Pattern::Variant`.
//! 3. Optional chaining `__opt_chain_wrap(inner)` -> `Some(inner)` or `inner` (auto-flattened).

use super::*;

impl LowerCtx {
    pub(super) fn is_dot_variant_expr(expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Ident(s) => s.starts_with('.'),
            ExprKind::Call { callee, .. } => {
                matches!(&callee.kind, ExprKind::Ident(s) if s.starts_with('.'))
            }
            ExprKind::RecordLit { name, .. } => name.starts_with('.'),
            _ => false,
        }
    }

    pub(super) fn resolve_dot_variant(
        &self,
        expr_id: NodeId,
        dot_name: &str,
        expected_ty: Option<&TypeExpr>,
    ) -> Option<(String, String)> {
        if expr_id.is_valid()
            && let Some(dv) = self.hir.dot_variants.get(&expr_id)
        {
            return Some((dv.enum_name.clone(), dv.variant_name.clone()));
        }
        let vname = dot_name.strip_prefix('.')?;
        let exp = expected_ty?;
        if let TypeExpr::Named { name, .. } = self.resolve_alias(exp)
            && name != "Any"
        {
            if name == "Option" && matches!(vname, "Some" | "None") {
                return Some(("Option".into(), vname.to_string()));
            }
            if name == "Result" && matches!(vname, "Ok" | "Err") {
                return Some(("Result".into(), vname.to_string()));
            }
            if let Some(ed) = self.enums.get(&name).or_else(|| self.generic_enums.get(&name))
                && ed.variants.iter().any(|v| v.name == vname)
            {
                return Some((ed.name.clone(), vname.to_string()));
            }
        }
        None
    }

    pub(super) fn resolve_enum_variant_lit_decl(
        &self,
        expr_id: NodeId,
        name: &str,
        expected_ty: Option<&TypeExpr>,
    ) -> Option<(EnumDecl, VariantDecl)> {
        if name.starts_with('.') {
            let (ename, vname) = self.resolve_dot_variant(expr_id, name, expected_ty)?;
            let ed = self
                .enums
                .get(&ename)
                .or_else(|| self.generic_enums.get(&ename))?;
            let vd = ed.variants.iter().find(|v| v.name == vname)?;
            return Some((ed.clone(), vd.clone()));
        }
        if let Some((ename, vname)) = name.rsplit_once('.') {
            let ed = self
                .enums
                .get(ename)
                .or_else(|| self.generic_enums.get(ename))?;
            let vd = ed.variants.iter().find(|v| v.name == vname)?;
            return Some((ed.clone(), vd.clone()));
        }
        if self.records.contains_key(name)
            || self.generic_records.contains_key(name)
            || self.unions.contains_key(name)
            || self.bitfields.contains_key(name)
        {
            return None;
        }
        if let Some((ename, _)) = self.enum_variants.get(name) {
            let ed = self
                .enums
                .get(ename)
                .or_else(|| self.generic_enums.get(ename))?;
            let vd = ed.variants.iter().find(|v| v.name == name)?;
            return Some((ed.clone(), vd.clone()));
        }
        None
    }

    pub(super) fn lower_dot_variant_ident(
        &self,
        expr_id: NodeId,
        dot_name: &str,
        expected_ty: Option<&TypeExpr>,
        sp: Span,
    ) -> Expr {
        if let Some((ename, vname)) = self.resolve_dot_variant(expr_id, dot_name, expected_ty) {
            if matches!(ename.as_str(), "Option" | "Result") {
                return Expr {
                    kind: ExprKind::Ident(vname),
                    span: sp,
                    id: expr_id,
                };
            }
            return Expr {
                kind: ExprKind::Field {
                    target: Box::new(Expr {
                        kind: ExprKind::Ident(ename),
                        span: sp,
                        id: Default::default(),
                    }),
                    field: vname,
                },
                span: sp,
                id: expr_id,
            };
        }
        Expr {
            kind: ExprKind::Ident(dot_name.strip_prefix('.').unwrap_or(dot_name).to_string()),
            span: sp,
            id: expr_id,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_dot_variant_call(
        &mut self,
        expr_id: NodeId,
        dot_name: &str,
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        expected_ty: Option<&TypeExpr>,
        sp: Span,
    ) -> Expr {
        let resolved = self.resolve_dot_variant(expr_id, dot_name, expected_ty);
        let (ename_opt, vname) = match resolved {
            Some((en, vn)) => (Some(en), vn),
            None => (None, dot_name.strip_prefix('.').unwrap_or(dot_name).to_string()),
        };
        let payload_tys: Vec<TypeExpr> = match (ename_opt.as_deref(), expected_ty) {
            (Some("Option"), Some(exp)) if vname == "Some" => {
                match self.resolve_alias(exp) {
                    TypeExpr::Named { name, args: ea, .. } if name == "Option" && !ea.is_empty() => {
                        vec![ea[0].clone()]
                    }
                    _ => Vec::new(),
                }
            }
            (Some("Result"), Some(exp)) if vname == "Ok" || vname == "Err" => {
                match self.resolve_alias(exp) {
                    TypeExpr::Named { name, args: ea, .. } if name == "Result" => {
                        let idx = if vname == "Ok" { 0 } else { 1 };
                        ea.get(idx).cloned().into_iter().collect()
                    }
                    _ => Vec::new(),
                }
            }
            (Some(en), _) => {
                let mut subst = BTreeMap::new();
                if let (Some(ge), Some(exp)) = (self.generic_enums.get(en), expected_ty)
                    && let TypeExpr::Named { args: ea, .. } = self.resolve_alias(exp)
                {
                    for (tp, ta) in ge.type_params.iter().zip(ea.iter()) {
                        subst.insert(tp.clone(), ta.clone());
                    }
                }
                self.enums
                    .get(en)
                    .or_else(|| self.generic_enums.get(en))
                    .and_then(|ed| ed.variants.iter().find(|v| v.name == vname))
                    .map(|vd| {
                        vd.fields
                            .iter()
                            .map(|f| {
                                if subst.is_empty() {
                                    f.ty.clone()
                                } else {
                                    subst_type(&f.ty, &subst)
                                }
                            })
                            .collect()
                    })
                    .unwrap_or_default()
            }
            _ => Vec::new(),
        };
        let lowered_args: Vec<CallArg> = args
            .iter()
            .enumerate()
            .map(|(i, a)| {
                let pty = payload_tys.get(i);
                let mut lv = self.lower_expr(&a.value, var_types, ret_ty, pty);
                if let Some(ft) = pty {
                    let aty = self.infer_expr_ty(&lv, var_types);
                    lv = self.maybe_box_dyn(lv, ft, &aty);
                }
                CallArg {
                    name: a.name.clone(),
                    value: lv,
                }
            })
            .collect();
        let callee_expr = match ename_opt {
            Some(ref en) if !matches!(en.as_str(), "Option" | "Result") => Expr {
                kind: ExprKind::Field {
                    target: Box::new(Expr {
                        kind: ExprKind::Ident(en.clone()),
                        span: sp,
                        id: Default::default(),
                    }),
                    field: vname,
                },
                span: sp,
                id: Default::default(),
            },
            _ => Expr {
                kind: ExprKind::Ident(vname),
                span: sp,
                id: Default::default(),
            },
        };
        Expr {
            kind: ExprKind::Call {
                callee: Box::new(callee_expr),
                args: lowered_args,
            },
            span: sp,
            id: expr_id,
        }
    }

    /// Lowers a named-field enum variant construction (`Enum.Var { f = v, ... }` or `.Var { ... }`)
    /// into positional `Enum.Var(v0, v1, ...)` in exact `VariantDecl.fields` declaration order.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_enum_variant_record_lit(
        &mut self,
        expr_id: NodeId,
        ed: &EnumDecl,
        vd: &VariantDecl,
        fields: &[(String, Expr)],
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        expected_ty: Option<&TypeExpr>,
        sp: Span,
    ) -> Expr {
        let mut esubst = BTreeMap::new();
        if !ed.type_params.is_empty()
            && let Some(exp) = expected_ty
            && let TypeExpr::Named { name: en, args: ea, .. } = self.resolve_alias(exp)
            && en == ed.name
        {
            for (tp, ta) in ed.type_params.iter().zip(ea.iter()) {
                esubst.insert(tp.clone(), ta.clone());
            }
        }
        let provided: BTreeMap<&str, &Expr> =
            fields.iter().map(|(k, v)| (k.as_str(), v)).collect();
        let empty_vars = BTreeMap::new();
        let mut args: Vec<CallArg> = Vec::with_capacity(vd.fields.len());
        for fd in &vd.fields {
            let eff_fty = if esubst.is_empty() {
                fd.ty.clone()
            } else {
                subst_type(&fd.ty, &esubst)
            };
            let lv = if let Some(&fval) = provided.get(fd.name.as_str()) {
                let mut v = self.lower_expr(fval, var_types, ret_ty, Some(&eff_fty));
                let aty = self.infer_expr_ty(&v, var_types);
                v = self.maybe_box_dyn(v, &eff_fty, &aty);
                v
            } else if let Some(def_expr) = &fd.default {
                let def_sub = if esubst.is_empty() {
                    def_expr.clone()
                } else {
                    subst_expr_types(def_expr, &esubst)
                };
                let mut v = self.lower_expr(&def_sub, &empty_vars, None, Some(&eff_fty));
                let aty = self.infer_expr_ty(&v, &empty_vars);
                v = self.maybe_box_dyn(v, &eff_fty, &aty);
                v
            } else {
                Expr {
                    kind: ExprKind::Int(0),
                    span: sp,
                    id: Default::default(),
                }
            };
            args.push(CallArg {
                name: None,
                value: lv,
            });
        }
        let ctor_ref = Expr {
            kind: ExprKind::Field {
                target: Box::new(Expr {
                    kind: ExprKind::Ident(ed.name.clone()),
                    span: sp,
                    id: Default::default(),
                }),
                field: vd.name.clone(),
            },
            span: sp,
            id: if args.is_empty() { expr_id } else { Default::default() },
        };
        if args.is_empty() {
            ctor_ref
        } else {
            Expr {
                kind: ExprKind::Call {
                    callee: Box::new(ctor_ref),
                    args,
                },
                span: sp,
                id: expr_id,
            }
        }
    }

    /// Lowers target-typed `.Variant` patterns and named-field enum `Pattern::Record` patterns
    /// into standard positional `Pattern::Variant` / `Pattern::VariantMulti` for all backends.
    pub(super) fn lower_enum_pattern(&self, scrutinee_ty: &TypeExpr, pat: &Pattern) -> Pattern {
        let base = self.resolve_alias(scrutinee_ty);
        match pat {
            Pattern::Bind { name, pat: inner, span } => Pattern::Bind {
                name: name.clone(),
                pat: Box::new(self.lower_enum_pattern(scrutinee_ty, inner)),
                span: *span,
            },
            Pattern::Tuple(ps, span) => {
                let elems = match &base {
                    TypeExpr::Tuple(ts, _) => ts.as_slice(),
                    _ => &[],
                };
                Pattern::Tuple(
                    ps.iter()
                        .enumerate()
                        .map(|(i, p)| {
                            let ety = elems.get(i).cloned().unwrap_or_else(|| named_ty("Any"));
                            self.lower_enum_pattern(&ety, p)
                        })
                        .collect(),
                    *span,
                )
            }
            Pattern::Variant {
                name,
                binding,
                span,
            } => {
                let norm_name = if let Some(short) = name.strip_prefix('.') {
                    match &base {
                        TypeExpr::Named { name: en, .. }
                            if !matches!(en.as_str(), "Option" | "Result" | "Any") =>
                        {
                            format!("{}.{}", en, short)
                        }
                        _ => short.to_string(),
                    }
                } else {
                    name.clone()
                };
                Pattern::Variant {
                    name: norm_name,
                    binding: binding.clone(),
                    span: *span,
                }
            }
            Pattern::VariantMulti {
                name,
                patterns,
                span,
            } => {
                let norm_name = if let Some(short) = name.strip_prefix('.') {
                    match &base {
                        TypeExpr::Named { name: en, .. }
                            if !matches!(en.as_str(), "Option" | "Result" | "Any") =>
                        {
                            format!("{}.{}", en, short)
                        }
                        _ => short.to_string(),
                    }
                } else {
                    name.clone()
                };
                let ptys = self.resolve_variant_payload_tys(&base, &norm_name);
                let lowered_pats = patterns
                    .iter()
                    .enumerate()
                    .map(|(i, sp)| {
                        let pty = ptys.get(i).cloned().unwrap_or_else(|| named_ty("Any"));
                        self.lower_enum_pattern(&pty, sp)
                    })
                    .collect();
                Pattern::VariantMulti {
                    name: norm_name,
                    patterns: lowered_pats,
                    span: *span,
                }
            }
            Pattern::Record {
                name,
                fields,
                has_rest,
                span,
            } => {
                if let TypeExpr::Named {
                    name: scrut_name,
                    args: scrut_args,
                    ..
                } = &base
                    && let Some(ed) = self
                        .enums
                        .get(scrut_name)
                        .or_else(|| self.generic_enums.get(scrut_name))
                {
                    let short = name.rsplit('.').next().unwrap_or(name);
                    if let Some(vd) = ed.variants.iter().find(|v| v.name == short) {
                        let mut tsubst = BTreeMap::new();
                        for (tp, ta) in ed.type_params.iter().zip(scrut_args.iter()) {
                            tsubst.insert(tp.clone(), ta.clone());
                        }
                        let mut subpats = Vec::with_capacity(vd.fields.len());
                        for fd in &vd.fields {
                            let fty = if tsubst.is_empty() {
                                fd.ty.clone()
                            } else {
                                subst_type(&fd.ty, &tsubst)
                            };
                            if let Some((_, fp)) = fields.iter().find(|(k, _)| k == &fd.name) {
                                subpats.push(self.lower_enum_pattern(&fty, fp));
                            } else {
                                subpats.push(Pattern::Wildcard(*span));
                            }
                        }
                        let qname = format!("{}.{}", ed.name, vd.name);
                        if subpats.is_empty() {
                            return Pattern::Variant {
                                name: qname,
                                binding: None,
                                span: *span,
                            };
                        }
                        if subpats.len() == 1 {
                            match &subpats[0] {
                                Pattern::Ident(b, _) => {
                                    return Pattern::Variant {
                                        name: qname,
                                        binding: Some(b.clone()),
                                        span: *span,
                                    };
                                }
                                Pattern::Wildcard(_) => {
                                    return Pattern::Variant {
                                        name: qname,
                                        binding: Some("_".into()),
                                        span: *span,
                                    };
                                }
                                _ => {}
                            }
                        }
                        return Pattern::VariantMulti {
                            name: qname,
                            patterns: subpats,
                            span: *span,
                        };
                    }
                }
                // Normal record pattern: still recurse into field sub-patterns!
                let rec = self
                    .records
                    .get(name)
                    .or_else(|| self.generic_records.get(name))
                    .or_else(|| {
                        let short = name.rsplit('.').next().unwrap_or(name);
                        self.records.get(short).or_else(|| self.generic_records.get(short))
                    });
                Pattern::Record {
                    name: name.clone(),
                    fields: fields
                        .iter()
                        .map(|(fnm, fp)| {
                            let fty = rec
                                .and_then(|rd| rd.fields.iter().find(|f| &f.name == fnm))
                                .map(|f| f.ty.clone())
                                .unwrap_or_else(|| named_ty("Any"));
                            (fnm.clone(), self.lower_enum_pattern(&fty, fp))
                        })
                        .collect(),
                    has_rest: *has_rest,
                    span: *span,
                }
            }
            other => other.clone(),
        }
    }

    /// Lowers `__opt_chain_wrap(inner)` to `Some(inner)` or `inner` (auto-flattening `Option[U]`).
    pub(super) fn lower_opt_chain_wrap(
        &mut self,
        expr_id: NodeId,
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
        ret_ty: Option<&TypeExpr>,
        sp: Span,
    ) -> Expr {
        let Some(arg0) = args.first() else {
            return Expr {
                kind: ExprKind::Ident("None".into()),
                span: sp,
                id: expr_id,
            };
        };
        let lowered_inner = self.lower_expr(&arg0.value, var_types, ret_ty, None);
        let should_wrap = if expr_id.is_valid()
            && let Some(&flag) = self.hir.opt_chain_wraps.get(&expr_id)
        {
            flag
        } else {
            let ity = self.resolve_alias(&self.infer_expr_ty(&lowered_inner, var_types));
            !matches!(ity, TypeExpr::Named { ref name, .. } if name == "Option")
        };
        if should_wrap {
            Expr {
                kind: ExprKind::Call {
                    callee: Box::new(Expr {
                        kind: ExprKind::Ident("Some".into()),
                        span: sp,
                        id: Default::default(),
                    }),
                    args: vec![CallArg {
                        name: None,
                        value: lowered_inner,
                    }],
                },
                span: sp,
                id: expr_id,
            }
        } else {
            lowered_inner
        }
    }
}
