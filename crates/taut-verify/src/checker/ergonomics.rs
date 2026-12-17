//! Wave L-2a Front-End Ergonomics verification & soundness helpers:
//! 1. Target-typed enum variant shorthand (`.Variant`, `.Variant(args)`, `.Variant { ... }`)
//!    with fail-closed resolution & `VerifiedHir.dot_variants` recording.
//! 2. Named-field enum variants (`Variant { pub f T, ... }`) & variant-level `where` invariants:
//!    - Fail-closed L0/L1-SMT verification (`E0412`) at every construction site;
//!    - Automatic assumption injection into L0 & L1-SMT inside every matching `match` arm.
//! 3. Optional chaining (`??.` / `??[`) receiver validation (`Option[T]`) & auto-flattening
//!    (`VerifiedHir.opt_chain_wraps`).

use super::*;

impl CheckerCtx {
    // -------------------------------------------------------------------------
    // 3. Optional Chaining (`??.` / `??[`)
    // -------------------------------------------------------------------------

    /// Detects the 1:1 parser-desugared optional chaining `Match`:
    /// `match recv { Some(__oc_N) => __opt_chain_wrap(inner), None => None }`.
    pub(super) fn opt_chain_wrap_call_arg(arms: &[MatchArm]) -> Option<(&str, &Expr, &Expr)> {
        if arms.len() != 2 {
            return None;
        }
        let a0 = &arms[0];
        let a1 = &arms[1];
        if a0.guard.is_some()
            || a1.guard.is_some()
            || a0.patterns.len() != 1
            || a1.patterns.len() != 1
        {
            return None;
        }
        let Pattern::Variant {
            name: p0,
            binding: Some(oc_var),
            ..
        } = &a0.patterns[0]
        else {
            return None;
        };
        if p0 != "Some" || !oc_var.starts_with("__oc_") {
            return None;
        }
        let Pattern::Variant {
            name: p1,
            binding: None,
            ..
        } = &a1.patterns[0]
        else {
            return None;
        };
        if p1 != "None" || !matches!(&a1.body.kind, ExprKind::Ident(s) if s == "None") {
            return None;
        }
        let ExprKind::Call { callee, args } = &a0.body.kind else {
            return None;
        };
        if args.len() != 1 || !matches!(&callee.kind, ExprKind::Ident(f) if f == "__opt_chain_wrap")
        {
            return None;
        }
        Some((oc_var.as_str(), &a0.body, &args[0].value))
    }

    /// Validates that an optional chaining receiver has type `Option[T]`.
    /// Returns `false` and emits `E0205` if the receiver is a known non-`Option` type.
    pub(super) fn check_opt_chain_receiver(&mut self, scrutinee_ty: &TypeExpr, span: Span) -> bool {
        let base = self.resolve_base_type(scrutinee_ty);
        match &base {
            TypeExpr::Named { name, .. } if name == "Option" || name == "Any" => true,
            _ => {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0205".into(),
                    message: format!(
                        "optional chaining `??.` / `??[` requires an `Option[T]` receiver, found `{}`",
                        scrutinee_ty.display_name()
                    ),
                    span,
                    notes: vec![
                        "use `.` / `[` directly on non-Option values, or wrap the receiver in `Option[T]`".into(),
                    ],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
                false
            }
        }
    }

    /// Records whether `__opt_chain_wrap(inner)` must wrap in `Some(...)` (`true`)
    /// or auto-flatten (`false`) because `inner` already has type `Option[U]`.
    pub(super) fn check_opt_chain_wrap_call(
        &mut self,
        expr: &Expr,
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
    ) {
        let Some(arg0) = args.first() else {
            return;
        };
        let inner_ty = self.infer_expr_type(&arg0.value, var_types);
        let inner_base = self.resolve_base_type(&inner_ty);
        let should_wrap = !matches!(&inner_base, TypeExpr::Named { name, .. } if name == "Option");
        if expr.id.is_valid() {
            self.acc.hir.opt_chain_wraps.insert(expr.id, should_wrap);
        }
    }

    /// Infers the auto-flattened `Option[...]` result type of `__opt_chain_wrap(inner)`.
    pub(super) fn infer_opt_chain_wrap_type(
        &self,
        args: &[CallArg],
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> TypeExpr {
        let Some(arg0) = args.first() else {
            return generic_ty("Option", vec![named_ty("Any")]);
        };
        let inner_ty = self.infer_expr_type(&arg0.value, var_types);
        let inner_base = self.resolve_base_type(&inner_ty);
        if matches!(&inner_base, TypeExpr::Named { name, .. } if name == "Option") {
            inner_base
        } else {
            generic_ty("Option", vec![inner_ty])
        }
    }

    // -------------------------------------------------------------------------
    // 1. Target-Typed Enum Variant Shorthand (`.Variant`)
    // -------------------------------------------------------------------------

    /// Infers an enum variant payload argument's type without implicitly coercing untyped
    /// numeric literals (`Payload.Value(7)` for `Int8` MUST still fail with `E0205`), while
    /// preserving expected-type resolution for `.Variant` shorthands.
    pub(super) fn infer_enum_payload_arg_type(
        &self,
        expr: &Expr,
        expected: &TypeExpr,
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> TypeExpr {
        if Self::is_dot_variant_expr(expr) {
            self.infer_expr_type_expected(expr, Some(expected), var_types)
        } else {
            self.infer_expr_type(expr, var_types)
        }
    }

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

    pub(super) fn is_reported_dot_variant_expr(&self, expr: &Expr) -> bool {
        expr.id.is_valid() && self.fn_state.cur_reported_dot_variants.contains(&expr.id)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn record_pending_dot_variant(
        &mut self,
        id: NodeId,
        span: Span,
        name: &str,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        var_types: &BTreeMap<String, TypeExpr>,
    ) {
        if id.is_valid() {
            self.fn_state
                .cur_pending_dot_variants
                .push((id, span, name.to_string()));
            self.fn_state.cur_dot_variant_envs.insert(
                id,
                state::DotVariantSiteEnv {
                    env: env.clone(),
                    smt_int_vars: smt_int_vars.clone(),
                    smt_premises: smt_premises.to_vec(),
                    var_types: var_types.clone(),
                },
            );
        }
    }

    /// Resolves variant `vname` (without leading `.`) against an expected enum type `expected`.
    /// Returns `(enum_name, enum_type_args, payload_tys, Option<(EnumDecl, VariantDecl)>)`.
    pub(super) fn lookup_enum_variant_for_expected(
        &self,
        vname: &str,
        expected: &TypeExpr,
    ) -> Result<(String, Vec<TypeExpr>, Vec<TypeExpr>, Option<(EnumDecl, VariantDecl)>), String> {
        let base = self.resolve_base_type(expected);
        let TypeExpr::Named { name: ename, args: eargs, .. } = &base else {
            return Err(format!(
                "expected type `{}` is not an enum",
                expected.display_name()
            ));
        };
        if ename == "Any" || self.fn_state.cur_type_params.contains(ename) {
            return Err(format!(
                "expected type `{}` is not a concrete enum",
                expected.display_name()
            ));
        }
        if ename == "Option" {
            let elem = eargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
            return match vname {
                "Some" => Ok(("Option".into(), vec![elem.clone()], vec![elem], None)),
                "None" => Ok(("Option".into(), vec![elem], Vec::new(), None)),
                _ => Err(format!("enum `Option` has no variant `{}`", vname)),
            };
        }
        if ename == "Result" {
            let ok_ty = eargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
            let err_ty = eargs.get(1).cloned().unwrap_or_else(|| named_ty("Any"));
            return match vname {
                "Ok" => Ok((
                    "Result".into(),
                    vec![ok_ty.clone(), err_ty],
                    vec![ok_ty],
                    None,
                )),
                "Err" => Ok((
                    "Result".into(),
                    vec![ok_ty, err_ty.clone()],
                    vec![err_ty],
                    None,
                )),
                _ => Err(format!("enum `Result` has no variant `{}`", vname)),
            };
        }
        let Some(ed) = self.defs.enums.get(ename) else {
            return Err(format!(
                "expected type `{}` is not an enum",
                expected.display_name()
            ));
        };
        let Some(vd) = ed.variants.iter().find(|v| v.name == vname) else {
            return Err(format!(
                "enum `{}` has no variant `{}`",
                strip_pkg_prefix(&ed.name),
                vname
            ));
        };
        let mut subst = BTreeMap::new();
        for (tp, ta) in ed.type_params.iter().zip(eargs.iter()) {
            subst.insert(tp.clone(), ta.clone());
        }
        let payload_tys: Vec<TypeExpr> = vd
            .fields
            .iter()
            .map(|f| {
                if subst.is_empty() {
                    f.ty.clone()
                } else {
                    subst_type_expr(&f.ty, &subst)
                }
            })
            .collect();
        Ok((
            ed.name.clone(),
            eargs.clone(),
            payload_tys,
            Some((ed.clone(), vd.clone())),
        ))
    }

    /// Infers the type of a target-typed `.Variant` expression using `expected` (or previously
    /// recorded `VerifiedHir.dot_variants`). Returns `None` if `expr` is not a dot-variant.
    pub(super) fn infer_dot_variant_expr_type(
        &self,
        expr: &Expr,
        expected: Option<&TypeExpr>,
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> Option<TypeExpr> {
        let vname = match &expr.kind {
            ExprKind::Ident(s) => s.strip_prefix('.')?,
            ExprKind::Call { callee, .. } => match &callee.kind {
                ExprKind::Ident(s) => s.strip_prefix('.')?,
                _ => return None,
            },
            ExprKind::RecordLit { name, .. } => name.strip_prefix('.')?,
            _ => return None,
        };
        if let Some(exp) = expected {
            let base = self.resolve_base_type(exp);
            if matches!(&base, TypeExpr::Named { name, .. } if name == "Any") {
                return Some(named_ty("Any"));
            }
            match self.lookup_enum_variant_for_expected(vname, exp) {
                Ok((enum_name, eargs, payload_tys, ed_vd)) => {
                    if let ExprKind::Call { args, .. } = &expr.kind {
                        if let Some((ed, _)) = ed_vd {
                            if !ed.type_params.is_empty()
                                && eargs.iter().any(|a| a.display_name() == "Any")
                            {
                                let mut subst = BTreeMap::new();
                                for (tp, ta) in ed.type_params.iter().zip(eargs.iter()) {
                                    if ta.display_name() != "Any" {
                                        subst.insert(tp.clone(), ta.clone());
                                    }
                                }
                                for (pty, a) in payload_tys.iter().zip(args.iter()) {
                                    let aty = self.infer_expr_type(&a.value, var_types);
                                    self.unify_type_pattern(pty, &aty, &ed.type_params, &mut subst);
                                }
                                let targs = ed
                                    .type_params
                                    .iter()
                                    .map(|tp| {
                                        subst.get(tp).cloned().unwrap_or_else(|| named_ty("Any"))
                                    })
                                    .collect();
                                return Some(generic_ty(&enum_name, targs));
                            }
                        } else if enum_name == "Option" && vname == "Some" && args.len() == 1 {
                            let elem_exp = eargs.first().filter(|t| t.display_name() != "Any");
                            let inner = self.infer_expr_type_expected(
                                &args[0].value,
                                elem_exp,
                                var_types,
                            );
                            return Some(generic_ty("Option", vec![inner]));
                        } else if enum_name == "Result" && args.len() == 1 {
                            if vname == "Ok" {
                                let ok_exp = eargs.first().filter(|t| t.display_name() != "Any");
                                let ok_t = self.infer_expr_type_expected(
                                    &args[0].value,
                                    ok_exp,
                                    var_types,
                                );
                                let err_t =
                                    eargs.get(1).cloned().unwrap_or_else(|| named_ty("Any"));
                                return Some(generic_ty("Result", vec![ok_t, err_t]));
                            } else if vname == "Err" {
                                let err_exp = eargs.get(1).filter(|t| t.display_name() != "Any");
                                let err_t = self.infer_expr_type_expected(
                                    &args[0].value,
                                    err_exp,
                                    var_types,
                                );
                                let ok_t =
                                    eargs.first().cloned().unwrap_or_else(|| named_ty("Any"));
                                return Some(generic_ty("Result", vec![ok_t, err_t]));
                            }
                        }
                    }
                    return Some(exp.clone());
                }
                Err(_) => {
                    // Return a non-`Any` sentinel so overload resolution & type-checking do NOT
                    // treat an invalid `.Variant` as compatible with non-enum types.
                    return Some(named_ty(&format!("__invalid_dot_variant_{}", vname)));
                }
            }
        }
        // Fallback: if already resolved earlier in `VerifiedHir.dot_variants`, reuse its enum type.
        if expr.id.is_valid()
            && let Some(dv) = self.acc.hir.dot_variants.get(&expr.id)
        {
            if let Some(ed) = self.defs.enums.get(&dv.enum_name) {
                if !ed.type_params.is_empty() {
                    return Some(generic_ty(
                        &dv.enum_name,
                        vec![named_ty("Any"); ed.type_params.len()],
                    ));
                }
            } else if dv.enum_name == "Option" {
                return Some(generic_ty("Option", vec![named_ty("Any")]));
            } else if dv.enum_name == "Result" {
                return Some(generic_ty(
                    "Result",
                    vec![named_ty("Any"), named_ty("Any")],
                ));
            }
            return Some(named_ty(&dv.enum_name));
        }
        Some(named_ty("Any"))
    }

    /// Recursively resolves and validates target-typed `.Variant` shorthands inside `expr`
    /// under `expected`, recording authoritative `VerifiedHir.dot_variants` entries and
    /// verifying payload types + variant `where` predicates (`E0412`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_expected_type_to_dot_variants(
        &mut self,
        expr: &Expr,
        expected: Option<&TypeExpr>,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        var_types: &BTreeMap<String, TypeExpr>,
    ) {
        let Some(exp) = expected else {
            return;
        };
        let exp_base = self.resolve_base_type(exp);
        if matches!(&exp_base, TypeExpr::Named { name, .. } if name == "Any") {
            return;
        }
        match &expr.kind {
            ExprKind::Ident(s) if s == "None" => {
                if matches!(&exp_base, TypeExpr::Named { name, .. } if name == "Option") {
                    self.record_hir_expr_type(expr, exp);
                }
            }
            ExprKind::Int(_) => {
                if self.scalar_kind_of_ty(exp).is_some_and(|k| k.is_int()) {
                    self.record_hir_expr_type(expr, exp);
                }
            }
            ExprKind::Float(_) => {
                if self.scalar_kind_of_ty(exp).is_some_and(|k| k.is_float()) {
                    self.record_hir_expr_type(expr, exp);
                }
            }
            ExprKind::Ident(s) if s.starts_with('.') => {
                if expr.id.is_valid()
                    && (self.acc.hir.dot_variants.contains_key(&expr.id)
                        || self.fn_state.cur_reported_dot_variants.contains(&expr.id))
                {
                    return;
                }
                let vname = &s[1..];
                match self.lookup_enum_variant_for_expected(vname, exp) {
                    Ok((enum_name, _, payload_tys, ed_vd)) => {
                        if let Some((ref ed, _)) = ed_vd {
                            self.check_symbol_visible(&ed.name, ed.span.file_id, expr.span);
                        }
                        if expr.id.is_valid() {
                            self.record_hir_expr_type(expr, exp);
                            self.acc.hir.dot_variants.insert(
                                expr.id,
                                ResolvedDotVariant {
                                    node_id: expr.id,
                                    span: expr.span,
                                    enum_name: enum_name.clone(),
                                    variant_name: vname.to_string(),
                                },
                            );
                        }
                        if !payload_tys.is_empty() {
                            let hint = if ed_vd.as_ref().is_some_and(|(_, vd)| vd.is_named_fields())
                            {
                                format!("construct with `.{} {{ ... }}`", vname)
                            } else {
                                format!(
                                    "construct with `.{}(...)` ({} argument(s))",
                                    vname,
                                    payload_tys.len()
                                )
                            };
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0202".into(),
                                message: format!(
                                    "enum variant `{}.{}` requires {} field(s), found 0",
                                    strip_pkg_prefix(&enum_name),
                                    vname,
                                    payload_tys.len()
                                ),
                                span: expr.span,
                                notes: vec![hint],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                            if expr.id.is_valid() {
                                self.fn_state.cur_reported_dot_variants.insert(expr.id);
                            }
                        } else if let Some((ed, vd)) = ed_vd {
                            let site_opt = if expr.id.is_valid() {
                                self.fn_state.cur_dot_variant_envs.get(&expr.id).cloned()
                            } else {
                                None
                            };
                            let (s_env, s_vars, s_prems, s_vt) = match site_opt.as_ref() {
                                Some(s) => (&s.env, &s.smt_int_vars, s.smt_premises.as_slice(), &s.var_types),
                                None => (env, smt_int_vars, smt_premises, var_types),
                            };
                            self.check_variant_where_obligation(
                                &ed,
                                &vd,
                                &[],
                                s_env,
                                s_vars,
                                s_prems,
                                s_vt,
                                expr.span,
                            );
                        }
                    }
                    Err(reason) => {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0205".into(),
                            message: format!(
                                "cannot resolve target-typed enum shorthand `{}`: {}",
                                s, reason
                            ),
                            span: expr.span,
                            notes: vec![format!("write `EnumName{}` explicitly", s)],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                        if expr.id.is_valid() {
                            self.fn_state.cur_reported_dot_variants.insert(expr.id);
                        }
                    }
                }
            }
            ExprKind::Call { callee, args }
                if matches!(&callee.kind, ExprKind::Ident(s) if s.starts_with('.')) =>
            {
                if expr.id.is_valid()
                    && (self.acc.hir.dot_variants.contains_key(&expr.id)
                        || self.fn_state.cur_reported_dot_variants.contains(&expr.id))
                {
                    return;
                }
                let ExprKind::Ident(s) = &callee.kind else {
                    unreachable!();
                };
                let vname = &s[1..];
                match self.lookup_enum_variant_for_expected(vname, exp) {
                    Ok((enum_name, _, payload_tys, ed_vd)) => {
                        if let Some((ref ed, _)) = ed_vd {
                            self.check_symbol_visible(&ed.name, ed.span.file_id, expr.span);
                        }
                        if expr.id.is_valid() {
                            self.record_hir_expr_type(expr, exp);
                            self.acc.hir.dot_variants.insert(
                                expr.id,
                                ResolvedDotVariant {
                                    node_id: expr.id,
                                    span: expr.span,
                                    enum_name: enum_name.clone(),
                                    variant_name: vname.to_string(),
                                },
                            );
                        }
                        if callee.id.is_valid() {
                            self.acc.hir.dot_variants.insert(
                                callee.id,
                                ResolvedDotVariant {
                                    node_id: callee.id,
                                    span: callee.span,
                                    enum_name: enum_name.clone(),
                                    variant_name: vname.to_string(),
                                },
                            );
                        }
                        if let Some((ref ed, ref vd)) = ed_vd
                            && vd.is_named_fields()
                            && !vd.fields.is_empty()
                        {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0204".into(),
                                message: format!(
                                    "variant `{}.{}` has named fields; construct it with `.{} {{ ... }}`",
                                    strip_pkg_prefix(&ed.name),
                                    vname,
                                    vname
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                            if expr.id.is_valid() {
                                self.fn_state.cur_reported_dot_variants.insert(expr.id);
                            }
                            return;
                        }
                        if args.len() != payload_tys.len() {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0202".into(),
                                message: format!(
                                    "variant `{}.{}` expects {} argument(s), found {}",
                                    strip_pkg_prefix(&enum_name),
                                    vname,
                                    payload_tys.len(),
                                    args.len()
                                ),
                                span: expr.span,
                                notes: vec![],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                        let site_opt = if expr.id.is_valid() {
                            self.fn_state.cur_dot_variant_envs.get(&expr.id).cloned()
                        } else {
                            None
                        };
                        let (s_env, s_vars, s_prems, s_vt) = match site_opt.as_ref() {
                            Some(s) => (&s.env, &s.smt_int_vars, s.smt_premises.as_slice(), &s.var_types),
                            None => (env, smt_int_vars, smt_premises, var_types),
                        };
                        for (pty, a) in payload_tys.iter().zip(args.iter()) {
                            self.apply_expected_type_to_dot_variants(
                                &a.value,
                                Some(pty),
                                s_env,
                                s_vars,
                                s_prems,
                                s_vt,
                            );
                            let actual =
                                self.infer_enum_payload_arg_type(&a.value, pty, s_vt);
                            if !self.is_reported_dot_variant_expr(&a.value)
                                && !self.types_compatible(pty, &actual)
                            {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: format!(
                                        "variant `{}.{}` payload expects `{}`, found `{}`",
                                        strip_pkg_prefix(&enum_name),
                                        vname,
                                        pty.display_name(),
                                        actual.display_name()
                                    ),
                                    span: a.value.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                });
                            }
                            self.check_expr_satisfies_type(
                                &a.value,
                                pty,
                                s_env,
                                s_vars,
                                s_prems,
                                s_vt,
                                &format!("variant `{}.{}` payload", strip_pkg_prefix(&enum_name), vname),
                                a.value.span,
                            );
                        }
                        if let Some((ed, vd)) = ed_vd {
                            let field_exprs: Vec<(String, TypeExpr, Expr)> = vd
                                .fields
                                .iter()
                                .zip(payload_tys.iter())
                                .zip(args.iter())
                                .map(|((f, fty), a)| (f.name.clone(), fty.clone(), a.value.clone()))
                                .collect();
                            self.check_variant_where_obligation(
                                &ed,
                                &vd,
                                &field_exprs,
                                s_env,
                                s_vars,
                                s_prems,
                                s_vt,
                                expr.span,
                            );
                        }
                    }
                    Err(reason) => {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0205".into(),
                            message: format!(
                                "cannot resolve target-typed enum shorthand `{}(...)`: {}",
                                s, reason
                            ),
                            span: expr.span,
                            notes: vec![format!("write `EnumName{}(...)` explicitly", s)],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                        if expr.id.is_valid() {
                            self.fn_state.cur_reported_dot_variants.insert(expr.id);
                        }
                        if callee.id.is_valid() {
                            self.fn_state.cur_reported_dot_variants.insert(callee.id);
                        }
                    }
                }
            }
            ExprKind::RecordLit { name, fields, .. } if name.starts_with('.') => {
                if expr.id.is_valid()
                    && (self.acc.hir.dot_variants.contains_key(&expr.id)
                        || self.fn_state.cur_reported_dot_variants.contains(&expr.id))
                {
                    return;
                }
                let vname = &name[1..];
                match self.lookup_enum_variant_for_expected(vname, exp) {
                    Ok((enum_name, eargs, _, Some((ed, vd)))) => {
                        if expr.id.is_valid() {
                            self.record_hir_expr_type(expr, exp);
                            self.acc.hir.dot_variants.insert(
                                expr.id,
                                ResolvedDotVariant {
                                    node_id: expr.id,
                                    span: expr.span,
                                    enum_name,
                                    variant_name: vname.to_string(),
                                },
                            );
                        }
                        let site_opt = if expr.id.is_valid() {
                            self.fn_state.cur_dot_variant_envs.get(&expr.id).cloned()
                        } else {
                            None
                        };
                        let (s_env, s_vars, s_prems, s_vt) = match site_opt.as_ref() {
                            Some(s) => (&s.env, &s.smt_int_vars, s.smt_premises.as_slice(), &s.var_types),
                            None => (env, smt_int_vars, smt_premises, var_types),
                        };
                        self.check_variant_record_lit(
                            &ed,
                            &vd,
                            &eargs,
                            fields,
                            s_env,
                            s_vars,
                            s_prems,
                            s_vt,
                            expr.span,
                        );
                    }
                    Ok((enum_name, _, _, None)) => {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0204".into(),
                            message: format!(
                                "built-in enum variant `{}.{}` does not have named fields",
                                enum_name, vname
                            ),
                            span: expr.span,
                            notes: vec![format!("use `.{}(...)` instead", vname)],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                        if expr.id.is_valid() {
                            self.fn_state.cur_reported_dot_variants.insert(expr.id);
                        }
                    }
                    Err(reason) => {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0205".into(),
                            message: format!(
                                "cannot resolve target-typed enum shorthand `{} {{ ... }}`: {}",
                                name, reason
                            ),
                            span: expr.span,
                            notes: vec![format!("write `EnumName{} {{ ... }}` explicitly", name)],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                        if expr.id.is_valid() {
                            self.fn_state.cur_reported_dot_variants.insert(expr.id);
                        }
                    }
                }
            }
            ExprKind::Call { callee, args } if args.len() == 1 => {
                if let ExprKind::Ident(fname) = &callee.kind {
                    if fname == "Some" && !self.defs.all_fns.contains_key(fname) {
                        if let TypeExpr::Named { name, args: ea, .. } = &exp_base
                            && name == "Option"
                            && let Some(inner_exp) = ea.first()
                        {
                            self.record_hir_expr_type(expr, exp);
                            self.apply_expected_type_to_dot_variants(
                                &args[0].value,
                                Some(inner_exp),
                                env,
                                smt_int_vars,
                                smt_premises,
                                var_types,
                            );
                        }
                    } else if (fname == "Ok" || fname == "Err")
                        && !self.defs.all_fns.contains_key(fname)
                    {
                        if let TypeExpr::Named { name, args: ea, .. } = &exp_base
                            && name == "Result"
                        {
                            self.record_hir_expr_type(expr, exp);
                            let inner_exp = if fname == "Ok" { ea.first() } else { ea.get(1) };
                            self.apply_expected_type_to_dot_variants(
                                &args[0].value,
                                inner_exp,
                                env,
                                smt_int_vars,
                                smt_premises,
                                var_types,
                            );
                        }
                    }
                }
            }
            ExprKind::If {
                then_block,
                else_branch,
                ..
            } => {
                if let Some(tail) = &then_block.tail {
                    self.apply_expected_type_to_dot_variants(
                        tail,
                        Some(exp),
                        env,
                        smt_int_vars,
                        smt_premises,
                        var_types,
                    );
                }
                if let Some(eb) = else_branch {
                    self.apply_expected_type_to_dot_variants(
                        eb,
                        Some(exp),
                        env,
                        smt_int_vars,
                        smt_premises,
                        var_types,
                    );
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                let st = self.infer_expr_type(scrutinee, var_types);
                for arm in arms {
                    let mut arm_vars = var_types.clone();
                    self.bind_match_arm_types(&st, arm, &mut arm_vars);
                    self.apply_expected_type_to_dot_variants(
                        &arm.body,
                        Some(exp),
                        env,
                        smt_int_vars,
                        smt_premises,
                        &arm_vars,
                    );
                }
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
                if let Some(tail) = &b.tail {
                    self.apply_expected_type_to_dot_variants(
                        tail,
                        Some(exp),
                        env,
                        smt_int_vars,
                        smt_premises,
                        var_types,
                    );
                }
            }
            ExprKind::Tuple(elems) => {
                if let TypeExpr::Tuple(exp_elems, _) = &exp_base {
                    for (e, ety) in elems.iter().zip(exp_elems.iter()) {
                        self.apply_expected_type_to_dot_variants(
                            e,
                            Some(ety),
                            env,
                            smt_int_vars,
                            smt_premises,
                            var_types,
                        );
                    }
                }
            }
            ExprKind::List(elems) => {
                let elem_exp = match &exp_base {
                    TypeExpr::Named { name, args: ea, .. } if name == "List" => ea.first(),
                    TypeExpr::Array { elem, .. } => Some(elem.as_ref()),
                    _ => None,
                };
                if let Some(ety) = elem_exp {
                    self.record_hir_expr_type(expr, exp);
                    for e in elems {
                        self.apply_expected_type_to_dot_variants(
                            e,
                            Some(ety),
                            env,
                            smt_int_vars,
                            smt_premises,
                            var_types,
                        );
                    }
                }
            }
            ExprKind::ArrayRepeat { value, .. } => {
                if let TypeExpr::Array { elem, .. } = &exp_base {
                    self.record_hir_expr_type(expr, exp);
                    self.apply_expected_type_to_dot_variants(
                        value,
                        Some(elem),
                        env,
                        smt_int_vars,
                        smt_premises,
                        var_types,
                    );
                }
            }
            _ => {}
        }
    }

    /// Fail-closed sweep executed after checking a function / const / default expression:
    /// every `.Variant` expression that never received a valid expected enum type fails with `E0205`.
    pub(super) fn flush_unresolved_dot_variants(&mut self) {
        let pending = std::mem::take(&mut self.fn_state.cur_pending_dot_variants);
        let mut seen = BTreeSet::new();
        for (id, span, name) in pending {
            if !seen.insert(id) {
                continue;
            }
            if self.acc.hir.dot_variants.contains_key(&id)
                || self.fn_state.cur_reported_dot_variants.contains(&id)
            {
                continue;
            }
            self.acc.diagnostics.push(Diagnostic {
                code: "E0205".into(),
                message: format!(
                    "cannot infer enum type for target-typed shorthand `{}`: expected type is unknown or not an enum",
                    name
                ),
                span,
                notes: vec![format!(
                    "provide an explicit type annotation or qualify it as `EnumName{}`",
                    name
                )],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
            self.fn_state.cur_reported_dot_variants.insert(id);
        }
    }

    // -------------------------------------------------------------------------
    // 2. Named-Field Enum Variants & Variant-Level `where` Invariants
    // -------------------------------------------------------------------------

    /// Resolves a record-literal target name (`Enum.Variant`, `.Variant`, or unqualified `Variant`)
    /// to `(EnumDecl, VariantDecl, expected_enum_type_args)` when it refers to an enum variant.
    pub(super) fn resolve_enum_variant_for_lit(
        &self,
        name: &str,
        expected: Option<&TypeExpr>,
        span: Span,
    ) -> Option<(EnumDecl, VariantDecl, Vec<TypeExpr>)> {
        if let Some(vname) = name.strip_prefix('.') {
            let exp = expected?;
            let (_, eargs, _, ed_vd) = self.lookup_enum_variant_for_expected(vname, exp).ok()?;
            let (ed, vd) = ed_vd?;
            return Some((ed, vd, eargs));
        }
        if let Some((ename, vname)) = name.rsplit_once('.') {
            let ed = self.defs.enums.get(ename)?;
            let vd = ed.variants.iter().find(|v| v.name == vname)?;
            let eargs = match expected.map(|t| self.resolve_base_type(t)) {
                Some(TypeExpr::Named { name: en, args, .. })
                    if en == ed.name || strip_pkg_prefix(&en) == strip_pkg_prefix(&ed.name) =>
                {
                    args
                }
                _ => Vec::new(),
            };
            return Some((ed.clone(), vd.clone(), eargs));
        }
        if self.defs.records.contains_key(name)
            || self.defs.bitfields.contains_key(name)
            || self.defs.unions.contains_key(name)
        {
            return None;
        }
        if let ResolvedVariant::Found(vi) = self.resolve_enum_variant(name, expected, span) {
            let ed = self.defs.enums.get(&vi.enum_name)?;
            let vd = ed.variants.iter().find(|v| v.name == name)?;
            let eargs = match expected.map(|t| self.resolve_base_type(t)) {
                Some(TypeExpr::Named { name: en, args, .. })
                    if en == ed.name || strip_pkg_prefix(&en) == strip_pkg_prefix(&ed.name) =>
                {
                    args
                }
                _ => Vec::new(),
            };
            return Some((ed.clone(), vd.clone(), eargs));
        }
        None
    }

    /// Resolves a pattern name (`Enum.Variant`, `.Variant`, or `Variant`) against a scrutinee enum type.
    pub(super) fn resolve_enum_variant_in_pattern(
        &self,
        scrutinee_base: &TypeExpr,
        pat_name: &str,
    ) -> Option<(EnumDecl, VariantDecl, Vec<TypeExpr>)> {
        let TypeExpr::Named {
            name: scrut_name,
            args: scrut_args,
            ..
        } = scrutinee_base
        else {
            return None;
        };
        let ed = self.defs.enums.get(scrut_name)?;
        let short = pat_name.rsplit('.').next().unwrap_or(pat_name);
        if let Some((pfx, _)) = pat_name.rsplit_once('.')
            && !pfx.is_empty()
        {
            let qual = pfx.rsplit('.').next().unwrap_or(pfx);
            if qual != ed.name && strip_pkg_prefix(qual) != strip_pkg_prefix(&ed.name) {
                return None;
            }
        }
        let vd = ed.variants.iter().find(|v| v.name == short)?;
        Some((ed.clone(), vd.clone(), scrut_args.clone()))
    }

    /// Checks visibility of a named enum variant field across packages (`D-63`).
    pub(super) fn check_enum_variant_field_visible(
        &mut self,
        ed: &EnumDecl,
        vd: &VariantDecl,
        fdecl: &FieldDecl,
        span: Span,
    ) {
        if vd.is_named_fields()
            && !fdecl.is_pub
            && !self.same_package(self.fn_state.cur_file_id, ed.span.file_id)
        {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0235".into(),
                message: format!(
                    "field `{}` of enum variant `{}.{}` is package-private; mark the field `pub` to access it across packages",
                    fdecl.name,
                    strip_pkg_prefix(&ed.name),
                    vd.name
                ),
                span,
                notes: vec![format!(
                    "mark `pub {} {}` on variant `{}` of `enum {}` (D-63)",
                    fdecl.name,
                    fdecl.ty.display_name(),
                    vd.name,
                    strip_pkg_prefix(&ed.name)
                )],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }
    }

    /// Validates a named-field enum variant construction (`Enum.Var { ... }` or `.Var { ... }`),
    /// checking field names, visibility, types, refinements, and variant-level `where` (`E0412`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_variant_record_lit(
        &mut self,
        ed: &EnumDecl,
        vd: &VariantDecl,
        exp_type_args: &[TypeExpr],
        fields: &[(String, Expr)],
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        var_types: &BTreeMap<String, TypeExpr>,
        span: Span,
    ) {
        self.check_symbol_visible(&ed.name, ed.span.file_id, span);
        let vlabel = format!("{}.{}", strip_pkg_prefix(&ed.name), vd.name);
        if !vd.is_named_fields() {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0204".into(),
                message: format!(
                    "enum variant `{}` does not have named fields; cannot construct with `{{ ... }}`",
                    vlabel
                ),
                span,
                notes: vec![if vd.fields.is_empty() {
                    format!("construct unit variant as `{}`", vlabel)
                } else {
                    format!("construct tuple variant as `{}(...)`", vlabel)
                }],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
            return;
        }
        let mut esubst: BTreeMap<String, TypeExpr> = BTreeMap::new();
        if !ed.type_params.is_empty() {
            for (tp, ta) in ed.type_params.iter().zip(exp_type_args.iter()) {
                if ta.display_name() != "Any" {
                    esubst.insert(tp.clone(), ta.clone());
                }
            }
            for (fname, fval) in fields {
                if let Some(fd) = vd.fields.iter().find(|f| f.name == *fname) {
                    let aty = self.infer_expr_type(fval, var_types);
                    self.unify_type_pattern(&fd.ty, &aty, &ed.type_params, &mut esubst);
                }
            }
            for (tp, def) in &ed.type_param_defaults {
                esubst.entry(tp.clone()).or_insert_with(|| def.clone());
            }
            for (tp, ta) in &esubst {
                if ta.display_name() != "Any"
                    && !self.fn_state.cur_type_params.contains(&ta.display_name())
                    && let Some(bounds) = ed.type_param_bounds.get(tp)
                {
                    for b in bounds {
                        if !self.type_implements(ta, b) {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0505".into(),
                                message: format!(
                                    "type `{}` does not satisfy trait bound `{}` for type parameter `{}` of `{}`",
                                    ta.display_name(),
                                    b,
                                    tp,
                                    ed.name
                                ),
                                span,
                                notes: vec![format!("add `impl {} for {} {{ ... }}`", b, ta.display_name())],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                    }
                }
            }
        }
        let mut seen: BTreeSet<&str> = BTreeSet::new();
        let mut provided_map: BTreeMap<&str, &Expr> = BTreeMap::new();
        for (fname, fval) in fields {
            if !seen.insert(fname.as_str()) {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0204".into(),
                    message: format!("duplicate field `{}` in enum variant `{}`", fname, vlabel),
                    span: fval.span,
                    notes: vec![],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
            provided_map.insert(fname.as_str(), fval);
            if let Some(fdecl) = vd.fields.iter().find(|f| f.name == *fname) {
                self.check_enum_variant_field_visible(ed, vd, fdecl, fval.span);
                let expected_fty = if esubst.is_empty() {
                    fdecl.ty.clone()
                } else {
                    subst_type_expr(&fdecl.ty, &esubst)
                };
                self.apply_expected_type_to_dot_variants(
                    fval,
                    Some(&expected_fty),
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
                );
                let actual_ty =
                    self.infer_enum_payload_arg_type(fval, &expected_fty, var_types);
                if !self.is_reported_dot_variant_expr(fval)
                    && !self.types_compatible(&expected_fty, &actual_ty)
                {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0205".into(),
                        message: format!(
                            "field `{}` of enum variant `{}` expects `{}`, found `{}`",
                            fname,
                            vlabel,
                            expected_fty.display_name(),
                            actual_ty.display_name()
                        ),
                        span: fval.span,
                        notes: vec![],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
            } else {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0204".into(),
                    message: format!("enum variant `{}` has no field `{}`", vlabel, fname),
                    span: fval.span,
                    notes: vec![],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
        }
        let mut ordered_field_exprs: Vec<(String, TypeExpr, Expr)> = Vec::new();
        for fdecl in &vd.fields {
            let eff_fty = if esubst.is_empty() {
                fdecl.ty.clone()
            } else {
                subst_type_expr(&fdecl.ty, &esubst)
            };
            let val_opt = provided_map
                .get(fdecl.name.as_str())
                .copied()
                .or(fdecl.default.as_ref());
            let Some(val_expr) = val_opt else {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0204".into(),
                    message: format!(
                        "missing required field `{}` in enum variant `{}`",
                        fdecl.name, vlabel
                    ),
                    span,
                    notes: vec![],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
                continue;
            };
            ordered_field_exprs.push((fdecl.name.clone(), eff_fty, val_expr.clone()));
        }
        // Soundness guard across field initializers (P1 #1): if any field initializer mutates
        // a variable/static/closure target, do not verify tainted sibling fields against stale
        // post-mutation facts from `env`/`smt_premises`.
        let all_mutated =
            self.collect_variant_field_mutated_targets(&ordered_field_exprs, var_types);
        let (havoc_env_opt, havoc_prems_opt) = if all_mutated.is_empty() {
            (None, None)
        } else {
            let mut he = env.clone();
            let mut hp = smt_premises.to_vec();
            for mv in &all_mutated {
                he.remove_var_and_fields(mv);
                hp.retain(|(p, s)| !premise_mentions_target(p, s, mv));
            }
            (Some(he), Some(hp))
        };
        for (fname, eff_fty, val_expr) in &ordered_field_exprs {
            let is_tainted = self.expr_tainted_by_mutations(val_expr, &all_mutated, var_types);
            let (chk_env, chk_prems) = if is_tainted {
                (
                    havoc_env_opt.as_ref().unwrap_or(env),
                    havoc_prems_opt.as_deref().unwrap_or(smt_premises),
                )
            } else {
                (env, smt_premises)
            };
            self.check_expr_satisfies_type(
                val_expr,
                eff_fty,
                chk_env,
                smt_int_vars,
                chk_prems,
                var_types,
                &format!("field `{}` of enum variant `{}`", fname, vlabel),
                val_expr.span,
            );
        }
        if ordered_field_exprs.len() == vd.fields.len() {
            self.check_variant_where_obligation(
                ed,
                vd,
                &ordered_field_exprs,
                env,
                smt_int_vars,
                smt_premises,
                var_types,
                span,
            );
        }
    }

    /// Collects all variables/paths mutated by any field/argument initializer of a variant
    /// construction, conservatively including closure-captured mutations and mutable statics
    /// whenever an impure call occurs.
    fn collect_variant_field_mutated_targets(
        &self,
        field_exprs: &[(String, TypeExpr, Expr)],
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> BTreeSet<String> {
        let mut all_mutated = BTreeSet::new();
        let mut any_impure_call = false;
        for (_, _, val_expr) in field_exprs {
            self.collect_mutated_targets_in_expr(val_expr, var_types, &mut all_mutated);
            self.collect_named_inout_targets_in_expr(val_expr, var_types, &mut all_mutated);
            if self.expr_has_non_pure_call(val_expr, var_types) {
                any_impure_call = true;
            }
        }
        if any_impure_call {
            for cv in &self.fn_state.cur_closure_mutated_vars {
                all_mutated.insert(cv.clone());
            }
            for (sv, (cdecl, _, _)) in self.defs.consts.iter() {
                if cdecl.is_mutable_static() {
                    all_mutated.insert(sv.clone());
                }
            }
        }
        all_mutated
    }

    /// Catches `inout` arguments passed by keyword name (`bump(x = v)`) in addition to positional `inout`.
    fn collect_named_inout_targets_in_expr(
        &self,
        expr: &Expr,
        var_types: &BTreeMap<String, TypeExpr>,
        out: &mut BTreeSet<String>,
    ) {
        struct NamedInoutCollector<'a> {
            ctx: &'a CheckerCtx,
            var_types: &'a BTreeMap<String, TypeExpr>,
            out: &'a mut BTreeSet<String>,
        }
        impl<'ast> AstVisitor<'ast> for NamedInoutCollector<'_> {
            fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
            fn visit_block(&mut self, block: &'ast Block) {
                if let Some(t) = &block.tail {
                    self.visit_expr(t);
                }
            }
            fn visit_expr(&mut self, expr: &'ast Expr) {
                match &expr.kind {
                    ExprKind::Call { callee, args } => {
                        walk_expr(self, expr);
                        if !args.iter().any(|a| a.name.is_some()) {
                            return;
                        }
                        let record = |e: &Expr, out: &mut BTreeSet<String>| {
                            if let Some(tp) = expr_simple_path(e) {
                                out.insert(tp);
                            } else if let Some(root) =
                                extract_access_path(e).and_then(|ap| ap.into_iter().next())
                            {
                                out.insert(root);
                            }
                        };
                        if let ExprKind::Ident(fname) = &callee.kind
                            && let Some(cands) = self.ctx.defs.fn_overloads.get(fname)
                        {
                            for fd in cands {
                                for a in args {
                                    if let Some(aname) = &a.name
                                        && fd.params.iter().any(|p| p.is_inout && p.name == *aname)
                                    {
                                        record(&a.value, self.out);
                                    }
                                }
                            }
                        } else if let ExprKind::Field { target, field } = &callee.kind {
                            let recv_ty = self.ctx.infer_expr_type(target, self.var_types);
                            if let Some(mdecl) = self.ctx.resolve_method_overload_best(
                                &recv_ty,
                                field,
                                &[],
                                args,
                                self.var_types,
                            ) {
                                for a in args {
                                    if let Some(aname) = &a.name
                                        && mdecl.params.iter().any(|p| p.is_inout && p.name == *aname)
                                    {
                                        record(&a.value, self.out);
                                    }
                                }
                            }
                        }
                    }
                    ExprKind::Match { scrutinee, arms } => {
                        self.visit_expr(scrutinee);
                        arms.iter().for_each(|arm| self.visit_expr(&arm.body));
                    }
                    ExprKind::Lambda { .. }
                    | ExprKind::QuoteExpr(_)
                    | ExprKind::QuoteItems(_)
                    | ExprKind::QuoteMatchArms(_) => {}
                    _ => walk_expr(self, expr),
                }
            }
        }
        NamedInoutCollector { ctx: self, var_types, out }.visit_expr(expr);
    }

    /// Returns `true` if `expr` contains a call to any non-pure function/method/closure.
    fn expr_has_non_pure_call(&self, expr: &Expr, var_types: &BTreeMap<String, TypeExpr>) -> bool {
        struct NonPureFinder<'a> {
            ctx: &'a CheckerCtx,
            var_types: &'a BTreeMap<String, TypeExpr>,
            found: bool,
        }
        impl<'ast> AstVisitor<'ast> for NonPureFinder<'_> {
            fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
            fn visit_block(&mut self, block: &'ast Block) {
                if !self.found
                    && let Some(t) = &block.tail
                {
                    self.visit_expr(t);
                }
            }
            fn visit_expr(&mut self, expr: &'ast Expr) {
                if self.found {
                    return;
                }
                match &expr.kind {
                    ExprKind::Call { callee, args } => {
                        for a in args {
                            self.visit_expr(&a.value);
                            if self.found {
                                return;
                            }
                        }
                        self.found = match &callee.kind {
                            ExprKind::Ident(fname) => {
                                if fname.starts_with('.')
                                    || matches!(fname.as_str(), "Some" | "Ok" | "Err" | "len")
                                    || self.ctx.defs.enum_variants.contains_key(fname)
                                {
                                    false
                                } else if self.var_types.contains_key(fname) {
                                    true
                                } else if let Some(fd) = self.ctx.defs.all_fns.get(fname) {
                                    !fd.is_pure && !self.ctx.defs.inferred_pure_fns.contains(fname)
                                } else {
                                    taut_syntax::lookup_builtin_decl(fname)
                                        .is_none_or(|b| !b.is_pure)
                                }
                            }
                            ExprKind::Field { target, field } => {
                                self.visit_expr(target);
                                if self.found {
                                    return;
                                }
                                if let ExprKind::Ident(en) = &target.kind
                                    && self
                                        .ctx
                                        .defs
                                        .enum_variants
                                        .contains_key(&format!("{}.{}", en, field))
                                {
                                    false
                                } else {
                                    let recv_ty = self.ctx.infer_expr_type(target, self.var_types);
                                    self.ctx
                                        .resolve_method_overload_best(
                                            &recv_ty,
                                            field,
                                            &[],
                                            args,
                                            self.var_types,
                                        )
                                        .is_none_or(|mdecl| {
                                            !mdecl.is_pure
                                                && !self
                                                    .ctx
                                                    .defs
                                                    .inferred_pure_fns
                                                    .contains(&mdecl.name)
                                                || mdecl.params.iter().any(|p| p.is_inout)
                                        })
                                }
                            }
                            _ => true,
                        };
                    }
                    ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
                        if !b.stmts.is_empty() {
                            self.found = true;
                        } else {
                            self.visit_block(b);
                        }
                    }
                    ExprKind::Match { scrutinee, arms } => {
                        self.visit_expr(scrutinee);
                        arms.iter().for_each(|a| self.visit_expr(&a.body));
                    }
                    ExprKind::Lambda { .. }
                    | ExprKind::QuoteExpr(_)
                    | ExprKind::QuoteItems(_)
                    | ExprKind::QuoteMatchArms(_) => {}
                    _ => walk_expr(self, expr),
                }
            }
        }
        let mut f = NonPureFinder { ctx: self, var_types, found: false };
        f.visit_expr(expr);
        f.found
    }

    fn expr_tainted_by_mutations(
        &self,
        val_expr: &Expr,
        all_mutated: &BTreeSet<String>,
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> bool {
        if all_mutated.is_empty() {
            return false;
        }
        let mut own_muts = BTreeSet::new();
        self.collect_mutated_targets_in_expr(val_expr, var_types, &mut own_muts);
        self.collect_named_inout_targets_in_expr(val_expr, var_types, &mut own_muts);
        if !own_muts.is_empty() {
            return true;
        }
        let mut val_refs = BTreeSet::new();
        collect_expr_var_refs(val_expr, &BTreeMap::new(), &mut val_refs);
        val_refs
            .iter()
            .any(|r| all_mutated.iter().any(|m| paths_overlap(r, m)))
    }

    /// Verifies a variant-level `where` invariant (plus any per-field `where` predicates)
    /// at a variant construction site via L0 + L1-SMT, failing closed with `E0412`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_variant_where_obligation(
        &mut self,
        ed: &EnumDecl,
        vd: &VariantDecl,
        field_exprs: &[(String, TypeExpr, Expr)],
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        var_types: &BTreeMap<String, TypeExpr>,
        span: Span,
    ) {
        let has_field_preds = vd.fields.iter().any(|f| f.predicate.is_some());
        if vd.predicate.is_none() && !has_field_preds {
            return;
        }
        let vlabel = format!("{}.{}", strip_pkg_prefix(&ed.name), vd.name);
        let mut local_env = env.clone();
        let mut local_vars = smt_int_vars.clone();
        let mut local_bool_vars = self.fn_state.cur_bool_vars.clone();
        let mut local_int_kinds = self.fn_state.cur_int_var_kinds.clone();
        let mut local_elem_kinds = self.fn_state.cur_elem_int_kinds.clone();
        let mut local_float_sorts = self.fn_state.cur_float_sorts.clone();
        let mut local_adt_vars = self.fn_state.cur_adt_vars.clone();
        let mut local_premises = smt_premises.to_vec();
        let mut field_subst: BTreeMap<String, Expr> = BTreeMap::new();
        let mut field_nc: BTreeSet<String> = BTreeSet::new();
        let mut field_syms: BTreeMap<String, String> = BTreeMap::new();
        let all_mutated = self.collect_variant_field_mutated_targets(field_exprs, var_types);

        for (fname, fty, val_expr) in field_exprs {
            let fsym = self.fresh_internal_name(&format!("__vf_{}", fname));
            field_subst.insert(
                fname.clone(),
                Expr {
                    kind: ExprKind::Ident(fsym.clone()),
                    span: val_expr.span,
                    id: Default::default(),
                },
            );
            if !matches!(self.resolve_base_type(fty), TypeExpr::Fn { .. }) {
                field_nc.insert(fname.clone());
            }
            field_syms.insert(fname.clone(), fsym.clone());

            let resolved_val = self.replace_call_ret_syms(val_expr);
            let tainted = self.expr_tainted_by_mutations(val_expr, &all_mutated, var_types)
                || self.expr_has_non_pure_call(&resolved_val, var_types);
            let abs = if tainted {
                AbsInt::top()
            } else {
                self.eval_checked_expr_abs_int(val_expr, env)
            };
            local_env.set_int(fsym.clone(), abs);
            if let Some(sk) = self.repr_scalar_kind_of_ty(fty) {
                if sk.is_int() {
                    local_env.int_kinds.insert(fsym.clone(), sk);
                    local_int_kinds.insert(fsym.clone(), sk);
                } else if sk.is_float() {
                    local_env.float_precisions.insert(fsym.clone(), sk);
                    if !tainted {
                        if let Some((lo, hi)) =
                            env.eval_abs_float_with_prec(val_expr, None, Some(sk))
                        {
                            local_env.floats.insert(fsym.clone(), (lo, hi));
                        }
                        if env.eval_is_finite_with_prec(val_expr, None, Some(sk)) {
                            local_env.finite_floats.insert(fsym.clone());
                        }
                    }
                }
            }
            if let Some(esk) = self.container_elem_scalar_kind(fty) {
                local_elem_kinds.insert(fsym.clone(), esk);
            }
            let repr_fty = self.resolve_repr_type(fty);
            let is_smt_scalar = if self.is_bool_ty(&repr_fty) {
                local_vars.remove(&fsym);
                local_bool_vars.insert(fsym.clone());
                if !tainted {
                    if let ExprKind::Bool(b) = &val_expr.kind {
                        local_env.bools.insert(fsym.clone(), *b);
                    } else if let ExprKind::Ident(src) = &val_expr.kind
                        && let Some(&b) = env.bools.get(src)
                    {
                        local_env.bools.insert(fsym.clone(), b);
                    }
                }
                true
            } else if let Some(fsort) = self.float_sort_of_ty(&repr_fty) {
                local_vars.remove(&fsym);
                local_float_sorts.insert(fsym.clone(), fsort);
                true
            } else if let TypeExpr::Named {
                name: ename, args, ..
            } = &repr_fty
                && args.is_empty()
                && self.smt.adt_registry.enums.contains_key(ename)
            {
                local_vars.remove(&fsym);
                local_adt_vars.insert(fsym.clone(), ename.clone());
                true
            } else if self.is_repr_int_ty(fty) {
                local_vars.insert(fsym.clone());
                true
            } else {
                false
            };
            if is_smt_scalar && !tainted {
                local_premises.push((
                    Self::make_bind_eq(fsym.clone(), resolved_val.clone(), val_expr.span),
                    BTreeMap::new(),
                ));
            }
            if self.distinct_type_info(fty).is_some() {
                let mut tmp_reals = BTreeSet::new();
                self.assume_type_facts_readonly(
                    &fsym,
                    fty,
                    &mut local_env,
                    &mut local_vars,
                    &mut tmp_reals,
                    &mut local_premises,
                );
            }
            if self.is_repr_int_ty(fty) && !tainted {
                local_env.apply_linear_assign(&fsym, &resolved_val, None);
            }
        }

        let outer_nc = non_callable_idents_from_type_map(var_types);
        let mut repl_nc = outer_nc;
        for (fname, fsym) in &field_syms {
            if field_nc.contains(fname) {
                repl_nc.insert(fsym.clone());
            }
        }

        // Collect all predicates to verify: per-field `where` + variant-level `where`.
        let mut obligations: Vec<(String, Expr, Span)> = Vec::new();
        for fdecl in &vd.fields {
            if let Some(fpred) = &fdecl.predicate
                && let Some(fsym) = field_syms.get(&fdecl.name)
            {
                let mut sub = field_subst.clone();
                sub.insert(
                    "self".into(),
                    Expr {
                        kind: ExprKind::Ident(fsym.clone()),
                        span: fdecl.span,
                        id: Default::default(),
                    },
                );
                let mut fnc = field_nc.clone();
                fnc.insert("self".into());
                let rewritten =
                    substitute_expr_idents_with_non_callable_env(fpred, &sub, &fnc, &repl_nc);
                obligations.push((
                    format!("enum variant `{}` field `{}` refinement", vlabel, fdecl.name),
                    rewritten,
                    span,
                ));
            }
        }
        if let Some(vpred) = &vd.predicate {
            let rewritten_self = substitute_self_fields(vpred);
            let rewritten = substitute_expr_idents_with_non_callable_env(
                &rewritten_self,
                &field_subst,
                &field_nc,
                &repl_nc,
            );
            obligations.push((format!("enum variant `{}` invariant", vlabel), rewritten, span));
        }

        for (ob_label, goal_expr, ob_span) in obligations {
            match local_env.check_predicate(&goal_expr, None) {
                L0Result::Proved => {
                    self.audit_l0_predicate_kernel(
                        &goal_expr,
                        None,
                        &local_env,
                        &local_premises,
                        &ob_label,
                    );
                    self.push_proof(
                        ObligationKind::FunctionalContract,
                        ObligationCategory::Invariant,
                        ProofTier::L0Fast,
                        ob_span,
                        ob_label,
                    );
                }
                L0Result::Disproved(reason) => {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0412".into(),
                        message: format!("variant invariant not satisfied for `{}`", vlabel),
                        span: ob_span,
                        notes: vec![reason],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
                L0Result::Unknown => {
                    let mut q = self.new_smt_query();
                    self.declare_query_vars(&mut q, &local_vars);
                    for (ik_v, &sk) in &local_int_kinds {
                        q.set_int_var_kind(ik_v.clone(), sk);
                    }
                    for (ek_v, &esk) in &local_elem_kinds {
                        q.set_elem_int_kind(ek_v.clone(), esk);
                    }
                    for bv in &local_bool_vars {
                        q.declare_bool(bv.clone());
                    }
                    for (fv, fs) in &local_float_sorts {
                        match fs {
                            crate::smt::SmtSort::Float32 => q.declare_f32(fv.clone()),
                            _ => q.declare_f64(fv.clone()),
                        }
                    }
                    for (av, an) in &local_adt_vars {
                        q.declare_adt(av.clone(), an.clone());
                    }
                    for (p, s) in &local_premises {
                        let _ = q.add_premise_expr(p, s);
                    }
                    match q.set_goal_expr(&goal_expr, &BTreeMap::new()) {
                        Ok(()) => {
                            if let Some(ce) = q.try_probe_counterexample() {
                                let mut diag = Diagnostic {
                                    code: "E0412".into(),
                                    message: format!("variant invariant not satisfied for `{}`", vlabel),
                                    span: ob_span,
                                    notes: vec!["concrete counterexample found by L0 verifier".into()],
                                    counterexample: ce, counterexample_kind: None,
                                };
                                self.annotate_counterexample_diag(&mut diag, &[&goal_expr]);
                                self.acc.diagnostics.push(diag);
                                continue;
                            }
                            match q.solve() {
                                SmtOutcome::Proved => {
                                    self.push_proof(
                                        ObligationKind::FunctionalContract,
                                        ObligationCategory::Invariant,
                                        ProofTier::L1Smt,
                                        ob_span,
                                        ob_label,
                                    );
                                }
                                SmtOutcome::Counterexample(ce) => {
                                    let mut diag = Diagnostic {
                                        code: "E0412".into(),
                                        message: format!("variant invariant not satisfied for `{}`", vlabel),
                                        span: ob_span,
                                        notes: vec!["counterexample found by L1 SMT (Z3)".into()],
                                        counterexample: ce, counterexample_kind: None,
                                    };
                                    self.annotate_counterexample_diag(&mut diag, &[&goal_expr]);
                                    self.acc.diagnostics.push(diag);
                                }
                                SmtOutcome::Unknown(msg) => {
                                    self.acc.diagnostics.push(Diagnostic {
                                        code: "E0412".into(),
                                        message: format!(
                                            "unproved variant invariant for `{}` (Fail-Closed)",
                                            vlabel
                                        ),
                                        span: ob_span,
                                        notes: vec![msg],
                                        counterexample: BTreeMap::new(), counterexample_kind: None,
                                    });
                                }
                            }
                        }
                        Err(err_msg) => {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0412".into(),
                                message: format!(
                                    "cannot statically prove variant invariant for `{}` (Fail-Closed)",
                                    vlabel
                                ),
                                span: ob_span,
                                notes: vec![err_msg],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                    }
                }
            }
        }
    }

    /// Validates `Pattern::Record` when matching an enum variant (`Enum.Var { ... }`,
    /// `.Var { ... }`, or `Var { ... }`). Returns `true` if handled as an enum variant pattern,
    /// `false` if it should fall through to normal `Record` pattern validation.
    pub(super) fn validate_enum_variant_record_pattern(
        &mut self,
        scrutinee_ty: &TypeExpr,
        name: &str,
        fields: &[(String, Pattern)],
        has_rest: bool,
        span: Span,
    ) -> bool {
        let base = self.resolve_base_type(scrutinee_ty);
        let scrut_is_enum = matches!(
            &base,
            TypeExpr::Named { name: sn, .. }
                if self.defs.enums.contains_key(sn) || matches!(sn.as_str(), "Option" | "Result")
        );
        if !scrut_is_enum && !name.starts_with('.') {
            return false;
        }
        if !scrut_is_enum {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0205".into(),
                message: format!(
                    "enum variant pattern `{} {{ ... }}` does not match non-enum scrutinee type `{}`",
                    name,
                    base.display_name()
                ),
                span,
                notes: vec![],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
            return true;
        }
        let Some((ed, vd, scrut_args)) = self.resolve_enum_variant_in_pattern(&base, name) else {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0205".into(),
                message: format!(
                    "variant pattern `{} {{ ... }}` does not match scrutinee type `{}`",
                    name,
                    base.display_name()
                ),
                span,
                notes: vec![],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
            return true;
        };
        let vlabel = format!("{}.{}", strip_pkg_prefix(&ed.name), vd.name);
        if !vd.is_named_fields() {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0204".into(),
                message: format!(
                    "enum variant `{}` does not have named fields; cannot match with `{{ ... }}`",
                    vlabel
                ),
                span,
                notes: vec![],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
            return true;
        }
        let mut tsubst = BTreeMap::new();
        for (tp, ta) in ed.type_params.iter().zip(scrut_args.iter()) {
            tsubst.insert(tp.clone(), ta.clone());
        }
        let mut seen = BTreeSet::new();
        for (fname, fpat) in fields {
            seen.insert(fname.clone());
            if let Some(fd) = vd.fields.iter().find(|f| f.name == *fname) {
                self.check_enum_variant_field_visible(&ed, &vd, fd, span);
                let fty = if tsubst.is_empty() {
                    fd.ty.clone()
                } else {
                    subst_type_expr(&fd.ty, &tsubst)
                };
                self.validate_single_pattern(&fty, fpat);
            } else {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0204".into(),
                    message: format!(
                        "enum variant `{}` has no field `{}` in match pattern",
                        vlabel, fname
                    ),
                    span,
                    notes: vec![],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
        }
        if !has_rest {
            let missing: Vec<&str> = vd
                .fields
                .iter()
                .filter(|f| !seen.contains(&f.name))
                .map(|f| f.name.as_str())
                .collect();
            if !missing.is_empty() {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0204".into(),
                    message: format!(
                        "variant pattern `{}` omits field(s) {}; list them or add `..`",
                        vlabel,
                        missing.join(", ")
                    ),
                    span,
                    notes: vec![format!(
                        "use `{} {{ {}, .. }}` to ignore omitted fields",
                        name,
                        fields
                            .iter()
                            .map(|(k, _)| k.as_str())
                            .collect::<Vec<_>>()
                            .join(", ")
                    )],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
        }
        true
    }

    /// Injects an enum variant's `where` predicate (bound to the matched field bindings,
    /// literal sub-patterns, or fresh existential symbols for omitted/`_` fields) into BOTH
    /// `arm_env` (L0) and `arm_premises` + `arm_smt_vars` (L1-SMT) inside a `match` arm.
    pub(super) fn assume_variant_where_in_match_arm(
        &mut self,
        scrutinee_ty: &TypeExpr,
        arm: &MatchArm,
        arm_env: &mut L0Env,
        arm_smt_vars: &mut BTreeSet<String>,
        arm_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        if arm.patterns.len() != 1 {
            return;
        }
        let mut pat = &arm.patterns[0];
        while let Pattern::Bind { pat: inner, .. } = pat {
            pat = inner;
        }
        let base = self.resolve_base_type(scrutinee_ty);
        let (pat_name, matched_by_field): (&str, Vec<Option<&Pattern>>) = match pat {
            Pattern::Record { name, fields, .. } => {
                let Some((ed, vd, scrut_args)) =
                    self.resolve_enum_variant_in_pattern(&base, name)
                else {
                    return;
                };
                if vd.predicate.is_none() && !vd.fields.iter().any(|f| f.predicate.is_some()) {
                    return;
                }
                let fpats: Vec<Option<&Pattern>> = vd
                    .fields
                    .iter()
                    .map(|fd| {
                        fields
                            .iter()
                            .find(|(fnm, _)| fnm == &fd.name)
                            .map(|(_, fp)| fp)
                    })
                    .collect();
                self.inject_variant_where_assumptions(
                    &ed,
                    &vd,
                    &scrut_args,
                    &fpats,
                    arm.span,
                    arm_env,
                    arm_smt_vars,
                    arm_premises,
                );
                return;
            }
            Pattern::Variant { name, binding, .. } => {
                let Some((ed, vd, scrut_args)) =
                    self.resolve_enum_variant_in_pattern(&base, name)
                else {
                    return;
                };
                if vd.predicate.is_none() && !vd.fields.iter().any(|f| f.predicate.is_some()) {
                    return;
                }
                let synthetic = binding
                    .as_ref()
                    .map(|b| Pattern::Ident(b.clone(), arm.span));
                let fpats: Vec<Option<&Pattern>> = if vd.fields.len() == 1 {
                    vec![synthetic.as_ref()]
                } else {
                    vec![None; vd.fields.len()]
                };
                self.inject_variant_where_assumptions(
                    &ed,
                    &vd,
                    &scrut_args,
                    &fpats,
                    arm.span,
                    arm_env,
                    arm_smt_vars,
                    arm_premises,
                );
                return;
            }
            Pattern::VariantMulti { name, patterns, .. } => (
                name.as_str(),
                patterns.iter().map(Some).collect::<Vec<_>>(),
            ),
            _ => return,
        };
        let Some((ed, vd, scrut_args)) = self.resolve_enum_variant_in_pattern(&base, pat_name)
        else {
            return;
        };
        if vd.predicate.is_none() && !vd.fields.iter().any(|f| f.predicate.is_some()) {
            return;
        }
        let mut fpats = matched_by_field;
        fpats.resize(vd.fields.len(), None);
        self.inject_variant_where_assumptions(
            &ed,
            &vd,
            &scrut_args,
            &fpats,
            arm.span,
            arm_env,
            arm_smt_vars,
            arm_premises,
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn inject_variant_where_assumptions(
        &mut self,
        ed: &EnumDecl,
        vd: &VariantDecl,
        scrut_args: &[TypeExpr],
        field_pats: &[Option<&Pattern>],
        span: Span,
        arm_env: &mut L0Env,
        arm_smt_vars: &mut BTreeSet<String>,
        arm_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        let mut tsubst = BTreeMap::new();
        for (tp, ta) in ed.type_params.iter().zip(scrut_args.iter()) {
            tsubst.insert(tp.clone(), ta.clone());
        }
        let mut field_subst: BTreeMap<String, Expr> = BTreeMap::new();
        let mut field_nc: BTreeSet<String> = BTreeSet::new();
        let mut repl_nc: BTreeSet<String> = BTreeSet::new();
        for (idx, fd) in vd.fields.iter().enumerate() {
            let eff_fty = if tsubst.is_empty() {
                fd.ty.clone()
            } else {
                subst_type_expr(&fd.ty, &tsubst)
            };
            if !matches!(self.resolve_base_type(&eff_fty), TypeExpr::Fn { .. }) {
                field_nc.insert(fd.name.clone());
            }
            let pat_opt = field_pats.get(idx).copied().flatten();
            let expr = match pat_opt {
                Some(Pattern::Ident(b, sp)) if b != "_" => {
                    repl_nc.insert(b.clone());
                    Expr {
                        kind: ExprKind::Ident(b.clone()),
                        span: *sp,
                        id: Default::default(),
                    }
                }
                Some(Pattern::Bind { name: b, span: sp, .. }) if b != "_" => {
                    repl_nc.insert(b.clone());
                    Expr {
                        kind: ExprKind::Ident(b.clone()),
                        span: *sp,
                        id: Default::default(),
                    }
                }
                Some(Pattern::Bool(v, sp)) => Expr {
                    kind: ExprKind::Bool(*v),
                    span: *sp,
                    id: Default::default(),
                },
                Some(Pattern::Int(n, sp)) => Expr {
                    kind: ExprKind::Int(*n),
                    span: *sp,
                    id: Default::default(),
                },
                Some(Pattern::Str(s, sp)) => Expr {
                    kind: ExprKind::Str(s.clone()),
                    span: *sp,
                    id: Default::default(),
                },
                _ => {
                    let fresh = self.fresh_internal_name(&format!("__vfield_{}", fd.name));
                    self.assume_type_facts(
                        &fresh,
                        &eff_fty,
                        arm_env,
                        arm_smt_vars,
                        arm_premises,
                    );
                    repl_nc.insert(fresh.clone());
                    Expr {
                        kind: ExprKind::Ident(fresh),
                        span,
                        id: Default::default(),
                    }
                }
            };
            field_subst.insert(fd.name.clone(), expr);
        }

        // Inject per-field `where` predicates and variant-level `where` predicate!
        for fd in &vd.fields {
            if let Some(fpred) = &fd.predicate
                && let Some(fexpr) = field_subst.get(&fd.name).cloned()
            {
                let mut sub = field_subst.clone();
                sub.insert("self".into(), fexpr);
                let mut fnc = field_nc.clone();
                fnc.insert("self".into());
                let inst = substitute_expr_idents_with_non_callable_env(fpred, &sub, &fnc, &repl_nc);
                arm_env.assume_expr(&inst, None);
                arm_env.assume_float_expr(&inst, None);
                if self.expr_smt_encodable(&inst) {
                    arm_premises.push((inst, BTreeMap::new()));
                }
            }
        }
        if let Some(vpred) = &vd.predicate {
            let rewritten_self = substitute_self_fields(vpred);
            let inst = substitute_expr_idents_with_non_callable_env(
                &rewritten_self,
                &field_subst,
                &field_nc,
                &repl_nc,
            );
            arm_env.assume_expr(&inst, None);
            arm_env.assume_float_expr(&inst, None);
            if self.expr_smt_encodable(&inst) {
                arm_premises.push((inst, BTreeMap::new()));
            }
        }
    }
}
