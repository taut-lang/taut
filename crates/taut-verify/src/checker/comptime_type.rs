//! Verification helpers for `D-76` chained syntax & comptime `.type` reflection:
//! - Chained `x.match(Pat)` anti-footgun guard (`E0306`) & pattern typing
//! - `T.type` / `x.type` comptime `TypeInfo` properties (`.size`, `.align`, `.name`, `.offset_of(f)`)
//!   with compile-time purity guard against C `sizeof(f())` footguns (`E0610`)
//! - Transitional `@allow(...)` checks for `W0453` (prefix `await`) and `W0454` (infix `as`/`as?`)

use super::*;
use taut_syntax::ComptimeTypePropVal;

pub(super) fn has_allow_legacy_await(attrs: &[Attr]) -> bool {
    attrs.iter().any(|a| {
        a.name == "allow"
            && a.args.iter().any(|arg| {
                let name = match &arg.value.kind {
                    ExprKind::Ident(s) | ExprKind::Str(s) => Some(s.as_str()),
                    _ => None,
                };
                matches!(
                    name,
                    Some("legacy_await" | "W0453" | "w0453" | "all" | "warnings")
                )
            })
    })
}

pub(super) fn has_allow_legacy_cast(attrs: &[Attr]) -> bool {
    attrs.iter().any(|a| {
        a.name == "allow"
            && a.args.iter().any(|arg| {
                let name = match &arg.value.kind {
                    ExprKind::Ident(s) | ExprKind::Str(s) => Some(s.as_str()),
                    _ => None,
                };
                matches!(
                    name,
                    Some("legacy_cast" | "W0454" | "w0454" | "all" | "warnings")
                )
            })
    })
}

/// Returns `Some(operand)` when `expr` is `operand.type`.
pub(super) fn unwrap_dot_type_expr(expr: &Expr) -> Option<&Expr> {
    if let ExprKind::Field { target, field } = &expr.kind
        && field == "type"
    {
        return Some(target);
    }
    None
}

/// Evaluates syntactic `Type.type.{size, size_bytes, align, align_bytes}` or
/// `Type.type.offset_of(field)` using only `LayoutEngine` (for `const` and contract folding).
pub(super) fn eval_const_comptime_type_int(expr: &Expr, layout: &LayoutEngine) -> Option<i64> {
    match &expr.kind {
        ExprKind::Field { target, field }
            if matches!(
                field.as_str(),
                "size" | "size_bytes" | "align" | "align_bytes"
            ) =>
        {
            let operand = unwrap_dot_type_expr(target)?;
            let ty = taut_syntax::comptime::expr_as_type_expr(operand)?;
            let (sz, al) = layout.size_and_align(&ty);
            Some(if field.starts_with("size") {
                sz as i64
            } else {
                al as i64
            })
        }
        ExprKind::Call { callee, args } if args.len() == 1 => {
            let ExprKind::Field { target, field } = &callee.kind else {
                return None;
            };
            if field != "offset_of" {
                return None;
            }
            let operand = unwrap_dot_type_expr(target)?;
            let ty = taut_syntax::comptime::expr_as_type_expr(operand)?;
            let fname = match &args[0].value.kind {
                ExprKind::Ident(s) | ExprKind::Str(s) => s.as_str(),
                _ => return None,
            };
            let resolved = layout.resolve_alias(&ty);
            let TypeExpr::Named { name, .. } = resolved else {
                return None;
            };
            layout.offset_of(&name, fname).map(|o| o as i64)
        }
        _ => None,
    }
}

impl CheckerCtx {
    /// Emits transitional warning `W0453` for legacy prefix `await expr`.
    pub(super) fn maybe_warn_legacy_await(&mut self, expr: &Expr, inner: &Expr, cur_fn: &FnDecl) {
        if expr.span.file_id == inner.span.file_id
            && expr.span.start < inner.span.start
            && !has_allow_legacy_await(&cur_fn.attrs)
        {
            self.acc.warnings.push(Diagnostic {
                code: "W0453".into(),
                message: "prefix `await expr` is deprecated; use chained postfix `expr.await` instead".into(),
                span: expr.span,
                notes: vec![
                    "run `taut fmt` to rewrite prefix `await expr` to `expr.await` automatically (or suppress with `@allow(legacy_await)` during migration)".into(),
                ],
                counterexample: BTreeMap::new(),
            });
        }
    }

    /// Emits transitional warning `W0454` for legacy infix `x as T` / `x as? T`.
    pub(super) fn maybe_warn_legacy_cast(
        &mut self,
        expr: &Expr,
        is_try: bool,
        cur_fn: &FnDecl,
    ) {
        if has_allow_legacy_cast(&cur_fn.attrs) {
            return;
        }
        let msg = if is_try {
            "infix `x as? T` is deprecated; use chained `x.as?(T)` (returns `Option[T]`)"
        } else {
            "infix `x as T` is deprecated; use chained `x.as(T)`, `x.as?(T)`, `x.as!(T)`, or `x.wrapping_as(T)`"
        };
        self.acc.warnings.push(Diagnostic {
            code: "W0454".into(),
            message: msg.into(),
            span: expr.span,
            notes: vec![
                "suppress during migration with `@allow(legacy_cast)`".into(),
            ],
            counterexample: BTreeMap::new(),
        });
    }

    /// Feature 4 (`D-76`): Checks `x.match(Pat1 | Pat2)`:
    /// - Enforces anti-footgun guard `E0306` forbidding any fresh variable bindings inside `.match(...)`
    /// - Reuses `validate_match_patterns` for full enum/record/range/tuple pattern typing (`E0205`/`D-71`).
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_expr_match_pred(
        &mut self,
        expr: &Expr,
        scrutinee: &Expr,
        patterns: &[Pattern],
        cur_fn: &FnDecl,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
        mutable_vars: &BTreeSet<String>,
        active_mutate: &Option<String>,
        saw_return: &mut bool,
    ) {
        self.check_expr(
            scrutinee,
            cur_fn,
            env,
            smt_int_vars,
            smt_premises,
            var_types,
            mutable_vars,
            active_mutate,
            saw_return,
        );
        let st = self.infer_expr_type(scrutinee, var_types);
        let base_st = self.resolve_base_type(&st);
        let scrut_enum_name = match &base_st {
            TypeExpr::Named { name, .. } if self.defs.enums.contains_key(name) => Some(name.as_str()),
            _ => None,
        };
        for p in patterns {
            self.check_match_pred_pat_no_bindings(p, scrut_enum_name);
        }
        let dummy_arm = MatchArm {
            patterns: patterns.to_vec(),
            guard: None,
            body: Expr {
                kind: ExprKind::Bool(true),
                span: expr.span,
                id: NodeId::DUMMY,
            },
            span: expr.span,
        };
        self.validate_match_patterns(&st, &[dummy_arm]);
    }

    fn check_match_pred_pat_no_bindings(&mut self, pat: &Pattern, scrut_enum: Option<&str>) {
        let emit_e0306 = |diags: &mut Vec<Diagnostic>, name: &str, span: Span| {
            diags.push(Diagnostic {
                code: "E0306".into(),
                message: format!(
                    "variable bindings are not allowed inside `.match(...)` (found `{}`); use `_` to ignore, `==` to compare variables, or `if let` / `match` to bind",
                    name
                ),
                span,
                notes: vec![
                    "`.match(Pat)` is a pure `Bool` predicate; only literals, ranges, `_`, `const` names, and enum variants are permitted".into(),
                ],
                counterexample: BTreeMap::new(),
            });
        };
        match pat {
            Pattern::Wildcard(_)
            | Pattern::Int(_, _)
            | Pattern::Bool(_, _)
            | Pattern::Str(_, _)
            | Pattern::Range { .. }
            | Pattern::ConstRange { .. } => {}
            Pattern::Ident(name, sp) => {
                if name == "_" {
                    return;
                }
                let is_const = self
                    .defs
                    .consts
                    .get(name)
                    .is_some_and(|(cdecl, _, _)| !cdecl.is_mutable_static());
                let is_unit_variant = self.defs.enum_variants.contains_key(name)
                    || self.defs.enum_variants_by_name.get(name).is_some_and(|vs| {
                        scrut_enum.map_or(
                            vs.iter().any(|v| v.payload_tys.is_empty()),
                            |en| vs.iter().any(|v| v.enum_name == en && v.payload_tys.is_empty()),
                        )
                    });
                if !is_const && !is_unit_variant {
                    emit_e0306(&mut self.acc.diagnostics, name, *sp);
                }
            }
            Pattern::Bind { name, pat: inner, span } => {
                emit_e0306(&mut self.acc.diagnostics, name, *span);
                self.check_match_pred_pat_no_bindings(inner, None);
            }
            Pattern::Variant { binding, span, .. } => {
                if let Some(b) = binding
                    && b != "_"
                {
                    emit_e0306(&mut self.acc.diagnostics, b, *span);
                }
            }
            Pattern::VariantMulti { patterns, .. } => {
                for p in patterns {
                    self.check_match_pred_pat_no_bindings(p, None);
                }
            }
            Pattern::Tuple(ps, _) => {
                for p in ps {
                    self.check_match_pred_pat_no_bindings(p, None);
                }
            }
            Pattern::Record { fields, .. } => {
                for (fname, p) in fields {
                    if let Pattern::Ident(b, sp) = p
                        && b == fname
                        && b != "_"
                    {
                        // Shorthand `{ id }` on records or named-field enum variants ALWAYS
                        // introduces a fresh local binding (even if a lowercase `const` shares
                        // the field name), so unconditionally reject with `E0306`.
                        emit_e0306(&mut self.acc.diagnostics, b, *sp);
                        continue;
                    }
                    self.check_match_pred_pat_no_bindings(p, None);
                }
            }
        }
    }

    /// Resolves the `TypeExpr` of the operand `X` in `X.type.*`.
    /// Distinguishes local variables / value expressions (`hdr`, `buf[0]`, `hdr.f`) from
    /// syntactic type expressions (`PyObjectHdr`, `List[Int]`, `[UInt8; 16]`, `(Int, Float32)`, `T`).
    pub(super) fn resolve_comptime_type_operand(
        &self,
        operand: &Expr,
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> (TypeExpr, bool) {
        let is_local_val = match &operand.kind {
            ExprKind::Ident(n) => var_types.contains_key(n) || self.defs.consts.contains_key(n),
            _ => false,
        };
        if !is_local_val
            && let Some(ty) = taut_syntax::comptime::expr_as_type_expr(operand)
        {
            return (ty, true);
        }
        (self.infer_expr_type(operand, var_types), false)
    }

    /// Rejects impure / side-effecting expressions inside `expr.type.*` (C `sizeof(f())` guard).
    fn find_impure_subexpr(
        &self,
        expr: &Expr,
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> Option<(Span, String)> {
        if taut_syntax::comptime::expr_as_type_expr(expr).is_some()
            && !matches!(&expr.kind, ExprKind::Ident(n) if var_types.contains_key(n))
        {
            return None;
        }
        match &expr.kind {
            ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::CStr(_)
            | ExprKind::ByteStr(_)
            | ExprKind::Ident(_)
            | ExprKind::UnitValue { .. } => None,
            ExprKind::Field { target, .. }
            | ExprKind::TupleIndex { target, .. }
            | ExprKind::Unary { expr: target, .. }
            | ExprKind::Cast { expr: target, .. }
            | ExprKind::TryCast { expr: target, .. }
            | ExprKind::GenericInst { expr: target, .. }
            | ExprKind::ArrayRepeat { value: target, .. } => {
                self.find_impure_subexpr(target, var_types)
            }
            ExprKind::Index { target, index }
            | ExprKind::Binary { left: target, right: index, .. }
            | ExprKind::Range { start: target, end: index } => self
                .find_impure_subexpr(target, var_types)
                .or_else(|| self.find_impure_subexpr(index, var_types)),
            ExprKind::Tuple(es) | ExprKind::List(es) => {
                es.iter().find_map(|e| self.find_impure_subexpr(e, var_types))
            }
            ExprKind::RecordLit { fields, .. } => {
                fields.iter().find_map(|(_, e)| self.find_impure_subexpr(e, var_types))
            }
            ExprKind::RecordUpdate { base, fields, .. } => self
                .find_impure_subexpr(base, var_types)
                .or_else(|| fields.iter().find_map(|(_, e)| self.find_impure_subexpr(e, var_types))),
            ExprKind::MatchPred { scrutinee, .. } => self.find_impure_subexpr(scrutinee, var_types),
            ExprKind::Call { callee, args } => {
                for a in args {
                    if let Some(bad) = self.find_impure_subexpr(&a.value, var_types) {
                        return Some(bad);
                    }
                }
                let is_pure_decl = |f: &FnDecl, check_inferred: bool| -> bool {
                    (f.is_pure
                        || (check_inferred && self.defs.inferred_pure_fns.contains(&f.name)))
                        && !f.is_async
                        && !f.params.iter().any(|p| p.is_inout)
                };
                let (base_callee, explicit_targs) = match &callee.kind {
                    ExprKind::GenericInst { expr: inner, type_args } => (inner.as_ref(), type_args.as_slice()),
                    _ => (callee.as_ref(), &[][..]),
                };
                let is_pure_call = match &base_callee.kind {
                    ExprKind::Ident(fname) => {
                        if let Some(res) = self.resolve_fn_overload(
                            fname,
                            explicit_targs,
                            args,
                            var_types,
                            base_callee.span,
                            expr.span,
                        ) {
                            res.is_ok_and(|f| is_pure_decl(&f, true))
                        } else {
                            self.defs
                                .all_fns
                                .get(fname)
                                .is_some_and(|f| is_pure_decl(f, true))
                        }
                    }
                    ExprKind::Field { target, field } => {
                        if unwrap_dot_type_expr(target).is_some() && field == "offset_of" {
                            if let Some(bad) = self.find_impure_subexpr(target, var_types) {
                                return Some(bad);
                            }
                            true
                        } else {
                            let is_type_target = matches!(
                                &target.kind,
                                ExprKind::Ident(tn)
                                    if !var_types.contains_key(tn)
                                        && !self.defs.consts.contains_key(tn)
                                        && (self.defs.records.contains_key(tn)
                                            || self.defs.enums.contains_key(tn)
                                            || self.defs.type_aliases.contains_key(tn)
                                            || ScalarKind::from_name(tn).is_some()
                                            || matches!(tn.as_str(), "Bool" | "Text" | "Bytes" | "List" | "Option" | "Result"))
                            );
                            if is_type_target {
                                let ExprKind::Ident(tn) = &target.kind else {
                                    unreachable!()
                                };
                                self.resolve_assoc_method_overload(
                                    tn,
                                    field,
                                    explicit_targs,
                                    args,
                                    var_types,
                                    expr.span,
                                )
                                .is_some_and(|res| res.is_ok_and(|m| is_pure_decl(&m, false)))
                            } else {
                                if let Some(bad) = self.find_impure_subexpr(target, var_types) {
                                    return Some(bad);
                                }
                                let recv_ty = self.infer_expr_type(target, var_types);
                                self.resolve_method_overload(
                                    &recv_ty,
                                    field,
                                    explicit_targs,
                                    args,
                                    var_types,
                                    expr.span,
                                )
                                .is_some_and(|res| res.is_ok_and(|m| is_pure_decl(&m, false)))
                            }
                        }
                    }
                    _ => false,
                };
                if is_pure_call {
                    None
                } else {
                    Some((
                        expr.span,
                        "impure or side-effecting call expression".into(),
                    ))
                }
            }
            ExprKind::Await(_) => Some((expr.span, "`await` expression".into())),
            ExprKind::Unsafe(_) => Some((expr.span, "`unsafe` block".into())),
            ExprKind::Try(_) => Some((expr.span, "fallible `?` expression".into())),
            ExprKind::Block(b) | ExprKind::Wrapping(b) => {
                if !b.stmts.is_empty() {
                    Some((expr.span, "statement block".into()))
                } else if let Some(t) = &b.tail {
                    self.find_impure_subexpr(t, var_types)
                } else {
                    None
                }
            }
            _ => Some((expr.span, "impure expression".into())),
        }
    }

    /// Infers the type of `X.type.{size, align, name, size_bytes, align_bytes}` or `X.type.offset_of(...)`.
    pub(super) fn infer_comptime_type_field(&self, target: &Expr, field: &str) -> Option<TypeExpr> {
        if unwrap_dot_type_expr(target).is_some() {
            return match field {
                "size" | "size_bytes" | "align" | "align_bytes" => Some(named_ty("Int")),
                "name" => Some(named_ty("Text")),
                _ => None,
            };
        }
        None
    }

    pub(super) fn infer_comptime_type_call(&self, callee: &Expr) -> Option<TypeExpr> {
        if let ExprKind::Field { target, field } = &callee.kind
            && unwrap_dot_type_expr(target).is_some()
            && field == "offset_of"
        {
            return Some(named_ty("Int"));
        }
        None
    }

    /// Handles `ExprKind::Field { target, field }` when either `field == "type"` (bare `.type`)
    /// or `target` is `X.type` (`X.type.size`, `X.type.align`, `X.type.name`, etc.).
    /// Returns `true` if handled as a comptime `.type` construct.
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_comptime_type_field(
        &mut self,
        expr: &Expr,
        target: &Expr,
        field: &str,
        cur_fn: &FnDecl,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
        mutable_vars: &BTreeSet<String>,
        active_mutate: &Option<String>,
        saw_return: &mut bool,
    ) -> bool {
        if field == "type" {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0206".into(),
                message: "compile-time `.type` metadata cannot be used as a runtime value".into(),
                span: expr.span,
                notes: vec![
                    "access `.size`, `.align`, `.name`, or `.offset_of(field)`, or inspect full `TypeInfo` inside `comptime` / `comptime if`".into(),
                ],
                counterexample: BTreeMap::new(),
            });
            return true;
        }
        let Some(operand) = unwrap_dot_type_expr(target) else {
            return false;
        };
        if let Some((bad_span, desc)) = self.find_impure_subexpr(operand, var_types) {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0610".into(),
                message: format!(
                    "{} cannot be used inside `.type`: `.type` evaluates at compile time and does not execute its operand",
                    desc
                ),
                span: bad_span,
                notes: vec![
                    "use a type name (`T.type.size`), variable (`x.type.size`), field/index place (`buf[0].type.align`), or pure expression".into(),
                ],
                counterexample: BTreeMap::new(),
            });
            return true;
        }
        let (ty, is_type_syntax) = self.resolve_comptime_type_operand(operand, var_types);
        if !is_type_syntax {
            self.check_expr(
                operand,
                cur_fn,
                env,
                smt_int_vars,
                smt_premises,
                var_types,
                mutable_vars,
                active_mutate,
                saw_return,
            );
        } else {
            self.check_type_bounds(&ty, operand.span);
        }
        let ty_dep = self.type_depends_on_active_tparam(&ty);
        match field {
            "size" | "size_bytes" => {
                if !ty_dep {
                    let sz = self.defs.layout.size_and_align(&ty).0 as i64;
                    if expr.id.is_valid() {
                        self.acc
                            .hir
                            .comptime_type_props
                            .insert(expr.id, ComptimeTypePropVal::Int(sz));
                    }
                    self.record_expr_abs_int(expr.id, Some(AbsInt::exact(sz as i128)));
                }
            }
            "align" | "align_bytes" => {
                if !ty_dep {
                    let al = self.defs.layout.size_and_align(&ty).1 as i64;
                    if expr.id.is_valid() {
                        self.acc
                            .hir
                            .comptime_type_props
                            .insert(expr.id, ComptimeTypePropVal::Int(al));
                    }
                    self.record_expr_abs_int(expr.id, Some(AbsInt::exact(al as i128)));
                }
            }
            "name" => {
                if !ty_dep && expr.id.is_valid() {
                    self.acc
                        .hir
                        .comptime_type_props
                        .insert(expr.id, ComptimeTypePropVal::Text(ty.display_name()));
                }
            }
            _ => {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0206".into(),
                    message: format!(
                        "unknown runtime `.type` property `{}` on `{}`",
                        field,
                        ty.display_name()
                    ),
                    span: expr.span,
                    notes: vec![
                        "runtime `.type` exposes `.size`, `.align`, `.name`, and `.offset_of(field)`; full `TypeInfo` fields are available inside `comptime`".into(),
                    ],
                    counterexample: BTreeMap::new(),
                });
            }
        }
        true
    }

    /// Handles `X.type.offset_of(field)` calls in `check_expr_call`.
    /// Returns `true` if handled.
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_comptime_type_offset_of_call(
        &mut self,
        expr: &Expr,
        callee: &Expr,
        args: &[CallArg],
        cur_fn: &FnDecl,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
        mutable_vars: &BTreeSet<String>,
        active_mutate: &Option<String>,
        saw_return: &mut bool,
    ) -> bool {
        let ExprKind::Field { target, field } = &callee.kind else {
            return false;
        };
        let Some(operand) = unwrap_dot_type_expr(target) else {
            return false;
        };
        if field != "offset_of" {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0206".into(),
                message: format!("unknown `.type` method `{}`", field),
                span: expr.span,
                notes: vec!["only `.type.offset_of(field)` is callable on `.type`".into()],
                counterexample: BTreeMap::new(),
            });
            return true;
        }
        if let Some((bad_span, desc)) = self.find_impure_subexpr(operand, var_types) {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0610".into(),
                message: format!(
                    "{} cannot be used inside `.type`: `.type` evaluates at compile time and does not execute its operand",
                    desc
                ),
                span: bad_span,
                notes: vec![
                    "use a type name (`T.type.offset_of(f)`), variable (`x.type.offset_of(f)`), or pure expression".into(),
                ],
                counterexample: BTreeMap::new(),
            });
            return true;
        }
        let (ty, is_type_syntax) = self.resolve_comptime_type_operand(operand, var_types);
        if !is_type_syntax {
            self.check_expr(
                operand,
                cur_fn,
                env,
                smt_int_vars,
                smt_premises,
                var_types,
                mutable_vars,
                active_mutate,
                saw_return,
            );
        } else {
            self.check_type_bounds(&ty, operand.span);
        }
        if args.len() != 1 {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0203".into(),
                message: format!(
                    "`.type.offset_of` expects 1 field-name argument, found {}",
                    args.len()
                ),
                span: expr.span,
                notes: vec![],
                counterexample: BTreeMap::new(),
            });
            return true;
        }
        let fname = match &args[0].value.kind {
            ExprKind::Ident(s) | ExprKind::Str(s) => s.as_str(),
            _ => {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0206".into(),
                    message: "`.type.offset_of(...)` expects a bare field identifier or string literal".into(),
                    span: args[0].value.span,
                    notes: vec![],
                    counterexample: BTreeMap::new(),
                });
                return true;
            }
        };
        if !self.type_depends_on_active_tparam(&ty) {
            let resolved = self.resolve_base_type(&ty);
            let off_opt = if let TypeExpr::Named { name, .. } = &resolved {
                self.defs.layout.offset_of(name, fname)
            } else {
                None
            };
            if let Some(off) = off_opt {
                let off_i64 = off as i64;
                if expr.id.is_valid() {
                    self.acc
                        .hir
                        .comptime_type_props
                        .insert(expr.id, ComptimeTypePropVal::Int(off_i64));
                }
                self.record_expr_abs_int(expr.id, Some(AbsInt::exact(off_i64 as i128)));
            } else {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0206".into(),
                    message: format!(
                        "unknown field `{}` on type `{}` in `.type.offset_of({})`",
                        fname,
                        ty.display_name(),
                        fname
                    ),
                    span: expr.span,
                    notes: vec![],
                    counterexample: BTreeMap::new(),
                });
            }
        }
        true
    }

    /// Normalizes a `UInt64` source interval for checked/fallible cast range proofs so an
    /// unconstrained signed `FULL_I64` / `TOP` / negative interval never falsely proves
    /// `UInt64 -> Int64` infallible.
    pub(super) fn normalize_u64_cast_abs_int(mut abs: AbsInt, src_sk: ScalarKind) -> AbsInt {
        if src_sk == ScalarKind::U64 {
            if abs.interval == Interval::FULL_I64 || abs.interval == Interval::TOP {
                abs = AbsInt::from_interval(Interval {
                    min: 0,
                    max: u64::MAX as i128,
                });
            } else if abs.interval.min < 0 {
                if abs.interval.min == abs.interval.max
                    && let Ok(raw_i64) = i64::try_from(abs.interval.min)
                {
                    let u = raw_i64 as u64 as i128;
                    abs = AbsInt::from_interval(Interval { min: u, max: u });
                } else {
                    abs = AbsInt::from_interval(Interval {
                        min: 0,
                        max: u64::MAX as i128,
                    });
                }
            }
        }
        abs
    }

    /// Evaluates `.type.{size, align, offset_of}` for an expression inside contracts / L0 / SMT,
    /// checking the active generic type-parameter guard BEFORE any layout folding.
    pub(super) fn eval_comptime_type_int_in_scope(
        &self,
        expr: &Expr,
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> Option<i64> {
        if expr.id.is_valid()
            && let Some(ComptimeTypePropVal::Int(n)) = self.acc.hir.comptime_type_props.get(&expr.id)
        {
            return Some(*n);
        }
        match &expr.kind {
            ExprKind::Field { target, field }
                if matches!(field.as_str(), "size" | "size_bytes" | "align" | "align_bytes") =>
            {
                let operand = unwrap_dot_type_expr(target)?;
                let (ty, _) = self.resolve_comptime_type_operand(operand, var_types);
                if self.type_depends_on_active_tparam(&ty) {
                    return None;
                }
                let (sz, al) = self.defs.layout.size_and_align(&ty);
                Some(if field.starts_with("size") { sz as i64 } else { al as i64 })
            }
            ExprKind::Call { callee, args } if args.len() == 1 => {
                let ExprKind::Field { target, field } = &callee.kind else {
                    return None;
                };
                if field != "offset_of" {
                    return None;
                }
                let operand = unwrap_dot_type_expr(target)?;
                let (ty, _) = self.resolve_comptime_type_operand(operand, var_types);
                if self.type_depends_on_active_tparam(&ty) {
                    return None;
                }
                let fname = match &args[0].value.kind {
                    ExprKind::Ident(s) | ExprKind::Str(s) => s.as_str(),
                    _ => return None,
                };
                let resolved = self.resolve_base_type(&ty);
                let TypeExpr::Named { name, .. } = resolved else {
                    return None;
                };
                self.defs.layout.offset_of(&name, fname).map(|o| o as i64)
            }
            _ => None,
        }
    }

    /// Rewrites any comptime `.type.{size, align, offset_of}` sub-expressions into integer literals
    /// so L0 and L1-SMT prove contracts mentioning `T.type.size` / `hdr.type.offset_of(f)` directly.
    pub(super) fn fold_comptime_type_exprs_for_proof(
        &self,
        expr: &Expr,
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> Expr {
        if let Some(n) = self.eval_comptime_type_int_in_scope(expr, var_types) {
            return Expr {
                kind: ExprKind::Int(n),
                span: expr.span,
                id: expr.id,
            };
        }
        let kind = match &expr.kind {
            ExprKind::Binary { op, left, right } => ExprKind::Binary {
                op: *op,
                left: Box::new(self.fold_comptime_type_exprs_for_proof(left, var_types)),
                right: Box::new(self.fold_comptime_type_exprs_for_proof(right, var_types)),
            },
            ExprKind::Unary { op, expr: inner } => ExprKind::Unary {
                op: *op,
                expr: Box::new(self.fold_comptime_type_exprs_for_proof(inner, var_types)),
            },
            ExprKind::Cast { expr: inner, ty, mode } => ExprKind::Cast {
                expr: Box::new(self.fold_comptime_type_exprs_for_proof(inner, var_types)),
                ty: ty.clone(),
                mode: *mode,
            },
            ExprKind::Call { callee, args } => ExprKind::Call {
                callee: Box::new(self.fold_comptime_type_exprs_for_proof(callee, var_types)),
                args: args
                    .iter()
                    .map(|a| CallArg {
                        name: a.name.clone(),
                        value: self.fold_comptime_type_exprs_for_proof(&a.value, var_types),
                    })
                    .collect(),
            },
            ExprKind::Index { target, index } => ExprKind::Index {
                target: Box::new(self.fold_comptime_type_exprs_for_proof(target, var_types)),
                index: Box::new(self.fold_comptime_type_exprs_for_proof(index, var_types)),
            },
            ExprKind::Field { target, field } => ExprKind::Field {
                target: Box::new(self.fold_comptime_type_exprs_for_proof(target, var_types)),
                field: field.clone(),
            },
            ExprKind::MatchPred { scrutinee, patterns } => ExprKind::MatchPred {
                scrutinee: Box::new(self.fold_comptime_type_exprs_for_proof(scrutinee, var_types)),
                patterns: patterns.clone(),
            },
            ExprKind::If { cond, then_block, else_branch } => ExprKind::If {
                cond: Box::new(self.fold_comptime_type_exprs_for_proof(cond, var_types)),
                then_block: Block {
                    stmts: then_block.stmts.clone(),
                    tail: then_block
                        .tail
                        .as_deref()
                        .map(|t| Box::new(self.fold_comptime_type_exprs_for_proof(t, var_types))),
                    span: then_block.span,
                },
                else_branch: else_branch
                    .as_deref()
                    .map(|e| Box::new(self.fold_comptime_type_exprs_for_proof(e, var_types))),
            },
            _ => return expr.clone(),
        };
        Expr {
            kind,
            span: expr.span,
            id: expr.id,
        }
    }

    /// Evaluates a constant float expression faithfully through IEEE-754 intermediate casts
    /// (failing closed on NaN/Inf or F16/BF16 intermediate casts that could round).
    fn eval_const_exact_float_val(&self, expr: &Expr) -> Option<f64> {
        match &expr.kind {
            ExprKind::Float(v) => v.is_finite().then_some(*v),
            ExprKind::Unary { op: UnOp::Neg, expr: inner } => {
                self.eval_const_exact_float_val(inner).map(|v| -v)
            }
            ExprKind::Cast { expr: inner, ty, .. } => {
                let v = self.eval_const_exact_float_val(inner)?;
                let dst = self.resolve_base_type(ty);
                let sk = self.scalar_kind_of_ty(&dst)?;
                match sk {
                    ScalarKind::F64 => Some(v),
                    ScalarKind::F32 => {
                        let rounded = (v as f32) as f64;
                        rounded.is_finite().then_some(rounded)
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// Returns `true` iff `expr` is a statically proved exact finite integer float literal in `[lo, hi]`.
    pub(super) fn is_exact_const_float_in_int_range(&self, expr: &Expr, lo: i128, hi: i128) -> bool {
        if let Some(v) = self.eval_const_exact_float_val(expr)
            && v.is_finite()
            && v.fract() == 0.0
            && v >= (lo as f64)
            && v <= (hi as f64)
        {
            let iv = v as i128;
            return iv >= lo && iv <= hi && (iv as f64) == v;
        }
        false
    }

    /// Returns `true` iff `expr` is a float literal representable losslessly in `dst_sk`.
    pub(super) fn is_exact_const_float_narrowing(&self, expr: &Expr, dst_sk: ScalarKind) -> bool {
        let Some(v) = self.eval_const_exact_float_val(expr) else {
            return false;
        };
        match dst_sk {
            ScalarKind::F32 => ((v as f32) as f64) == v,
            _ => false,
        }
    }

    /// Returns `true` if `src_sk -> dst_sk` is a lossless float conversion.
    pub(super) fn is_lossless_float_cast(src_sk: ScalarKind, dst_sk: ScalarKind) -> bool {
        if src_sk == dst_sk {
            return true;
        }
        matches!(
            (src_sk, dst_sk),
            (ScalarKind::F16 | ScalarKind::BF16, ScalarKind::F32 | ScalarKind::F64)
                | (ScalarKind::F32, ScalarKind::F64)
        )
    }

    /// Emits `E0413` for an unproved narrowing / sign-changing / lossy `.as(T)` cast.
    pub(super) fn emit_unproved_proved_cast_e0413(
        &mut self,
        src_ty: &TypeExpr,
        dst_ty: &TypeExpr,
        raw_ty: &TypeExpr,
        range_hint: Option<(i128, i128)>,
        span: Span,
    ) {
        let tname = raw_ty.display_name();
        let note = if let Some((lo, hi)) = range_hint {
            format!(
                "prove the operand lies in `[{}, {}]` via contracts/guards, or choose `.as?({})` (safe Option), `.as!({})` (runtime-checked trap), or `.wrapping_as({})` (two's-complement bit truncation)",
                lo, hi, tname, tname, tname
            )
        } else {
            format!(
                "`.as({})` requires a statically proved lossless conversion; use `.as?({})` (safe Option), `.as!({})` (runtime-checked trap), or `.wrapping_as({})` (truncating/narrowing conversion)",
                tname, tname, tname, tname
            )
        };
        self.acc.diagnostics.push(Diagnostic {
            code: "E0413".into(),
            message: format!(
                "unproved lossy or narrowing cast from `{}` to `{}` in `.as({})`",
                src_ty.display_name(),
                dst_ty.display_name(),
                tname
            ),
            span,
            notes: vec![note],
            counterexample: BTreeMap::new(),
        });
    }
}
