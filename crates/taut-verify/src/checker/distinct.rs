//! Nominal distinct `type Name = Base [where ...]` verification (`D-54`).
//!
//! Enforces:
//!   - Default 0 implicit inheritance (strict nominal isolation from `Base` and other nominal `type`s)
//!   - Explicit boundary construction (`Type.from(x)` / `Type.new(x)`) with static L0/L1 `where` proof
//!   - Explicit extraction (`x.raw()`) preserving `where` refinement facts into L0/L1
//!   - Explicit `@derive(Eq, Ord, Hash, Display, Json, Add, Sub)` authorization with automatic
//!     L0/L1 refinement-closure verification for closed value-producing arithmetic (`Add` / `Sub`)
//!   - Retired `@distinct` attribute fails closed with `E0452` (`type` is nominal distinct by default).

use super::*;

const DISTINCT_ALLOWED_DERIVES: &[&str] = &[
    "PartialEq",
    "Eq",
    "PartialOrd",
    "Ord",
    "Hash",
    "Display",
    "Json",
    "ToJson",
    "FromJson",
    "Serialize",
    "Deserialize",
    "Add",
    "Sub",
];

fn subst_expr_for_self(expr: &Expr, replacement: &Expr) -> Expr {
    struct SelfSubst<'a>(&'a Expr);
    impl AstMutVisitor for SelfSubst<'_> {
        fn visit_type_expr_mut(&mut self, _: &mut TypeExpr) {}
        fn visit_block_mut(&mut self, blk: &mut Block) {
            if let Some(tail) = &mut blk.tail {
                self.visit_expr_mut(tail);
            }
        }
        fn visit_expr_mut(&mut self, expr: &mut Expr) {
            if matches!(&expr.kind, ExprKind::Ident(s) if s == "self") {
                *expr = self.0.clone();
                return;
            }
            expr.id = Default::default();
            if matches!(
                expr.kind,
                ExprKind::Binary { .. }
                    | ExprKind::Unary { .. }
                    | ExprKind::Call { .. }
                    | ExprKind::Field { .. }
                    | ExprKind::Cast { .. }
                    | ExprKind::MatchPred { .. }
                    | ExprKind::If { .. }
            ) {
                walk_expr_mut(self, expr);
            }
        }
    }
    let mut out = expr.clone();
    SelfSubst(replacement).visit_expr_mut(&mut out);
    out
}

impl CheckerCtx {
    /// If `ty` (after unwrapping transparent aliases) names a `@distinct` type, returns
    /// `(TypeAliasDecl, instantiated_base_type)`.
    pub(super) fn distinct_type_info(&self, ty: &TypeExpr) -> Option<(TypeAliasDecl, TypeExpr)> {
        let base = self.resolve_base_type(ty);
        if let TypeExpr::Named { name, args, .. } = &base
            && let Some(ta) = self.defs.type_aliases.get(name)
            && ta.is_distinct
        {
            let inst_base = instantiate_alias_base(ta, args);
            return Some((ta.clone(), inst_base));
        }
        None
    }

    /// Returns `Some(distinct_name)` if `ty` (unwrapping ONLY unpredicated transparent aliases)
    /// resolves directly to a nominal `@distinct` type with a `where` predicate (with NO stricter
    /// transparent refinement predicate layered on top). Because `@distinct` types are strictly
    /// nominal (`D-54`) and can only be constructed through verified `T.from(...)`/`T.new(...)`
    /// boundaries or closure-proved `@derive(Add/Sub)`, any well-typed expression of nominal type
    /// `T` already satisfies `T`'s `where` invariant (`DEF-95`/`DEF-99`).
    pub(super) fn is_pure_distinct_refinement(&self, ty: &TypeExpr) -> Option<String> {
        let mut cur = ty.clone();
        for _ in 0..16 {
            let TypeExpr::Named { name, args, .. } = cur else {
                return None;
            };
            let alias = self.defs.type_aliases.get(&name)?;
            if alias.is_distinct {
                return alias.predicate.as_ref().map(|_| alias.name.clone());
            }
            if alias.predicate.is_some() {
                // Transparent refinement alias on top of a distinct/base type: must still check!
                return None;
            }
            cur = instantiate_alias_base(alias, &args);
        }
        None
    }

    /// Returns `true` iff `name` refers to a `@distinct` type alias.
    pub(super) fn is_distinct_type_name(&self, name: &str) -> bool {
        self.defs.type_aliases.get(name).is_some_and(|ta| ta.is_distinct)
    }

    /// Enforces `@verify.gate_only_raw` (`E0764`): calling `.raw()` on a `@distinct` type
    /// annotated with `@verify.gate_only_raw` is forbidden outside `@verify.gate` functions
    /// (exempting `@test`/`@bench` harnesses and 0-byte erased `ghost` specs).
    pub(super) fn check_distinct_raw_gate_policy(
        &mut self,
        ta: &TypeAliasDecl,
        recv_ty: &TypeExpr,
        cur_fn: &FnDecl,
        span: Span,
    ) {
        if !ta.attrs.iter().any(|a| a.name == "verify.gate_only_raw") {
            return;
        }
        let allowed = cur_fn.attrs.iter().any(|a| a.name == "verify.gate")
            || cur_fn.is_test
            || cur_fn.attrs.iter().any(|a| a.name == "test" || a.name == "bench")
            || cur_fn.is_ghost
            || self.fn_state.in_ghost;
        if allowed {
            return;
        }
        let fn_name = self
            .fn_state
            .cur_fn_name
            .as_deref()
            .unwrap_or(&cur_fn.name);
        let recv_disp = recv_ty.display_name();
        let pretty_ty = crate::verify_gate::short_type_stem(&recv_disp);
        self.acc.diagnostics.push(Diagnostic {
            code: "E0764".into(),
            message: format!(
                "`.raw()` on `@verify.gate_only_raw` type `{}` is forbidden outside `@verify.gate` functions (called in `{}`)",
                pretty_ty,
                crate::verify_gate::pretty_fn_name(fn_name)
            ),
            span,
            notes: vec![format!(
                "unwrap `{}` via `.raw()` only inside a `@verify.gate` function that validates/sanitizes it before returning a checkable outcome",
                pretty_ty
            )],
            counterexample: BTreeMap::new(), counterexample_kind: None,
        });
    }

    /// DEF-102 (`D-71`): Reject bare `@distinct` nominal types used directly as sequence indices
    /// on built-in `List[T]` / `[T; N]` / `Bytes` / `BytesSlice` / `Span` / `MutSpan` / `Text`
    /// (`E0205`), while allowing user `trait Index[K]` / `IndexMut[K]` impls (e.g. `TypedList[K, V]`).
    pub(super) fn check_builtin_sequence_index_not_distinct(
        &mut self,
        target: &Expr,
        raw_tty: &TypeExpr,
        tty: &TypeExpr,
        index: &Expr,
        var_types: &BTreeMap<String, TypeExpr>,
    ) {
        let is_builtin_seq = matches!(&target.kind, ExprKind::ByteStr(_))
            || matches!(tty, TypeExpr::Array { .. })
            || matches!(
                tty,
                TypeExpr::Named { name, .. }
                    if matches!(
                        strip_pkg_prefix(name.as_str()),
                        "List" | "Bytes" | "BytesSlice" | "Span" | "MutSpan" | "Text"
                    )
            );
        if !is_builtin_seq {
            return;
        }
        let elem_hint = match tty {
            TypeExpr::Named { name, args, .. } if strip_pkg_prefix(name.as_str()) == "List" => {
                args.first().map(|a| a.display_name()).unwrap_or_else(|| "T".into())
            }
            TypeExpr::Array { elem, .. } => elem.display_name(),
            TypeExpr::Named { name, .. }
                if matches!(strip_pkg_prefix(name.as_str()), "Bytes" | "BytesSlice") =>
            {
                "UInt8".into()
            }
            TypeExpr::Named { name, args, .. }
                if matches!(strip_pkg_prefix(name.as_str()), "Span" | "MutSpan") =>
            {
                args.first().map(|a| a.display_name()).unwrap_or_else(|| "UInt8".into())
            }
            _ => "T".into(),
        };
        let check_one = |this: &mut Self, idx_expr: &Expr| {
            let raw_idx_ty = this.infer_expr_type(idx_expr, var_types);
            if let Some((ta, _)) = this.distinct_type_info(&raw_idx_ty) {
                let dname = strip_pkg_prefix(&ta.name);
                this.acc.diagnostics.push(Diagnostic {
                    code: "E0205".into(),
                    message: format!(
                        "cannot index `{}` with nominal distinct type `{}`; use `.raw()` or `TypedList[{}, {}]`",
                        raw_tty.display_name(),
                        dname,
                        dname,
                        elem_hint
                    ),
                    span: idx_expr.span,
                    notes: vec![format!(
                        "call `.raw()` on `{}` to explicitly extract its underlying integer index, or store values in `TypedList[{}, {}]`",
                        dname, dname, elem_hint
                    )],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
        };
        if let ExprKind::Range { start, end } = &index.kind {
            check_one(self, start);
            check_one(self, end);
        } else {
            check_one(self, index);
        }
    }

    /// Resolves `Type.from(x)` / `Type.new(x)` or `Type[T].from(x)` / `Type[T].new(x)` when `Type`
    /// is a `@distinct` type (and no explicit user associated method overrides it).
    pub(super) fn resolve_distinct_ctor_target(
        &self,
        target: &Expr,
        field: &str,
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> Option<(TypeAliasDecl, TypeExpr, TypeExpr)> {
        if field != "from" && field != "new" {
            return None;
        }
        let (tname, targs): (&str, Vec<TypeExpr>) = match &target.kind {
            ExprKind::Ident(n) if !var_types.contains_key(n) => (n.as_str(), Vec::new()),
            ExprKind::GenericInst { expr: inner, type_args } => match &inner.kind {
                ExprKind::Ident(n) if !var_types.contains_key(n) => (n.as_str(), type_args.clone()),
                _ => return None,
            },
            _ => return None,
        };
        let ta = self.defs.type_aliases.get(tname)?;
        if !ta.is_distinct {
            return None;
        }
        if !self.resolve_assoc_method_candidates(tname, field).is_empty() {
            return None;
        }
        let distinct_ty = if targs.is_empty() {
            named_ty(tname)
        } else {
            generic_ty(tname, targs.clone())
        };
        let base_ty = instantiate_alias_base(ta, &targs);
        Some((ta.clone(), distinct_ty, base_ty))
    }

    /// Validates nominal `type` vs transparent `alias` declaration rules:
    /// - Rejects retired `@distinct` with fail-closed `E0452`;
    /// - Checks `@derive(...)` allow-list & L0/L1 closure proofs for `@derive(Add)` / `@derive(Sub)` when a `where` refinement is present.
    pub(super) fn check_distinct_type_alias_decl(&mut self, ta: &TypeAliasDecl) {
        if let Some(da) = ta.attrs.iter().find(|a| a.name == "distinct") {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0452".into(),
                message: format!(
                    "`@distinct` on `{}` has been retired (`D-54`): `type` declarations are nominal distinct by default; remove `@distinct` or use `alias` for a transparent alias",
                    ta.name
                ),
                span: da.span,
                notes: vec![format!(
                    "write `type {} = ...` for a nominal distinct type or `alias {} = ...` for a transparent alias",
                    ta.name, ta.name
                )],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }
        if !ta.is_distinct {
            if let Some(na) = ta.attrs.iter().find(|a| a.name == "layout.niche") {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0806".into(),
                    message: format!(
                        "`@layout.niche(...)` is not allowed on transparent `alias {}`; declare a nominal `type {} = ... where ...` instead",
                        ta.name, ta.name
                    ),
                    span: na.span,
                    notes: vec![
                        "only nominal `type` declarations with a `where` invariant (or `@ffi.repr` unit enums) have an ABI-stable niche".into(),
                    ],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
            return;
        }
        let repr_base = self.resolve_repr_type(&ta.base);
        let repr_scalar = match &repr_base {
            TypeExpr::Named { name, .. } => self.target_scalar_kind(name),
            _ => None,
        };
        self.check_distinct_niche_attr(ta, repr_scalar);
        let derives = ta.distinct_derives();
        for d in &derives {
            if !DISTINCT_ALLOWED_DERIVES.contains(&d.as_str()) {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0506".into(),
                    message: format!(
                        "unsupported `@derive({})` on nominal `type {}`",
                        d, ta.name
                    ),
                    span: ta.span,
                    notes: vec![
                        "supported nominal `type` derives are `Eq`, `Ord`, `Hash`, `Display`, `Json`, `Add`, `Sub` (D-54)".into(),
                    ],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
                continue;
            }
            if d == "Add" || d == "Sub" {
                let Some(sk) = repr_scalar else {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0506".into(),
                        message: format!(
                            "`@derive({})` on nominal `type {}` requires a numeric scalar base type, found `{}`",
                            d,
                            ta.name,
                            ta.base.display_name()
                        ),
                        span: ta.span,
                        notes: vec!["remove `@derive(Add/Sub)` or implement a custom method in `impl`".into()],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                    continue;
                };
                if let Some(pred) = &ta.predicate {
                    let binop = if d == "Add" { BinOp::Add } else { BinOp::Sub };
                    self.verify_distinct_arith_closure(ta, d, binop, sk, pred);
                }
            }
        }
    }

    /// Validates `@layout.niche(val)` on a nominal `type T = BaseInt where P(self)` declaration:
    /// 1. Rejects target-dependent / pointer-width integer bases (`USize`, `ISize`, `CSize`, `CLong`, `CULong`) with `E0806`.
    /// 2. Requires a `where` refinement predicate (direct or inherited along nominal base chains) and a fixed-width integer scalar base.
    /// 3. Checks that `val` is a constant integer fitting `BaseInt`'s machine range (and matching suffix if present).
    /// 4. Mechanically proves `¬P(val)` via L0Fast / L1 Z3 (`QF_BV` for bitwise predicates), failing closed (`E0412`) if SAT or Unknown.
    fn check_distinct_niche_attr(&mut self, ta: &TypeAliasDecl, repr_scalar: Option<ScalarKind>) {
        let Some(raw) = taut_syntax::layout::extract_niche_attr_raw(&ta.attrs) else {
            return;
        };
        let (_, attr_span) = match raw {
            Ok(v) => v,
            Err((msg, sp)) => {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0806".into(),
                    message: format!("invalid `@layout.niche` on `{}`: {}", ta.name, msg),
                    span: sp,
                    notes: vec![],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
                return;
            }
        };
        if self.defs.layout.has_target_dependent_niche_int(&ta.base) {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0806".into(),
                message: format!(
                    "`@layout.niche(...)` on `type {}` cannot use target-dependent integer type `{}`; use an explicit fixed-width integer (`Int8`..`Int64`, `UInt8`..`UInt64`)",
                    ta.name,
                    ta.base.display_name()
                ),
                span: attr_span,
                notes: vec![
                    "pointer-width / target-dependent integers (`USize`, `ISize`, `CSize`, `CLong`, `CULong`) vary across 32-bit vs 64-bit targets".into(),
                ],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
            return;
        }
        let Some(sk) = repr_scalar.filter(|k| k.is_int()) else {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0806".into(),
                message: format!(
                    "`@layout.niche(...)` on `type {}` requires a fixed-width integer scalar base type, found `{}`",
                    ta.name,
                    ta.base.display_name()
                ),
                span: attr_span,
                notes: vec![
                    "use a fixed-width integer base (`Int8`..`Int64`/`Int`, `UInt8`..`UInt64`) with a `where` clause".into(),
                ],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
            return;
        };
        let pred_opt = self
            .resolve_alias_predicate(&named_ty(&ta.name))
            .or_else(|| ta.predicate.clone());
        let Some(pred) = pred_opt else {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0806".into(),
                message: format!(
                    "`@layout.niche(...)` on `type {}` requires a `where` refinement predicate proving the niche sentinel is invalid",
                    ta.name
                ),
                span: attr_span,
                notes: vec![format!(
                    "an unrefined `{}` permits all bit patterns; add a `where` clause excluding the niche sentinel",
                    ta.base.display_name()
                )],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
            return;
        };
        let (spec, _) = match taut_syntax::layout::parse_niche_spec_for_scalar(&ta.attrs, sk) {
            Some(Ok(v)) => v,
            Some(Err((msg, sp))) => {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0806".into(),
                    message: format!("invalid `@layout.niche` on `{}`: {}", ta.name, msg),
                    span: sp,
                    notes: vec![],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
                return;
            }
            None => return,
        };

        let i128_to_expr = |v: i128, span: Span| -> Expr {
            if v >= i64::MIN as i128 && v <= i64::MAX as i128 {
                Expr {
                    kind: ExprKind::Int(v as i64),
                    span,
                    id: Default::default(),
                }
            } else {
                let hi = (v / 2) as i64;
                let rem = (v - 2 * i128::from(hi)) as i64;
                let two_hi = Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Add,
                        left: Box::new(Expr {
                            kind: ExprKind::Int(hi),
                            span,
                            id: Default::default(),
                        }),
                        right: Box::new(Expr {
                            kind: ExprKind::Int(hi),
                            span,
                            id: Default::default(),
                        }),
                    },
                    span,
                    id: Default::default(),
                };
                Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Add,
                        left: Box::new(two_hi),
                        right: Box::new(Expr {
                            kind: ExprKind::Int(rem),
                            span,
                            id: Default::default(),
                        }),
                    },
                    span,
                    id: Default::default(),
                }
            }
        };

        // 1. L0 fast disjointness proof: evaluate `pred[self := val]` and require `Disproved`.
        let mut l0 = L0Env {
            pure_fns: self.defs.pure_fns.clone(),
            pure_fn_overloads: self.defs.pure_fn_overloads.clone(),
            type_aliases: self.defs.type_aliases.clone(),
            overridden_distinct_ctors: self.defs.overridden_distinct_ctors.clone(),
            ..Default::default()
        };
        for (cname, (cdecl, iv, _)) in self.defs.consts.iter() {
            if !cdecl.is_mutable_static()
                && let Some(n) = iv
            {
                let c_is_u64 = self.repr_scalar_kind_of_ty(&cdecl.ty) == Some(ScalarKind::U64);
                let cv = if c_is_u64 {
                    i128::from(*n as u64)
                } else {
                    i128::from(*n)
                };
                l0.set_int(cname.clone(), AbsInt::exact(cv));
                if c_is_u64 {
                    l0.int_kinds.insert(cname.clone(), ScalarKind::U64);
                }
            }
        }
        l0.set_int("self", AbsInt::exact(spec.value_i128));
        l0.int_kinds.insert("self".into(), sk);
        match l0.check_predicate(&pred, Some("self")) {
            L0Result::Disproved(_) => {
                self.acc.hir.niche_types.insert(ta.name.clone(), spec);
                self.push_proof_for_fn(
                    ta.name.clone(),
                    ObligationKind::Safety,
                    ObligationCategory::OtherSafety,
                    ProofTier::L0Fast,
                    attr_span,
                    format!(
                        "`@layout.niche({})` disjoint from `{}` `where` invariant",
                        spec.value_i128, ta.name
                    ),
                );
                return;
            }
            L0Result::Proved => {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0412".into(),
                    message: format!(
                        "invalid `@layout.niche({})` on `{}`: niche value satisfies the `where` invariant (must be provably disjoint)",
                        spec.value_i128, ta.name
                    ),
                    span: attr_span,
                    notes: vec![
                        "choose a sentinel value that violates the `where` clause for every valid value of this type".into(),
                    ],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
                return;
            }
            L0Result::Unknown => {}
        }

        // 2. L1 Z3 / QF_BV disjointness proof: prove `(self == val) => !pred(self)` (i.e. `pred(val)` is UNSAT).
        let sp = ta.span;
        let var_s = "__niche_self".to_string();
        let pred_sub = subst_expr_for_self(
            &pred,
            &Expr {
                kind: ExprKind::Ident(var_s.clone()),
                span: sp,
                id: Default::default(),
            },
        );
        let neg_pred = Expr {
            kind: ExprKind::Unary {
                op: UnOp::Not,
                expr: Box::new(pred_sub),
            },
            span: sp,
            id: Default::default(),
        };
        let eq_prem = Expr {
            kind: ExprKind::Binary {
                op: BinOp::Eq,
                left: Box::new(Expr {
                    kind: ExprKind::Ident(var_s.clone()),
                    span: attr_span,
                    id: Default::default(),
                }),
                right: Box::new(i128_to_expr(spec.value_i128, attr_span)),
            },
            span: attr_span,
            id: Default::default(),
        };

        let mut q = self.new_smt_query();
        q.declare_int(var_s.clone());
        if sk == ScalarKind::U64 {
            q.mark_uint64_var(&var_s);
        }
        let mut pred_refs = BTreeSet::new();
        collect_expr_var_refs(&pred, &BTreeMap::new(), &mut pred_refs);
        for cname in pred_refs {
            if cname == "self" {
                continue;
            }
            if let Some((cdecl, Some(iv), _)) = self.defs.consts.get(&cname)
                && !cdecl.is_mutable_static()
            {
                let c_is_u64 = self.repr_scalar_kind_of_ty(&cdecl.ty) == Some(ScalarKind::U64);
                let cv = if c_is_u64 {
                    i128::from(*iv as u64)
                } else {
                    i128::from(*iv)
                };
                q.declare_int(cname.clone());
                if c_is_u64 {
                    q.mark_uint64_var(&cname);
                }
                let c_eq = Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Eq,
                        left: Box::new(Expr {
                            kind: ExprKind::Ident(cname),
                            span: cdecl.span,
                            id: Default::default(),
                        }),
                        right: Box::new(i128_to_expr(cv, cdecl.span)),
                    },
                    span: cdecl.span,
                    id: Default::default(),
                };
                let _ = q.add_premise_expr(&c_eq, &BTreeMap::new());
            }
        }
        let outcome = if let Err(err) = q.add_premise_expr(&eq_prem, &BTreeMap::new()) {
            SmtOutcome::Unknown(err)
        } else if let Err(err) = q.set_goal_expr(&neg_pred, &BTreeMap::new()) {
            SmtOutcome::Unknown(err)
        } else {
            q.solve()
        };
        match outcome {
            SmtOutcome::Proved => {
                self.acc.hir.niche_types.insert(ta.name.clone(), spec);
                self.push_proof_for_fn(
                    ta.name.clone(),
                    ObligationKind::Safety,
                    ObligationCategory::OtherSafety,
                    ProofTier::L1Smt,
                    attr_span,
                    format!(
                        "`@layout.niche({})` disjoint from `{}` `where` invariant",
                        spec.value_i128, ta.name
                    ),
                );
            }
            SmtOutcome::Counterexample(model) => {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0412".into(),
                    message: format!(
                        "invalid `@layout.niche({})` on `{}`: niche value satisfies the `where` invariant (must be provably disjoint)",
                        spec.value_i128, ta.name
                    ),
                    span: attr_span,
                    notes: vec![
                        "choose a sentinel value that violates the `where` clause for every valid value of this type".into(),
                    ],
                    counterexample: model, counterexample_kind: None,
                });
            }
            SmtOutcome::Unknown(reason) => {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0412".into(),
                    message: format!(
                        "failed to prove `@layout.niche({})` is disjoint from `{}` `where` invariant",
                        spec.value_i128, ta.name
                    ),
                    span: attr_span,
                    notes: vec![format!("solver returned Unknown (fail-closed): {}", reason)],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
        }
    }

    /// Proves `forall a b. P(a) && P(b) => P(a op b)` via L0 fast path then L1 Z3 for
    /// `@distinct @derive(Add|Sub)` types carrying a `where` predicate (`D-54`).
    fn verify_distinct_arith_closure(
        &mut self,
        ta: &TypeAliasDecl,
        derive_name: &str,
        op: BinOp,
        sk: ScalarKind,
        pred: &Expr,
    ) {
        let sp = ta.span;
        let var_a = "__d_a".to_string();
        let var_b = "__d_b".to_string();
        let pa = subst_expr_for_self(
            pred,
            &Expr {
                kind: ExprKind::Ident(var_a.clone()),
                span: sp,
                id: Default::default(),
            },
        );
        let pb = subst_expr_for_self(
            pred,
            &Expr {
                kind: ExprKind::Ident(var_b.clone()),
                span: sp,
                id: Default::default(),
            },
        );
        let sum_expr = Expr {
            kind: ExprKind::Binary {
                op,
                left: Box::new(Expr {
                    kind: ExprKind::Ident(var_a.clone()),
                    span: sp,
                    id: Default::default(),
                }),
                right: Box::new(Expr {
                    kind: ExprKind::Ident(var_b.clone()),
                    span: sp,
                    id: Default::default(),
                }),
            },
            span: sp,
            id: Default::default(),
        };
        let p_res = subst_expr_for_self(pred, &sum_expr);

        // 1. L0 fast path (interval + congruence arithmetic handles e.g. `self >= 0 && self % 8 == 0` under Add!)
        if sk.is_int() {
            let mut l0 = L0Env::default();
            if let (Some(lo), Some(hi)) = (sk.min_i128(), sk.max_i128()) {
                let bounds = AbsInt {
                    interval: Interval { min: lo, max: hi },
                    cong: crate::l0::Congruence::TOP,
                    non_zero: false,
                };
                l0.set_int(var_a.clone(), bounds);
                l0.set_int(var_b.clone(), bounds);
            }
            l0.assume_expr(&pa, None);
            l0.assume_expr(&pb, None);
            if matches!(l0.check_predicate(&p_res, None), L0Result::Proved) {
                self.push_proof_for_fn(
                    ta.name.clone(),
                    ObligationKind::FunctionalContract,
                    ObligationCategory::Invariant,
                    ProofTier::L0Fast,
                    sp,
                    format!(
                        "@derive({}) refinement closure on `type {}`",
                        derive_name, ta.name
                    ),
                );
                return;
            }
        }

        // 2. L1 Z3 universal closure proof: `P(a) && P(b) && !P(a op b)` must be UNSAT.
        let mut q = self.new_smt_query();
        if sk.is_float() {
            q.declare_real(var_a.clone());
            q.declare_real(var_b.clone());
        } else {
            q.declare_int(var_a.clone());
            q.declare_int(var_b.clone());
        }
        let _ = q.add_premise_expr(&pa, &BTreeMap::new());
        let _ = q.add_premise_expr(&pb, &BTreeMap::new());
        let outcome = if let Err(err) = q.set_goal_expr(&p_res, &BTreeMap::new()) {
            SmtOutcome::Unknown(err)
        } else {
            q.solve()
        };
        match outcome {
            SmtOutcome::Proved => {
                self.push_proof_for_fn(
                    ta.name.clone(),
                    ObligationKind::FunctionalContract,
                    ObligationCategory::Invariant,
                    ProofTier::L1Smt,
                    sp,
                    format!(
                        "@derive({}) refinement closure on `type {}`",
                        derive_name, ta.name
                    ),
                );
            }
            SmtOutcome::Counterexample(model) => {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0412".into(),
                    message: format!(
                        "`@derive({})` on nominal `type {}` violates refinement closure: `where` predicate is not closed under `{}`",
                        derive_name,
                        ta.name,
                        if op == BinOp::Add { "+" } else { "-" }
                    ),
                    span: sp,
                    notes: vec![format!(
                        "if `a` and `b` satisfy `{}`'s `where` clause, `a {} b` is not guaranteed to satisfy it",
                        ta.name,
                        if op == BinOp::Add { "+" } else { "-" }
                    )],
                    counterexample: model, counterexample_kind: None,
                });
            }
            SmtOutcome::Unknown(reason) => {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0412".into(),
                    message: format!(
                        "`@derive({})` on nominal `type {}` could not prove refinement closure",
                        derive_name, ta.name
                    ),
                    span: sp,
                    notes: vec![reason],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
        }
    }

    /// Checks `DistinctType.from(arg)` / `DistinctType.new(arg)` construction, enforcing
    /// exact `Base` type compatibility and static L0/L1 verification of `where` refinements.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_distinct_ctor_call(
        &mut self,
        ta: &TypeAliasDecl,
        distinct_ty: &TypeExpr,
        base_ty: &TypeExpr,
        field: &str,
        args: &[CallArg],
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        var_types: &BTreeMap<String, TypeExpr>,
        span: Span,
    ) {
        if args.len() != 1 {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0202".into(),
                message: format!(
                    "`{}.{}` expects 1 argument, found {}",
                    distinct_ty.display_name(),
                    field,
                    args.len()
                ),
                span,
                notes: vec![],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
            return;
        }
        let arg_expr = &args[0].value;
        let arg_ty = self.infer_expr_type_expected(arg_expr, Some(base_ty), var_types);
        if !self.types_compatible(base_ty, &arg_ty) {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0205".into(),
                message: format!(
                    "`{}.{}` expects `{}`, found `{}`",
                    distinct_ty.display_name(),
                    field,
                    base_ty.display_name(),
                    arg_ty.display_name()
                ),
                span: arg_expr.span,
                notes: vec![],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
            return;
        }
        if let Some(pred) = &ta.predicate {
            // DEF-97: Replace embedded call expressions (`T.from(callee(...))`) with their
            // ANF proof return symbols (`__call_ret_N`) so callee `ensures` premises prove `where`!
            let resolved_arg = self.replace_call_ret_syms(arg_expr);
            let obligation_expr = subst_expr_for_self(pred, &resolved_arg);
            let mut l0_ok = matches!(env.check_predicate(&obligation_expr, None), L0Result::Proved);
            if !l0_ok
                && let Some(sk) = self.repr_scalar_kind_of_ty(base_ty)
                && sk.is_float()
                && let Some((lo, hi)) = env.eval_abs_float_with_prec(&resolved_arg, None, Some(sk))
                && let Some(true) = check_float_interval_l0(pred, lo, hi)
            {
                l0_ok = true;
            }
            if l0_ok {
                self.push_proof(
                    ObligationKind::FunctionalContract,
                    ObligationCategory::Precondition,
                    ProofTier::L0Fast,
                    span,
                    format!(
                        "`{}.{}(...)` satisfies `where` refinement",
                        distinct_ty.display_name(),
                        field
                    ),
                );
                return;
            }
            let mut q = self.new_smt_query();
            self.declare_query_vars(&mut q, smt_int_vars);
            if let ExprKind::Ident(sym) = &resolved_arg.kind
                && !smt_int_vars.contains(sym)
                && !self.fn_state.cur_adt_vars.contains_key(sym)
                && !self.fn_state.cur_bool_vars.contains(sym)
                && !self.fn_state.cur_float_sorts.contains_key(sym)
            {
                q.declare_int(sym.clone());
            }
            for (prem, psub) in smt_premises {
                let _ = q.add_premise_expr(prem, psub);
            }
            let outcome = if let Err(err) = q.set_goal_expr(&obligation_expr, &BTreeMap::new()) {
                SmtOutcome::Unknown(err)
            } else {
                q.solve()
            };
            match outcome {
                SmtOutcome::Proved => {
                    self.push_proof(
                        ObligationKind::FunctionalContract,
                        ObligationCategory::Precondition,
                        ProofTier::L1Smt,
                        span,
                        format!(
                            "`{}.{}(...)` satisfies `where` refinement",
                            distinct_ty.display_name(),
                            field
                        ),
                    );
                }
                SmtOutcome::Counterexample(model) => {
                    let mut diag = Diagnostic {
                        code: "E0412".into(),
                        message: format!(
                            "refinement violation in `{}.{}(...)`: argument does not satisfy `{}`'s `where` clause",
                            distinct_ty.display_name(),
                            field,
                            ta.name
                        ),
                        span,
                        notes: vec![],
                        counterexample: model, counterexample_kind: None,
                    };
                    self.annotate_counterexample_diag(&mut diag, &[&args[0].value, &obligation_expr]);
                    self.acc.diagnostics.push(diag);
                }
                SmtOutcome::Unknown(reason) => {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0412".into(),
                        message: format!(
                            "unproved refinement in `{}.{}(...)`: could not prove `{}`'s `where` clause",
                            distinct_ty.display_name(),
                            field,
                            ta.name
                        ),
                        span,
                        notes: vec![reason],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
            }
        }
    }

    /// Validates `const X T = T.from(v)` top-level constant expressions for `@distinct` refinement soundness.
    pub(super) fn check_distinct_const_value(&mut self, expr: &Expr) {
        if let ExprKind::Call { callee, args } = &expr.kind
            && let ExprKind::Field { target, field } = &callee.kind
        {
            let empty_vt = BTreeMap::new();
            if let Some((ta, distinct_ty, base_ty)) =
                self.resolve_distinct_ctor_target(target, field, &empty_vt)
            {
                let env = L0Env::default();
                let smt_vars = BTreeSet::new();
                let smt_prems = Vec::new();
                self.check_distinct_ctor_call(
                    &ta,
                    &distinct_ty,
                    &base_ty,
                    field,
                    args,
                    &env,
                    &smt_vars,
                    &smt_prems,
                    &empty_vt,
                    expr.span,
                );
            }
        }
    }

    /// Returns `Some(result_ty)` for binary ops involving `@distinct` types.
    pub(super) fn infer_distinct_binary_type(
        &self,
        op: &BinOp,
        lt: &TypeExpr,
        rt: &TypeExpr,
    ) -> Option<TypeExpr> {
        let l_is = self.distinct_type_info(lt).is_some();
        let r_is = self.distinct_type_info(rt).is_some();
        if !l_is && !r_is {
            return None;
        }
        match op {
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                Some(named_ty("Bool"))
            }
            _ => {
                if l_is {
                    Some(lt.clone())
                } else {
                    Some(rt.clone())
                }
            }
        }
    }

    /// Enforces `D-54` operator isolation & explicit `@derive(...)` checks for binary expressions
    /// where at least one operand is a `@distinct` type. Returns `true` if handled.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_distinct_binary_op(
        &mut self,
        op: BinOp,
        left: &Expr,
        right: &Expr,
        raw_lt: &TypeExpr,
        lt: &TypeExpr,
        rt: &TypeExpr,
        has_user_op_method: bool,
        cur_fn: &FnDecl,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        expr: &Expr,
    ) -> bool {
        let l_dist = self.distinct_type_info(lt);
        let r_dist = self.distinct_type_info(rt);
        if l_dist.is_none() && r_dist.is_none() {
            return false;
        }
        if has_user_op_method {
            return false;
        }
        let op_sym = match op {
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Mod => "%",
            BinOp::Eq => "==",
            BinOp::Ne => "!=",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
            BinOp::BitAnd => "&",
            BinOp::BitOr => "|",
            BinOp::BitXor => "^",
            BinOp::Shl => "<<",
            BinOp::Shr => ">>",
            BinOp::Concat => "++",
            BinOp::MatMul => "@",
            BinOp::And => "&&",
            BinOp::Or => "||",
            BinOp::Implies => "==>",
        };
        if !self.types_compatible(lt, rt) {
            self.acc.diagnostics.push(Diagnostic {
                code: "E0205".into(),
                message: format!(
                    "cannot apply `{}` to distinct types `{}` and `{}`",
                    op_sym,
                    lt.display_name(),
                    rt.display_name()
                ),
                span: expr.span,
                notes: vec![
                    "nominal `type` declarations never implicitly mix with their base type or other distinct types; convert explicitly via `.raw()` or `Type.from(...)` (or use `alias` for a transparent alias)".into(),
                ],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
            return true;
        }
        let Some((ta, _base_ty)) = l_dist.or(r_dist) else {
            return true;
        };
        let required_derive = match op {
            BinOp::Eq | BinOp::Ne => Some("Eq"),
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => Some("Ord"),
            BinOp::Add => Some("Add"),
            BinOp::Sub => Some("Sub"),
            _ => None,
        };
        let allowed = match required_derive {
            Some(d) => ta.has_distinct_derive(d) || self.type_implements(lt, d),
            None => false,
        };
        if !allowed {
            let hint = match required_derive {
                Some(d) => format!("add `@derive({})` to `type {}` or extract `.raw()`", d, ta.name),
                None => format!(
                    "nominal `type {}` has 0 implicit operators; extract `.raw()` or implement a method in `impl {}`",
                    ta.name, ta.name
                ),
            };
            self.acc.diagnostics.push(Diagnostic {
                code: "E0205".into(),
                message: format!(
                    "operator `{}` is not enabled on nominal `type {}`",
                    op_sym,
                    lt.display_name()
                ),
                span: expr.span,
                notes: vec![hint],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
            return true;
        }
        if matches!(op, BinOp::Eq | BinOp::Ne)
            && let Some(eq_m) = self.resolve_op_method(raw_lt, "eq")
        {
            self.record_hir_op_call(expr, raw_lt.clone(), "eq", &eq_m, eq_m.span);
        }
        // For derived `Add`/`Sub` on integer-backed `@distinct` types, run full overflow checking!
        if matches!(op, BinOp::Add | BinOp::Sub)
            && let Some(sk) = self.repr_scalar_kind_of_ty(lt)
            && sk.is_int()
        {
            let ty_dep = self.type_depends_on_active_tparam(raw_lt)
                || self.type_depends_on_active_tparam(rt);
            if prove_binop_no_overflow(op, left, right, Some(sk), env) {
                self.record_proved_no_overflow(expr.id, ty_dep);
            } else {
                self.check_strict_binop_overflow(
                    expr.id,
                    op,
                    left,
                    right,
                    Some(sk),
                    ty_dep,
                    cur_fn,
                    env,
                    smt_int_vars,
                    smt_premises,
                    expr.span,
                );
            }
        }
        true
    }

    /// Rejects unary `-`, `~`, `!` on `@distinct` types unless explicitly implemented.
    pub(super) fn check_distinct_unary_op(
        &mut self,
        op: UnOp,
        inner: &Expr,
        var_types: &BTreeMap<String, TypeExpr>,
        span: Span,
    ) {
        let ity = self.infer_expr_type(inner, var_types);
        if let Some((ta, _)) = self.distinct_type_info(&ity) {
            if matches!(op, UnOp::Neg) && self.resolve_op_method(&ity, "neg").is_some() {
                return;
            }
            let sym = match op {
                UnOp::Neg => "-",
                UnOp::BitNot => "~",
                UnOp::Not => "!",
            };
            self.acc.diagnostics.push(Diagnostic {
                code: "E0205".into(),
                message: format!(
                    "unary operator `{}` is not enabled on nominal `type {}`",
                    sym,
                    ity.display_name()
                ),
                span,
                notes: vec![format!("extract `.raw()` first or define an explicit method on `{}`", ta.name)],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }
    }

    /// Propagates L0 & SMT equality + `where` refinement facts when binding `let name = expr`
    /// for resolved intrinsic nominal-type constructors (`T.from(x)` / `T.new(x)`) and extractions (`u.raw()`).
    pub(super) fn bind_distinct_let_facts(
        &self,
        name: &str,
        value: &Expr,
        effective_ty: &TypeExpr,
        resolved_distinct_ctor: Option<&TypeAliasDecl>,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    ) {
        if self.is_repr_int_ty(effective_ty) && self.distinct_type_info(effective_ty).is_some() {
            smt_int_vars.insert(name.to_string());
        }
        // Propagate `: N` bitfield bindings (`let pte = Sv39Pte { ... }` / `Sv39Pte.from_raw(...)`)
        // into `smt_int_vars` and `smt_premises` so `pte.raw()` encodes in exact `QF_BV` (`DEF-66`).
        if let TypeExpr::Named { name: bf_name, .. } = self.resolve_base_type(effective_ty)
            && self.defs.bitfields.contains_key(&bf_name)
        {
            smt_int_vars.insert(name.to_string());
            let is_bf_rhs = match &value.kind {
                ExprKind::RecordLit { name: rn, .. } => self.defs.bitfields.contains_key(rn),
                ExprKind::Ident(_) => true,
                ExprKind::Call { callee, args } => matches!(
                    &callee.kind,
                    ExprKind::Field { target, field }
                        if field == "from_raw"
                            && args.len() == 1
                            && matches!(&target.kind, ExprKind::Ident(tn) if self.defs.bitfields.contains_key(tn))
                ),
                _ => false,
            };
            if is_bf_rhs && self.expr_smt_encodable(value) {
                smt_premises.push((
                    Self::make_bind_eq(name.to_string(), value.clone(), value.span),
                    BTreeMap::new(),
                ));
            }
        }
        // Propagate `u.raw()` -> `name == u` (preserving `u`'s `where` refinement and bitfield packing in L0 & SMT!)
        if let ExprKind::Call { callee, args } = &value.kind
            && let ExprKind::Field { target, field } = &callee.kind
        {
            if field == "raw" && args.is_empty() {
                if let Some(src_path) = expr_simple_path(target) {
                    let src_abs = env.get_int(&src_path);
                    env.set_int(name.to_string(), src_abs);
                    env.diffs.insert((name.to_string(), src_path.clone()), 0);
                    env.diffs.insert((src_path.clone(), name.to_string()), 0);
                    env.add_linear_var_eq(name, &src_path);
                    smt_int_vars.insert(name.to_string());
                    smt_premises.push((
                        Self::make_bind_eq(
                            name.to_string(),
                            Expr {
                                kind: ExprKind::Ident(src_path),
                                span: value.span,
                                id: Default::default(),
                            },
                            value.span,
                        ),
                        BTreeMap::new(),
                    ));
                } else if self.expr_smt_encodable(target) {
                    smt_int_vars.insert(name.to_string());
                    smt_premises.push((
                        Self::make_bind_eq(name.to_string(), target.as_ref().clone(), value.span),
                        BTreeMap::new(),
                    ));
                }
            } else if field == "tag" && args.is_empty() && self.expr_smt_encodable(target) {
                if let Some(src_path) = expr_simple_path(target) {
                    let src_abs = env.get_int(&src_path);
                    env.set_int(name.to_string(), src_abs);
                    env.diffs.insert((name.to_string(), src_path.clone()), 0);
                    env.diffs.insert((src_path.clone(), name.to_string()), 0);
                    env.add_linear_var_eq(name, &src_path);
                }
                smt_int_vars.insert(name.to_string());
                smt_premises.push((
                    Self::make_bind_eq(name.to_string(), value.clone(), value.span),
                    BTreeMap::new(),
                ));
            } else if let Some(ta) = resolved_distinct_ctor
                && args.len() == 1
            {
                let resolved_arg = self.replace_call_ret_syms(&args[0].value);
                let arg_abs = env.eval_abs_int(&resolved_arg, None);
                env.set_int(name.to_string(), arg_abs);
                if self.is_repr_int_ty(&ta.base) {
                    smt_int_vars.insert(name.to_string());
                    smt_premises.push((
                        Self::make_bind_eq(name.to_string(), resolved_arg, value.span),
                        BTreeMap::new(),
                    ));
                }
                if let Some(pred) = &ta.predicate {
                    let inst = subst_expr_for_self(
                        pred,
                        &Expr {
                            kind: ExprKind::Ident(name.to_string()),
                            span: value.span,
                            id: Default::default(),
                        },
                    );
                    env.assume_expr(&inst, None);
                    smt_premises.push((inst, BTreeMap::new()));
                }
            }
        }
    }

    /// Bounds checking helper for `b"..."` and `Span[T]` / `MutSpan[T]` indexing (`D-55`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_span_or_bytestr_index_bounds(
        &mut self,
        expr: &Expr,
        target: &Expr,
        index: &Expr,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        is_checkfree: bool,
    ) {
        if let ExprKind::ByteStr(bytes) = &target.kind {
            let len = bytes.len();
            let idx_abs = env.eval_abs_int(index, None);
            if idx_abs.interval.max < 0 || idx_abs.interval.min >= len as i128 {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0410".into(),
                    message: format!("byte string literal index out of bounds for length {}", len),
                    span: index.span,
                    notes: vec![format!(
                        "index interval [{}, {}] outside 0..{}",
                        idx_abs.interval.min, idx_abs.interval.max, len
                    )],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            } else if idx_abs.interval.min >= 0 && idx_abs.interval.max < len as i128 {
                self.record_proved_safe_index(expr.id);
                if let Some(op) = self.acc.hir.index_ops.get_mut(&expr.id)
                    && let IndexTargetKind::Span { proved_safe, .. } = &mut op.kind
                {
                    *proved_safe = true;
                }
                self.push_proof(
                    ObligationKind::Safety,
                    ObligationCategory::Bounds,
                    ProofTier::L0Fast,
                    index.span,
                    format!("byte string index in bounds 0..{} (elided)", len),
                );
            }
            return;
        }
        if let Some(lpath) = expr_simple_path(target) {
            let idx_abs = env.eval_abs_int(index, None);
            let len_key = format!("{}.len", lpath);
            let len_abs = env.get_int(&len_key);
            if idx_abs.interval.max < 0
                || (len_abs.interval.max < i64::MAX as i128 && idx_abs.interval.min >= len_abs.interval.max)
            {
                self.acc.diagnostics.push(Diagnostic {
                    code: "E0410".into(),
                    message: format!("span index `{}` out of bounds", lpath),
                    span: index.span,
                    notes: vec![format!(
                        "index interval [{}, {}] outside 0..[{}, {}]",
                        idx_abs.interval.min, idx_abs.interval.max, len_abs.interval.min, len_abs.interval.max
                    )],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            } else if idx_abs.interval.min >= 0 && idx_abs.interval.max < len_abs.interval.min {
                self.record_proved_safe_index(expr.id);
                if let Some(op) = self.acc.hir.index_ops.get_mut(&expr.id)
                    && let IndexTargetKind::Span { proved_safe, .. } = &mut op.kind
                {
                    *proved_safe = true;
                }
                self.push_proof(
                    ObligationKind::Safety,
                    ObligationCategory::Bounds,
                    ProofTier::L0Fast,
                    index.span,
                    format!(
                        "span index `{}[...]` proved in bounds `0 <= idx < {}.len` (bounds-check elided)",
                        lpath, lpath
                    ),
                );
            } else {
                let ob_text = format!(
                    "span index `{}[...]` proved in bounds `0 <= idx < {}.len` (bounds-check elided)",
                    lpath, lpath
                );
                match self.try_prove_list_index_l0_or_build_l1(
                    target,
                    index,
                    env,
                    smt_int_vars,
                    smt_premises,
                    !is_checkfree,
                ) {
                    Ok(Some(tier)) => {
                        self.record_proved_safe_index(expr.id);
                        if let Some(op) = self.acc.hir.index_ops.get_mut(&expr.id)
                            && let IndexTargetKind::Span { proved_safe, .. } = &mut op.kind
                        {
                            *proved_safe = true;
                        }
                        self.push_proof(
                            ObligationKind::Safety,
                            ObligationCategory::Bounds,
                            tier,
                            index.span,
                            ob_text,
                        );
                    }
                    Ok(None) => {}
                    Err((base_q, goal_smt, q_prems)) => {
                        let ob = Self::make_pending_l1_safe_index(
                            expr.id,
                            true,
                            None,
                            base_q,
                            goal_smt,
                            q_prems,
                            ob_text,
                            index.span,
                        );
                        self.queue_or_solve_l1_safety(ob);
                    }
                }
            }
        }
    }
}
