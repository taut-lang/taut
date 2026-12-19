//! Type & contract verification for `ExprKind::Cast` (`.as`, `.as!`, `.wrapping_as`)
//! and `ExprKind::TryCast` (`.as?`), including single-hop `From`/`TryFrom` and nominal `type` conversions.

use super::*;

impl CheckerCtx {
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_expr_cast(
        &mut self,
        expr: &Expr,
        inner: &Expr,
        ty: &TypeExpr,
        mode: &taut_syntax::CastMode,
        cur_fn: &FnDecl,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
        mutable_vars: &BTreeSet<String>,
        active_mutate: &Option<String>,
        saw_return: &mut bool,
    ) {
                use taut_syntax::CastMode;
                self.check_expr(
                    inner,
                    cur_fn,
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
                    mutable_vars,
                    active_mutate,
                    saw_return,
                );
                let raw_src_ty = self.infer_expr_type(inner, var_types);
                let src_ty = self.resolve_base_type(&raw_src_ty);
                let dst_ty = self.resolve_base_type(ty);
                // 1. User-defined single-hop `impl From[S] for T` takes precedence for non-primitive casts
                //    (and explicit cross-nominal casts `impl From[Port] for Meter`).
                let src_distinct = self.distinct_type_info(&src_ty);
                let dst_distinct = self.distinct_type_info(&dst_ty);
                let src_is_repr_int_enum = matches!(
                    &src_ty,
                    TypeExpr::Named { name, .. }
                        if self.defs.enums.get(name).is_some_and(|e| {
                            taut_syntax::layout::explicit_int_repr_attr(&e.attrs).is_some()
                        })
                );
                let src_is_prim = self.scalar_kind_of_ty(&src_ty).is_some()
                    || src_is_repr_int_enum
                    || matches!(&src_ty, TypeExpr::Named { name, .. } if matches!(name.as_str(), "Bool" | "Ptr" | "MutPtr" | "CStr" | "Any") || self.defs.bitfields.contains_key(name));
                let dst_is_prim = self.scalar_kind_of_ty(&dst_ty).is_some()
                    || matches!(&dst_ty, TypeExpr::Named { name, .. } if matches!(name.as_str(), "Bool" | "Ptr" | "MutPtr" | "CStr" | "Any") || self.defs.bitfields.contains_key(name));

                if *mode != CastMode::Wrapping
                    && (!src_is_prim || !dst_is_prim)
                    && let Some((from_fn, resolved_sym)) = self.lookup_from_impl_decl(ty, &raw_src_ty)
                {
                    self.check_type_bounds(ty, expr.span);
                    let ty_dep = self.type_depends_on_active_tparam(&src_ty)
                        || self.type_depends_on_active_tparam(ty);
                    self.record_infallible_cast(expr.id, ty_dep);
                    if expr.id.is_valid() {
                        self.acc.hir.cast_conversions.insert(
                            expr.id,
                            ResolvedConversion {
                                node_id: expr.id,
                                span: expr.span,
                                src_ty: raw_src_ty.clone(),
                                dst_ty: ty.clone(),
                                trait_name: "From".into(),
                                method_name: "from".into(),
                                resolved_sym,
                                method_def_span: Some(from_fn.span),
                            },
                        );
                    }
                    let conv_label = format!("{}.from", ty.display_name());
                    self.check_conversion_fn_contract(
                        &from_fn,
                        &conv_label,
                        Some(inner),
                        &raw_src_ty,
                        cur_fn,
                        env,
                        smt_int_vars,
                        smt_premises,
                        var_types,
                        expr.span,
                    );
                } else if *mode == CastMode::CheckedTrap
                    && (!src_is_prim || !dst_is_prim)
                    && let Some((tf_fn, resolved_sym)) = self.lookup_try_from_impl_decl(ty, &raw_src_ty)
                {
                    self.check_type_bounds(ty, expr.span);
                    if expr.id.is_valid() {
                        self.acc.hir.cast_conversions.insert(
                            expr.id,
                            ResolvedConversion {
                                node_id: expr.id,
                                span: expr.span,
                                src_ty: raw_src_ty.clone(),
                                dst_ty: ty.clone(),
                                trait_name: "TryFrom".into(),
                                method_name: "try_from".into(),
                                resolved_sym,
                                method_def_span: Some(tf_fn.span),
                            },
                        );
                    }
                    let conv_label = format!("{}.try_from", ty.display_name());
                    self.check_conversion_fn_contract(
                        &tf_fn,
                        &conv_label,
                        Some(inner),
                        &raw_src_ty,
                        cur_fn,
                        env,
                        smt_int_vars,
                        smt_premises,
                        var_types,
                        expr.span,
                    );
                    if !cur_fn.is_ghost && !self.fn_state.in_ghost {
                        self.fn_state.cur_unproved_narrow_casts.push((
                            expr.id,
                            expr.span,
                            ty.display_name(),
                        ));
                    }
                } else if *mode != CastMode::Wrapping
                    && let Some((ref ta, ref base_ty)) = src_distinct
                    && dst_distinct.is_none()
                    && self.types_compatible(&dst_ty, base_ty)
                {
                    // Nominal `type` -> base type (`port.as(Int)`): always lossless (subject to `@verify.gate_only_raw`).
                    self.check_distinct_raw_gate_policy(ta, &raw_src_ty, cur_fn, expr.span);
                    self.check_type_bounds(ty, expr.span);
                    let ty_dep = self.type_depends_on_active_tparam(&src_ty)
                        || self.type_depends_on_active_tparam(ty);
                    if self.resolve_alias_predicate(ty).is_some() {
                        match self.eval_refinement_cast(inner, ty, env, smt_int_vars, smt_premises, var_types) {
                            CastVerdict::Infallible => self.record_infallible_cast(expr.id, ty_dep),
                            CastVerdict::Disjoint(reason) => {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0416".into(),
                                    message: format!(
                                        "impossible cast to `{}`: source and target refinements are provably disjoint",
                                        ty.display_name()
                                    ),
                                    span: expr.span,
                                    notes: vec![reason],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                });
                            }
                            CastVerdict::Fallible => {
                                if *mode == CastMode::CheckedTrap {
                                    if !cur_fn.is_ghost && !self.fn_state.in_ghost {
                                        self.fn_state.cur_unproved_narrow_casts.push((
                                            expr.id,
                                            expr.span,
                                            ty.display_name(),
                                        ));
                                    }
                                } else {
                                    self.check_expr_satisfies_type(
                                        inner,
                                        ty,
                                        env,
                                        smt_int_vars,
                                        smt_premises,
                                        var_types,
                                        &format!("cast to `{}`", ty.display_name()),
                                        expr.span,
                                    );
                                }
                            }
                        }
                    } else {
                        self.record_infallible_cast(expr.id, ty_dep);
                    }
                    if expr.id.is_valid() {
                        self.acc.hir.cast_conversions.insert(
                            expr.id,
                            ResolvedConversion {
                                node_id: expr.id,
                                span: expr.span,
                                src_ty: raw_src_ty.clone(),
                                dst_ty: ty.clone(),
                                trait_name: "Distinct".into(),
                                method_name: String::new(),
                                resolved_sym: String::new(),
                                method_def_span: None,
                            },
                        );
                    }
                } else if *mode != CastMode::Wrapping
                    && let Some((ref ta, ref base_ty)) = dst_distinct
                    && src_distinct.is_none()
                    && (self.types_compatible(base_ty, &src_ty)
                        || (matches!(inner.kind, ExprKind::Int(_)) && self.is_int_ty(base_ty)))
                {
                    // Base type -> Nominal `type` (`x.as(Port)` / `x.as!(Port)`):
                    // verify `Port`'s `where` invariant via L0/L1-SMT!
                    self.check_type_bounds(ty, expr.span);
                    let ty_dep = self.type_depends_on_active_tparam(&src_ty)
                        || self.type_depends_on_active_tparam(ty);
                    let mut trap_try_from_sym = String::new();
                    if self.resolve_alias_predicate(ty).is_some() {
                        match self.eval_refinement_cast(inner, ty, env, smt_int_vars, smt_premises, var_types) {
                            CastVerdict::Infallible => {
                                self.record_infallible_cast(expr.id, ty_dep);
                                self.push_proof(
                                    ObligationKind::Safety,
                                    ObligationCategory::Cast,
                                    ProofTier::L0Fast,
                                    expr.span,
                                    format!("infallible nominal cast to `{}`", ta.name),
                                );
                            }
                            CastVerdict::Disjoint(reason) => {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0416".into(),
                                    message: format!(
                                        "impossible cast to `{}`: value violates `where` invariant",
                                        ta.name
                                    ),
                                    span: expr.span,
                                    notes: vec![reason],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                });
                            }
                            CastVerdict::Fallible => {
                                let diag_before = self.acc.diagnostics.len();
                                let one_arg = [CallArg {
                                    name: None,
                                    value: inner.clone(),
                                }];
                                self.check_distinct_ctor_call(
                                    ta,
                                    ty,
                                    base_ty,
                                    if *mode == CastMode::CheckedTrap { "as!" } else { "as" },
                                    &one_arg,
                                    env,
                                    smt_int_vars,
                                    smt_premises,
                                    var_types,
                                    expr.span,
                                );
                                if self.acc.diagnostics.len() == diag_before {
                                    self.record_infallible_cast(expr.id, ty_dep);
                                } else if *mode == CastMode::CheckedTrap {
                                    self.acc.diagnostics.truncate(diag_before);
                                    if !cur_fn.is_ghost && !self.fn_state.in_ghost {
                                        self.fn_state.cur_unproved_narrow_casts.push((
                                            expr.id,
                                            expr.span,
                                            ta.name.clone(),
                                        ));
                                    }
                                    let cands = self.resolve_assoc_method_candidates(&ta.name, "try_from");
                                    trap_try_from_sym = cands
                                        .first()
                                        .and_then(|m| {
                                            self.defs
                                                .method_lowered_syms
                                                .get(&(
                                                    ta.name.clone(),
                                                    "try_from".into(),
                                                    (m.span.file_id, m.span.start, m.span.end),
                                                ))
                                                .cloned()
                                        })
                                        .unwrap_or_else(|| format!("__m__{}__try_from", ta.name));
                                } else if *mode == CastMode::Proved {
                                    for d in &mut self.acc.diagnostics[diag_before..] {
                                        if d.code == "E0412" {
                                            d.code = "E0413".into();
                                            d.notes.push(format!(
                                                "`.as({})` requires a statically proved `where` invariant; use `.as?({})` for safe Option or `.as!({})` for runtime-checked cast",
                                                ta.name, ta.name, ta.name
                                            ));
                                        }
                                    }
                                }
                            }
                        }
                    } else {
                        self.record_infallible_cast(expr.id, ty_dep);
                    }
                    if expr.id.is_valid() {
                        self.acc.hir.cast_conversions.insert(
                            expr.id,
                            ResolvedConversion {
                                node_id: expr.id,
                                span: expr.span,
                                src_ty: raw_src_ty.clone(),
                                dst_ty: ty.clone(),
                                trait_name: "Distinct".into(),
                                method_name: if trap_try_from_sym.is_empty() {
                                    String::new()
                                } else {
                                    "try_from".into()
                                },
                                resolved_sym: trap_try_from_sym,
                                method_def_span: Some(ta.span),
                            },
                        );
                    }
                } else {
                if let Some(sk_src) = self.scalar_kind_of_ty(&src_ty)
                    && let Some(sk_dst) = self.scalar_kind_of_ty(&dst_ty)
                    && let (Some(smin), Some(smax), Some(dmin), Some(dmax)) = (
                        sk_src.min_i128(),
                        sk_src.max_i128(),
                        sk_dst.min_i128(),
                        sk_dst.max_i128(),
                    )
                    && smin >= dmin
                    && smax <= dmax
                    && let Some(crs) = self
                        .fn_state.cur_call_ret_syms
                        .get(&(inner.span.start, inner.span.end))
                        .cloned()
                {
                    self.fn_state.cur_call_ret_syms
                        .insert((expr.span.start, expr.span.end), crs);
                }
                let cast_valid = if let TypeExpr::Dyn { interface, .. } = &dst_ty {
                    if matches!(&src_ty, TypeExpr::Dyn { interface: si, .. } if si == interface) {
                        true
                    } else if self.type_implements(&src_ty, interface) {
                        self.record_dyn_coercion_use(&dst_ty, &src_ty, expr.span);
                        true
                    } else {
                        false
                    }
                } else {
                    src_is_prim && dst_is_prim
                };
                if *mode == CastMode::Wrapping
                    && (src_distinct.is_some()
                        || dst_distinct.is_some()
                        || !(self.scalar_kind_of_ty(&src_ty).is_some_and(|s| s.is_int())
                            && self.scalar_kind_of_ty(&dst_ty).is_some_and(|s| s.is_int())))
                {
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0413".into(),
                        message: format!(
                            "`.wrapping_as({})` is only valid for two's-complement integer conversions (got `{}` -> `{}`)",
                            ty.display_name(),
                            src_ty.display_name(),
                            dst_ty.display_name()
                        ),
                        span: expr.span,
                        notes: vec![format!(
                            "for non-integer, nominal, trait, or floating-point conversions, use `.as({})` (proved lossless), `.as?({})` (safe Option), or `.as!({})` (explicit lossy / runtime-checked conversion)",
                            ty.display_name(),
                            ty.display_name(),
                            ty.display_name()
                        )],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                } else if !cast_valid {
                    let mut notes = vec![format!(
                        "implement `impl From[{}] for {}` for user-defined infallible casts",
                        src_ty.display_name(),
                        dst_ty.display_name()
                    )];
                    if *mode == CastMode::CheckedTrap {
                        notes.push(format!(
                            "or implement `impl TryFrom[{}] for {}` for runtime-checked `.as!({})` casts",
                            src_ty.display_name(),
                            dst_ty.display_name(),
                            dst_ty.display_name()
                        ));
                    }
                    if let Some(mid) = self.find_two_hop_from_chain(ty, &raw_src_ty) {
                        notes.push(format!(
                            "casts perform strictly single-hop `From` dispatch and will not chain `{} -> {} -> {}`",
                            src_ty.display_name(),
                            mid,
                            dst_ty.display_name()
                        ));
                    }
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0205".into(),
                        message: format!(
                            "invalid cast from `{}` to `{}` (missing `impl From[{}] for {}`)",
                            src_ty.display_name(),
                            dst_ty.display_name(),
                            src_ty.display_name(),
                            dst_ty.display_name()
                        ),
                        span: expr.span,
                        notes,
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                } else if let TypeExpr::Named { name: dst_name, .. } = ty {
                    self.check_type_bounds(ty, expr.span);
                    let eff_wrapping = self.fn_state.in_wrapping || *mode == CastMode::Wrapping;
                    let ty_dep = self.type_depends_on_active_tparam(&src_ty)
                        || self.type_depends_on_active_tparam(ty);
                    // Refined type alias target: `.wrapping_as` can NEVER bypass a `where` refinement!
                    if self.resolve_alias_predicate(ty).is_some() {
                        if *mode == CastMode::Wrapping {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0205".into(),
                                message: format!(
                                    "cannot use `.wrapping_as({})` to bypass refinement predicate on `{}`",
                                    dst_name, dst_name
                                ),
                                span: expr.span,
                                notes: vec![format!("use `.as({})` (statically proved), `.as?({})` (Option), or `.as!({})` (runtime-checked)", dst_name, dst_name, dst_name)],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        } else {
                            match self.eval_refinement_cast(inner, ty, env, smt_int_vars, smt_premises, var_types) {
                                CastVerdict::Infallible => {
                                    self.record_infallible_cast(expr.id, ty_dep);
                                    self.push_proof(
                                        ObligationKind::Safety,
                                        ObligationCategory::Cast,
                                        ProofTier::L0Fast,
                                        expr.span,
                                        format!("infallible refinement cast to `{}`", dst_name),
                                    );
                                }
                                CastVerdict::Disjoint(reason) => {
                                    self.acc.diagnostics.push(Diagnostic {
                                        code: "E0416".into(),
                                        message: format!(
                                            "impossible cast to `{}`: source and target refinements are provably disjoint",
                                            dst_name
                                        ),
                                        span: expr.span,
                                        notes: vec![reason],
                                        counterexample: BTreeMap::new(), counterexample_kind: None,
                                    });
                                }
                                CastVerdict::Fallible => {
                                    if *mode == CastMode::CheckedTrap {
                                        self.fn_state.cur_unproved_narrow_casts.push((
                                            expr.id,
                                            expr.span,
                                            ty.display_name(),
                                        ));
                                    } else {
                                        self.check_expr_satisfies_type(
                                            inner,
                                            ty,
                                            env,
                                            smt_int_vars,
                                            smt_premises,
                                            var_types,
                                            &format!("cast to `{}` (use `.as?({})` for Option or `.as!({})` for runtime-checked cast)", dst_name, dst_name, dst_name),
                                            expr.span,
                                        );
                                    }
                                }
                            }
                        }
                    } else if eff_wrapping
                        && self.scalar_kind_of_ty(&src_ty).is_some_and(|s| s.is_int())
                        && self.scalar_kind_of_ty(&dst_ty).is_some_and(|s| s.is_int())
                    {
                        // Explicit two's-complement integer bit-truncating / reinterpreting cast
                        // (`x.wrapping_as(T)` or integer cast inside `wrapping { ... }`).
                        if expr.id.is_valid() {
                            self.acc.hir.wrapping_arith_nodes.insert(expr.id);
                        }
                    } else if let Some(dst_sk) = self.scalar_kind_of_ty(&dst_ty)
                        && let Some(src_sk) = self.scalar_kind_of_ty(&src_ty)
                    {
                        if dst_sk.is_int() && src_sk.is_int() {
                            if let (Some(slo), Some(shi), Some(lo), Some(hi)) = (
                                src_sk.min_i128(),
                                src_sk.max_i128(),
                                dst_sk.min_i128(),
                                dst_sk.max_i128(),
                            ) {
                                if slo >= lo && shi <= hi {
                                    self.record_infallible_cast(expr.id, ty_dep);
                                } else {
                                    let mut abs = self.eval_checked_expr_abs_int(inner, env);
                                    if dst_sk == ScalarKind::U64
                                        && let ExprKind::Int(n) = inner.kind
                                        && n < 0
                                        && inner.span.start < inner.span.end
                                        && inner.span.end == ty.span().start
                                    {
                                        let u = n as u64 as i128;
                                        abs = AbsInt::from_interval(Interval { min: u, max: u });
                                    }
                                    abs = Self::normalize_u64_cast_abs_int(abs, src_sk);
                                    if abs.interval.min >= lo && abs.interval.max <= hi {
                                        self.record_infallible_cast(expr.id, ty_dep);
                                        self.record_expr_abs_int(expr.id, Some(abs));
                                        if let Some(crs) = self
                                            .fn_state
                                            .cur_call_ret_syms
                                            .get(&(inner.span.start, inner.span.end))
                                            .cloned()
                                        {
                                            self.fn_state
                                                .cur_call_ret_syms
                                                .insert((expr.span.start, expr.span.end), crs);
                                        }
                                        if let (Ok(alo), Ok(ahi), Ok(rlo), Ok(rhi)) = (
                                            i64::try_from(abs.interval.min),
                                            i64::try_from(abs.interval.max),
                                            i64::try_from(lo),
                                            i64::try_from(hi),
                                        ) {
                                            let rule = taut_prove::proof_kernel::KernelRule::IntervalContains {
                                                lo: alo,
                                                hi: ahi,
                                                req_lo: Some(rlo),
                                                req_hi: Some(rhi),
                                            };
                                            if taut_prove::proof_kernel::verify_kernel_rule(&rule, None).is_ok() {
                                                self.record_farkas_audit(
                                                    format!("infallible narrowing cast to `{}`", dst_name),
                                                    rule,
                                                );
                                            }
                                        }
                                    } else if !cur_fn.is_ghost && !self.fn_state.in_ghost {
                                        let is_checkfree =
                                            cur_fn.attrs.iter().any(|a| a.name == "verify.checkfree");
                                        let try_smt = *mode == CastMode::Proved
                                            || is_checkfree
                                            || !smt_premises.is_empty();
                                        let proved_smt = try_smt
                                            && self.smt_proves_int_bounds(
                                                inner,
                                                lo,
                                                hi,
                                                env,
                                                smt_int_vars,
                                                smt_premises,
                                                !(is_checkfree || *mode == CastMode::Proved),
                                            );
                                        if proved_smt {
                                            self.record_infallible_cast(expr.id, ty_dep);
                                            self.record_expr_abs_int(
                                                expr.id,
                                                Some(abs.refine_interval(Interval { min: lo, max: hi })),
                                            );
                                            if let Some(crs) = self
                                                .fn_state
                                                .cur_call_ret_syms
                                                .get(&(inner.span.start, inner.span.end))
                                                .cloned()
                                            {
                                                self.fn_state
                                                    .cur_call_ret_syms
                                                    .insert((expr.span.start, expr.span.end), crs);
                                            }
                                            self.push_proof(
                                                ObligationKind::Safety,
                                                ObligationCategory::Cast,
                                                ProofTier::L1Smt,
                                                expr.span,
                                                format!(
                                                    "infallible narrowing cast to `{}`",
                                                    dst_name
                                                ),
                                            );
                                        } else if *mode == CastMode::Proved {
                                            self.emit_unproved_proved_cast_e0413(
                                                &src_ty,
                                                &dst_ty,
                                                ty,
                                                Some((lo, hi)),
                                                expr.span,
                                            );
                                        } else {
                                            self.fn_state.cur_unproved_narrow_casts.push((
                                                expr.id,
                                                expr.span,
                                                ty.display_name(),
                                            ));
                                        }
                                    }
                                }
                            }
                        } else if src_sk.is_float() && dst_sk.is_int() {
                            if let (Some(lo), Some(hi)) = (dst_sk.min_i128(), dst_sk.max_i128()) {
                                if self.is_exact_const_float_in_int_range(inner, lo, hi) {
                                    self.record_infallible_cast(expr.id, ty_dep);
                                } else if *mode == CastMode::Proved {
                                    self.emit_unproved_proved_cast_e0413(
                                        &src_ty,
                                        &dst_ty,
                                        ty,
                                        Some((lo, hi)),
                                        expr.span,
                                    );
                                } else if *mode == CastMode::CheckedTrap && !cur_fn.is_ghost && !self.fn_state.in_ghost {
                                    self.fn_state.cur_unproved_narrow_casts.push((
                                        expr.id,
                                        expr.span,
                                        ty.display_name(),
                                    ));
                                }
                            }
                        } else if src_sk.is_float() && dst_sk.is_float() {
                            if Self::is_lossless_float_cast(src_sk, dst_sk)
                                || self.is_exact_const_float_narrowing(inner, dst_sk)
                            {
                                self.record_infallible_cast(expr.id, ty_dep);
                            } else if *mode == CastMode::Proved {
                                self.emit_unproved_proved_cast_e0413(
                                    &src_ty,
                                    &dst_ty,
                                    ty,
                                    None,
                                    expr.span,
                                );
                            }
                        } else {
                            // Int -> Float is total IEEE-754 conversion (zero runtime trap).
                            self.record_infallible_cast(expr.id, ty_dep);
                        }
                    } else {
                        // Pointer / Bool / Bitfield / `@ffi.repr` enum / Any casts are trap-free.
                        self.record_infallible_cast(expr.id, ty_dep);
                    }
                }
                }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_expr_try_cast(
        &mut self,
        expr: &Expr,
        inner: &Expr,
        ty: &TypeExpr,
        cur_fn: &FnDecl,
        env: &mut L0Env,
        smt_int_vars: &mut BTreeSet<String>,
        smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
        var_types: &BTreeMap<String, TypeExpr>,
        mutable_vars: &BTreeSet<String>,
        active_mutate: &Option<String>,
        saw_return: &mut bool,
    ) {
                self.check_type_bounds(ty, expr.span);
                self.check_expr(
                    inner,
                    cur_fn,
                    env,
                    smt_int_vars,
                    smt_premises,
                    var_types,
                    mutable_vars,
                    active_mutate,
                    saw_return,
                );
                let raw_src_ty = self.infer_expr_type(inner, var_types);
                let src_ty = self.resolve_base_type(&raw_src_ty);
                let dst_ty = self.resolve_base_type(ty);
                let ty_dep = self.type_depends_on_active_tparam(&raw_src_ty)
                    || self.type_depends_on_active_tparam(ty);
                if let Some((tf_fn, resolved_sym)) = self.lookup_try_from_impl_decl(ty, &raw_src_ty) {
                    if expr.id.is_valid() {
                        self.acc.hir.cast_conversions.insert(
                            expr.id,
                            ResolvedConversion {
                                node_id: expr.id,
                                span: expr.span,
                                src_ty: raw_src_ty.clone(),
                                dst_ty: ty.clone(),
                                trait_name: "TryFrom".into(),
                                method_name: "try_from".into(),
                                resolved_sym,
                                method_def_span: Some(tf_fn.span),
                            },
                        );
                    }
                    let conv_label = format!("{}.try_from", ty.display_name());
                    self.check_conversion_fn_contract(
                        &tf_fn,
                        &conv_label,
                        Some(inner),
                        &raw_src_ty,
                        cur_fn,
                        env,
                        smt_int_vars,
                        smt_premises,
                        var_types,
                        expr.span,
                    );
                } else if let Some((ta, base_ty)) = self.distinct_type_info(&dst_ty) {
                    let same_distinct = self.types_compatible(&dst_ty, &src_ty);
                    let base_ok = same_distinct
                        || self.types_compatible(&base_ty, &src_ty)
                        || (matches!(inner.kind, ExprKind::Int(_)) && self.is_int_ty(&base_ty));
                    if !base_ok {
                        self.acc.diagnostics.push(Diagnostic {
                            code: "E0205".into(),
                            message: format!(
                                "invalid fallible cast `.as?({})` from `{}` (expected `{}` or `impl TryFrom[{}] for {}`)",
                                ta.name,
                                src_ty.display_name(),
                                base_ty.display_name(),
                                src_ty.display_name(),
                                ta.name
                            ),
                            span: expr.span,
                            notes: vec![],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    } else if same_distinct {
                        self.record_infallible_cast(expr.id, ty_dep);
                        self.warn_redundant_try_cast(expr, &raw_src_ty, ty, true, ty_dep, cur_fn);
                        if expr.id.is_valid() {
                            self.acc.hir.cast_conversions.insert(
                                expr.id,
                                ResolvedConversion {
                                    node_id: expr.id,
                                    span: expr.span,
                                    src_ty: raw_src_ty.clone(),
                                    dst_ty: ty.clone(),
                                    trait_name: "Distinct".into(),
                                    method_name: String::new(),
                                    resolved_sym: String::new(),
                                    method_def_span: Some(ta.span),
                                },
                            );
                        }
                    } else {
                        let cands = self.resolve_assoc_method_candidates(&ta.name, "try_from");
                        let has_custom_try_from = cands.iter().any(|m| m.span != ta.span);
                        if !has_custom_try_from {
                            let is_infallible = if ta.predicate.is_some() {
                                matches!(
                                    self.eval_refinement_cast(
                                        inner,
                                        ty,
                                        env,
                                        smt_int_vars,
                                        smt_premises,
                                        var_types,
                                    ),
                                    CastVerdict::Infallible
                                )
                            } else {
                                matches!(
                                    self.eval_refinement_cast(
                                        inner,
                                        &base_ty,
                                        env,
                                        smt_int_vars,
                                        smt_premises,
                                        var_types,
                                    ),
                                    CastVerdict::Infallible
                                )
                            };
                            if is_infallible {
                                self.record_infallible_cast(expr.id, ty_dep);
                                self.warn_redundant_try_cast(
                                    expr,
                                    &raw_src_ty,
                                    ty,
                                    false,
                                    ty_dep,
                                    cur_fn,
                                );
                            }
                        }
                        if expr.id.is_valid() {
                            let resolved_sym = if ta.predicate.is_some() || !cands.is_empty() {
                                cands
                                    .first()
                                    .and_then(|m| {
                                        self.defs
                                            .method_lowered_syms
                                            .get(&(
                                                ta.name.clone(),
                                                "try_from".into(),
                                                (m.span.file_id, m.span.start, m.span.end),
                                            ))
                                            .cloned()
                                    })
                                    .unwrap_or_else(|| format!("__m__{}__try_from", ta.name))
                            } else {
                                String::new()
                            };
                            self.acc.hir.cast_conversions.insert(
                                expr.id,
                                ResolvedConversion {
                                    node_id: expr.id,
                                    span: expr.span,
                                    src_ty: raw_src_ty.clone(),
                                    dst_ty: ty.clone(),
                                    trait_name: "Distinct".into(),
                                    method_name: if resolved_sym.is_empty() {
                                        String::new()
                                    } else {
                                        "try_from".into()
                                    },
                                    resolved_sym,
                                    method_def_span: Some(ta.span),
                                },
                            );
                        }
                    }
                } else if self.is_non_prim_try_cast_target(ty) {
                    let mut notes = vec![format!(
                        "implement `impl TryFrom[{}] for {}` to enable fallible `.as?({})` conversion",
                        src_ty.display_name(),
                        dst_ty.display_name(),
                        dst_ty.display_name()
                    )];
                    if let Some(mid) = self.find_two_hop_try_from_chain(ty, &raw_src_ty) {
                        notes.push(format!(
                            "`.as?` performs strictly single-hop `TryFrom` dispatch and will not chain `{} -> {} -> {}`",
                            src_ty.display_name(),
                            mid,
                            dst_ty.display_name()
                        ));
                    }
                    self.acc.diagnostics.push(Diagnostic {
                        code: "E0205".into(),
                        message: format!(
                            "invalid fallible cast from `{}` to `{}` (missing `impl TryFrom[{}] for {}`)",
                            src_ty.display_name(),
                            dst_ty.display_name(),
                            src_ty.display_name(),
                            dst_ty.display_name()
                        ),
                        span: expr.span,
                        notes,
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                } else if self.resolve_alias_predicate(ty).is_some() {
                    match self.eval_refinement_cast(inner, ty, env, smt_int_vars, smt_premises, var_types) {
                        CastVerdict::Infallible => {
                            self.record_infallible_cast(expr.id, ty_dep);
                            let same_ty = raw_src_ty.display_name() == ty.display_name();
                            self.warn_redundant_try_cast(expr, &raw_src_ty, ty, same_ty, ty_dep, cur_fn);
                            self.push_proof(
                                ObligationKind::Safety,
                                ObligationCategory::Cast,
                                ProofTier::L0Fast,
                                expr.span,
                                format!("`.as?({})` proved infallible (check elided)", ty.display_name()),
                            );
                        }
                        CastVerdict::Disjoint(reason) => {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0416".into(),
                                message: format!(
                                    "impossible fallible cast `.as?({})`: source and target refinements are provably disjoint",
                                    ty.display_name()
                                ),
                                span: expr.span,
                                notes: vec![reason],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                        CastVerdict::Fallible => {}
                    }
                } else if let (Some(src_sk), Some(dst_sk)) =
                    (self.scalar_kind_of_ty(&src_ty), self.scalar_kind_of_ty(&dst_ty))
                    && src_sk.is_int()
                    && dst_sk.is_int()
                    && let (Some(lo), Some(hi)) = (dst_sk.min_i128(), dst_sk.max_i128())
                {
                    let abs = Self::normalize_u64_cast_abs_int(
                        self.eval_checked_expr_abs_int(inner, env),
                        src_sk,
                    );
                    let proved_infallible = (abs.interval.min >= lo && abs.interval.max <= hi)
                        || (!cur_fn.is_ghost
                            && !self.fn_state.in_ghost
                            && !smt_premises.is_empty()
                            && self.smt_proves_int_bounds(
                                inner,
                                lo,
                                hi,
                                env,
                                smt_int_vars,
                                smt_premises,
                                true,
                            ));
                    if proved_infallible {
                        self.record_infallible_cast(expr.id, ty_dep);
                        let same_ty = src_sk == dst_sk && raw_src_ty.display_name() == ty.display_name();
                        self.warn_redundant_try_cast(expr, &raw_src_ty, ty, same_ty, ty_dep, cur_fn);
                    }
                }
    }
}
