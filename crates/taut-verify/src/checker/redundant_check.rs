use super::*;

/// Returns `true` if `attrs` carries an `@allow(...)` attribute suppressing `W0451`
/// (`redundant_check`, `W0451`, `all`, or `warnings`).
pub(super) fn has_allow_redundant_check(attrs: &[Attr]) -> bool {
    attrs.iter().any(|a| {
        a.name == "allow"
            && a.args.iter().any(|arg| {
                let name = match &arg.value.kind {
                    ExprKind::Ident(s) | ExprKind::Str(s) => Some(s.as_str()),
                    _ => None,
                };
                matches!(
                    name,
                    Some("redundant_check" | "W0451" | "w0451" | "all" | "warnings")
                )
            })
    })
}

/// Returns `true` iff `expr` is strictly side-effect-free and pure enough to fold away when
/// an `if cond` branch is statically proved constant from `@distinct` / `type ... where` invariants.
fn expr_is_pure_for_const_if_fold(
    ctx: &CheckerCtx,
    expr: &Expr,
    var_types: &BTreeMap<String, TypeExpr>,
) -> bool {
    match &expr.kind {
        ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Str(_) => true,
        ExprKind::Ident(name) => {
            if let Some((cdecl, _, _)) = ctx.defs.consts.get(name) {
                return !cdecl.is_mutable_static();
            }
            true
        }
        ExprKind::Field { target, .. } | ExprKind::TupleIndex { target, .. } => {
            expr_is_pure_for_const_if_fold(ctx, target, var_types)
        }
        ExprKind::Unary { op, expr: inner } => {
            if matches!(op, UnOp::Neg) {
                let inner_ty = ctx.resolve_base_type(&ctx.infer_expr_type(inner, var_types));
                let is_float = ctx
                    .scalar_kind_of_ty(&inner_ty)
                    .is_some_and(|k| k.is_float());
                let proved_safe = ctx
                    .acc
                    .proved_no_overflow
                    .contains_for(expr.id, ctx.fn_state.cur_proof_inst.as_deref());
                if !is_float && !proved_safe {
                    return false;
                }
            }
            expr_is_pure_for_const_if_fold(ctx, inner, var_types)
        }
        ExprKind::Binary { op, left, right } => {
            // Never fold away expressions that could trap on division/modulo/overflow.
            if matches!(
                op,
                BinOp::Div | BinOp::Mod | BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Shl | BinOp::Shr
            ) {
                return false;
            }
            expr_is_pure_for_const_if_fold(ctx, left, var_types)
                && expr_is_pure_for_const_if_fold(ctx, right, var_types)
        }
        ExprKind::Call { callee, args } => {
            if let ExprKind::Field { target, field } = &callee.kind {
                if field == "raw" && args.is_empty() {
                    let recv_ty = ctx.infer_expr_type(target, var_types);
                    if ctx.distinct_type_info(&recv_ty).is_some() {
                        return expr_is_pure_for_const_if_fold(ctx, target, var_types);
                    }
                }
                if (field == "from" || field == "new") && args.len() == 1 {
                    if let ExprKind::Ident(tn) = &target.kind
                        && ctx.defs.type_aliases.get(tn).is_some_and(|ta| ta.is_distinct)
                    {
                        return expr_is_pure_for_const_if_fold(ctx, &args[0].value, var_types);
                    }
                }
            }
            false
        }
        _ => false,
    }
}

/// Normalizes `@distinct` zero-cost wrappers (`p.raw()` -> `p`, `Port.from(c)` -> `c`)
/// so `L0Env::check_predicate` can evaluate conditions against pure type invariants.
fn normalize_distinct_for_w0451(
    ctx: &CheckerCtx,
    expr: &Expr,
    var_types: &BTreeMap<String, TypeExpr>,
) -> Expr {
    let kind = match &expr.kind {
        ExprKind::Call { callee, args } => {
            if let ExprKind::Field { target, field } = &callee.kind {
                if field == "raw" && args.is_empty() {
                    let recv_ty = ctx.infer_expr_type(target, var_types);
                    if ctx.distinct_type_info(&recv_ty).is_some() {
                        return normalize_distinct_for_w0451(ctx, target, var_types);
                    }
                }
                if (field == "from" || field == "new") && args.len() == 1 {
                    if let ExprKind::Ident(tn) = &target.kind
                        && ctx.defs.type_aliases.get(tn).is_some_and(|ta| ta.is_distinct)
                    {
                        return normalize_distinct_for_w0451(ctx, &args[0].value, var_types);
                    }
                }
            }
            ExprKind::Call {
                callee: Box::new(normalize_distinct_for_w0451(ctx, callee, var_types)),
                args: args
                    .iter()
                    .map(|a| CallArg {
                        name: a.name.clone(),
                        value: normalize_distinct_for_w0451(ctx, &a.value, var_types),
                    })
                    .collect(),
            }
        }
        ExprKind::Binary { op, left, right } => ExprKind::Binary {
            op: *op,
            left: Box::new(normalize_distinct_for_w0451(ctx, left, var_types)),
            right: Box::new(normalize_distinct_for_w0451(ctx, right, var_types)),
        },
        ExprKind::Unary { op, expr: inner } => ExprKind::Unary {
            op: *op,
            expr: Box::new(normalize_distinct_for_w0451(ctx, inner, var_types)),
        },
        ExprKind::Field { target, field } => ExprKind::Field {
            target: Box::new(normalize_distinct_for_w0451(ctx, target, var_types)),
            field: field.clone(),
        },
        other => other.clone(),
    };
    Expr {
        kind,
        span: expr.span,
        id: expr.id,
    }
}

fn collect_cond_refs(
    expr: &Expr,
    idents: &mut BTreeSet<String>,
    field_paths: &mut BTreeSet<(String, String)>,
) {
    match &expr.kind {
        ExprKind::Ident(s) => {
            idents.insert(s.clone());
        }
        ExprKind::Field { target, field } => {
            if let ExprKind::Ident(base) = &target.kind {
                field_paths.insert((base.clone(), field.clone()));
            }
            collect_cond_refs(target, idents, field_paths);
        }
        ExprKind::Binary { left, right, .. } => {
            collect_cond_refs(left, idents, field_paths);
            collect_cond_refs(right, idents, field_paths);
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. } => {
            collect_cond_refs(inner, idents, field_paths);
        }
        ExprKind::Call { callee, args } => {
            collect_cond_refs(callee, idents, field_paths);
            for a in args {
                collect_cond_refs(&a.value, idents, field_paths);
            }
        }
        _ => {}
    }
}

impl CheckerCtx {
    /// Returns `true` when `W0451` checks must stay strictly silent (generics, `comptime`,
    /// `ghost`, `unsafe`, `@test`, `@ffi.export`, `@verify.model_check`, `@allow(redundant_check)`).
    pub(super) fn is_w0451_exempt(&self, cur_fn: &FnDecl, span: Span) -> bool {
        !cur_fn.type_params.is_empty()
            || !self.fn_state.cur_type_params.is_empty()
            || cur_fn.is_comptime
            || cur_fn.is_ghost
            || cur_fn.is_unsafe
            || cur_fn.is_test
            || self.fn_state.in_ghost
            || self.fn_state.in_unsafe
            || self.fn_state.cur_allow_redundant_check
            || has_allow_redundant_check(&cur_fn.attrs)
            || span.end <= span.start
            || self.defs.test_file_ids.contains(&cur_fn.span.file_id)
            || self.defs.inferred_ghost_fns.contains(&cur_fn.name)
            || self.defs.model_check_fns.contains(&cur_fn.name)
            || self.defs.erased_layer3_proof_spans.contains(&(
                cur_fn.span.file_id,
                cur_fn.span.start,
                cur_fn.span.end,
            ))
            || cur_fn.attrs.iter().any(|a| {
                matches!(
                    a.name.as_str(),
                    "ffi.export" | "test" | "verify.model_check"
                )
            })
    }

    /// Emits suppressible Warning `W0451` (opt-in via `--warn-redundant-checks`) when a fallible
    /// boundary cast `expr.as?(T)` is statically proved infallible (always `Some(...)`), outside
    /// generic/polymorphic bodies and standard `W0451` exemptions.
    pub(super) fn warn_redundant_try_cast(
        &mut self,
        expr: &Expr,
        src_ty: &TypeExpr,
        dst_ty: &TypeExpr,
        already_same_type: bool,
        ty_dep: bool,
        cur_fn: &FnDecl,
    ) {
        if ty_dep || self.is_w0451_exempt(cur_fn, expr.span) {
            return;
        }
        let dst_disp = dst_ty.display_name();
        let src_disp = src_ty.display_name();
        let (message, note) = if already_same_type {
            (
                format!(
                    "redundant fallible cast `.as?({})` in `{}`: value already has type `{}`",
                    dst_disp, cur_fn.name, src_disp
                ),
                "use the already-refined value directly (or `Some(...)` if an `Option` is required), or silence with `@allow(redundant_check)`".to_string(),
            )
        } else {
            (
                format!(
                    "redundant fallible cast `.as?({})` in `{}`: conversion from `{}` is statically proved infallible",
                    dst_disp, cur_fn.name, src_disp
                ),
                format!(
                    "replace `.as?({})` with `.as({})` (or silence with `@allow(redundant_check)`)",
                    dst_disp, dst_disp
                ),
            )
        };
        self.acc.warnings.push(Diagnostic {
            code: "W0451".into(),
            message,
            span: expr.span,
            notes: vec![note],
            counterexample: BTreeMap::new(), counterexample_kind: None,
        });
    }

    /// Emits suppressible Warning `W0451` when a runtime `if cond` branch condition is
    /// statically always `true` or always `false` **purely due to a variable's `@distinct` or
    /// `type ... where` refinement invariant** (never from explicit `requires` preconditions).
    /// Also records pure constant conditions in `VerifiedHir.const_if_conds` for 0-cost folding.
    pub(super) fn check_redundant_type_invariant_if(
        &mut self,
        expr_id: NodeId,
        cond: &Expr,
        cur_fn: &FnDecl,
        var_types: &BTreeMap<String, TypeExpr>,
    ) {
        // Strict exemptions (must remain 100% silent):
        if self.is_w0451_exempt(cur_fn, cond.span) {
            return;
        }

        let norm_cond = normalize_distinct_for_w0451(self, cond, var_types);
        let mut idents = BTreeSet::new();
        let mut field_paths = BTreeSet::new();
        collect_cond_refs(&norm_cond, &mut idents, &mut field_paths);
        if idents.is_empty() && field_paths.is_empty() {
            return;
        }

        let mut base_env = L0Env {
            pure_fns: self.defs.pure_fns.clone(),
            pure_fn_overloads: self.defs.pure_fn_overloads.clone(),
            type_aliases: self.defs.type_aliases.clone(),
            overridden_distinct_ctors: self.defs.overridden_distinct_ctors.clone(),
            ..Default::default()
        };
        let mut inv_env = base_env.clone();

        let mut refined_sources: Vec<(String, String)> = Vec::new();
        for name in &idents {
            let eff_ty = self
                .fn_state
                .cur_distinct_raw_origins
                .get(name)
                .or_else(|| var_types.get(name));
            let Some(ty) = eff_ty else {
                continue;
            };
            if let Some(pred) = self.resolve_alias_predicate(ty) {
                if let Some(sk) = self.repr_scalar_kind_of_ty(ty) {
                    if let (Some(lo), Some(hi)) = (sk.min_i128(), sk.max_i128()) {
                        let abs = AbsInt::from_interval(Interval { min: lo, max: hi });
                        base_env.set_int(name.clone(), abs);
                        base_env.int_kinds.insert(name.clone(), sk);
                        inv_env.set_int(name.clone(), abs);
                        inv_env.int_kinds.insert(name.clone(), sk);
                    }
                }
                inv_env.assume_expr(&pred, Some(name));
                if self.is_float_ty(ty) {
                    inv_env.assume_float_expr(&pred, Some(name));
                }
                refined_sources.push((name.clone(), ty.display_name()));
            } else if let Some(sk) = self.repr_scalar_kind_of_ty(ty) {
                if let (Some(lo), Some(hi)) = (sk.min_i128(), sk.max_i128()) {
                    let abs = AbsInt::from_interval(Interval { min: lo, max: hi });
                    base_env.set_int(name.clone(), abs);
                    base_env.int_kinds.insert(name.clone(), sk);
                    inv_env.set_int(name.clone(), abs);
                    inv_env.int_kinds.insert(name.clone(), sk);
                }
            }
        }

        for (base_var, fld_name) in &field_paths {
            let Some(base_ty) = var_types.get(base_var) else {
                continue;
            };
            let resolved = self.resolve_base_type(base_ty);
            let TypeExpr::Named { name: rname, .. } = resolved else {
                continue;
            };
            let Some(rec) = self.defs.records.get(&rname) else {
                continue;
            };
            let Some(fdecl) = rec.fields.iter().find(|f| f.name == *fld_name) else {
                continue;
            };
            let fkey = format!("{}.{}", base_var, fld_name);
            if let Some(pred) = self.resolve_alias_predicate(&fdecl.ty) {
                if let Some(sk) = self.repr_scalar_kind_of_ty(&fdecl.ty) {
                    if let (Some(lo), Some(hi)) = (sk.min_i128(), sk.max_i128()) {
                        let abs = AbsInt::from_interval(Interval { min: lo, max: hi });
                        base_env.set_int(fkey.clone(), abs);
                        base_env.int_kinds.insert(fkey.clone(), sk);
                        inv_env.set_int(fkey.clone(), abs);
                        inv_env.int_kinds.insert(fkey.clone(), sk);
                    }
                }
                inv_env.assume_expr(&pred, Some(&fkey));
                if self.is_float_ty(&fdecl.ty) {
                    inv_env.assume_float_expr(&pred, Some(&fkey));
                }
                refined_sources.push((fkey, fdecl.ty.display_name()));
            }
        }

        // Must depend on at least one variable/field with a `@distinct` or `type ... where` invariant.
        if refined_sources.is_empty() {
            return;
        }

        // Seed immutable compile-time constants referenced in `cond` into both envs equally.
        for name in &idents {
            if var_types.contains_key(name) || self.fn_state.cur_shadowed_consts.contains(name) {
                continue;
            }
            if let Some((cdecl, iv, fv)) = self.defs.consts.get(name) {
                if cdecl.is_mutable_static() {
                    continue;
                }
                if let Some(n) = iv {
                    let abs = AbsInt::exact(*n as i128);
                    base_env.set_int(name.clone(), abs);
                    inv_env.set_int(name.clone(), abs);
                }
                if let Some(x) = fv {
                    base_env.set_float(name.clone(), *x, *x);
                    inv_env.set_float(name.clone(), *x, *x);
                }
                if let ExprKind::Bool(b) = cdecl.value.kind {
                    base_env.bools.insert(name.clone(), b);
                    inv_env.bools.insert(name.clone(), b);
                }
            }
        }

        // If the condition is already constant WITHOUT the `@distinct`/`type ... where`
        // refinement predicates (e.g., tautology or bare scalar width), stay 100% silent.
        if !matches!(base_env.check_predicate(&norm_cond, None), L0Result::Unknown) {
            return;
        }

        let always_val = match inv_env.check_predicate(&norm_cond, None) {
            L0Result::Proved => Some(true),
            L0Result::Disproved(_) => Some(false),
            L0Result::Unknown => None,
        };
        let Some(always_val) = always_val else {
            return;
        };

        let src_desc = refined_sources
            .iter()
            .map(|(v, ty)| format!("`{}: {}`", v, ty))
            .collect::<Vec<_>>()
            .join(", ");
        let outcome = if always_val {
            "always `true`"
        } else {
            "always `false`"
        };
        let can_fold = expr_id.is_valid() && expr_is_pure_for_const_if_fold(self, cond, var_types);
        let note = if can_fold {
            "the dead branch will be elided at codegen; remove the redundant check or silence with `@allow(redundant_check)`"
        } else {
            "remove the redundant check or silence with `@allow(redundant_check)`"
        };
        self.acc.warnings.push(Diagnostic {
            code: "W0451".into(),
            message: format!(
                "redundant runtime check in `{}`: condition is statically {} from type invariant on {}",
                cur_fn.name, outcome, src_desc
            ),
            span: cond.span,
            notes: vec![note.into()],
            counterexample: BTreeMap::new(), counterexample_kind: None,
        });

        if can_fold {
            self.acc.hir.const_if_conds.insert(expr_id, always_val);
        }
    }

    // -------------------------------------------------------------------------
    // Opt-in `--audit-specs` Unreachable Branch Hook (`W0463`)
    // Runs inside `CheckerCtx::check_fn` on alpha-renamed `alpha_body` with exact
    // L0 + Z3 premises, shadowing, `LetRecord`, loops, `Wrapping`, and `inout`.
    // -------------------------------------------------------------------------

    pub(crate) fn has_allow_unreachable_branch(attrs: &[Attr]) -> bool {
        attrs.iter().any(|a| {
            a.name == "allow"
                && a.args.iter().any(|arg| {
                    let name = match &arg.value.kind {
                        ExprKind::Ident(s) | ExprKind::Str(s) => Some(s.as_str()),
                        _ => None,
                    };
                    matches!(
                        name,
                        Some("unreachable_branch" | "W0463" | "w0463" | "all" | "warnings")
                    )
                })
        })
    }

    /// Audits `f` for provably unreachable `if` / `else` / `match` branches (`W0463`) by
    /// reusing `CheckerCtx::check_fn` in isolated `branch_audit_only` mode.
    pub(crate) fn audit_fn_unreachable_branches(
        &mut self,
        f: &FnDecl,
        impl_attrs: &[Attr],
    ) -> Vec<crate::spec_audit::SpecAuditFinding> {
        if f.is_ghost
            || f.is_comptime
            || !f.type_params.is_empty()
            || Self::has_allow_unreachable_branch(&f.attrs)
            || Self::has_allow_unreachable_branch(impl_attrs)
            || f.attrs.iter().any(|a| a.name == "verify.model_check")
            || (f.body.stmts.is_empty() && f.body.tail.is_none())
        {
            return Vec::new();
        }
        let prev_audit = self.smt.audit_branch_reachability;
        let prev_only = self.smt.branch_audit_only;
        let prev_allow = self.fn_state.cur_allow_unreachable_branch;
        let prev_active = self.fn_state.cur_branch_audit_active;
        let diag_len = self.acc.diagnostics.len();
        let proof_len = self.acc.proofs.len();
        let warn_len = self.acc.warnings.len();
        let kw_len = self.acc.kernel_witnesses.len();
        let farkas_n = self.acc.farkas_kernel_audited;
        let prev_findings = std::mem::take(&mut self.acc.audit_branch_findings);

        self.smt.audit_branch_reachability = true;
        self.smt.branch_audit_only = true;
        self.fn_state.cur_allow_unreachable_branch = false;
        self.check_fn(f);

        let findings = std::mem::replace(&mut self.acc.audit_branch_findings, prev_findings);
        self.acc.diagnostics.truncate(diag_len);
        self.acc.proofs.truncate(proof_len);
        self.acc.warnings.truncate(warn_len);
        self.acc.kernel_witnesses.truncate(kw_len);
        self.acc.farkas_kernel_audited = farkas_n;
        self.smt.audit_branch_reachability = prev_audit;
        self.smt.branch_audit_only = prev_only;
        self.fn_state.cur_allow_unreachable_branch = prev_allow;
        self.fn_state.cur_branch_audit_active = prev_active;
        findings
    }

    fn audit_condition_is_unsat(
        &self,
        cond: &Expr,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> bool {
        let norm = normalize_distinct_for_w0451(self, cond, var_types);
        if matches!(norm.kind, ExprKind::Bool(false))
            || env.has_contradiction().is_some()
            || matches!(env.check_predicate(&norm, None), L0Result::Disproved(_))
        {
            return true;
        }
        if !self.expr_smt_encodable(&norm) {
            return false;
        }
        let mut q = self.new_smt_query();
        q.speculative = true;
        q.need_model = false;
        q.allow_concrete_probe = false;
        q.rlimit = 100_000;
        self.declare_query_vars(&mut q, smt_int_vars);
        for (p, s) in smt_premises {
            let _ = q.add_premise_expr(p, s);
        }
        if !matches!(norm.kind, ExprKind::Bool(true))
            && q.add_premise_expr(&norm, &BTreeMap::new()).is_err()
        {
            return false;
        }
        q.check_premises_unsat_any_stage()
    }

    fn audit_emit_unreachable(&mut self, span: Span, label: &str, detail: String) {
        let fn_name = self.fn_state.cur_fn_name.clone().unwrap_or_default();
        let file = self
            .defs
            .source_files
            .get(span.file_id as usize)
            .cloned()
            .unwrap_or_else(|| "<input>".to_string());
        self.acc.audit_branch_findings.push(crate::spec_audit::SpecAuditFinding {
            kind: crate::spec_audit::SpecAuditKind::UnreachableBranch,
            code: "W0463".into(),
            fn_name: fn_name.clone(),
            file,
            line: span.line,
            col: span.col,
            message: format!(
                "unreachable {} in `{}`: path condition contradicts branch guard",
                label, fn_name
            ),
            detail: Some(detail),
            counterexample: BTreeMap::new(),
        });
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn audit_check_if_branches(
        &mut self,
        expr_id: NodeId,
        cond: &Expr,
        else_branch: Option<&Expr>,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> (bool, bool) {
        if (expr_id.is_valid() && self.smt.audit_desugared_nodes.contains(&expr_id))
            || cond.span.end <= cond.span.start
        {
            return (false, false);
        }
        let mut cond_mut = BTreeSet::new();
        self.collect_mutated_targets_in_expr(cond, var_types, &mut cond_mut);
        if !cond_mut.is_empty() {
            return (false, false);
        }
        let then_unreach =
            self.audit_condition_is_unsat(cond, env, smt_int_vars, smt_premises, var_types);
        let neg_cond = audit_negate(cond);
        let else_unreach = else_branch.is_some()
            && !then_unreach
            && self.audit_condition_is_unsat(&neg_cond, env, smt_int_vars, smt_premises, var_types);
        if then_unreach {
            self.audit_emit_unreachable(
                cond.span,
                "`if` branch",
                format!(
                    "condition `{}` is provably `false` along this path (UNSAT); silence with `@allow(unreachable_branch)`",
                    taut_syntax::ast_helpers::expr_brief(cond)
                ),
            );
        }
        if let Some(eb) = else_branch
            && else_unreach
        {
            self.audit_emit_unreachable(
                eb.span,
                "`else` branch",
                format!(
                    "condition `{}` is provably `true` along this path (`!({})` is UNSAT); silence with `@allow(unreachable_branch)`",
                    taut_syntax::ast_helpers::expr_brief(cond),
                    taut_syntax::ast_helpers::expr_brief(cond)
                ),
            );
        }
        (then_unreach, else_unreach)
    }

    pub(super) fn audit_match_scrutinee_ok(
        &self,
        expr_id: NodeId,
        scrutinee: &Expr,
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> bool {
        if (expr_id.is_valid() && self.smt.audit_desugared_nodes.contains(&expr_id))
            || scrutinee.span.end <= scrutinee.span.start
        {
            return false;
        }
        let mut scr_mut = BTreeSet::new();
        self.collect_mutated_targets_in_expr(scrutinee, var_types, &mut scr_mut);
        scr_mut.is_empty() && self.expr_smt_encodable(scrutinee)
    }

    fn audit_encode_pattern_cond(&self, scrutinee: &Expr, pat: &Pattern) -> (Option<Expr>, Option<String>) {
        match pat {
            Pattern::Wildcard(sp) => (Some(audit_mk(ExprKind::Bool(true), *sp)), None),
            Pattern::Ident(name, sp) => {
                if self.defs.consts.contains_key(name) {
                    return (
                        Some(audit_bin(BinOp::Eq, scrutinee.clone(), audit_mk(ExprKind::Ident(name.clone()), *sp), *sp)),
                        None,
                    );
                }
                let is_variant = name == "None"
                    || self.defs.enums.values().any(|e| e.variants.iter().any(|v| v.name == *name));
                if is_variant {
                    let is_unit = name == "None"
                        || self.smt.adt_registry.lookup_variant(name).is_some_and(|vi| vi.field_sorts.is_empty());
                    return if is_unit {
                        (Some(audit_bin(BinOp::Eq, scrutinee.clone(), audit_mk(ExprKind::Ident(name.clone()), *sp), *sp)), None)
                    } else {
                        (None, None)
                    };
                }
                (Some(audit_mk(ExprKind::Bool(true), *sp)), (name != "_").then(|| name.clone()))
            }
            Pattern::Int(n, sp) => (Some(audit_bin(BinOp::Eq, scrutinee.clone(), audit_mk(ExprKind::Int(*n), *sp), *sp)), None),
            Pattern::Bool(b, sp) => (Some(audit_bin(BinOp::Eq, scrutinee.clone(), audit_mk(ExprKind::Bool(*b), *sp), *sp)), None),
            Pattern::Range { start, end, inclusive, span } => {
                let ge = audit_bin(BinOp::Ge, scrutinee.clone(), audit_mk(ExprKind::Int(*start), *span), *span);
                let hi = audit_bin(if *inclusive { BinOp::Le } else { BinOp::Lt }, scrutinee.clone(), audit_mk(ExprKind::Int(*end), *span), *span);
                (Some(audit_bin(BinOp::And, ge, hi, *span)), None)
            }
            Pattern::ConstRange { start_const, start_int, end_const, end_int, inclusive, span } => {
                let s = match (start_int, start_const) {
                    (Some(n), _) => audit_mk(ExprKind::Int(*n), *span),
                    (None, Some(c)) => audit_mk(ExprKind::Ident(c.clone()), *span),
                    _ => return (None, None),
                };
                let e = match (end_int, end_const) {
                    (Some(n), _) => audit_mk(ExprKind::Int(*n), *span),
                    (None, Some(c)) => audit_mk(ExprKind::Ident(c.clone()), *span),
                    _ => return (None, None),
                };
                let ge = audit_bin(BinOp::Ge, scrutinee.clone(), s, *span);
                let hi = audit_bin(if *inclusive { BinOp::Le } else { BinOp::Lt }, scrutinee.clone(), e, *span);
                (Some(audit_bin(BinOp::And, ge, hi, *span)), None)
            }
            Pattern::Bind { name, pat: inner, .. } => {
                let (c, _) = self.audit_encode_pattern_cond(scrutinee, inner);
                (c, (name != "_").then(|| name.clone()))
            }
            Pattern::Variant { name, binding: None, span } => {
                let is_unit = name == "None"
                    || match name.rsplit_once('.') {
                        Some((en, vn)) => self.smt.adt_registry.lookup_qualified(en, vn).is_some_and(|vi| vi.field_sorts.is_empty()),
                        None => self.smt.adt_registry.lookup_variant(name).is_some_and(|vi| vi.field_sorts.is_empty()),
                    };
                if !is_unit {
                    return (None, None);
                }
                let rhs = match name.rsplit_once('.') {
                    Some((en, vn)) => audit_mk(
                        ExprKind::Field { target: Box::new(audit_mk(ExprKind::Ident(en.to_string()), *span)), field: vn.to_string() },
                        *span,
                    ),
                    None => audit_mk(ExprKind::Ident(name.clone()), *span),
                };
                (Some(audit_bin(BinOp::Eq, scrutinee.clone(), rhs, *span)), None)
            }
            _ => (None, None),
        }
    }

    fn audit_encode_arm_cond(&self, scrutinee: &Expr, arm: &MatchArm) -> Option<Expr> {
        let mut pat_cond: Option<Expr> = None;
        let mut single_binder: Option<String> = None;
        for (idx, p) in arm.patterns.iter().enumerate() {
            let (c_opt, binder) = self.audit_encode_pattern_cond(scrutinee, p);
            let c = c_opt?;
            single_binder = if idx == 0 { binder } else { None };
            pat_cond = Some(match pat_cond {
                None => c,
                Some(acc) => audit_bin(BinOp::Or, acc, c, arm.span),
            });
        }
        let pc = pat_cond?;
        match &arm.guard {
            None => Some(pc),
            Some(g) => {
                let g_sub = match &single_binder {
                    Some(b) => taut_syntax::subst_ident_with_expr(g, b, scrutinee),
                    None => g.clone(),
                };
                self.expr_smt_encodable(&g_sub)
                    .then(|| audit_bin(BinOp::And, pc, g_sub, arm.span))
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn audit_check_match_arm(
        &mut self,
        arm_idx: usize,
        scrutinee: &Expr,
        arm: &MatchArm,
        prior_failed: &[Expr],
        fall_env: &L0Env,
        fall_smt_vars: &BTreeSet<String>,
        fall_premises: &[(Expr, BTreeMap<String, String>)],
        var_types: &BTreeMap<String, TypeExpr>,
    ) -> (bool, Option<Expr>) {
        let arm_cond = self.audit_encode_arm_cond(scrutinee, arm);
        let mut a_env = fall_env.clone();
        let mut a_prems = fall_premises.to_vec();
        for pf in prior_failed {
            a_env.assume_expr(pf, None);
            a_prems.push((pf.clone(), BTreeMap::new()));
        }
        let arm_unreach = if let Some(ref ac) = arm_cond {
            self.audit_condition_is_unsat(ac, &a_env, fall_smt_vars, &a_prems, var_types)
        } else if !prior_failed.is_empty() {
            self.audit_condition_is_unsat(
                &audit_mk(ExprKind::Bool(true), arm.span),
                &a_env,
                fall_smt_vars,
                &a_prems,
                var_types,
            )
        } else {
            false
        };
        if arm_unreach {
            self.audit_emit_unreachable(
                arm.span,
                "`match` arm",
                format!(
                    "match arm #{} is provably unreachable under path condition and prior arms (UNSAT); silence with `@allow(unreachable_branch)`",
                    arm_idx + 1
                ),
            );
        }
        (arm_unreach, arm_cond)
    }
}

pub(super) fn audit_negate(expr: &Expr) -> Expr {
    audit_mk(ExprKind::Unary { op: UnOp::Not, expr: Box::new(expr.clone()) }, expr.span)
}

fn audit_mk(kind: ExprKind, span: Span) -> Expr {
    Expr { kind, span, id: Default::default() }
}

fn audit_bin(op: BinOp, left: Expr, right: Expr, span: Span) -> Expr {
    audit_mk(ExprKind::Binary { op, left: Box::new(left), right: Box::new(right) }, span)
}
