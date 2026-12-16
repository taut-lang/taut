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
        if !cur_fn.type_params.is_empty()
            || !self.fn_state.cur_type_params.is_empty()
            || cur_fn.is_comptime
            || cur_fn.is_ghost
            || cur_fn.is_unsafe
            || cur_fn.is_test
            || self.fn_state.in_ghost
            || self.fn_state.in_unsafe
            || self.fn_state.cur_allow_redundant_check
            || has_allow_redundant_check(&cur_fn.attrs)
            || cond.span.end <= cond.span.start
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
        {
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
            counterexample: BTreeMap::new(),
        });

        if can_fold {
            self.acc.hir.const_if_conds.insert(expr_id, always_val);
        }
    }
}
