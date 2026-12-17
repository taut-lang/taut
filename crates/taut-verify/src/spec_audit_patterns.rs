//! Pure pattern-encoding, bound-variable collection, and nominal-wrapper normalization helpers
//! shared by the `--audit-specs` unreachable-branch walker (`spec_audit_branches.rs`).

use crate::checker::CheckerCtx;
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::{BinOp, CallArg, Expr, ExprKind, MatchArm, Pattern, Span, TypeExpr, UnOp};

pub(crate) fn mk_expr(kind: ExprKind, span: Span) -> Expr {
    Expr { kind, span, id: Default::default() }
}

pub(crate) fn negate_expr(expr: &Expr) -> Expr {
    mk_expr(ExprKind::Unary { op: UnOp::Not, expr: Box::new(expr.clone()) }, expr.span)
}

pub(crate) fn make_bin(op: BinOp, left: Expr, right: Expr, span: Span) -> Expr {
    mk_expr(ExprKind::Binary { op, left: Box::new(left), right: Box::new(right) }, span)
}

fn substitute_ident_in_expr(expr: &Expr, name: &str, replacement: &Expr) -> Expr {
    let kind = match &expr.kind {
        ExprKind::Ident(s) if s == name => return replacement.clone(),
        ExprKind::Binary { op, left, right } => ExprKind::Binary {
            op: *op,
            left: Box::new(substitute_ident_in_expr(left, name, replacement)),
            right: Box::new(substitute_ident_in_expr(right, name, replacement)),
        },
        ExprKind::Unary { op, expr: inner } => ExprKind::Unary {
            op: *op,
            expr: Box::new(substitute_ident_in_expr(inner, name, replacement)),
        },
        ExprKind::Field { target, field } => ExprKind::Field {
            target: Box::new(substitute_ident_in_expr(target, name, replacement)),
            field: field.clone(),
        },
        ExprKind::TupleIndex { target, index } => ExprKind::TupleIndex {
            target: Box::new(substitute_ident_in_expr(target, name, replacement)),
            index: *index,
        },
        ExprKind::Call { callee, args } => ExprKind::Call {
            callee: Box::new(substitute_ident_in_expr(callee, name, replacement)),
            args: args
                .iter()
                .map(|a| CallArg {
                    name: a.name.clone(),
                    value: substitute_ident_in_expr(&a.value, name, replacement),
                })
                .collect(),
        },
        other => other.clone(),
    };
    Expr { kind, span: expr.span, id: expr.id }
}

/// Normalizes zero-cost nominal `type` wrappers (`p.raw()` -> `p`) for L0/SMT branch checking.
pub(crate) fn normalize_distinct_expr(
    ctx: &CheckerCtx,
    expr: &Expr,
    var_types: &BTreeMap<String, TypeExpr>,
) -> Expr {
    let kind = match &expr.kind {
        ExprKind::Call { callee, args } => {
            if let ExprKind::Field { target, field } = &callee.kind
                && field == "raw"
                && args.is_empty()
            {
                let recv_ty = ctx.infer_expr_type(target, var_types);
                if let TypeExpr::Named { name, .. } = ctx.resolve_base_type(&recv_ty)
                    && ctx.defs.type_aliases.get(&name).is_some_and(|ta| ta.is_distinct)
                {
                    return normalize_distinct_expr(ctx, target, var_types);
                }
            }
            ExprKind::Call {
                callee: Box::new(normalize_distinct_expr(ctx, callee, var_types)),
                args: args
                    .iter()
                    .map(|a| CallArg {
                        name: a.name.clone(),
                        value: normalize_distinct_expr(ctx, &a.value, var_types),
                    })
                    .collect(),
            }
        }
        ExprKind::Binary { op, left, right } => ExprKind::Binary {
            op: *op,
            left: Box::new(normalize_distinct_expr(ctx, left, var_types)),
            right: Box::new(normalize_distinct_expr(ctx, right, var_types)),
        },
        ExprKind::Unary { op, expr: inner } => ExprKind::Unary {
            op: *op,
            expr: Box::new(normalize_distinct_expr(ctx, inner, var_types)),
        },
        other => other.clone(),
    };
    Expr { kind, span: expr.span, id: expr.id }
}

fn is_known_unit_or_const_ident(ctx: &CheckerCtx, name: &str) -> bool {
    name == "None"
        || ctx.defs.consts.contains_key(name)
        || ctx.defs.enums.values().any(|e| e.variants.iter().any(|v| v.name == *name))
}

/// Collects every variable name bound by `pat` (including payload, tuple, record, and `@` bindings).
pub(crate) fn collect_pattern_bound_vars(ctx: &CheckerCtx, pat: &Pattern, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::Ident(n, _) if n != "_" && !is_known_unit_or_const_ident(ctx, n) => {
            out.insert(n.clone());
        }
        Pattern::Variant { binding: Some(b), .. } if b != "_" => {
            out.insert(b.clone());
        }
        Pattern::VariantMulti { patterns, .. } | Pattern::Tuple(patterns, _) => {
            for p in patterns {
                collect_pattern_bound_vars(ctx, p, out);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_pattern_bound_vars(ctx, p, out);
            }
        }
        Pattern::Bind { name, pat, .. } => {
            if name != "_" {
                out.insert(name.clone());
            }
            collect_pattern_bound_vars(ctx, pat, out);
        }
        _ => {}
    }
}

/// Encodes a single `Pattern` against `scrutinee` into an exact boolean `Expr` when supported.
fn encode_pattern_cond(
    ctx: &CheckerCtx,
    scrutinee: &Expr,
    pat: &Pattern,
) -> (Option<Expr>, Option<String>) {
    match pat {
        Pattern::Wildcard(sp) => (Some(mk_expr(ExprKind::Bool(true), *sp)), None),
        Pattern::Ident(name, sp) => {
            if ctx.defs.consts.contains_key(name) {
                return (
                    Some(make_bin(BinOp::Eq, scrutinee.clone(), mk_expr(ExprKind::Ident(name.clone()), *sp), *sp)),
                    None,
                );
            }
            let is_known_variant = name == "None"
                || ctx.defs.enums.values().any(|e| e.variants.iter().any(|v| v.name == *name));
            if is_known_variant {
                let unit_var = name == "None"
                    || ctx.smt.adt_registry.lookup_variant(name).is_some_and(|vi| vi.field_sorts.is_empty());
                if unit_var {
                    return (
                        Some(make_bin(BinOp::Eq, scrutinee.clone(), mk_expr(ExprKind::Ident(name.clone()), *sp), *sp)),
                        None,
                    );
                }
                return (None, None);
            }
            (Some(mk_expr(ExprKind::Bool(true), *sp)), (name != "_").then(|| name.clone()))
        }
        Pattern::Int(n, sp) => (
            Some(make_bin(BinOp::Eq, scrutinee.clone(), mk_expr(ExprKind::Int(*n), *sp), *sp)),
            None,
        ),
        Pattern::Bool(b, sp) => (
            Some(make_bin(BinOp::Eq, scrutinee.clone(), mk_expr(ExprKind::Bool(*b), *sp), *sp)),
            None,
        ),
        Pattern::Range { start, end, inclusive, span } => {
            let ge = make_bin(BinOp::Ge, scrutinee.clone(), mk_expr(ExprKind::Int(*start), *span), *span);
            let upper = make_bin(
                if *inclusive { BinOp::Le } else { BinOp::Lt },
                scrutinee.clone(),
                mk_expr(ExprKind::Int(*end), *span),
                *span,
            );
            (Some(make_bin(BinOp::And, ge, upper, *span)), None)
        }
        Pattern::ConstRange { start_const, start_int, end_const, end_int, inclusive, span } => {
            let s_expr = match (start_int, start_const) {
                (Some(n), _) => mk_expr(ExprKind::Int(*n), *span),
                (None, Some(c)) => mk_expr(ExprKind::Ident(c.clone()), *span),
                _ => return (None, None),
            };
            let e_expr = match (end_int, end_const) {
                (Some(n), _) => mk_expr(ExprKind::Int(*n), *span),
                (None, Some(c)) => mk_expr(ExprKind::Ident(c.clone()), *span),
                _ => return (None, None),
            };
            let ge = make_bin(BinOp::Ge, scrutinee.clone(), s_expr, *span);
            let upper = make_bin(
                if *inclusive { BinOp::Le } else { BinOp::Lt },
                scrutinee.clone(),
                e_expr,
                *span,
            );
            (Some(make_bin(BinOp::And, ge, upper, *span)), None)
        }
        Pattern::Bind { name, pat: inner, .. } => {
            let (cond, _) = encode_pattern_cond(ctx, scrutinee, inner);
            (cond, (name != "_").then(|| name.clone()))
        }
        Pattern::Variant { name, binding: None, span } => {
            let is_unit = name == "None"
                || if let Some((en, vn)) = name.rsplit_once('.') {
                    ctx.smt.adt_registry.lookup_qualified(en, vn).is_some_and(|vi| vi.field_sorts.is_empty())
                } else {
                    ctx.smt.adt_registry.lookup_variant(name).is_some_and(|vi| vi.field_sorts.is_empty())
                };
            if !is_unit {
                return (None, None);
            }
            let rhs = if let Some((en, vn)) = name.rsplit_once('.') {
                mk_expr(
                    ExprKind::Field {
                        target: Box::new(mk_expr(ExprKind::Ident(en.to_string()), *span)),
                        field: vn.to_string(),
                    },
                    *span,
                )
            } else {
                mk_expr(ExprKind::Ident(name.clone()), *span)
            };
            (Some(make_bin(BinOp::Eq, scrutinee.clone(), rhs, *span)), None)
        }
        _ => (None, None),
    }
}

/// Encodes a `MatchArm` into `(Option<exact_cond>, Option<simple_binder>)`.
pub(crate) fn encode_arm_exact_cond(
    ctx: &CheckerCtx,
    scrutinee: &Expr,
    arm: &MatchArm,
) -> (Option<Expr>, Option<String>) {
    if arm.patterns.is_empty() {
        return (None, None);
    }
    let mut pat_cond: Option<Expr> = None;
    let mut single_binder: Option<String> = None;
    for (idx, p) in arm.patterns.iter().enumerate() {
        let (c_opt, binder) = encode_pattern_cond(ctx, scrutinee, p);
        let Some(c) = c_opt else {
            return (None, None);
        };
        single_binder = if idx == 0 { binder } else { None };
        pat_cond = Some(match pat_cond {
            None => c,
            Some(acc) => make_bin(BinOp::Or, acc, c, arm.span),
        });
    }
    let Some(pc) = pat_cond else {
        return (None, None);
    };
    let cond = match &arm.guard {
        None => Some(pc),
        Some(g) => {
            let g_sub = match &single_binder {
                Some(b) => substitute_ident_in_expr(g, b, scrutinee),
                None => g.clone(),
            };
            ctx.expr_smt_encodable(&g_sub)
                .then(|| make_bin(BinOp::And, pc, g_sub, arm.span))
        }
    };
    (cond, single_binder)
}
