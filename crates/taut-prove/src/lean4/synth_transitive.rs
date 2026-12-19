//! `DEF-83` closed/constant-pinned bitwise `decide` synthesis & `DEF-89` transitive
//! pure-callee unfolding / verified `taut_obl_<callee>_ensures_k` lemma reuse for Lean 4.

use super::synth::{
    eval_const_i64, expr_is_pure_decidable_arith, is_int_or_bool_ty, strip_casts, PureCalleeInfo,
};
use super::RefinedAliasMap;
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::ast::*;
use taut_syntax::subst_expr_map;

fn is_const_scalar_lit(expr: &Expr) -> bool {
    match &strip_casts(expr).kind {
        ExprKind::Int(_) | ExprKind::Bool(_) => true,
        ExprKind::Unary {
            op: UnOp::Neg,
            expr: inner,
        } => matches!(strip_casts(inner).kind, ExprKind::Int(_)),
        _ => false,
    }
}

fn expr_is_closed_decidable_scalar(expr: &Expr, allowed_vars: &BTreeSet<String>) -> bool {
    match &expr.kind {
        ExprKind::Int(_) | ExprKind::Bool(_) => true,
        ExprKind::Ident(s) => allowed_vars.contains(s),
        ExprKind::Cast { expr: inner, .. } | ExprKind::TryCast { expr: inner, .. } => {
            expr_is_closed_decidable_scalar(inner, allowed_vars)
        }
        ExprKind::Call { callee, args }
            if args.is_empty()
                && matches!(&callee.kind, ExprKind::Field { field, .. } if field == "raw") =>
        {
            let ExprKind::Field { target, .. } = &callee.kind else {
                unreachable!()
            };
            expr_is_closed_decidable_scalar(target, allowed_vars)
        }
        ExprKind::Unary { op, expr: inner } => {
            matches!(op, UnOp::Neg | UnOp::Not)
                && expr_is_closed_decidable_scalar(inner, allowed_vars)
        }
        ExprKind::Binary { op, left, right } => {
            matches!(
                op,
                BinOp::Add
                    | BinOp::Sub
                    | BinOp::Mul
                    | BinOp::Div
                    | BinOp::Mod
                    | BinOp::BitAnd
                    | BinOp::BitOr
                    | BinOp::BitXor
                    | BinOp::Shl
                    | BinOp::Shr
                    | BinOp::Eq
                    | BinOp::Ne
                    | BinOp::Lt
                    | BinOp::Le
                    | BinOp::Gt
                    | BinOp::Ge
                    | BinOp::And
                    | BinOp::Or
            ) && expr_is_closed_decidable_scalar(left, allowed_vars)
                && expr_is_closed_decidable_scalar(right, allowed_vars)
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            expr_is_closed_decidable_scalar(cond, allowed_vars)
                && block_is_closed_decidable_scalar(then_block, allowed_vars)
                && else_branch
                    .as_deref()
                    .is_some_and(|e| expr_is_closed_decidable_scalar(e, allowed_vars))
        }
        ExprKind::Block(b) | ExprKind::Wrapping(b) => {
            block_is_closed_decidable_scalar(b, allowed_vars)
        }
        _ => false,
    }
}

fn block_is_closed_decidable_scalar(blk: &Block, allowed_vars: &BTreeSet<String>) -> bool {
    let mut vars = allowed_vars.clone();
    for st in &blk.stmts {
        match st {
            Stmt::Let {
                is_mut: false,
                name,
                value,
                ..
            } => {
                if !expr_is_closed_decidable_scalar(value, &vars) {
                    return false;
                }
                vars.insert(name.clone());
            }
            Stmt::Ghost { .. } | Stmt::Assert { .. } => {}
            _ => return false,
        }
    }
    blk.tail
        .as_deref()
        .is_some_and(|t| expr_is_closed_decidable_scalar(t, &vars))
}

/// Pattern 0 (`DEF-83`): Closed or constant-pinned bitwise/integer functions
/// (e.g. `(0x8000000000000000u64 >> 1u64) == 0x4000000000000000u64`) discharged via `decide`.
pub(super) fn try_synth_closed_bitwise_decide(
    f: &FnDecl,
    ens: &Expr,
    fname: &str,
) -> Option<String> {
    let mut pinned: BTreeSet<String> = BTreeSet::new();
    let mut rewrites: Vec<String> = Vec::new();
    fn unwrap_param_or_raw<'a>(expr: &'a Expr) -> Option<&'a str> {
        let cur = strip_casts(expr);
        match &cur.kind {
            ExprKind::Ident(p) => Some(p.as_str()),
            ExprKind::Call { callee, args } if args.is_empty() => {
                if let ExprKind::Field { target, field } = &callee.kind
                    && field == "raw"
                {
                    return unwrap_param_or_raw(target);
                }
                None
            }
            _ => None,
        }
    }
    for (ridx, req) in f.requires.iter().enumerate() {
        if let ExprKind::Binary {
            op: BinOp::Eq,
            left,
            right,
        } = &req.kind
        {
            if let Some(p) = unwrap_param_or_raw(left)
                && is_const_scalar_lit(right)
                && f.params.iter().any(|fp| fp.name == p)
                && pinned.insert(p.to_string())
            {
                rewrites.push(format!("h_req_{}", ridx));
            } else if let Some(p) = unwrap_param_or_raw(right)
                && is_const_scalar_lit(left)
                && f.params.iter().any(|fp| fp.name == p)
                && pinned.insert(p.to_string())
            {
                rewrites.push(format!("← h_req_{}", ridx));
            }
        }
    }
    if f.params.iter().any(|p| !pinned.contains(&p.name)) {
        return None;
    }
    if !block_is_closed_decidable_scalar(&f.body, &pinned) {
        return None;
    }
    let mut ens_vars = pinned.clone();
    ens_vars.insert("result".into());
    if !expr_is_closed_decidable_scalar(ens, &ens_vars) {
        return None;
    }
    // DEF-106: Use `<;>` combinators so if `dsimp only` or `rw` already closes a reflexive
    // constant equality (e.g. `0xBF00 = 0xBF00` in Lean 4.36+), `decide` runs on 0 remaining
    // goals cleanly instead of failing with `error: No goals to be solved`.
    if rewrites.is_empty() {
        Some(format!("by\n  dsimp only [{}] <;> decide", fname))
    } else {
        Some(format!(
            "by\n  dsimp only [{}] <;> rw [{}] <;> decide",
            fname,
            rewrites.join(", ")
        ))
    }
}

fn collapse_pure_block_to_expr(blk: &Block) -> Option<Expr> {
    let mut env = BTreeMap::new();
    for st in &blk.stmts {
        match st {
            Stmt::Let {
                is_mut: false,
                name,
                value,
                ..
            } => {
                let sv = subst_expr_map(value, &env);
                env.insert(name.clone(), sv);
            }
            Stmt::Ghost { .. } | Stmt::Assert { .. } => {}
            _ => return None,
        }
    }
    let tail = blk.tail.as_deref()?;
    Some(subst_expr_map(tail, &env))
}

pub(super) fn inline_pure_callees_block(
    blk: &Block,
    pure_callees: &BTreeMap<String, PureCalleeInfo<'_>>,
    distinct_types: &BTreeSet<String>,
    depth: usize,
    unfolded: &mut Vec<String>,
) -> Block {
    let mut new_stmts = Vec::with_capacity(blk.stmts.len());
    for st in &blk.stmts {
        match st {
            Stmt::Let {
                is_mut,
                name,
                ty,
                value,
                span,
            } => {
                new_stmts.push(Stmt::Let {
                    is_mut: *is_mut,
                    name: name.clone(),
                    ty: ty.clone(),
                    value: inline_pure_callees_expr(
                        value,
                        pure_callees,
                        distinct_types,
                        depth,
                        unfolded,
                    ),
                    span: *span,
                });
            }
            other => new_stmts.push(other.clone()),
        }
    }
    let new_tail = blk.tail.as_ref().map(|t| {
        Box::new(inline_pure_callees_expr(
            t,
            pure_callees,
            distinct_types,
            depth,
            unfolded,
        ))
    });
    Block {
        stmts: new_stmts,
        tail: new_tail,
        span: blk.span,
    }
}

pub(super) fn inline_pure_callees_expr(
    expr: &Expr,
    pure_callees: &BTreeMap<String, PureCalleeInfo<'_>>,
    distinct_types: &BTreeSet<String>,
    depth: usize,
    unfolded: &mut Vec<String>,
) -> Expr {
    if depth >= 3 {
        return expr.clone();
    }
    match &expr.kind {
        ExprKind::Call { callee, args } => {
            let inlined_args: Vec<Expr> = args
                .iter()
                .map(|a| {
                    inline_pure_callees_expr(
                        &a.value,
                        pure_callees,
                        distinct_types,
                        depth,
                        unfolded,
                    )
                })
                .collect();
            if let ExprKind::Lambda { params, body, .. } = &callee.kind
                && params.len() == inlined_args.len()
                && params.iter().all(|p| !p.is_inout)
            {
                let mut subst_map = BTreeMap::new();
                for (lp, a) in params.iter().zip(inlined_args.into_iter()) {
                    subst_map.insert(lp.name.clone(), a);
                }
                let reduced = subst_expr_map(body, &subst_map);
                return inline_pure_callees_expr(
                    &reduced,
                    pure_callees,
                    distinct_types,
                    depth + 1,
                    unfolded,
                );
            }
            if let ExprKind::Field { target, field } = &callee.kind {
                if field == "raw" && inlined_args.is_empty() {
                    return inline_pure_callees_expr(
                        target,
                        pure_callees,
                        distinct_types,
                        depth,
                        unfolded,
                    );
                }
                if (field == "from" || field == "new") && inlined_args.len() == 1 {
                    if let ExprKind::Ident(tn) = &target.kind
                        && distinct_types.contains(tn)
                    {
                        return inlined_args[0].clone();
                    }
                }
            }
            let callee_info_opt: Option<(&PureCalleeInfo<'_>, Vec<Expr>)> = match &callee.kind {
                ExprKind::Ident(cn) => pure_callees
                    .get(cn)
                    .filter(|ci| ci.fn_decl.params.len() == inlined_args.len())
                    .map(|ci| (ci, inlined_args.clone())),
                ExprKind::Field { target, field } => {
                    if let ExprKind::Ident(tn) = &target.kind {
                        let key = format!("{}::{}", tn, field);
                        if let Some(ci) = pure_callees
                            .get(&key)
                            .filter(|ci| ci.fn_decl.params.len() == inlined_args.len())
                        {
                            Some((ci, inlined_args.clone()))
                        } else {
                            let mut recv_args = vec![inline_pure_callees_expr(
                                target,
                                pure_callees,
                                distinct_types,
                                depth,
                                unfolded,
                            )];
                            recv_args.extend(inlined_args.clone());
                            pure_callees
                                .get(field)
                                .filter(|ci| {
                                    ci.fn_decl.params.len() == recv_args.len()
                                        && ci
                                            .fn_decl
                                            .params
                                            .first()
                                            .is_some_and(|p| p.name == "self")
                                })
                                .map(|ci| (ci, recv_args))
                        }
                    } else {
                        let mut recv_args = vec![inline_pure_callees_expr(
                            target,
                            pure_callees,
                            distinct_types,
                            depth,
                            unfolded,
                        )];
                        recv_args.extend(inlined_args.clone());
                        pure_callees
                            .get(field)
                            .filter(|ci| {
                                ci.fn_decl.params.len() == recv_args.len()
                                    && ci.fn_decl.params.first().is_some_and(|p| p.name == "self")
                            })
                            .map(|ci| (ci, recv_args))
                    }
                }
                _ => None,
            };
            if let Some((ci, bound_args)) = callee_info_opt
                && let Some(callee_expr) = collapse_pure_block_to_expr(&ci.fn_decl.body)
            {
                if !unfolded.contains(&ci.lean_name) {
                    unfolded.push(ci.lean_name.clone());
                }
                let mut subst_map = BTreeMap::new();
                for (p, a) in ci.fn_decl.params.iter().zip(bound_args.into_iter()) {
                    subst_map.insert(p.name.clone(), a);
                }
                let substituted = subst_expr_map(&callee_expr, &subst_map);
                return inline_pure_callees_expr(
                    &substituted,
                    pure_callees,
                    distinct_types,
                    depth + 1,
                    unfolded,
                );
            }
            Expr {
                kind: ExprKind::Call {
                    callee: Box::new(inline_pure_callees_expr(
                        callee,
                        pure_callees,
                        distinct_types,
                        depth,
                        unfolded,
                    )),
                    args: args
                        .iter()
                        .zip(inlined_args.into_iter())
                        .map(|(a, v)| CallArg {
                            name: a.name.clone(),
                            value: v,
                        })
                        .collect(),
                },
                span: expr.span,
                id: expr.id,
            }
        }
        ExprKind::Binary { op, left, right } => Expr {
            kind: ExprKind::Binary {
                op: *op,
                left: Box::new(inline_pure_callees_expr(
                    left,
                    pure_callees,
                    distinct_types,
                    depth,
                    unfolded,
                )),
                right: Box::new(inline_pure_callees_expr(
                    right,
                    pure_callees,
                    distinct_types,
                    depth,
                    unfolded,
                )),
            },
            span: expr.span,
            id: expr.id,
        },
        ExprKind::Unary { op, expr: inner } => Expr {
            kind: ExprKind::Unary {
                op: *op,
                expr: Box::new(inline_pure_callees_expr(
                    inner,
                    pure_callees,
                    distinct_types,
                    depth,
                    unfolded,
                )),
            },
            span: expr.span,
            id: expr.id,
        },
        ExprKind::Cast { expr: inner, ty, mode } => Expr {
            kind: ExprKind::Cast {
                expr: Box::new(inline_pure_callees_expr(
                    inner,
                    pure_callees,
                    distinct_types,
                    depth,
                    unfolded,
                )),
                ty: ty.clone(),
                mode: *mode,
            },
            span: expr.span,
            id: expr.id,
        },
        ExprKind::MatchPred { scrutinee, patterns } => Expr {
            kind: ExprKind::MatchPred {
                scrutinee: Box::new(inline_pure_callees_expr(
                    scrutinee,
                    pure_callees,
                    distinct_types,
                    depth,
                    unfolded,
                )),
                patterns: patterns.clone(),
            },
            span: expr.span,
            id: expr.id,
        },
        ExprKind::Match { scrutinee, arms } => Expr {
            kind: ExprKind::Match {
                scrutinee: Box::new(inline_pure_callees_expr(
                    scrutinee,
                    pure_callees,
                    distinct_types,
                    depth,
                    unfolded,
                )),
                arms: arms
                    .iter()
                    .map(|arm| MatchArm {
                        patterns: arm.patterns.clone(),
                        guard: arm.guard.as_ref().map(|g| {
                            inline_pure_callees_expr(g, pure_callees, distinct_types, depth, unfolded)
                        }),
                        body: inline_pure_callees_expr(
                            &arm.body,
                            pure_callees,
                            distinct_types,
                            depth,
                            unfolded,
                        ),
                        span: arm.span,
                    })
                    .collect(),
            },
            span: expr.span,
            id: expr.id,
        },
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => Expr {
            kind: ExprKind::If {
                cond: Box::new(inline_pure_callees_expr(
                    cond,
                    pure_callees,
                    distinct_types,
                    depth,
                    unfolded,
                )),
                then_block: inline_pure_callees_block(
                    then_block,
                    pure_callees,
                    distinct_types,
                    depth,
                    unfolded,
                ),
                else_branch: else_branch.as_ref().map(|e| {
                    Box::new(inline_pure_callees_expr(
                        e,
                        pure_callees,
                        distinct_types,
                        depth,
                        unfolded,
                    ))
                }),
            },
            span: expr.span,
            id: expr.id,
        },
        ExprKind::Block(b) => Expr {
            kind: ExprKind::Block(inline_pure_callees_block(
                b,
                pure_callees,
                distinct_types,
                depth,
                unfolded,
            )),
            span: expr.span,
            id: expr.id,
        },
        ExprKind::Wrapping(b) => Expr {
            kind: ExprKind::Wrapping(inline_pure_callees_block(
                b,
                pure_callees,
                distinct_types,
                depth,
                unfolded,
            )),
            span: expr.span,
            id: expr.id,
        },
        _ => expr.clone(),
    }
}

/// Inlines transitive pure callees across `f.body`, `f.requires`, inline parameter predicates,
/// type-domain `where` refinements, and `ens`, returning the inlined `FnDecl`, inlined `ens`,
/// and the ordered list of extra unfolded callee Lean names (excluding the caller itself).
pub(super) fn inline_pure_callees_for_fn(
    f: &FnDecl,
    ens: &Expr,
    domain_resolver: &super::TypeDomainResolver,
    pure_callees: &BTreeMap<String, PureCalleeInfo<'_>>,
    distinct_types: &BTreeSet<String>,
) -> (FnDecl, Expr, Vec<String>) {
    let mut extra: Vec<String> = Vec::new();
    let mut f_inlined = f.clone();
    f_inlined.body = inline_pure_callees_block(&f.body, pure_callees, distinct_types, 0, &mut extra);
    f_inlined.requires = f
        .requires
        .iter()
        .map(|r| inline_pure_callees_expr(r, pure_callees, distinct_types, 0, &mut extra))
        .collect();
    for p in &mut f_inlined.params {
        if let Some(pred) = &p.predicate {
            p.predicate = Some(inline_pure_callees_expr(
                pred,
                pure_callees,
                distinct_types,
                0,
                &mut extra,
            ));
        }
        let dom = domain_resolver.resolve(&p.ty);
        for r in &dom.refinements {
            let _ = inline_pure_callees_expr(r, pure_callees, distinct_types, 0, &mut extra);
        }
    }
    let inlined_ens = inline_pure_callees_expr(ens, pure_callees, distinct_types, 0, &mut extra);
    (f_inlined, inlined_ens, extra)
}

/// DEF-89 Strategy 2: When a caller combines calls to already-verified pure callees
/// (`taut_obl_<callee>_ensures_k`) with decidable arithmetic, inject `have _h_callee_i := ...`
/// so Lean's `omega` discharges the wrapper without unfolding the callee's body.
pub(super) fn try_synth_callee_ensures_lemma_reuse(
    f: &FnDecl,
    ens: &Expr,
    fname: &str,
    refined_aliases: &RefinedAliasMap,
    domain_resolver: &super::TypeDomainResolver,
    pure_callees: &BTreeMap<String, PureCalleeInfo<'_>>,
    render_ctx: &super::LeanRenderCtx<'_>,
) -> Option<String> {
    if !f
        .params
        .iter()
        .all(|p| is_int_or_bool_ty(&p.ty, refined_aliases))
    {
        return None;
    }
    if !f
        .ret_ty
        .as_ref()
        .is_some_and(|rt| is_int_or_bool_ty(rt, refined_aliases))
    {
        return None;
    }
    if !expr_is_pure_decidable_arith(ens, true) {
        return None;
    }
    if !f
        .requires
        .iter()
        .all(|r| expr_is_pure_decidable_arith(r, true))
    {
        return None;
    }
    let body_expr = collapse_pure_block_to_expr(&f.body)?;
    let mut have_lines: Vec<String> = Vec::new();
    let mut have_names: Vec<String> = Vec::new();
    let mut seen_haves: BTreeSet<String> = BTreeSet::new();

    fn collect_verified_calls(
        expr: &Expr,
        domain_resolver: &super::TypeDomainResolver,
        pure_callees: &BTreeMap<String, PureCalleeInfo<'_>>,
        render_ctx: &super::LeanRenderCtx<'_>,
        have_lines: &mut Vec<String>,
        have_names: &mut Vec<String>,
        seen_haves: &mut BTreeSet<String>,
    ) -> bool {
        match &expr.kind {
            ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Ident(_) => true,
            ExprKind::Cast { expr: inner, .. } | ExprKind::Unary { expr: inner, .. } => {
                collect_verified_calls(
                    inner,
                    domain_resolver,
                    pure_callees,
                    render_ctx,
                    have_lines,
                    have_names,
                    seen_haves,
                )
            }
            ExprKind::Binary { op, left, right } => {
                matches!(
                    op,
                    BinOp::Add
                        | BinOp::Sub
                        | BinOp::Mul
                        | BinOp::Eq
                        | BinOp::Ne
                        | BinOp::Lt
                        | BinOp::Le
                        | BinOp::Gt
                        | BinOp::Ge
                        | BinOp::And
                        | BinOp::Or
                ) && collect_verified_calls(
                    left,
                    domain_resolver,
                    pure_callees,
                    render_ctx,
                    have_lines,
                    have_names,
                    seen_haves,
                ) && collect_verified_calls(
                    right,
                    domain_resolver,
                    pure_callees,
                    render_ctx,
                    have_lines,
                    have_names,
                    seen_haves,
                )
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                collect_verified_calls(
                    cond,
                    domain_resolver,
                    pure_callees,
                    render_ctx,
                    have_lines,
                    have_names,
                    seen_haves,
                ) && then_block.tail.as_deref().is_some_and(|t| {
                    then_block.stmts.is_empty()
                        && collect_verified_calls(
                            t,
                            domain_resolver,
                            pure_callees,
                            render_ctx,
                            have_lines,
                            have_names,
                            seen_haves,
                        )
                }) && else_branch.as_deref().is_some_and(|e| {
                    collect_verified_calls(
                        e,
                        domain_resolver,
                        pure_callees,
                        render_ctx,
                        have_lines,
                        have_names,
                        seen_haves,
                    )
                })
            }
            ExprKind::Call { callee, args } => {
                let ExprKind::Ident(cn) = &callee.kind else {
                    return false;
                };
                let Some(ci) = pure_callees.get(cn) else {
                    return false;
                };
                if ci.verified_ensures.is_empty()
                    || ci.fn_decl.params.len() != args.len()
                    || !ci.fn_decl.requires.is_empty()
                    || ci.fn_decl.params.iter().any(|p| {
                        p.predicate.is_some() || {
                            let d = domain_resolver.resolve(&p.ty);
                            d.has_alias_refinements() || d.has_lean_elem_constraints()
                        }
                    })
                {
                    return false;
                }
                for a in args {
                    if !collect_verified_calls(
                        &a.value,
                        domain_resolver,
                        pure_callees,
                        render_ctx,
                        have_lines,
                        have_names,
                        seen_haves,
                    ) {
                        return false;
                    }
                }
                let arg_strs: Vec<String> = args
                    .iter()
                    .map(|a| {
                        format!(
                            "({})",
                            super::render_lean_expr_with_ctx(&a.value, false, render_ctx)
                        )
                    })
                    .collect();
                for (thm, _) in &ci.verified_ensures {
                    let app = if arg_strs.is_empty() {
                        thm.clone()
                    } else {
                        format!("{} {}", thm, arg_strs.join(" "))
                    };
                    if seen_haves.insert(app.clone()) {
                        let hname = format!("_h_callee_{}", have_names.len());
                        have_lines.push(format!("  have {} := {}", hname, app));
                        have_lines.push(format!("  dsimp only at {}", hname));
                        have_names.push(hname);
                    }
                }
                true
            }
            _ => false,
        }
    }

    if !collect_verified_calls(
        &body_expr,
        domain_resolver,
        pure_callees,
        render_ctx,
        &mut have_lines,
        &mut have_names,
        &mut seen_haves,
    ) || have_names.is_empty()
    {
        return None;
    }
    let exacts = have_names
        .iter()
        .map(|h| format!("exact {}", h))
        .collect::<Vec<_>>()
        .join(" | ");
    Some(format!(
        "by\n  dsimp only [{}]\n{}\n  repeat (first | {} | omega | split | decide)",
        fname,
        have_lines.join("\n"),
        exacts
    ))
}

fn ens_implied_by_result_range(
    expr: &Expr,
    lo: i128,
    hi: i128,
    consts: &BTreeMap<String, i64>,
) -> bool {
    match &expr.kind {
        ExprKind::Binary {
            op: BinOp::And,
            left,
            right,
        } => {
            ens_implied_by_result_range(left, lo, hi, consts)
                && ens_implied_by_result_range(right, lo, hi, consts)
        }
        ExprKind::Binary { op, left, right } => {
            let l_is_res = matches!(&strip_casts(left).kind, ExprKind::Ident(s) if s == "result");
            let r_is_res = matches!(&strip_casts(right).kind, ExprKind::Ident(s) if s == "result");
            if l_is_res
                && let Some(c) = eval_const_i64(right, consts)
            {
                let ci = c as i128;
                return match op {
                    BinOp::Le => hi <= ci,
                    BinOp::Lt => hi < ci,
                    BinOp::Ge => lo >= ci,
                    BinOp::Gt => lo > ci,
                    _ => false,
                };
            }
            if r_is_res
                && let Some(c) = eval_const_i64(left, consts)
            {
                let ci = c as i128;
                return match op {
                    BinOp::Ge => hi <= ci,
                    BinOp::Gt => hi < ci,
                    BinOp::Le => lo >= ci,
                    BinOp::Lt => lo > ci,
                    _ => false,
                };
            }
            false
        }
        _ => false,
    }
}

pub(super) fn try_synth_shr_bounds_proof(
    f: &FnDecl,
    ens: &Expr,
    combined_unfold: &str,
    consts: &BTreeMap<String, i64>,
    render_ctx: &super::LeanRenderCtx<'_>,
) -> Option<String> {
    if !f.body.stmts.is_empty() {
        return None;
    }
    let tail = f.body.tail.as_deref()?;
    let ExprKind::Binary {
        op: BinOp::Shr,
        left,
        right,
    } = &strip_casts(tail).kind
    else {
        return None;
    };
    let shift_amt = eval_const_i64(right, consts)?;
    let is_u = super::pkg_export::expr_is_unsigned_int(left, render_ctx);
    let is_32 = super::pkg_export::expr_is_32bit_ptr_size(left, render_ctx);
    let (lemma, lo, hi) = if is_32 && is_u && (0..=32).contains(&shift_amt) {
        ("taut_ushr32_bounds", 0i128, (1i128 << (32 - shift_amt)) - 1)
    } else if is_32 && !is_u && (0..=31).contains(&shift_amt) {
        let half = 1i128 << (31 - shift_amt);
        ("taut_shr32_bounds", -half, half - 1)
    } else if !is_32 && is_u && (1..=64).contains(&shift_amt) {
        ("taut_ushr64_bounds", 0i128, (1i128 << (64 - shift_amt)) - 1)
    } else if !is_32 && !is_u && (0..=63).contains(&shift_amt) {
        let half = 1i128 << (63 - shift_amt);
        ("taut_shr64_bounds", -half, half - 1)
    } else {
        return None;
    };
    if !ens_implied_by_result_range(ens, lo, hi, consts) {
        return None;
    }
    let left_lean = super::render_lean_expr_with_ctx(left, false, render_ctx);
    Some(format!(
        "by\n  dsimp only [{}]\n  have _h_shr := {} ({}) {} (by omega) (by omega)\n  simp only [Int.toNat] at _h_shr\n  omega",
        combined_unfold, lemma, left_lean, shift_amt
    ))
}
