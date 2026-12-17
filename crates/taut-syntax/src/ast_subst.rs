//! Exhaustive, shadowing-aware AST type and identifier substitution helpers.
//!
//! Every routine matches ALL variants of `Stmt`, `ExprKind`, and `TypeExpr` explicitly
//! (zero `_ =>` wildcards) so adding a new AST variant triggers a compile-time error.

use crate::ast::*;
use crate::ast_visit::collect_pattern_bound_vars;
use crate::span::Span;
use std::collections::{BTreeMap, BTreeSet};

/// Exhaustively substitutes type parameter names in `ty` according to `subst`,
/// including associated-type projections (`T.Item` -> `Concrete.Item`).
pub fn subst_type_expr(ty: &TypeExpr, subst: &BTreeMap<String, TypeExpr>) -> TypeExpr {
    if subst.is_empty() {
        return ty.clone();
    }
    match ty {
        TypeExpr::Named { name, version, args, span } => {
            if args.is_empty() {
                if let Some(rep) = subst.get(name) {
                    return rep.clone();
                }
                if let Some((head, assoc)) = name.split_once('.')
                    && let Some(TypeExpr::Named { name: hname, args: hargs, .. }) = subst.get(head)
                    && hargs.is_empty()
                {
                    return TypeExpr::Named {
                        name: format!("{hname}.{assoc}"),
                        version: None,
                        args: Vec::new(),
                        span: *span,
                    };
                }
            }
            TypeExpr::Named {
                name: name.clone(),
                version: version.clone(),
                args: args.iter().map(|a| subst_type_expr(a, subst)).collect(),
                span: *span,
            }
        }
        TypeExpr::Dyn { interface, args, span } => TypeExpr::Dyn {
            interface: interface.clone(),
            args: args.iter().map(|a| subst_type_expr(a, subst)).collect(),
            span: *span,
        },
        TypeExpr::Tuple(elems, span) => {
            TypeExpr::Tuple(elems.iter().map(|e| subst_type_expr(e, subst)).collect(), *span)
        }
        TypeExpr::Fn { params, ret, effects, contract, span } => TypeExpr::Fn {
            params: params.iter().map(|p| subst_type_expr(p, subst)).collect(),
            ret: ret.as_ref().map(|r| Box::new(subst_type_expr(r, subst))),
            effects: effects.clone(),
            contract: contract.clone(),
            span: *span,
        },
        TypeExpr::Array { elem, len, span } => TypeExpr::Array {
            elem: Box::new(subst_type_expr(elem, subst)),
            len: *len,
            span: *span,
        },
    }
}

/// Returns a copy of `ty` with all `Span`s normalized to `Span::default()` for canonical interning.
pub fn strip_type_expr_spans(ty: &TypeExpr) -> TypeExpr {
    match ty {
        TypeExpr::Named { name, version, args, .. } => TypeExpr::Named {
            name: name.clone(),
            version: version.clone(),
            args: args.iter().map(strip_type_expr_spans).collect(),
            span: Span::default(),
        },
        TypeExpr::Dyn { interface, args, .. } => TypeExpr::Dyn {
            interface: interface.clone(),
            args: args.iter().map(strip_type_expr_spans).collect(),
            span: Span::default(),
        },
        TypeExpr::Tuple(elems, _) => {
            TypeExpr::Tuple(elems.iter().map(strip_type_expr_spans).collect(), Span::default())
        }
        TypeExpr::Fn { params, ret, effects, contract, .. } => TypeExpr::Fn {
            params: params.iter().map(strip_type_expr_spans).collect(),
            ret: ret.as_ref().map(|r| Box::new(strip_type_expr_spans(r))),
            effects: effects.clone(),
            contract: contract.clone(),
            span: Span::default(),
        },
        TypeExpr::Array { elem, len, .. } => TypeExpr::Array {
            elem: Box::new(strip_type_expr_spans(elem)),
            len: *len,
            span: Span::default(),
        },
    }
}

/// Returns `true` iff `ty` mentions any type name in `names` (exhaustively across all variants).
pub fn type_expr_contains_any_name(ty: &TypeExpr, names: &BTreeSet<String>) -> bool {
    if names.is_empty() {
        return false;
    }
    match ty {
        TypeExpr::Named { name, args, .. } => {
            names.contains(name) || args.iter().any(|a| type_expr_contains_any_name(a, names))
        }
        TypeExpr::Dyn { args, .. } => args.iter().any(|a| type_expr_contains_any_name(a, names)),
        TypeExpr::Tuple(elems, _) => elems.iter().any(|e| type_expr_contains_any_name(e, names)),
        TypeExpr::Fn { params, ret, .. } => {
            params.iter().any(|p| type_expr_contains_any_name(p, names))
                || ret.as_deref().is_some_and(|r| type_expr_contains_any_name(r, names))
        }
        TypeExpr::Array { elem, .. } => type_expr_contains_any_name(elem, names),
    }
}

#[derive(Clone, Copy)]
enum SubstTarget<'a> {
    Ident(&'a str),
    Expr(&'a Expr),
}

fn subst_block_inner(blk: &Block, from: &str, target: SubstTarget<'_>) -> Block {
    let mut shadowed = false;
    let mut stmts = Vec::with_capacity(blk.stmts.len());
    for s in &blk.stmts {
        if shadowed {
            stmts.push(s.clone());
            continue;
        }
        let ns = match s {
            Stmt::Let { name, ty, value, is_mut, span } => {
                let nv = subst_expr_inner(value, from, target);
                if name == from {
                    shadowed = true;
                }
                Stmt::Let {
                    name: name.clone(),
                    ty: ty.clone(),
                    value: nv,
                    is_mut: *is_mut,
                    span: *span,
                }
            }
            Stmt::LetTuple { names, ty, value, is_mut, span } => {
                let nv = subst_expr_inner(value, from, target);
                if names.iter().any(|n| n == from) {
                    shadowed = true;
                }
                Stmt::LetTuple {
                    names: names.clone(),
                    ty: ty.clone(),
                    value: nv,
                    is_mut: *is_mut,
                    span: *span,
                }
            }
            Stmt::LetRecord { ty, fields, has_rest, value, is_mut, span } => {
                let nv = subst_expr_inner(value, from, target);
                if fields.iter().any(|(_, b, _)| b == from) {
                    shadowed = true;
                }
                Stmt::LetRecord {
                    ty: ty.clone(),
                    fields: fields.clone(),
                    has_rest: *has_rest,
                    value: nv,
                    is_mut: *is_mut,
                    span: *span,
                }
            }
            Stmt::Assign { id, target: lhs, op, value, span } => Stmt::Assign {
                id: *id,
                target: subst_expr_inner(lhs, from, target),
                op: *op,
                value: subst_expr_inner(value, from, target),
                span: *span,
            },
            Stmt::Return { value, span } => Stmt::Return {
                value: value.as_ref().map(|e| subst_expr_inner(e, from, target)),
                span: *span,
            },
            Stmt::Assert { cond, proof, span } => Stmt::Assert {
                cond: subst_expr_inner(cond, from, target),
                proof: proof.as_ref().map(|b| subst_block_inner(b, from, target)),
                span: *span,
            },
            Stmt::Phase { target: pt, body, span } => Stmt::Phase {
                target: match target {
                    SubstTarget::Ident(to) if pt == from => to.to_string(),
                    _ => pt.clone(),
                },
                body: subst_block_inner(body, from, target),
                span: *span,
            },
            Stmt::While { label, cond, invariants, decreases, body, span } => Stmt::While {
                label: label.clone(),
                cond: subst_expr_inner(cond, from, target),
                invariants: invariants.iter().map(|i| subst_expr_inner(i, from, target)).collect(),
                decreases: decreases.as_deref().map(|d| Box::new(subst_expr_inner(d, from, target))),
                body: subst_block_inner(body, from, target),
                span: *span,
            },
            Stmt::For { label, binding, iter, step, invariants, decreases, body, span } => {
                let niter = subst_expr_inner(iter, from, target);
                let nstep = step.as_deref().map(|e| Box::new(subst_expr_inner(e, from, target)));
                let binds_from = match binding {
                    ForBinding::Ident(n) => n == from,
                    ForBinding::Tuple(ns) => ns.iter().any(|n| n == from),
                };
                if binds_from {
                    Stmt::For {
                        label: label.clone(),
                        binding: binding.clone(),
                        iter: niter,
                        step: nstep,
                        invariants: invariants.clone(),
                        decreases: decreases.clone(),
                        body: body.clone(),
                        span: *span,
                    }
                } else {
                    Stmt::For {
                        label: label.clone(),
                        binding: binding.clone(),
                        iter: niter,
                        step: nstep,
                        invariants: invariants.iter().map(|i| subst_expr_inner(i, from, target)).collect(),
                        decreases: decreases.as_deref().map(|d| Box::new(subst_expr_inner(d, from, target))),
                        body: subst_block_inner(body, from, target),
                        span: *span,
                    }
                }
            }
            Stmt::Break { label, value, span } => Stmt::Break {
                label: label.clone(),
                value: value.as_deref().map(|e| Box::new(subst_expr_inner(e, from, target))),
                span: *span,
            },
            Stmt::Continue { label, span } => Stmt::Continue { label: label.clone(), span: *span },
            Stmt::Defer { body, span } => Stmt::Defer {
                body: subst_block_inner(body, from, target),
                span: *span,
            },
            Stmt::Ghost { body, proof_steps, span } => Stmt::Ghost {
                body: subst_block_inner(body, from, target),
                proof_steps: proof_steps.clone(),
                span: *span,
            },
            Stmt::Expr { expr, is_discard, span } => Stmt::Expr {
                expr: subst_expr_inner(expr, from, target),
                is_discard: *is_discard,
                span: *span,
            },
        };
        stmts.push(ns);
    }
    let tail = if shadowed {
        blk.tail.clone()
    } else {
        blk.tail.as_deref().map(|t| Box::new(subst_expr_inner(t, from, target)))
    };
    Block { stmts, tail, span: blk.span }
}

fn subst_expr_inner(expr: &Expr, from: &str, target: SubstTarget<'_>) -> Expr {
    let kind = match &expr.kind {
        ExprKind::Ident(s) if s == from => match target {
            SubstTarget::Ident(to) => ExprKind::Ident(to.to_string()),
            SubstTarget::Expr(repl) => return repl.clone(),
        },
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::CStr(_)
        | ExprKind::ByteStr(_)
        | ExprKind::Ident(_)
        | ExprKind::UnitValue { .. }
        | ExprKind::QuoteItems(_) => expr.kind.clone(),
        ExprKind::Binary { op, left, right } => ExprKind::Binary {
            op: *op,
            left: Box::new(subst_expr_inner(left, from, target)),
            right: Box::new(subst_expr_inner(right, from, target)),
        },
        ExprKind::Unary { op, expr: inner } => ExprKind::Unary {
            op: *op,
            expr: Box::new(subst_expr_inner(inner, from, target)),
        },
        ExprKind::Call { callee, args } => ExprKind::Call {
            callee: Box::new(subst_expr_inner(callee, from, target)),
            args: args
                .iter()
                .map(|a| CallArg {
                    name: a.name.clone(),
                    value: subst_expr_inner(&a.value, from, target),
                })
                .collect(),
        },
        ExprKind::GenericInst { expr: inner, type_args } => ExprKind::GenericInst {
            expr: Box::new(subst_expr_inner(inner, from, target)),
            type_args: type_args.clone(),
        },
        ExprKind::Field { target: inner, field } => ExprKind::Field {
            target: Box::new(subst_expr_inner(inner, from, target)),
            field: field.clone(),
        },
        ExprKind::TupleIndex { target: inner, index } => ExprKind::TupleIndex {
            target: Box::new(subst_expr_inner(inner, from, target)),
            index: *index,
        },
        ExprKind::Index { target: lhs, index } => ExprKind::Index {
            target: Box::new(subst_expr_inner(lhs, from, target)),
            index: Box::new(subst_expr_inner(index, from, target)),
        },
        ExprKind::Try(inner) => ExprKind::Try(Box::new(subst_expr_inner(inner, from, target))),
        ExprKind::Range { start, end } => ExprKind::Range {
            start: Box::new(subst_expr_inner(start, from, target)),
            end: Box::new(subst_expr_inner(end, from, target)),
        },
        ExprKind::Lambda { params, ret_ty, body } => {
            if params.iter().any(|p| p.name == from) {
                expr.kind.clone()
            } else {
                ExprKind::Lambda {
                    params: params.clone(),
                    ret_ty: ret_ty.clone(),
                    body: Box::new(subst_expr_inner(body, from, target)),
                }
            }
        }
        ExprKind::RecordLit { name, version, fields } => ExprKind::RecordLit {
            name: name.clone(),
            version: version.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), subst_expr_inner(v, from, target)))
                .collect(),
        },
        ExprKind::RecordUpdate { name, version, base, fields } => ExprKind::RecordUpdate {
            name: name.clone(),
            version: version.clone(),
            base: Box::new(subst_expr_inner(base, from, target)),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), subst_expr_inner(v, from, target)))
                .collect(),
        },
        ExprKind::Tuple(es) => {
            ExprKind::Tuple(es.iter().map(|e| subst_expr_inner(e, from, target)).collect())
        }
        ExprKind::List(es) => {
            ExprKind::List(es.iter().map(|e| subst_expr_inner(e, from, target)).collect())
        }
        ExprKind::ArrayRepeat { value, len } => ExprKind::ArrayRepeat {
            value: Box::new(subst_expr_inner(value, from, target)),
            len: *len,
        },
        ExprKind::Cast { expr: inner, ty, mode } => ExprKind::Cast {
            expr: Box::new(subst_expr_inner(inner, from, target)),
            ty: ty.clone(),
            mode: *mode,
        },
        ExprKind::TryCast { expr: inner, ty } => ExprKind::TryCast {
            expr: Box::new(subst_expr_inner(inner, from, target)),
            ty: ty.clone(),
        },
        ExprKind::Unsafe(b) => ExprKind::Unsafe(subst_block_inner(b, from, target)),
        ExprKind::Wrapping(b) => ExprKind::Wrapping(subst_block_inner(b, from, target)),
        ExprKind::Comptime(b) => ExprKind::Comptime(subst_block_inner(b, from, target)),
        ExprKind::QuoteExpr(b) => ExprKind::QuoteExpr(subst_block_inner(b, from, target)),
        ExprKind::Block(b) => ExprKind::Block(subst_block_inner(b, from, target)),
        ExprKind::ComptimeIf { cond, then_block, else_branch } => ExprKind::ComptimeIf {
            cond: Box::new(subst_expr_inner(cond, from, target)),
            then_block: subst_block_inner(then_block, from, target),
            else_branch: else_branch
                .as_deref()
                .map(|e| Box::new(subst_expr_inner(e, from, target))),
        },
        ExprKind::If { cond, then_block, else_branch } => ExprKind::If {
            cond: Box::new(subst_expr_inner(cond, from, target)),
            then_block: subst_block_inner(then_block, from, target),
            else_branch: else_branch
                .as_deref()
                .map(|e| Box::new(subst_expr_inner(e, from, target))),
        },
        ExprKind::ComptimeFor { binding, iter, body } => {
            let niter = subst_expr_inner(iter, from, target);
            ExprKind::ComptimeFor {
                binding: binding.clone(),
                iter: Box::new(niter),
                body: if binding == from {
                    body.clone()
                } else {
                    subst_block_inner(body, from, target)
                },
            }
        }
        ExprKind::MacroCall { name, args } => ExprKind::MacroCall {
            name: name.clone(),
            args: args.iter().map(|a| subst_expr_inner(a, from, target)).collect(),
        },
        ExprKind::QuoteMatchArms(arms) => ExprKind::QuoteMatchArms(
            arms.iter().map(|a| subst_match_arm(a, from, target)).collect(),
        ),
        ExprKind::Match { scrutinee, arms } => ExprKind::Match {
            scrutinee: Box::new(subst_expr_inner(scrutinee, from, target)),
            arms: arms.iter().map(|a| subst_match_arm(a, from, target)).collect(),
        },
        ExprKind::MatchPred { scrutinee, patterns } => ExprKind::MatchPred {
            scrutinee: Box::new(subst_expr_inner(scrutinee, from, target)),
            patterns: patterns.clone(),
        },
        ExprKind::Await(inner) => ExprKind::Await(Box::new(subst_expr_inner(inner, from, target))),
        ExprKind::Old(inner) => ExprKind::Old(Box::new(subst_expr_inner(inner, from, target))),
        ExprKind::Quantifier { is_forall, var, var_ty, triggers, lo, hi, body } => {
            let nlo = subst_expr_inner(lo, from, target);
            let nhi = subst_expr_inner(hi, from, target);
            let shadowed = var == from;
            ExprKind::Quantifier {
                is_forall: *is_forall,
                var: var.clone(),
                var_ty: var_ty.clone(),
                triggers: if shadowed {
                    triggers.clone()
                } else {
                    triggers.iter().map(|t| subst_expr_inner(t, from, target)).collect()
                },
                lo: Box::new(nlo),
                hi: Box::new(nhi),
                body: Box::new(if shadowed {
                    (**body).clone()
                } else {
                    subst_expr_inner(body, from, target)
                }),
            }
        }
    };
    Expr { kind, span: expr.span, id: expr.id }
}

fn subst_match_arm(arm: &MatchArm, from: &str, target: SubstTarget<'_>) -> MatchArm {
    let mut bound = Vec::new();
    for p in &arm.patterns {
        collect_pattern_bound_vars(p, &mut bound);
    }
    if bound.iter().any(|b| b == from) {
        return arm.clone();
    }
    MatchArm {
        patterns: arm.patterns.clone(),
        guard: arm.guard.as_ref().map(|g| subst_expr_inner(g, from, target)),
        body: subst_expr_inner(&arm.body, from, target),
        span: arm.span,
    }
}

/// Exhaustively replaces free occurrences of identifier `from` with identifier `to` inside `expr`,
/// respecting lexical shadowing (`let`, `for`, `match`, lambdas, quantifiers).
pub fn subst_ident_in_expr(expr: &Expr, from: &str, to: &str) -> Expr {
    if from == to {
        return expr.clone();
    }
    subst_expr_inner(expr, from, SubstTarget::Ident(to))
}

/// Exhaustively replaces free occurrences of identifier `from` with `repl` inside `expr`,
/// respecting lexical shadowing (`let`, `for`, `match`, lambdas, quantifiers).
pub fn subst_ident_with_expr(expr: &Expr, from: &str, repl: &Expr) -> Expr {
    subst_expr_inner(expr, from, SubstTarget::Expr(repl))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast_visit::{AstVisitor, walk_expr};
    use crate::parser::{parse, parse_expr_str};

    #[test]
    fn visitor_walks_nested_exprs_and_patterns() {
        struct IdentCounter(usize);
        impl AstVisitor for IdentCounter {
            fn visit_expr(&mut self, expr: &Expr) {
                if matches!(expr.kind, ExprKind::Ident(_)) {
                    self.0 += 1;
                }
                walk_expr(self, expr);
            }
        }
        let prog = parse("fn f(x Int) Int { if x > 0 { x + 1 } else { 0 } }").unwrap();
        let mut c = IdentCounter(0);
        for item in &prog.items {
            c.visit_item(item);
        }
        assert_eq!(c.0, 2);
    }

    #[test]
    fn collect_pattern_bound_vars_handles_all_binders_and_skips_wildcard() {
        let pat = Pattern::Tuple(
            vec![
                Pattern::Ident("a".into(), Span::default()),
                Pattern::Wildcard(Span::default()),
                Pattern::Ident("_".into(), Span::default()),
                Pattern::Bind {
                    name: "whole".into(),
                    pat: Box::new(Pattern::Variant {
                        name: "Some".into(),
                        binding: Some("inner".into()),
                        span: Span::default(),
                    }),
                    span: Span::default(),
                },
                Pattern::Record {
                    name: "R".into(),
                    fields: vec![("f".into(), Pattern::Ident("fv".into(), Span::default()))],
                    has_rest: true,
                    span: Span::default(),
                },
            ],
            Span::default(),
        );
        let mut out = Vec::new();
        collect_pattern_bound_vars(&pat, &mut out);
        assert_eq!(out, vec!["a", "whole", "inner", "fv"]);
    }

    #[test]
    fn subst_type_expr_handles_generics_and_assoc_projection() {
        let mut subst = BTreeMap::new();
        subst.insert(
            "Self".into(),
            TypeExpr::Named { name: "Buf".into(), version: None, args: vec![], span: Span::default() },
        );
        subst.insert(
            "T".into(),
            TypeExpr::Named { name: "UInt8".into(), version: None, args: vec![], span: Span::default() },
        );
        let ty = TypeExpr::Tuple(
            vec![
                TypeExpr::Named { name: "Self.Item".into(), version: None, args: vec![], span: Span::default() },
                TypeExpr::Array {
                    elem: Box::new(TypeExpr::Named { name: "T".into(), version: None, args: vec![], span: Span::default() }),
                    len: 4,
                    span: Span::default(),
                },
            ],
            Span::default(),
        );
        let out = subst_type_expr(&ty, &subst);
        assert_eq!(out.display_name(), "(Buf.Item, Array[UInt8, 4])");
    }

    #[test]
    fn subst_ident_respects_shadowing_and_replaces_free_vars() {
        let e = parse_expr_str("{ let y = self + 1; let self = self + 2; self + y }", 0).unwrap();
        let renamed = subst_ident_in_expr(&e, "self", "v");
        let ExprKind::Block(b) = &renamed.kind else { panic!("expected block") };
        let Stmt::Let { value: v0, .. } = &b.stmts[0] else { panic!() };
        let Stmt::Let { value: v1, .. } = &b.stmts[1] else { panic!() };
        assert!(matches!(&v0.kind, ExprKind::Binary { left, .. } if matches!(&left.kind, ExprKind::Ident(s) if s == "v")));
        assert!(matches!(&v1.kind, ExprKind::Binary { left, .. } if matches!(&left.kind, ExprKind::Ident(s) if s == "v")));
        let tail = b.tail.as_ref().unwrap();
        assert!(matches!(&tail.kind, ExprKind::Binary { left, .. } if matches!(&left.kind, ExprKind::Ident(s) if s == "self")));

        let repl = parse_expr_str("xs[i]", 0).unwrap();
        let pred = parse_expr_str("self >= 0 && self < 10", 0).unwrap();
        let sub = subst_ident_with_expr(&pred, "self", &repl);
        assert!(matches!(
            &sub.kind,
            ExprKind::Binary { left, right, .. }
                if matches!(&left.kind, ExprKind::Binary { left: ll, .. } if matches!(&ll.kind, ExprKind::Index { .. }))
                && matches!(&right.kind, ExprKind::Binary { left: rl, .. } if matches!(&rl.kind, ExprKind::Index { .. }))
        ));
    }
}
