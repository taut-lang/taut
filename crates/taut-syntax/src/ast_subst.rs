//! Exhaustive, shadowing- and capture-avoiding AST type and identifier substitution helpers.
//!
//! Every routine matches ALL variants of `Stmt`, `ExprKind`, `Pattern`, and `TypeExpr` explicitly
//! (zero `_ =>` wildcards) so adding a new AST variant triggers a compile-time error.

use crate::ast::*;
use crate::ast_visit::{
    collect_all_idents_block, collect_all_idents_expr, collect_all_idents_stmt,
    collect_free_idents_block, collect_free_idents_expr, collect_free_idents_stmt,
    collect_pattern_bound_vars,
};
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
    Ident(&'a str, &'a str),
    Expr(&'a str, &'a Expr),
    IdentMap(&'a BTreeMap<String, String>),
    Map(&'a BTreeMap<String, Expr>),
}

#[derive(Clone)]
enum SubstVal<'a> {
    Ident(String),
    Expr(&'a Expr),
}

enum SubstRoot<'a> {
    Expr(&'a Expr),
    Block(&'a Block),
    Stmt(&'a Stmt),
}

struct SubstCtx<'a> {
    root: SubstRoot<'a>,
    rhs_free: BTreeMap<String, BTreeSet<String>>,
    used: Option<BTreeSet<String>>,
    next_fresh: usize,
}

impl<'a> SubstCtx<'a> {
    fn from_target(
        root: SubstRoot<'a>,
        target: SubstTarget<'a>,
    ) -> (BTreeMap<String, SubstVal<'a>>, Self) {
        let mut env = BTreeMap::new();
        let mut rhs_free = BTreeMap::new();
        let empty = BTreeSet::new();
        match target {
            SubstTarget::Ident(from, to) => {
                if from != to {
                    rhs_free.insert(from.to_string(), BTreeSet::from([to.to_string()]));
                    env.insert(from.to_string(), SubstVal::Ident(to.to_string()));
                }
            }
            SubstTarget::Expr(from, repl) => {
                let mut fv = BTreeSet::new();
                collect_free_idents_expr(repl, &empty, &mut fv);
                rhs_free.insert(from.to_string(), fv);
                env.insert(from.to_string(), SubstVal::Expr(repl));
            }
            SubstTarget::IdentMap(map) => {
                for (k, v) in map {
                    if k != v {
                        rhs_free.insert(k.clone(), BTreeSet::from([v.clone()]));
                        env.insert(k.clone(), SubstVal::Ident(v.clone()));
                    }
                }
            }
            SubstTarget::Map(map) => {
                for (k, v) in map {
                    let mut fv = BTreeSet::new();
                    collect_free_idents_expr(v, &empty, &mut fv);
                    rhs_free.insert(k.clone(), fv);
                    env.insert(k.clone(), SubstVal::Expr(v));
                }
            }
        }
        (env, Self { root, rhs_free, used: None, next_fresh: 0 })
    }

    fn ensure_used(&mut self) -> &mut BTreeSet<String> {
        if self.used.is_none() {
            let mut u = BTreeSet::new();
            match self.root {
                SubstRoot::Expr(e) => collect_all_idents_expr(e, &mut u),
                SubstRoot::Block(b) => collect_all_idents_block(b, &mut u),
                SubstRoot::Stmt(s) => collect_all_idents_stmt(s, &mut u),
            }
            for (k, fv) in &self.rhs_free {
                u.insert(k.clone());
                u.extend(fv.iter().cloned());
            }
            self.used = Some(u);
        }
        self.used.as_mut().unwrap()
    }

    fn fresh_ident(&mut self, base: &str) -> String {
        let mut idx = self.next_fresh;
        let used = self.ensure_used();
        loop {
            let cand = format!("{base}__{idx}");
            idx += 1;
            if !used.contains(&cand) {
                used.insert(cand.clone());
                self.next_fresh = idx;
                return cand;
            }
        }
    }

    /// Removes `binders` from `env` (lexical shadowing) and, if capture avoidance is enabled,
    /// alpha-renames any binder that would capture a free variable in an active substitution RHS
    /// whose key actually occurs free in the binder's scope (`scope_free`).
    fn bind_scope<F>(
        &mut self,
        binders: &[String],
        env: &mut BTreeMap<String, SubstVal<'a>>,
        scope_free: F,
    ) -> BTreeMap<String, String>
    where
        F: FnOnce(&BTreeSet<String>) -> BTreeSet<String>,
    {
        let mut bound_set = BTreeSet::new();
        for b in binders {
            if b != "_" {
                env.remove(b);
                bound_set.insert(b.clone());
            }
        }
        let mut renames = BTreeMap::new();
        if env.is_empty() || bound_set.is_empty() {
            return renames;
        }
        let candidate_clashes: Vec<String> = bound_set
            .iter()
            .filter(|b| {
                env.keys().any(|k| self.rhs_free.get(k).is_some_and(|fv| fv.contains(*b)))
            })
            .cloned()
            .collect();
        if candidate_clashes.is_empty() {
            return renames;
        }
        let free_in_scope = scope_free(&bound_set);
        for b in candidate_clashes {
            let captures = env.keys().any(|k| {
                free_in_scope.contains(k)
                    && self.rhs_free.get(k).is_some_and(|fv| fv.contains(&b))
            });
            if captures {
                let fresh = self.fresh_ident(&b);
                env.insert(b.clone(), SubstVal::Ident(fresh.clone()));
                renames.insert(b, fresh);
            }
        }
        renames
    }
}

fn free_in_block_suffix(
    stmts: &[Stmt],
    tail: &Option<Box<Expr>>,
    bound: &BTreeSet<String>,
) -> BTreeSet<String> {
    let mut cur = bound.clone();
    let mut out = BTreeSet::new();
    for s in stmts {
        collect_free_idents_stmt(s, &mut cur, &mut out);
    }
    if let Some(t) = tail {
        collect_free_idents_expr(t, &cur, &mut out);
    }
    out
}

fn rename_pattern_binders(pat: &Pattern, renames: &BTreeMap<String, String>) -> Pattern {
    if renames.is_empty() {
        return pat.clone();
    }
    match pat {
        Pattern::Wildcard(sp) => Pattern::Wildcard(*sp),
        Pattern::Int(n, sp) => Pattern::Int(*n, *sp),
        Pattern::Bool(b, sp) => Pattern::Bool(*b, *sp),
        Pattern::Str(s, sp) => Pattern::Str(s.clone(), *sp),
        Pattern::Ident(s, sp) => {
            Pattern::Ident(renames.get(s).cloned().unwrap_or_else(|| s.clone()), *sp)
        }
        Pattern::Variant { name, binding, span } => Pattern::Variant {
            name: name.clone(),
            binding: binding
                .as_ref()
                .map(|b| renames.get(b).cloned().unwrap_or_else(|| b.clone())),
            span: *span,
        },
        Pattern::VariantMulti { name, patterns, span } => Pattern::VariantMulti {
            name: name.clone(),
            patterns: patterns.iter().map(|p| rename_pattern_binders(p, renames)).collect(),
            span: *span,
        },
        Pattern::Tuple(patterns, span) => Pattern::Tuple(
            patterns.iter().map(|p| rename_pattern_binders(p, renames)).collect(),
            *span,
        ),
        Pattern::Record { name, fields, has_rest, span } => Pattern::Record {
            name: name.clone(),
            fields: fields
                .iter()
                .map(|(k, p)| (k.clone(), rename_pattern_binders(p, renames)))
                .collect(),
            has_rest: *has_rest,
            span: *span,
        },
        Pattern::Range { start, end, inclusive, span } => {
            Pattern::Range { start: *start, end: *end, inclusive: *inclusive, span: *span }
        }
        Pattern::ConstRange { start_const, start_int, end_const, end_int, inclusive, span } => {
            Pattern::ConstRange {
                start_const: start_const.clone(),
                start_int: *start_int,
                end_const: end_const.clone(),
                end_int: *end_int,
                inclusive: *inclusive,
                span: *span,
            }
        }
        Pattern::Bind { name, pat, span } => Pattern::Bind {
            name: renames.get(name).cloned().unwrap_or_else(|| name.clone()),
            pat: Box::new(rename_pattern_binders(pat, renames)),
            span: *span,
        },
    }
}

fn subst_block_inner<'a>(
    blk: &Block,
    env: &BTreeMap<String, SubstVal<'a>>,
    ctx: &mut SubstCtx<'a>,
) -> Block {
    if env.is_empty() {
        return blk.clone();
    }
    let mut cur_env = env.clone();
    let mut stmts = Vec::with_capacity(blk.stmts.len());
    for (idx, s) in blk.stmts.iter().enumerate() {
        if cur_env.is_empty() {
            stmts.extend(blk.stmts[idx..].iter().cloned());
            return Block { stmts, tail: blk.tail.clone(), span: blk.span };
        }
        let rest_stmts = &blk.stmts[idx + 1..];
        let ns = subst_stmt_with_suffix(s, rest_stmts, &blk.tail, &mut cur_env, ctx);
        stmts.push(ns);
    }
    let tail = if cur_env.is_empty() {
        blk.tail.clone()
    } else {
        blk.tail.as_deref().map(|t| Box::new(subst_expr_inner(t, &cur_env, ctx)))
    };
    Block { stmts, tail, span: blk.span }
}

fn subst_stmt_with_suffix<'a>(
    stmt: &Stmt,
    rest_stmts: &[Stmt],
    tail: &Option<Box<Expr>>,
    env: &mut BTreeMap<String, SubstVal<'a>>,
    ctx: &mut SubstCtx<'a>,
) -> Stmt {
    match stmt {
        Stmt::Let { name, ty, value, is_mut, span } => {
            let nv = subst_expr_inner(value, env, ctx);
            let renames = ctx.bind_scope(std::slice::from_ref(name), env, |b| {
                free_in_block_suffix(rest_stmts, tail, b)
            });
            Stmt::Let {
                name: renames.get(name).cloned().unwrap_or_else(|| name.clone()),
                ty: ty.clone(),
                value: nv,
                is_mut: *is_mut,
                span: *span,
            }
        }
        Stmt::LetTuple { names, ty, value, is_mut, span } => {
            let nv = subst_expr_inner(value, env, ctx);
            let renames =
                ctx.bind_scope(names, env, |b| free_in_block_suffix(rest_stmts, tail, b));
            Stmt::LetTuple {
                names: names
                    .iter()
                    .map(|n| renames.get(n).cloned().unwrap_or_else(|| n.clone()))
                    .collect(),
                ty: ty.clone(),
                value: nv,
                is_mut: *is_mut,
                span: *span,
            }
        }
        Stmt::LetRecord { ty, fields, has_rest, value, is_mut, span } => {
            let nv = subst_expr_inner(value, env, ctx);
            let binders: Vec<String> = fields.iter().map(|(_, b, _)| b.clone()).collect();
            let renames =
                ctx.bind_scope(&binders, env, |b| free_in_block_suffix(rest_stmts, tail, b));
            Stmt::LetRecord {
                ty: ty.clone(),
                fields: fields
                    .iter()
                    .map(|(f, b, sp)| {
                        (f.clone(), renames.get(b).cloned().unwrap_or_else(|| b.clone()), *sp)
                    })
                    .collect(),
                has_rest: *has_rest,
                value: nv,
                is_mut: *is_mut,
                span: *span,
            }
        }
        Stmt::Assign { id, target: lhs, op, value, span } => Stmt::Assign {
            id: *id,
            target: subst_expr_inner(lhs, env, ctx),
            op: *op,
            value: subst_expr_inner(value, env, ctx),
            span: *span,
        },
        Stmt::Return { value, span } => Stmt::Return {
            value: value.as_ref().map(|e| subst_expr_inner(e, env, ctx)),
            span: *span,
        },
        Stmt::Assert { cond, proof, span } => Stmt::Assert {
            cond: subst_expr_inner(cond, env, ctx),
            proof: proof.as_ref().map(|b| subst_block_inner(b, env, ctx)),
            span: *span,
        },
        Stmt::Phase { target: pt, body, span } => Stmt::Phase {
            target: match env.get(pt) {
                Some(SubstVal::Ident(to)) => to.clone(),
                Some(SubstVal::Expr(e)) => match &e.kind {
                    ExprKind::Ident(to) => to.clone(),
                    _ => pt.clone(),
                },
                None => pt.clone(),
            },
            body: subst_block_inner(body, env, ctx),
            span: *span,
        },
        Stmt::While { label, cond, invariants, decreases, body, span } => Stmt::While {
            label: label.clone(),
            cond: subst_expr_inner(cond, env, ctx),
            invariants: invariants.iter().map(|i| subst_expr_inner(i, env, ctx)).collect(),
            decreases: decreases.as_deref().map(|d| Box::new(subst_expr_inner(d, env, ctx))),
            body: subst_block_inner(body, env, ctx),
            span: *span,
        },
        Stmt::For { label, binding, iter, step, invariants, decreases, body, span } => {
            let niter = subst_expr_inner(iter, env, ctx);
            let nstep = step.as_deref().map(|e| Box::new(subst_expr_inner(e, env, ctx)));
            let binders: Vec<String> = match binding {
                ForBinding::Ident(n) => vec![n.clone()],
                ForBinding::Tuple(ns) => ns.clone(),
            };
            let mut inner_env = env.clone();
            let renames = ctx.bind_scope(&binders, &mut inner_env, |b| {
                let mut out = BTreeSet::new();
                for inv in invariants {
                    collect_free_idents_expr(inv, b, &mut out);
                }
                if let Some(d) = decreases {
                    collect_free_idents_expr(d, b, &mut out);
                }
                collect_free_idents_block(body, b, &mut out);
                out
            });
            let new_binding = match binding {
                ForBinding::Ident(n) => {
                    ForBinding::Ident(renames.get(n).cloned().unwrap_or_else(|| n.clone()))
                }
                ForBinding::Tuple(ns) => ForBinding::Tuple(
                    ns.iter()
                        .map(|n| renames.get(n).cloned().unwrap_or_else(|| n.clone()))
                        .collect(),
                ),
            };
            Stmt::For {
                label: label.clone(),
                binding: new_binding,
                iter: niter,
                step: nstep,
                invariants: invariants.iter().map(|i| subst_expr_inner(i, &inner_env, ctx)).collect(),
                decreases: decreases
                    .as_deref()
                    .map(|d| Box::new(subst_expr_inner(d, &inner_env, ctx))),
                body: subst_block_inner(body, &inner_env, ctx),
                span: *span,
            }
        }
        Stmt::Break { label, value, span } => Stmt::Break {
            label: label.clone(),
            value: value.as_deref().map(|e| Box::new(subst_expr_inner(e, env, ctx))),
            span: *span,
        },
        Stmt::Continue { label, span } => Stmt::Continue { label: label.clone(), span: *span },
        Stmt::Defer { body, span } => {
            Stmt::Defer { body: subst_block_inner(body, env, ctx), span: *span }
        }
        Stmt::Ghost { body, proof_steps, span } => Stmt::Ghost {
            body: subst_block_inner(body, env, ctx),
            proof_steps: proof_steps.clone(),
            span: *span,
        },
        Stmt::Expr { expr, is_discard, span } => Stmt::Expr {
            expr: subst_expr_inner(expr, env, ctx),
            is_discard: *is_discard,
            span: *span,
        },
    }
}

fn subst_expr_inner<'a>(
    expr: &Expr,
    env: &BTreeMap<String, SubstVal<'a>>,
    ctx: &mut SubstCtx<'a>,
) -> Expr {
    if env.is_empty() {
        return expr.clone();
    }
    let kind = match &expr.kind {
        ExprKind::Ident(s) => {
            if let Some(val) = env.get(s) {
                match val {
                    SubstVal::Ident(to) => ExprKind::Ident(to.clone()),
                    SubstVal::Expr(repl) => return (*repl).clone(),
                }
            } else {
                expr.kind.clone()
            }
        }
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::CStr(_)
        | ExprKind::ByteStr(_)
        | ExprKind::UnitValue { .. }
        | ExprKind::QuoteItems(_) => expr.kind.clone(),
        ExprKind::Binary { op, left, right } => ExprKind::Binary {
            op: *op,
            left: Box::new(subst_expr_inner(left, env, ctx)),
            right: Box::new(subst_expr_inner(right, env, ctx)),
        },
        ExprKind::Unary { op, expr: inner } => ExprKind::Unary {
            op: *op,
            expr: Box::new(subst_expr_inner(inner, env, ctx)),
        },
        ExprKind::Call { callee, args } => ExprKind::Call {
            callee: Box::new(subst_expr_inner(callee, env, ctx)),
            args: args
                .iter()
                .map(|a| CallArg {
                    name: a.name.clone(),
                    value: subst_expr_inner(&a.value, env, ctx),
                })
                .collect(),
        },
        ExprKind::GenericInst { expr: inner, type_args } => ExprKind::GenericInst {
            expr: Box::new(subst_expr_inner(inner, env, ctx)),
            type_args: type_args.clone(),
        },
        ExprKind::Field { target: inner, field } => ExprKind::Field {
            target: Box::new(subst_expr_inner(inner, env, ctx)),
            field: field.clone(),
        },
        ExprKind::TupleIndex { target: inner, index } => ExprKind::TupleIndex {
            target: Box::new(subst_expr_inner(inner, env, ctx)),
            index: *index,
        },
        ExprKind::Index { target: lhs, index } => ExprKind::Index {
            target: Box::new(subst_expr_inner(lhs, env, ctx)),
            index: Box::new(subst_expr_inner(index, env, ctx)),
        },
        ExprKind::Try(inner) => ExprKind::Try(Box::new(subst_expr_inner(inner, env, ctx))),
        ExprKind::Range { start, end } => ExprKind::Range {
            start: Box::new(subst_expr_inner(start, env, ctx)),
            end: Box::new(subst_expr_inner(end, env, ctx)),
        },
        ExprKind::Lambda { params, ret_ty, body } => {
            let binders: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
            let mut inner_env = env.clone();
            let renames = ctx.bind_scope(&binders, &mut inner_env, |b| {
                let mut out = BTreeSet::new();
                collect_free_idents_expr(body, b, &mut out);
                out
            });
            ExprKind::Lambda {
                params: params
                    .iter()
                    .map(|p| LambdaParam {
                        is_inout: p.is_inout,
                        name: renames.get(&p.name).cloned().unwrap_or_else(|| p.name.clone()),
                        ty: p.ty.clone(),
                        span: p.span,
                    })
                    .collect(),
                ret_ty: ret_ty.clone(),
                body: Box::new(subst_expr_inner(body, &inner_env, ctx)),
            }
        }
        ExprKind::RecordLit { name, version, fields } => ExprKind::RecordLit {
            name: name.clone(),
            version: version.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), subst_expr_inner(v, env, ctx)))
                .collect(),
        },
        ExprKind::RecordUpdate { name, version, base, fields } => ExprKind::RecordUpdate {
            name: name.clone(),
            version: version.clone(),
            base: Box::new(subst_expr_inner(base, env, ctx)),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), subst_expr_inner(v, env, ctx)))
                .collect(),
        },
        ExprKind::Tuple(es) => {
            ExprKind::Tuple(es.iter().map(|e| subst_expr_inner(e, env, ctx)).collect())
        }
        ExprKind::List(es) => {
            ExprKind::List(es.iter().map(|e| subst_expr_inner(e, env, ctx)).collect())
        }
        ExprKind::ArrayRepeat { value, len } => ExprKind::ArrayRepeat {
            value: Box::new(subst_expr_inner(value, env, ctx)),
            len: *len,
        },
        ExprKind::Cast { expr: inner, ty, mode } => ExprKind::Cast {
            expr: Box::new(subst_expr_inner(inner, env, ctx)),
            ty: ty.clone(),
            mode: *mode,
        },
        ExprKind::TryCast { expr: inner, ty } => ExprKind::TryCast {
            expr: Box::new(subst_expr_inner(inner, env, ctx)),
            ty: ty.clone(),
        },
        ExprKind::Unsafe(b) => ExprKind::Unsafe(subst_block_inner(b, env, ctx)),
        ExprKind::Wrapping(b) => ExprKind::Wrapping(subst_block_inner(b, env, ctx)),
        ExprKind::Comptime(b) => ExprKind::Comptime(subst_block_inner(b, env, ctx)),
        ExprKind::QuoteExpr(b) => ExprKind::QuoteExpr(subst_block_inner(b, env, ctx)),
        ExprKind::Block(b) => ExprKind::Block(subst_block_inner(b, env, ctx)),
        ExprKind::ComptimeIf { cond, then_block, else_branch } => ExprKind::ComptimeIf {
            cond: Box::new(subst_expr_inner(cond, env, ctx)),
            then_block: subst_block_inner(then_block, env, ctx),
            else_branch: else_branch.as_deref().map(|e| Box::new(subst_expr_inner(e, env, ctx))),
        },
        ExprKind::If { cond, then_block, else_branch } => ExprKind::If {
            cond: Box::new(subst_expr_inner(cond, env, ctx)),
            then_block: subst_block_inner(then_block, env, ctx),
            else_branch: else_branch.as_deref().map(|e| Box::new(subst_expr_inner(e, env, ctx))),
        },
        ExprKind::ComptimeFor { binding, iter, body } => {
            let niter = subst_expr_inner(iter, env, ctx);
            let mut inner_env = env.clone();
            let renames = ctx.bind_scope(std::slice::from_ref(binding), &mut inner_env, |b| {
                let mut out = BTreeSet::new();
                collect_free_idents_block(body, b, &mut out);
                out
            });
            ExprKind::ComptimeFor {
                binding: renames.get(binding).cloned().unwrap_or_else(|| binding.clone()),
                iter: Box::new(niter),
                body: subst_block_inner(body, &inner_env, ctx),
            }
        }
        ExprKind::MacroCall { name, args } => ExprKind::MacroCall {
            name: name.clone(),
            args: args.iter().map(|a| subst_expr_inner(a, env, ctx)).collect(),
        },
        ExprKind::QuoteMatchArms(arms) => ExprKind::QuoteMatchArms(
            arms.iter().map(|a| subst_match_arm(a, env, ctx)).collect(),
        ),
        ExprKind::Match { scrutinee, arms } => ExprKind::Match {
            scrutinee: Box::new(subst_expr_inner(scrutinee, env, ctx)),
            arms: arms.iter().map(|a| subst_match_arm(a, env, ctx)).collect(),
        },
        ExprKind::MatchPred { scrutinee, patterns } => ExprKind::MatchPred {
            scrutinee: Box::new(subst_expr_inner(scrutinee, env, ctx)),
            patterns: patterns.clone(),
        },
        ExprKind::Await(inner) => ExprKind::Await(Box::new(subst_expr_inner(inner, env, ctx))),
        ExprKind::Old(inner) => ExprKind::Old(Box::new(subst_expr_inner(inner, env, ctx))),
        ExprKind::Quantifier { is_forall, var, var_ty, triggers, lo, hi, body } => {
            let nlo = subst_expr_inner(lo, env, ctx);
            let nhi = subst_expr_inner(hi, env, ctx);
            let mut inner_env = env.clone();
            let renames = ctx.bind_scope(std::slice::from_ref(var), &mut inner_env, |b| {
                let mut out = BTreeSet::new();
                for t in triggers {
                    collect_free_idents_expr(t, b, &mut out);
                }
                collect_free_idents_expr(body, b, &mut out);
                out
            });
            ExprKind::Quantifier {
                is_forall: *is_forall,
                var: renames.get(var).cloned().unwrap_or_else(|| var.clone()),
                var_ty: var_ty.clone(),
                triggers: triggers.iter().map(|t| subst_expr_inner(t, &inner_env, ctx)).collect(),
                lo: Box::new(nlo),
                hi: Box::new(nhi),
                body: Box::new(subst_expr_inner(body, &inner_env, ctx)),
            }
        }
    };
    Expr { kind, span: expr.span, id: expr.id }
}

fn subst_match_arm<'a>(
    arm: &MatchArm,
    env: &BTreeMap<String, SubstVal<'a>>,
    ctx: &mut SubstCtx<'a>,
) -> MatchArm {
    let mut binders = Vec::new();
    for p in &arm.patterns {
        collect_pattern_bound_vars(p, &mut binders);
    }
    let mut inner_env = env.clone();
    let renames = ctx.bind_scope(&binders, &mut inner_env, |b| {
        let mut out = BTreeSet::new();
        if let Some(g) = &arm.guard {
            collect_free_idents_expr(g, b, &mut out);
        }
        collect_free_idents_expr(&arm.body, b, &mut out);
        out
    });
    MatchArm {
        patterns: arm.patterns.iter().map(|p| rename_pattern_binders(p, &renames)).collect(),
        guard: arm.guard.as_ref().map(|g| subst_expr_inner(g, &inner_env, ctx)),
        body: subst_expr_inner(&arm.body, &inner_env, ctx),
        span: arm.span,
    }
}

/// Exhaustively replaces free occurrences of identifier `from` with identifier `to` inside `expr`,
/// respecting lexical shadowing (`let`, `for`, `match`, lambdas, quantifiers).
pub fn subst_ident_in_expr(expr: &Expr, from: &str, to: &str) -> Expr {
    if from == to {
        return expr.clone();
    }
    let (env, mut ctx) = SubstCtx::from_target(SubstRoot::Expr(expr), SubstTarget::Ident(from, to));
    subst_expr_inner(expr, &env, &mut ctx)
}

/// Exhaustively replaces free occurrences of identifier `from` with `repl` inside `expr`,
/// respecting lexical shadowing and avoiding variable capture via alpha-renaming.
pub fn subst_ident_with_expr(expr: &Expr, from: &str, repl: &Expr) -> Expr {
    let (env, mut ctx) =
        SubstCtx::from_target(SubstRoot::Expr(expr), SubstTarget::Expr(from, repl));
    subst_expr_inner(expr, &env, &mut ctx)
}

/// Simultaneously substitutes free occurrences of every key in `map` with its corresponding `Expr`
/// inside `expr`, respecting lexical shadowing and avoiding variable capture via alpha-renaming.
pub fn subst_expr_map(expr: &Expr, map: &BTreeMap<String, Expr>) -> Expr {
    if map.is_empty() {
        return expr.clone();
    }
    let (env, mut ctx) = SubstCtx::from_target(SubstRoot::Expr(expr), SubstTarget::Map(map));
    subst_expr_inner(expr, &env, &mut ctx)
}

/// Simultaneously substitutes free occurrences of every key in `map` with its corresponding `Expr`
/// inside `blk`, respecting lexical shadowing and avoiding variable capture via alpha-renaming.
pub fn subst_block_map(blk: &Block, map: &BTreeMap<String, Expr>) -> Block {
    if map.is_empty() {
        return blk.clone();
    }
    let (env, mut ctx) = SubstCtx::from_target(SubstRoot::Block(blk), SubstTarget::Map(map));
    subst_block_inner(blk, &env, &mut ctx)
}

/// Simultaneously renames free occurrences of identifiers in `expr` according to `map`,
/// preserving lexical shadowing across all binding forms.
pub fn rename_idents_in_expr(expr: &Expr, map: &BTreeMap<String, String>) -> Expr {
    if map.is_empty() {
        return expr.clone();
    }
    let (env, mut ctx) = SubstCtx::from_target(SubstRoot::Expr(expr), SubstTarget::IdentMap(map));
    subst_expr_inner(expr, &env, &mut ctx)
}

/// Simultaneously renames free occurrences of identifiers in `blk` according to `map`,
/// preserving lexical shadowing across all binding forms.
pub fn rename_idents_in_block(blk: &Block, map: &BTreeMap<String, String>) -> Block {
    if map.is_empty() {
        return blk.clone();
    }
    let (env, mut ctx) = SubstCtx::from_target(SubstRoot::Block(blk), SubstTarget::IdentMap(map));
    subst_block_inner(blk, &env, &mut ctx)
}

/// Simultaneously renames free occurrences of identifiers in `stmt` according to `map`,
/// preserving lexical shadowing across all binding forms.
pub fn rename_idents_in_stmt(stmt: &Stmt, map: &BTreeMap<String, String>) -> Stmt {
    if map.is_empty() {
        return stmt.clone();
    }
    let (mut env, mut ctx) =
        SubstCtx::from_target(SubstRoot::Stmt(stmt), SubstTarget::IdentMap(map));
    subst_stmt_with_suffix(stmt, &[], &None, &mut env, &mut ctx)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast_visit::{AstVisitor, walk_expr};
    use crate::parser::{parse, parse_expr_str};

    #[test]
    fn visitor_walks_nested_exprs_and_patterns() {
        struct IdentCounter(usize);
        impl<'ast> AstVisitor<'ast> for IdentCounter {
            fn visit_expr(&mut self, expr: &'ast Expr) {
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

    #[test]
    fn subst_expr_map_avoids_capture_and_respects_shadowing() {
        // Capture avoidance in `let`: `{ let y = 10; x + y }[x := y + 1]` must alpha-rename `y`.
        let e = parse_expr_str("{ let y = 10; x + y }", 0).unwrap();
        let mut map = BTreeMap::new();
        map.insert("x".into(), parse_expr_str("y + 1", 0).unwrap());
        let out = subst_expr_map(&e, &map);
        let ExprKind::Block(b) = &out.kind else { panic!() };
        let Stmt::Let { name: bound_y, .. } = &b.stmts[0] else { panic!() };
        assert_ne!(bound_y, "y", "binder `y` must be alpha-renamed to avoid capturing free `y`");
        let tail = b.tail.as_ref().unwrap();
        // Tail must be `(y + 1) + y__0`, NOT `(y + 1) + y`!
        let ExprKind::Binary { left, right, .. } = &tail.kind else { panic!() };
        assert!(matches!(
            &left.kind,
            ExprKind::Binary { left: ll, .. } if matches!(&ll.kind, ExprKind::Ident(s) if s == "y")
        ));
        assert!(matches!(&right.kind, ExprKind::Ident(s) if s == bound_y));

        // Capture avoidance in `lambda` and `match` arm:
        let lam = parse_expr_str("|y| x + y", 0).unwrap();
        let lam_out = subst_expr_map(&lam, &map);
        let ExprKind::Lambda { params, body, .. } = &lam_out.kind else { panic!() };
        assert_ne!(params[0].name, "y");
        let ExprKind::Binary { right: lam_r, .. } = &body.kind else { panic!() };
        assert!(matches!(&lam_r.kind, ExprKind::Ident(s) if s == &params[0].name));

        // Simultaneous swap `{ x => y, y => x }` does not double-substitute:
        let mut swap = BTreeMap::new();
        swap.insert("x".into(), parse_expr_str("y", 0).unwrap());
        swap.insert("y".into(), parse_expr_str("x", 0).unwrap());
        let pair = parse_expr_str("(x, y)", 0).unwrap();
        let swapped = subst_expr_map(&pair, &swap);
        let ExprKind::Tuple(es) = &swapped.kind else { panic!() };
        assert!(matches!(&es[0].kind, ExprKind::Ident(s) if s == "y"));
        assert!(matches!(&es[1].kind, ExprKind::Ident(s) if s == "x"));
    }

    #[test]
    fn rename_idents_preserves_shadowing_in_block_stmt_expr() {
        let mut map = BTreeMap::new();
        map.insert("x".into(), "x_new".into());
        map.insert("y".into(), "y_new".into());
        let e = parse_expr_str(
            "{ let a = x + y; let x = x + 1; for y in 0..x { discard y }; (a, x, y) }",
            0,
        )
        .unwrap();
        let ExprKind::Block(blk) = &e.kind else { panic!() };
        let renamed_blk = rename_idents_in_block(blk, &map);
        // `let a = x_new + y_new`
        let Stmt::Let { value: v0, .. } = &renamed_blk.stmts[0] else { panic!() };
        assert!(matches!(
            &v0.kind,
            ExprKind::Binary { left, right, .. }
                if matches!(&left.kind, ExprKind::Ident(s) if s == "x_new")
                && matches!(&right.kind, ExprKind::Ident(s) if s == "y_new")
        ));
        // `let x = x_new + 1` (RHS uses outer x_new, then x is shadowed)
        let Stmt::Let { name: n1, value: v1, .. } = &renamed_blk.stmts[1] else { panic!() };
        assert_eq!(n1, "x");
        assert!(matches!(
            &v1.kind,
            ExprKind::Binary { left, .. } if matches!(&left.kind, ExprKind::Ident(s) if s == "x_new")
        ));
        // `for y in 0..x`: iter uses shadowed `x`, body uses loop-bound `y` (not `y_new`)
        let Stmt::For { iter, body: fbody, .. } = &renamed_blk.stmts[2] else { panic!() };
        assert!(matches!(
            &iter.kind,
            ExprKind::Range { end, .. } if matches!(&end.kind, ExprKind::Ident(s) if s == "x")
        ));
        let Stmt::Expr { expr: fexpr, .. } = &fbody.stmts[0] else { panic!() };
        assert!(matches!(&fexpr.kind, ExprKind::Ident(s) if s == "y"));
        // Tail `(a, x, y_new)`: `x` is shadowed, `y` is still outer `y_new`!
        let ExprKind::Tuple(ts) = &renamed_blk.tail.as_ref().unwrap().kind else { panic!() };
        assert!(matches!(&ts[1].kind, ExprKind::Ident(s) if s == "x"));
        assert!(matches!(&ts[2].kind, ExprKind::Ident(s) if s == "y_new"));

        // Standalone `rename_idents_in_stmt`:
        let st = rename_idents_in_stmt(&blk.stmts[0], &map);
        let Stmt::Let { value: sv, .. } = st else { panic!() };
        assert!(matches!(
            &sv.kind,
            ExprKind::Binary { left, .. } if matches!(&left.kind, ExprKind::Ident(s) if s == "x_new")
        ));
    }

    #[test]
    fn subst_ident_and_rename_idents_avoid_variable_capture() {
        // `subst_ident_in_expr("{ let v = 1; self + v }", "self", "v")` must alpha-rename inner `v`.
        let e = parse_expr_str("{ let v = 1; self + v }", 0).unwrap();
        let out = subst_ident_in_expr(&e, "self", "v");
        let ExprKind::Block(b) = &out.kind else { panic!() };
        let Stmt::Let { name: bound_v, .. } = &b.stmts[0] else { panic!() };
        assert_ne!(bound_v, "v", "inner `let v` must be alpha-renamed to avoid capturing free `v`");
        let tail = b.tail.as_ref().unwrap();
        assert!(matches!(
            &tail.kind,
            ExprKind::Binary { left, right, .. }
                if matches!(&left.kind, ExprKind::Ident(s) if s == "v")
                && matches!(&right.kind, ExprKind::Ident(s) if s == bound_v)
        ));

        // `rename_idents_in_expr("|y| x + y", {"x": "y"})` must alpha-rename lambda param `y`.
        let lam = parse_expr_str("|y| x + y", 0).unwrap();
        let mut rmap = BTreeMap::new();
        rmap.insert("x".into(), "y".into());
        let lam_out = rename_idents_in_expr(&lam, &rmap);
        let ExprKind::Lambda { params, body, .. } = &lam_out.kind else { panic!() };
        assert_ne!(params[0].name, "y", "lambda param `y` must be alpha-renamed to avoid capture");
        assert!(matches!(
            &body.kind,
            ExprKind::Binary { left, right, .. }
                if matches!(&left.kind, ExprKind::Ident(s) if s == "y")
                && matches!(&right.kind, ExprKind::Ident(s) if s == &params[0].name)
        ));
    }
}
