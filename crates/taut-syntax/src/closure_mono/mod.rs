//! Non-escaping higher-order closure monomorphization (`Wave L-2b`).
//!
//! Specializes call sites of higher-order functions taking non-escaping `fn(...)` parameters
//! (such as `apply(x, |v| v + 1)`, `with_tx(|inout tx| ...)`, `Option.map`, `Result.map`,
//! `List.filter`) into direct static `Item::Fn` calls with explicit capture parameters.
//!
//! Shared identically by `taut-lower` (LLVM AOT, Kova AOT, Cranelift JIT, Wasm Direct) and
//! direct `taut-mir` lowering (MIR Eval & M5 MIR verification) while preserving zero extra
//! crate dependencies in `taut-syntax`.

mod rewrite;

use crate::ast::*;
use crate::span::Span;
use rewrite::ClosureMonoCtx;
use std::collections::{BTreeMap, BTreeSet};

/// Returns `true` if `ty` (after unwrapping transparent non-distinct aliases) is a `TypeExpr::Fn`.
pub(super) fn resolve_fn_type(
    ty: &TypeExpr,
    aliases: &BTreeMap<String, TypeAliasDecl>,
) -> Option<(Vec<TypeExpr>, Option<TypeExpr>, Option<FnTypeContract>)> {
    let mut cur = ty.clone();
    for _ in 0..16 {
        match cur {
            TypeExpr::Fn {
                params,
                ret,
                contract,
                ..
            } => {
                return Some((params, ret.map(|r| *r), contract.map(|c| *c)));
            }
            TypeExpr::Named { name, args, .. } => {
                if let Some(ta) = aliases.get(&name)
                    && !ta.is_distinct
                {
                    cur = instantiate_alias_base(ta, &args);
                    continue;
                }
                return None;
            }
            _ => return None,
        }
    }
    None
}

/// Returns `true` iff `program` contains any non-generic function with a `TypeExpr::Fn` param.
pub fn program_has_fn_params(program: &Program) -> bool {
    let aliases: BTreeMap<String, TypeAliasDecl> = program
        .items
        .iter()
        .filter_map(|it| match it {
            Item::TypeAlias(ta) => Some((ta.name.clone(), ta.clone())),
            _ => None,
        })
        .collect();
    program.items.iter().any(|it| match it {
        Item::Fn(f) if f.type_params.is_empty() && !f.is_async && !f.is_ghost => f
            .params
            .iter()
            .any(|p| resolve_fn_type(&p.ty, &aliases).is_some()),
        _ => false,
    })
}

/// Conservative static check: returns `true` iff `param_name` is invoked **at most once**
/// and **at least once** (exactly once along every non-diverging path, never inside a loop)
/// inside `f.body` and never escapes. Used by `taut-verify` linear-resource analysis for
/// single-shot callbacks (`with_tx`, `apply_once`, etc.).
pub fn is_fn_param_single_shot(f: &FnDecl, param_name: &str) -> bool {
    let empty_hofs = BTreeMap::new();
    if !is_param_non_escaping_block(&f.body, param_name, &f.name, &empty_hofs) {
        return false;
    }
    count_param_calls_block(&f.body, param_name, 0) == Some(1)
}

fn count_param_calls_block(blk: &Block, param_name: &str, loop_depth: usize) -> Option<usize> {
    let mut total = 0usize;
    let mut shadowed = false;
    for stmt in &blk.stmts {
        if shadowed {
            break;
        }
        match stmt {
            Stmt::Let { name, value, .. } => {
                total += count_param_calls_expr(value, param_name, loop_depth)?;
                if name == param_name {
                    shadowed = true;
                }
            }
            Stmt::LetTuple { names, value, .. } => {
                total += count_param_calls_expr(value, param_name, loop_depth)?;
                if names.iter().any(|n| n == param_name) {
                    shadowed = true;
                }
            }
            Stmt::LetRecord { fields, value, .. } => {
                total += count_param_calls_expr(value, param_name, loop_depth)?;
                if fields.iter().any(|(_, b, _)| b == param_name) {
                    shadowed = true;
                }
            }
            Stmt::Assign { target, value, .. } => {
                total += count_param_calls_expr(target, param_name, loop_depth)?;
                total += count_param_calls_expr(value, param_name, loop_depth)?;
            }
            Stmt::Expr { expr, .. } => {
                total += count_param_calls_expr(expr, param_name, loop_depth)?;
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    total += count_param_calls_expr(v, param_name, loop_depth)?;
                }
                return Some(total);
            }
            Stmt::While { cond, body, .. } => {
                total += count_param_calls_expr(cond, param_name, loop_depth + 1)?;
                if count_param_calls_block(body, param_name, loop_depth + 1)? > 0 {
                    return None;
                }
            }
            Stmt::For { iter, step, body, .. } => {
                total += count_param_calls_expr(iter, param_name, loop_depth)?;
                if let Some(s) = step {
                    total += count_param_calls_expr(s, param_name, loop_depth)?;
                }
                if count_param_calls_block(body, param_name, loop_depth + 1)? > 0 {
                    return None;
                }
            }
            Stmt::Defer { body, .. } | Stmt::Phase { body, .. } => {
                total += count_param_calls_block(body, param_name, loop_depth)?;
            }
            Stmt::Assert { .. } | Stmt::Ghost { .. } | Stmt::Break { .. } | Stmt::Continue { .. } => {}
        }
    }
    if !shadowed
        && let Some(tail) = &blk.tail
    {
        total += count_param_calls_expr(tail, param_name, loop_depth)?;
    }
    Some(total)
}

fn count_param_calls_expr(expr: &Expr, param_name: &str, loop_depth: usize) -> Option<usize> {
    match &expr.kind {
        ExprKind::Call { callee, args } => {
            let mut n = 0usize;
            if matches!(&callee.kind, ExprKind::Ident(s) if s == param_name) {
                if loop_depth > 0 {
                    return None;
                }
                n += 1;
            } else {
                n += count_param_calls_expr(callee, param_name, loop_depth)?;
            }
            for a in args {
                n += count_param_calls_expr(&a.value, param_name, loop_depth)?;
            }
            Some(n)
        }
        ExprKind::Binary { left, right, .. } => {
            Some(count_param_calls_expr(left, param_name, loop_depth)?
                + count_param_calls_expr(right, param_name, loop_depth)?)
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::Await(e)
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::ArrayRepeat { value: e, .. }
        | ExprKind::GenericInst { expr: e, .. } => count_param_calls_expr(e, param_name, loop_depth),
        ExprKind::Index { target, index } => {
            Some(count_param_calls_expr(target, param_name, loop_depth)?
                + count_param_calls_expr(index, param_name, loop_depth)?)
        }
        ExprKind::Range { start, end } => {
            Some(count_param_calls_expr(start, param_name, loop_depth)?
                + count_param_calls_expr(end, param_name, loop_depth)?)
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => {
            let mut n = 0;
            for e in es {
                n += count_param_calls_expr(e, param_name, loop_depth)?;
            }
            Some(n)
        }
        ExprKind::RecordLit { fields, .. } => {
            let mut n = 0;
            for (_, v) in fields {
                n += count_param_calls_expr(v, param_name, loop_depth)?;
            }
            Some(n)
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            let mut n = count_param_calls_expr(base, param_name, loop_depth)?;
            for (_, v) in fields {
                n += count_param_calls_expr(v, param_name, loop_depth)?;
            }
            Some(n)
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            let c = count_param_calls_expr(cond, param_name, loop_depth)?;
            let t = count_param_calls_block(then_block, param_name, loop_depth)?;
            let e = match else_branch {
                Some(eb) => count_param_calls_expr(eb, param_name, loop_depth)?,
                None => 0,
            };
            if t != e {
                return None;
            }
            Some(c + t)
        }
        ExprKind::Match { scrutinee, arms } => {
            let s = count_param_calls_expr(scrutinee, param_name, loop_depth)?;
            let mut arm_count: Option<usize> = None;
            for arm in arms {
                if let Some(g) = &arm.guard
                    && count_param_calls_expr(g, param_name, loop_depth)? > 0
                {
                    return None;
                }
                let ac = count_param_calls_expr(&arm.body, param_name, loop_depth)?;
                match arm_count {
                    None => arm_count = Some(ac),
                    Some(prev) if prev != ac => return None,
                    Some(_) => {}
                }
            }
            Some(s + arm_count.unwrap_or(0))
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
            count_param_calls_block(b, param_name, loop_depth)
        }
        ExprKind::Lambda { body, .. } => {
            if count_param_calls_expr(body, param_name, loop_depth + 1)? > 0 {
                return None;
            }
            Some(0)
        }
        _ => Some(0),
    }
}

pub(super) fn pattern_binds_name(pat: &Pattern, target: &str) -> bool {
    match pat {
        Pattern::Ident(n, _) => n == target,
        Pattern::Variant { binding, .. } => binding.as_deref() == Some(target),
        Pattern::VariantMulti { patterns, .. } => {
            patterns.iter().any(|p| pattern_binds_name(p, target))
        }
        Pattern::Tuple(ps, _) => ps.iter().any(|p| pattern_binds_name(p, target)),
        Pattern::Record { fields, .. } => fields.iter().any(|(_, p)| pattern_binds_name(p, target)),
        Pattern::Bind { name, pat, .. } => name == target || pattern_binds_name(pat, target),
        _ => false,
    }
}

pub(super) fn collect_pattern_binds(pat: &Pattern, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::Ident(n, _) if n != "_" => {
            out.insert(n.clone());
        }
        Pattern::Variant { binding: Some(b), .. } if b != "_" => {
            out.insert(b.clone());
        }
        Pattern::VariantMulti { patterns, .. } => {
            for p in patterns {
                collect_pattern_binds(p, out);
            }
        }
        Pattern::Tuple(ps, _) => {
            for p in ps {
                collect_pattern_binds(p, out);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_pattern_binds(p, out);
            }
        }
        Pattern::Bind { name, pat, .. } => {
            if name != "_" {
                out.insert(name.clone());
            }
            collect_pattern_binds(pat, out);
        }
        _ => {}
    }
}

fn is_param_non_escaping_block(
    blk: &Block,
    param_name: &str,
    cur_fn_name: &str,
    hof_non_escaping_slots: &BTreeMap<String, BTreeSet<usize>>,
) -> bool {
    let mut shadowed = false;
    for stmt in &blk.stmts {
        if shadowed {
            break;
        }
        match stmt {
            Stmt::Let { name, value, .. } => {
                if !is_param_non_escaping_expr(value, param_name, cur_fn_name, hof_non_escaping_slots) {
                    return false;
                }
                if name == param_name {
                    shadowed = true;
                }
            }
            Stmt::LetTuple { names, value, .. } => {
                if !is_param_non_escaping_expr(value, param_name, cur_fn_name, hof_non_escaping_slots) {
                    return false;
                }
                if names.iter().any(|n| n == param_name) {
                    shadowed = true;
                }
            }
            Stmt::LetRecord { fields, value, .. } => {
                if !is_param_non_escaping_expr(value, param_name, cur_fn_name, hof_non_escaping_slots) {
                    return false;
                }
                if fields.iter().any(|(_, b, _)| b == param_name) {
                    shadowed = true;
                }
            }
            Stmt::Assign { target, value, .. } => {
                if !is_param_non_escaping_expr(target, param_name, cur_fn_name, hof_non_escaping_slots)
                    || !is_param_non_escaping_expr(value, param_name, cur_fn_name, hof_non_escaping_slots)
                {
                    return false;
                }
            }
            Stmt::Return { value: Some(v), .. } => {
                if !is_param_non_escaping_expr(v, param_name, cur_fn_name, hof_non_escaping_slots) {
                    return false;
                }
            }
            Stmt::Break { value: Some(v), .. } => {
                if !is_param_non_escaping_expr(v, param_name, cur_fn_name, hof_non_escaping_slots) {
                    return false;
                }
            }
            Stmt::Expr { expr, .. } => {
                if !is_param_non_escaping_expr(expr, param_name, cur_fn_name, hof_non_escaping_slots) {
                    return false;
                }
            }
            Stmt::While { cond, body, .. } => {
                if !is_param_non_escaping_expr(cond, param_name, cur_fn_name, hof_non_escaping_slots)
                    || !is_param_non_escaping_block(body, param_name, cur_fn_name, hof_non_escaping_slots)
                {
                    return false;
                }
            }
            Stmt::For {
                binding,
                iter,
                step,
                body,
                ..
            } => {
                if !is_param_non_escaping_expr(iter, param_name, cur_fn_name, hof_non_escaping_slots) {
                    return false;
                }
                if let Some(s) = step
                    && !is_param_non_escaping_expr(s, param_name, cur_fn_name, hof_non_escaping_slots)
                {
                    return false;
                }
                let shadows = match binding {
                    ForBinding::Ident(n) => n == param_name,
                    ForBinding::Tuple(ns) => ns.iter().any(|n| n == param_name),
                };
                if !shadows
                    && !is_param_non_escaping_block(body, param_name, cur_fn_name, hof_non_escaping_slots)
                {
                    return false;
                }
            }
            Stmt::Defer { body, .. } | Stmt::Phase { body, .. } => {
                if !is_param_non_escaping_block(body, param_name, cur_fn_name, hof_non_escaping_slots) {
                    return false;
                }
            }
            _ => {}
        }
    }
    if !shadowed
        && let Some(tail) = &blk.tail
        && !is_param_non_escaping_expr(tail, param_name, cur_fn_name, hof_non_escaping_slots)
    {
        return false;
    }
    true
}

fn is_param_non_escaping_expr(
    expr: &Expr,
    param_name: &str,
    cur_fn_name: &str,
    hof_non_escaping_slots: &BTreeMap<String, BTreeSet<usize>>,
) -> bool {
    match &expr.kind {
        ExprKind::Ident(s) => s != param_name,
        ExprKind::Call { callee, args } => {
            if matches!(&callee.kind, ExprKind::Ident(s) if s == param_name) {
                return args.iter().all(|a| {
                    is_param_non_escaping_expr(&a.value, param_name, cur_fn_name, hof_non_escaping_slots)
                });
            }
            if !is_param_non_escaping_expr(callee, param_name, cur_fn_name, hof_non_escaping_slots) {
                return false;
            }
            let callee_slots = match &callee.kind {
                ExprKind::Ident(cname) => hof_non_escaping_slots.get(cname),
                _ => None,
            };
            for (idx, a) in args.iter().enumerate() {
                if matches!(&a.value.kind, ExprKind::Ident(s) if s == param_name) {
                    let allowed_forward = callee_slots.is_some_and(|s| s.contains(&idx))
                        || matches!(&callee.kind, ExprKind::Ident(cname) if cname == cur_fn_name);
                    if !allowed_forward {
                        return false;
                    }
                } else if !is_param_non_escaping_expr(
                    &a.value,
                    param_name,
                    cur_fn_name,
                    hof_non_escaping_slots,
                ) {
                    return false;
                }
            }
            true
        }
        ExprKind::Binary { left, right, .. } => {
            is_param_non_escaping_expr(left, param_name, cur_fn_name, hof_non_escaping_slots)
                && is_param_non_escaping_expr(right, param_name, cur_fn_name, hof_non_escaping_slots)
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::Await(e)
        | ExprKind::Old(e)
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::ArrayRepeat { value: e, .. }
        | ExprKind::GenericInst { expr: e, .. } => {
            is_param_non_escaping_expr(e, param_name, cur_fn_name, hof_non_escaping_slots)
        }
        ExprKind::Index { target, index } => {
            is_param_non_escaping_expr(target, param_name, cur_fn_name, hof_non_escaping_slots)
                && is_param_non_escaping_expr(index, param_name, cur_fn_name, hof_non_escaping_slots)
        }
        ExprKind::Range { start, end } => {
            is_param_non_escaping_expr(start, param_name, cur_fn_name, hof_non_escaping_slots)
                && is_param_non_escaping_expr(end, param_name, cur_fn_name, hof_non_escaping_slots)
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => es.iter().all(|e| {
            is_param_non_escaping_expr(e, param_name, cur_fn_name, hof_non_escaping_slots)
        }),
        ExprKind::RecordLit { fields, .. } => fields.iter().all(|(_, v)| {
            is_param_non_escaping_expr(v, param_name, cur_fn_name, hof_non_escaping_slots)
        }),
        ExprKind::RecordUpdate { base, fields, .. } => {
            is_param_non_escaping_expr(base, param_name, cur_fn_name, hof_non_escaping_slots)
                && fields.iter().all(|(_, v)| {
                    is_param_non_escaping_expr(v, param_name, cur_fn_name, hof_non_escaping_slots)
                })
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            is_param_non_escaping_expr(cond, param_name, cur_fn_name, hof_non_escaping_slots)
                && is_param_non_escaping_block(
                    then_block,
                    param_name,
                    cur_fn_name,
                    hof_non_escaping_slots,
                )
                && else_branch.as_deref().is_none_or(|eb| {
                    is_param_non_escaping_expr(eb, param_name, cur_fn_name, hof_non_escaping_slots)
                })
        }
        ExprKind::Match { scrutinee, arms } => {
            is_param_non_escaping_expr(scrutinee, param_name, cur_fn_name, hof_non_escaping_slots)
                && arms.iter().all(|arm| {
                    if arm.patterns.iter().any(|p| pattern_binds_name(p, param_name)) {
                        true
                    } else {
                        arm.guard.as_ref().is_none_or(|g| {
                            is_param_non_escaping_expr(
                                g,
                                param_name,
                                cur_fn_name,
                                hof_non_escaping_slots,
                            )
                        }) && is_param_non_escaping_expr(
                            &arm.body,
                            param_name,
                            cur_fn_name,
                            hof_non_escaping_slots,
                        )
                    }
                })
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
            is_param_non_escaping_block(b, param_name, cur_fn_name, hof_non_escaping_slots)
        }
        ExprKind::Lambda { params, body, .. } => {
            if params.iter().any(|p| p.name == param_name) {
                true
            } else {
                !expr_mentions_free_ident(body, param_name)
            }
        }
        _ => true,
    }
}

fn expr_mentions_free_ident(expr: &Expr, target: &str) -> bool {
    let mut free = BTreeSet::new();
    collect_free_idents_expr(expr, &BTreeSet::new(), &mut free);
    free.contains(target)
}

pub(super) fn collect_free_idents_block(
    blk: &Block,
    bound: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    let mut cur = bound.clone();
    for stmt in &blk.stmts {
        collect_free_idents_stmt(stmt, &mut cur, out);
    }
    if let Some(tail) = &blk.tail {
        collect_free_idents_expr(tail, &cur, out);
    }
}

pub(super) fn collect_free_idents_stmt(
    stmt: &Stmt,
    cur: &mut BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    match stmt {
        Stmt::Let { name, value, .. } => {
            collect_free_idents_expr(value, cur, out);
            if name != "_" {
                cur.insert(name.clone());
            }
        }
        Stmt::LetTuple { names, value, .. } => {
            collect_free_idents_expr(value, cur, out);
            for n in names {
                if n != "_" {
                    cur.insert(n.clone());
                }
            }
        }
        Stmt::LetRecord { fields, value, .. } => {
            collect_free_idents_expr(value, cur, out);
            for (_, b, _) in fields {
                if b != "_" {
                    cur.insert(b.clone());
                }
            }
        }
        Stmt::Assign { target, value, .. } => {
            collect_free_idents_expr(target, cur, out);
            collect_free_idents_expr(value, cur, out);
        }
        Stmt::Return { value: Some(v), .. } => {
            collect_free_idents_expr(v, cur, out);
        }
        Stmt::Break { value: Some(v), .. } => {
            collect_free_idents_expr(v, cur, out);
        }
        Stmt::Expr { expr, .. } => collect_free_idents_expr(expr, cur, out),
        Stmt::While { cond, body, .. } => {
            collect_free_idents_expr(cond, cur, out);
            collect_free_idents_block(body, cur, out);
        }
        Stmt::For {
            binding,
            iter,
            step,
            body,
            ..
        } => {
            collect_free_idents_expr(iter, cur, out);
            if let Some(s) = step {
                collect_free_idents_expr(s, cur, out);
            }
            let mut inner = cur.clone();
            match binding {
                ForBinding::Ident(n) if n != "_" => {
                    inner.insert(n.clone());
                }
                ForBinding::Tuple(ns) => {
                    for n in ns {
                        if n != "_" {
                            inner.insert(n.clone());
                        }
                    }
                }
                _ => {}
            }
            collect_free_idents_block(body, &inner, out);
        }
        Stmt::Defer { body, .. } | Stmt::Phase { body, .. } => {
            collect_free_idents_block(body, cur, out);
        }
        _ => {}
    }
}

pub(super) fn collect_free_idents_expr(
    expr: &Expr,
    bound: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    match &expr.kind {
        ExprKind::Ident(s) => {
            if !bound.contains(s) {
                out.insert(s.clone());
            }
        }
        ExprKind::Binary { left, right, .. } => {
            collect_free_idents_expr(left, bound, out);
            collect_free_idents_expr(right, bound, out);
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::Await(e)
        | ExprKind::Old(e)
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::ArrayRepeat { value: e, .. }
        | ExprKind::GenericInst { expr: e, .. } => collect_free_idents_expr(e, bound, out),
        ExprKind::Call { callee, args } => {
            collect_free_idents_expr(callee, bound, out);
            for a in args {
                collect_free_idents_expr(&a.value, bound, out);
            }
        }
        ExprKind::Index { target, index } => {
            collect_free_idents_expr(target, bound, out);
            collect_free_idents_expr(index, bound, out);
        }
        ExprKind::Range { start, end } => {
            collect_free_idents_expr(start, bound, out);
            collect_free_idents_expr(end, bound, out);
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => {
            for e in es {
                collect_free_idents_expr(e, bound, out);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                collect_free_idents_expr(v, bound, out);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            collect_free_idents_expr(base, bound, out);
            for (_, v) in fields {
                collect_free_idents_expr(v, bound, out);
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            collect_free_idents_expr(cond, bound, out);
            collect_free_idents_block(then_block, bound, out);
            if let Some(eb) = else_branch {
                collect_free_idents_expr(eb, bound, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_free_idents_expr(scrutinee, bound, out);
            for arm in arms {
                let mut inner = bound.clone();
                for p in &arm.patterns {
                    collect_pattern_binds(p, &mut inner);
                }
                if let Some(g) = &arm.guard {
                    collect_free_idents_expr(g, &inner, out);
                }
                collect_free_idents_expr(&arm.body, &inner, out);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
            collect_free_idents_block(b, bound, out);
        }
        ExprKind::Lambda { params, body, .. } => {
            let mut inner = bound.clone();
            for p in params {
                if p.name != "_" {
                    inner.insert(p.name.clone());
                }
            }
            collect_free_idents_expr(body, &inner, out);
        }
        ExprKind::Quantifier {
            var, lo, hi, body, ..
        } => {
            collect_free_idents_expr(lo, bound, out);
            collect_free_idents_expr(hi, bound, out);
            let mut inner = bound.clone();
            inner.insert(var.clone());
            collect_free_idents_expr(body, &inner, out);
        }
        _ => {}
    }
}

pub(super) fn root_ident_of_lvalue(expr: &Expr) -> Option<&str> {
    match &expr.kind {
        ExprKind::Ident(s) => Some(s.as_str()),
        ExprKind::Field { target, .. }
        | ExprKind::TupleIndex { target, .. }
        | ExprKind::Index { target, .. } => root_ident_of_lvalue(target),
        _ => None,
    }
}

pub(super) fn collect_mutated_idents_block(
    blk: &Block,
    bound: &BTreeSet<String>,
    fn_inout_params: &BTreeMap<String, Vec<usize>>,
    out: &mut BTreeSet<String>,
) {
    let mut cur = bound.clone();
    for stmt in &blk.stmts {
        match stmt {
            Stmt::Let { name, value, .. } => {
                collect_mutated_idents_expr(value, &cur, fn_inout_params, out);
                if name != "_" {
                    cur.insert(name.clone());
                }
            }
            Stmt::LetTuple { names, value, .. } => {
                collect_mutated_idents_expr(value, &cur, fn_inout_params, out);
                for n in names {
                    if n != "_" {
                        cur.insert(n.clone());
                    }
                }
            }
            Stmt::LetRecord { fields, value, .. } => {
                collect_mutated_idents_expr(value, &cur, fn_inout_params, out);
                for (_, b, _) in fields {
                    if b != "_" {
                        cur.insert(b.clone());
                    }
                }
            }
            Stmt::Assign { target, value, .. } => {
                if let Some(root) = root_ident_of_lvalue(target)
                    && !cur.contains(root)
                {
                    out.insert(root.to_string());
                }
                collect_mutated_idents_expr(target, &cur, fn_inout_params, out);
                collect_mutated_idents_expr(value, &cur, fn_inout_params, out);
            }
            Stmt::Return { value: Some(v), .. } => {
                collect_mutated_idents_expr(v, &cur, fn_inout_params, out);
            }
            Stmt::Break { value: Some(v), .. } => {
                collect_mutated_idents_expr(v, &cur, fn_inout_params, out);
            }
            Stmt::Expr { expr, .. } => {
                collect_mutated_idents_expr(expr, &cur, fn_inout_params, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_mutated_idents_expr(cond, &cur, fn_inout_params, out);
                collect_mutated_idents_block(body, &cur, fn_inout_params, out);
            }
            Stmt::For {
                binding,
                iter,
                step,
                body,
                ..
            } => {
                collect_mutated_idents_expr(iter, &cur, fn_inout_params, out);
                if let Some(s) = step {
                    collect_mutated_idents_expr(s, &cur, fn_inout_params, out);
                }
                let mut inner = cur.clone();
                match binding {
                    ForBinding::Ident(n) if n != "_" => {
                        inner.insert(n.clone());
                    }
                    ForBinding::Tuple(ns) => {
                        for n in ns {
                            if n != "_" {
                                inner.insert(n.clone());
                            }
                        }
                    }
                    _ => {}
                }
                collect_mutated_idents_block(body, &inner, fn_inout_params, out);
            }
            Stmt::Defer { body, .. } | Stmt::Phase { body, .. } => {
                collect_mutated_idents_block(body, &cur, fn_inout_params, out);
            }
            _ => {}
        }
    }
    if let Some(tail) = &blk.tail {
        collect_mutated_idents_expr(tail, &cur, fn_inout_params, out);
    }
}

pub(super) fn collect_mutated_idents_expr(
    expr: &Expr,
    bound: &BTreeSet<String>,
    fn_inout_params: &BTreeMap<String, Vec<usize>>,
    out: &mut BTreeSet<String>,
) {
    match &expr.kind {
        ExprKind::Call { callee, args } => {
            if let ExprKind::Ident(cname) = &callee.kind
                && let Some(io_idxs) = fn_inout_params.get(cname)
            {
                for &idx in io_idxs {
                    if let Some(arg) = args.get(idx)
                        && let Some(root) = root_ident_of_lvalue(&arg.value)
                        && !bound.contains(root)
                    {
                        out.insert(root.to_string());
                    }
                }
            }
            if let ExprKind::Field { target, field } = &callee.kind
                && matches!(
                    field.as_str(),
                    "push" | "pop" | "clear" | "extend" | "set" | "swap" | "reverse"
                )
                && let Some(root) = root_ident_of_lvalue(target)
                && !bound.contains(root)
            {
                out.insert(root.to_string());
            }
            collect_mutated_idents_expr(callee, bound, fn_inout_params, out);
            for a in args {
                collect_mutated_idents_expr(&a.value, bound, fn_inout_params, out);
            }
        }
        ExprKind::Binary { left, right, .. } => {
            collect_mutated_idents_expr(left, bound, fn_inout_params, out);
            collect_mutated_idents_expr(right, bound, fn_inout_params, out);
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::Await(e)
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::ArrayRepeat { value: e, .. }
        | ExprKind::GenericInst { expr: e, .. } => {
            collect_mutated_idents_expr(e, bound, fn_inout_params, out);
        }
        ExprKind::Index { target, index } => {
            collect_mutated_idents_expr(target, bound, fn_inout_params, out);
            collect_mutated_idents_expr(index, bound, fn_inout_params, out);
        }
        ExprKind::Range { start, end } => {
            collect_mutated_idents_expr(start, bound, fn_inout_params, out);
            collect_mutated_idents_expr(end, bound, fn_inout_params, out);
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => {
            for e in es {
                collect_mutated_idents_expr(e, bound, fn_inout_params, out);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                collect_mutated_idents_expr(v, bound, fn_inout_params, out);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            collect_mutated_idents_expr(base, bound, fn_inout_params, out);
            for (_, v) in fields {
                collect_mutated_idents_expr(v, bound, fn_inout_params, out);
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            collect_mutated_idents_expr(cond, bound, fn_inout_params, out);
            collect_mutated_idents_block(then_block, bound, fn_inout_params, out);
            if let Some(eb) = else_branch {
                collect_mutated_idents_expr(eb, bound, fn_inout_params, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_mutated_idents_expr(scrutinee, bound, fn_inout_params, out);
            for arm in arms {
                let mut inner = bound.clone();
                for p in &arm.patterns {
                    collect_pattern_binds(p, &mut inner);
                }
                if let Some(g) = &arm.guard {
                    collect_mutated_idents_expr(g, &inner, fn_inout_params, out);
                }
                collect_mutated_idents_expr(&arm.body, &inner, fn_inout_params, out);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
            collect_mutated_idents_block(b, bound, fn_inout_params, out);
        }
        ExprKind::Lambda { params, body, .. } => {
            let mut inner = bound.clone();
            for p in params {
                if p.name != "_" {
                    inner.insert(p.name.clone());
                }
            }
            collect_mutated_idents_expr(body, &inner, fn_inout_params, out);
        }
        _ => {}
    }
}

pub(super) fn named_ty(name: &str, span: Span) -> TypeExpr {
    TypeExpr::Named {
        name: name.to_string(),
        version: None,
        args: Vec::new(),
        span,
    }
}

/// Monomorphizes all call sites of non-escaping higher-order functions in `program` into
/// direct static `Item::Fn` calls with explicit capture parameters.
pub fn monomorphize_non_escaping_closures(program: &mut Program) -> bool {
    if !program_has_fn_params(program) {
        return false;
    }
    let mut aliases = BTreeMap::new();
    let mut fn_decls = BTreeMap::new();
    let mut fn_ret_tys = BTreeMap::new();
    let mut impl_method_ret_tys = BTreeMap::new();
    let mut fn_inout_params = BTreeMap::new();
    let mut record_fields = BTreeMap::new();
    let mut const_tys = BTreeMap::new();
    let mut name_counts: BTreeMap<String, usize> = BTreeMap::new();
    for item in &program.items {
        if let Item::Fn(f) = item {
            *name_counts.entry(f.name.clone()).or_insert(0) += 1;
        }
    }
    for item in &program.items {
        match item {
            Item::TypeAlias(ta) => {
                aliases.insert(ta.name.clone(), ta.clone());
            }
            Item::Record(r) => {
                let mut fs = BTreeMap::new();
                for f in &r.fields {
                    fs.insert(f.name.clone(), f.ty.clone());
                }
                record_fields.insert(r.name.clone(), fs);
            }
            Item::Const(c) => {
                const_tys.insert(c.name.clone(), c.ty.clone());
            }
            Item::Impl(imp) if imp.type_params.is_empty() => {
                let tname = imp.target_ty.display_name();
                for m in &imp.methods {
                    if let Some(rt) = &m.ret_ty {
                        let eff = if rt.display_name() == "Self" {
                            imp.target_ty.clone()
                        } else {
                            rt.clone()
                        };
                        impl_method_ret_tys.insert((tname.clone(), m.name.clone()), eff);
                    }
                }
            }
            Item::Fn(f)
                if f.type_params.is_empty() && name_counts.get(&f.name).copied() == Some(1) =>
            {
                if let Some(rt) = &f.ret_ty {
                    fn_ret_tys.insert(f.name.clone(), rt.clone());
                }
                let io: Vec<usize> = f
                    .params
                    .iter()
                    .enumerate()
                    .filter(|(_, p)| p.is_inout)
                    .map(|(i, _)| i)
                    .collect();
                if !io.is_empty() {
                    fn_inout_params.insert(f.name.clone(), io);
                }
                fn_decls.insert(f.name.clone(), f.clone());
            }
            _ => {}
        }
    }

    // Compute fixed-point non-escaping `TypeExpr::Fn` parameter slots for every candidate HOF.
    let mut hof_slots: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    for (fname, f) in &fn_decls {
        if f.is_async || f.is_ghost {
            continue;
        }
        let fn_idxs: BTreeSet<usize> = f
            .params
            .iter()
            .enumerate()
            .filter(|(_, p)| resolve_fn_type(&p.ty, &aliases).is_some())
            .map(|(i, _)| i)
            .collect();
        if !fn_idxs.is_empty() {
            hof_slots.insert(fname.clone(), fn_idxs);
        }
    }
    loop {
        let mut removed_any = false;
        let snapshot = hof_slots.clone();
        for (fname, slots) in hof_slots.iter_mut() {
            let f = &fn_decls[fname];
            slots.retain(|&idx| {
                let keep = is_param_non_escaping_block(&f.body, &f.params[idx].name, fname, &snapshot);
                if !keep {
                    removed_any = true;
                }
                keep
            });
        }
        hof_slots.retain(|_, s| !s.is_empty());
        if !removed_any {
            break;
        }
    }
    if hof_slots.is_empty() {
        return false;
    }

    let mut ctx = ClosureMonoCtx {
        aliases,
        fn_decls,
        fn_ret_tys,
        impl_method_ret_tys,
        fn_inout_params,
        record_fields,
        const_tys,
        hof_slots,
        generated_fns: Vec::new(),
        specialized_hofs: BTreeSet::new(),
        next_id: 0,
    };

    let mut any_changed = false;
    for _round in 0..16 {
        let mut round_changed = false;
        let mut cur_fns_start = 0usize;
        for item in &mut program.items {
            match item {
                Item::Fn(f) if f.type_params.is_empty() && !f.is_ghost => {
                    let mut locals = BTreeMap::new();
                    for p in &f.params {
                        locals.insert(p.name.clone(), p.ty.clone());
                    }
                    let mut lams = BTreeMap::new();
                    if ctx.rewrite_block(&mut f.body, &mut locals, &mut lams) {
                        round_changed = true;
                    }
                }
                Item::Impl(imp) if imp.type_params.is_empty() => {
                    for m in &mut imp.methods {
                        if !m.type_params.is_empty() || m.is_ghost {
                            continue;
                        }
                        let mut locals = BTreeMap::new();
                        for p in &m.params {
                            let pty = if p.name == "self" || p.ty.display_name() == "Self" {
                                imp.target_ty.clone()
                            } else {
                                p.ty.clone()
                            };
                            locals.insert(p.name.clone(), pty);
                        }
                        let mut lams = BTreeMap::new();
                        if ctx.rewrite_block(&mut m.body, &mut locals, &mut lams) {
                            round_changed = true;
                        }
                    }
                }
                _ => {}
            }
        }
        while cur_fns_start < ctx.generated_fns.len() {
            let mut f = ctx.generated_fns[cur_fns_start].clone();
            let mut locals = BTreeMap::new();
            for p in &f.params {
                locals.insert(p.name.clone(), p.ty.clone());
            }
            let mut lams = BTreeMap::new();
            if ctx.rewrite_block(&mut f.body, &mut locals, &mut lams) {
                round_changed = true;
            }
            ctx.generated_fns[cur_fns_start] = f;
            cur_fns_start += 1;
        }
        if !ctx.generated_fns.is_empty() {
            let new_items: Vec<Item> = ctx.generated_fns.drain(..).map(Item::Fn).collect();
            program.items.extend(new_items);
            round_changed = true;
        }
        if round_changed {
            any_changed = true;
        } else {
            break;
        }
    }

    if !any_changed {
        return false;
    }

    let mut still_referenced: BTreeSet<String> = BTreeSet::new();
    for item in &program.items {
        match item {
            Item::Fn(f) if !ctx.specialized_hofs.contains(&f.name) => {
                collect_free_idents_block(&f.body, &BTreeSet::new(), &mut still_referenced);
            }
            Item::Const(c) => {
                collect_free_idents_expr(&c.value, &BTreeSet::new(), &mut still_referenced);
            }
            Item::Impl(imp) => {
                for m in &imp.methods {
                    collect_free_idents_block(&m.body, &BTreeSet::new(), &mut still_referenced);
                }
            }
            _ => {}
        }
    }
    program.items.retain(|it| match it {
        Item::Fn(f) if ctx.specialized_hofs.contains(&f.name) => {
            let keep_exported = f.name == "main"
                || f.is_test
                || f.attrs
                    .iter()
                    .any(|a| a.name == "ffi.export" || a.name == "codegen.used" || a.name == "test");
            keep_exported || still_referenced.contains(&f.name)
        }
        _ => true,
    });

    true
}
