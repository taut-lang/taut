//! Conservative termination & trap-freedom witness classifier for `--audit-specs`.
//!
//! Partial-correctness verification can prove `ensures false` with zero diagnostics when a
//! function body diverges (`while true {}`, unguarded recursion) or aborts (`panic`,
//! `unreachable`, `assert`, unproved runtime trap). This pass computes the closed set of
//! functions that MUST NOT be trusted as terminating realizability witnesses so Z3 verifies
//! `∀x. P(x) ⇒ ∃y. R(y) ∧ Q(x, y)` directly instead.

use crate::checker::{CheckReport, CheckerCtx, expr_simple_path, type_head_name};
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::{Block, CastMode, Expr, ExprKind, FnDecl, Item, Program, Stmt};

fn is_aborting_or_trapping_name(name: &str) -> bool {
    matches!(
        name,
        "panic"
            | "unreachable"
            | "trap"
            | "abort"
            | "exit"
            | "todo"
            | "unimplemented"
            | "assert"
            | "debug_assert"
            | "expect"
            | "unwrap"
    ) || [
        "panic_", "assert_", "sys_", "raw_", "ptr_", "c_", "extern_", "thread_", "net_", "chan_",
        "mutex_", "reactor_", "tn_gpu_",
    ]
    .iter()
    .any(|p| name.starts_with(p))
}

#[allow(clippy::too_many_arguments)]
fn expr_may_diverge_or_abort(
    ctx: &CheckerCtx,
    f: &FnDecl,
    short_name: &str,
    rep: Option<&CheckReport>,
    expr: &Expr,
    locals: &BTreeSet<String>,
    fn_callees: &mut BTreeSet<String>,
    method_callees: &mut BTreeSet<String>,
) -> bool {
    match &expr.kind {
        ExprKind::Unsafe(_) | ExprKind::Try(_) | ExprKind::Await(_) => true,
        ExprKind::Cast { expr: inner, mode, .. } => {
            (*mode == CastMode::CheckedTrap
                && !rep.is_some_and(|r| r.infallible_casts.contains_for(expr.id, None)))
                || expr_may_diverge_or_abort(ctx, f, short_name, rep, inner, locals, fn_callees, method_callees)
        }
        ExprKind::Index { target, index } => {
            !rep.is_some_and(|r| r.proved_safe_indices.contains_for(expr.id, None))
                || expr_may_diverge_or_abort(ctx, f, short_name, rep, target, locals, fn_callees, method_callees)
                || expr_may_diverge_or_abort(ctx, f, short_name, rep, index, locals, fn_callees, method_callees)
        }
        ExprKind::Call { callee, args } => {
            let head = match &callee.kind {
                ExprKind::GenericInst { expr: inner, .. } => inner.as_ref(),
                _ => callee.as_ref(),
            };
            let bad_callee = match &head.kind {
                ExprKind::Ident(n) => {
                    fn_callees.insert(n.clone());
                    is_aborting_or_trapping_name(n)
                        || locals.contains(n)
                        || ((n == &f.name || n == short_name) && f.decreases.is_empty())
                        || ctx.defs.non_total_fns.contains(n)
                        || (ctx.defs.recursive_sccs.contains_key(n) && f.decreases.is_empty())
                }
                ExprKind::Field { target, field } => {
                    method_callees.insert(field.clone());
                    if let Some(p) = expr_simple_path(target) {
                        fn_callees.insert(format!("{}::{}", p, field));
                    }
                    is_aborting_or_trapping_name(field)
                        || (field == short_name && f.decreases.is_empty())
                        || ctx.defs.non_total_fns.contains(field)
                        || expr_may_diverge_or_abort(ctx, f, short_name, rep, target, locals, fn_callees, method_callees)
                }
                _ => true,
            };
            bad_callee
                || args.iter().any(|a| {
                    expr_may_diverge_or_abort(ctx, f, short_name, rep, &a.value, locals, fn_callees, method_callees)
                })
        }
        ExprKind::Block(b) | ExprKind::Wrapping(b) => {
            block_may_diverge_or_abort(ctx, f, short_name, rep, b, locals, fn_callees, method_callees)
        }
        ExprKind::If { cond, then_block, else_branch } => {
            expr_may_diverge_or_abort(ctx, f, short_name, rep, cond, locals, fn_callees, method_callees)
                || block_may_diverge_or_abort(ctx, f, short_name, rep, then_block, locals, fn_callees, method_callees)
                || else_branch.as_deref().is_some_and(|e| {
                    expr_may_diverge_or_abort(ctx, f, short_name, rep, e, locals, fn_callees, method_callees)
                })
        }
        ExprKind::Match { scrutinee, arms } => {
            expr_may_diverge_or_abort(ctx, f, short_name, rep, scrutinee, locals, fn_callees, method_callees)
                || arms.iter().any(|a| {
                    a.guard.as_ref().is_some_and(|g| {
                        expr_may_diverge_or_abort(ctx, f, short_name, rep, g, locals, fn_callees, method_callees)
                    }) || expr_may_diverge_or_abort(ctx, f, short_name, rep, &a.body, locals, fn_callees, method_callees)
                })
        }
        ExprKind::Binary { left, right, .. } | ExprKind::Range { start: left, end: right } => {
            expr_may_diverge_or_abort(ctx, f, short_name, rep, left, locals, fn_callees, method_callees)
                || expr_may_diverge_or_abort(ctx, f, short_name, rep, right, locals, fn_callees, method_callees)
        }
        ExprKind::Unary { expr: i, .. }
        | ExprKind::TryCast { expr: i, .. }
        | ExprKind::Field { target: i, .. }
        | ExprKind::TupleIndex { target: i, .. }
        | ExprKind::MatchPred { scrutinee: i, .. }
        | ExprKind::GenericInst { expr: i, .. }
        | ExprKind::ArrayRepeat { value: i, .. } => {
            expr_may_diverge_or_abort(ctx, f, short_name, rep, i, locals, fn_callees, method_callees)
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => es
            .iter()
            .any(|e| expr_may_diverge_or_abort(ctx, f, short_name, rep, e, locals, fn_callees, method_callees)),
        ExprKind::RecordLit { fields, .. } => fields
            .iter()
            .any(|(_, v)| expr_may_diverge_or_abort(ctx, f, short_name, rep, v, locals, fn_callees, method_callees)),
        ExprKind::RecordUpdate { base, fields, .. } => {
            expr_may_diverge_or_abort(ctx, f, short_name, rep, base, locals, fn_callees, method_callees)
                || fields.iter().any(|(_, v)| {
                    expr_may_diverge_or_abort(ctx, f, short_name, rep, v, locals, fn_callees, method_callees)
                })
        }
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn block_may_diverge_or_abort(
    ctx: &CheckerCtx,
    f: &FnDecl,
    short_name: &str,
    rep: Option<&CheckReport>,
    blk: &Block,
    outer_locals: &BTreeSet<String>,
    fn_callees: &mut BTreeSet<String>,
    method_callees: &mut BTreeSet<String>,
) -> bool {
    let mut locals = outer_locals.clone();
    for s in &blk.stmts {
        let bad = match s {
            Stmt::Assert { .. } => true,
            Stmt::While { cond, decreases, body, .. } => {
                decreases.is_none()
                    || expr_may_diverge_or_abort(ctx, f, short_name, rep, cond, &locals, fn_callees, method_callees)
                    || block_may_diverge_or_abort(ctx, f, short_name, rep, body, &locals, fn_callees, method_callees)
            }
            Stmt::For { iter, body, .. } => {
                !matches!(iter.kind, ExprKind::Range { .. })
                    || expr_may_diverge_or_abort(ctx, f, short_name, rep, iter, &locals, fn_callees, method_callees)
                    || block_may_diverge_or_abort(ctx, f, short_name, rep, body, &locals, fn_callees, method_callees)
            }
            Stmt::Let { name, value, .. } => {
                let b = expr_may_diverge_or_abort(ctx, f, short_name, rep, value, &locals, fn_callees, method_callees);
                if name != "_" {
                    locals.insert(name.clone());
                }
                b
            }
            Stmt::LetTuple { names, value, .. } => {
                let b = expr_may_diverge_or_abort(ctx, f, short_name, rep, value, &locals, fn_callees, method_callees);
                for n in names {
                    if n != "_" {
                        locals.insert(n.clone());
                    }
                }
                b
            }
            Stmt::LetRecord { fields, value, .. } => {
                let b = expr_may_diverge_or_abort(ctx, f, short_name, rep, value, &locals, fn_callees, method_callees);
                for (_, bn, _) in fields {
                    if bn != "_" {
                        locals.insert(bn.clone());
                    }
                }
                b
            }
            Stmt::Assign { target, value, .. } => {
                expr_may_diverge_or_abort(ctx, f, short_name, rep, target, &locals, fn_callees, method_callees)
                    || expr_may_diverge_or_abort(ctx, f, short_name, rep, value, &locals, fn_callees, method_callees)
            }
            Stmt::Expr { expr, .. } => {
                expr_may_diverge_or_abort(ctx, f, short_name, rep, expr, &locals, fn_callees, method_callees)
            }
            Stmt::Return { value, .. } => value.as_ref().is_some_and(|v| {
                expr_may_diverge_or_abort(ctx, f, short_name, rep, v, &locals, fn_callees, method_callees)
            }),
            Stmt::Break { value, .. } => value.as_deref().is_some_and(|v| {
                expr_may_diverge_or_abort(ctx, f, short_name, rep, v, &locals, fn_callees, method_callees)
            }),
            Stmt::Phase { body, .. } | Stmt::Defer { body, .. } => {
                block_may_diverge_or_abort(ctx, f, short_name, rep, body, &locals, fn_callees, method_callees)
            }
            Stmt::Continue { .. } | Stmt::Ghost { .. } => false,
        };
        if bad {
            return true;
        }
    }
    blk.tail.as_deref().is_some_and(|t| {
        expr_may_diverge_or_abort(ctx, f, short_name, rep, t, &locals, fn_callees, method_callees)
    })
}

/// Computes the call-graph-closed set of functions and `impl` methods (`Type::method`) that may
/// diverge, abort, trap, or recurse without a verified `decreases` clause.
pub(crate) fn compute_non_witness_fns(
    program: &Program,
    ctx: &CheckerCtx,
    rep: Option<&CheckReport>,
) -> BTreeSet<String> {
    struct NodeInfo {
        short_method: Option<String>,
        has_decreases: bool,
        fn_callees: BTreeSet<String>,
        method_callees: BTreeSet<String>,
    }
    let mut non_witness: BTreeSet<String> = BTreeSet::new();
    let mut non_witness_methods: BTreeSet<String> = BTreeSet::new();
    let mut nodes: BTreeMap<String, NodeInfo> = BTreeMap::new();
    let mut by_method: BTreeMap<String, Vec<String>> = BTreeMap::new();

    let mut visit = |f: &FnDecl, canon_name: String, short_method: Option<String>| {
        let short = short_method.as_deref().unwrap_or(&f.name);
        let mut locals: BTreeSet<String> = f.params.iter().map(|p| p.name.clone()).collect();
        locals.remove("self");
        let mut fn_callees = BTreeSet::new();
        let mut method_callees = BTreeSet::new();
        let direct_bad = (f.body.stmts.is_empty() && f.body.tail.is_none())
            || f.is_unsafe
            || f.is_ghost
            || f.is_async
            || f.attrs.iter().any(|a| a.name == "verify.opaque")
            || ctx.defs.non_total_fns.contains(&f.name)
            || (ctx.defs.recursive_sccs.contains_key(&f.name) && f.decreases.is_empty())
            || block_may_diverge_or_abort(ctx, f, short, rep, &f.body, &locals, &mut fn_callees, &mut method_callees);
        if direct_bad {
            non_witness.insert(canon_name.clone());
            if let Some(ref m) = short_method {
                non_witness_methods.insert(m.clone());
            }
        }
        if let Some(ref m) = short_method {
            by_method.entry(m.clone()).or_default().push(canon_name.clone());
        }
        nodes.insert(
            canon_name,
            NodeInfo {
                short_method,
                has_decreases: !f.decreases.is_empty(),
                fn_callees,
                method_callees,
            },
        );
    };

    for item in &program.items {
        match item {
            Item::Fn(f) => visit(f, f.name.clone(), None),
            Item::Impl(imp) => {
                let tname = type_head_name(&imp.target_ty);
                for m in &imp.methods {
                    visit(m, format!("{}::{}", tname, m.name), Some(m.name.clone()));
                }
            }
            _ => {}
        }
    }
    drop(visit);
    for item in &program.items {
        match item {
            Item::ExternFn(ef) => {
                non_witness.insert(ef.name.clone());
            }
            Item::Interface(iface) => {
                for m in &iface.methods {
                    non_witness.insert(format!("{}::{}", iface.name, m.name));
                    non_witness_methods.insert(m.name.clone());
                }
            }
            _ => {}
        }
    }

    // Also mark any mutually-recursive function or impl method lacking `decreases`.
    for (start, info) in &nodes {
        if info.has_decreases || non_witness.contains(start) {
            continue;
        }
        let mut stack: Vec<String> = Vec::new();
        let mut visited: BTreeSet<String> = BTreeSet::new();
        for c in &info.fn_callees {
            stack.push(c.clone());
        }
        for m in &info.method_callees {
            if let Some(ms) = by_method.get(m) {
                stack.extend(ms.iter().cloned());
            }
        }
        while let Some(cur) = stack.pop() {
            if cur == *start {
                non_witness.insert(start.clone());
                if let Some(ref m) = info.short_method {
                    non_witness_methods.insert(m.clone());
                }
                break;
            }
            if !visited.insert(cur.clone()) {
                continue;
            }
            if let Some(ci) = nodes.get(&cur) {
                for c in &ci.fn_callees {
                    stack.push(c.clone());
                }
                for m in &ci.method_callees {
                    if let Some(ms) = by_method.get(m) {
                        stack.extend(ms.iter().cloned());
                    }
                }
            }
        }
    }

    // Transitive call-graph closure: any caller of a non-witness function/method is non-witness.
    loop {
        let mut changed = false;
        for (name, info) in &nodes {
            if !non_witness.contains(name)
                && (info.fn_callees.iter().any(|c| non_witness.contains(c))
                    || info.method_callees.iter().any(|m| non_witness_methods.contains(m)))
            {
                non_witness.insert(name.clone());
                if let Some(ref m) = info.short_method {
                    non_witness_methods.insert(m.clone());
                }
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    non_witness
}
