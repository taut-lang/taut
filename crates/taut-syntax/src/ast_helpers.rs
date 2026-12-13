//! Shared frontend AST query helpers (`ast_helpers.rs`).
//!
//! Centralizes common `ExprKind` / `Stmt` traversals (human-readable expression summaries,
//! fallback inlay type inference, and call-site collection) inside `taut-syntax` so
//! downstream crates (`taut-cli`, `taut-pkg`, etc.) avoid duplicating `ExprKind::` matches.

use crate::ast::*;
use crate::span::Span;
use std::collections::BTreeMap;

/// Concise single-line human-readable summary of an expression (used by LSP hover/diagnostics).
pub fn expr_brief(expr: &Expr) -> String {
    match &expr.kind {
        ExprKind::Int(n) => n.to_string(),
        ExprKind::Float(f) => f.to_string(),
        ExprKind::Bool(b) => b.to_string(),
        ExprKind::Str(s) => format!("{:?}", s),
        ExprKind::Ident(s) => s.clone(),
        ExprKind::Binary { op, left, right } => {
            let op_s = match op {
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::Mul => "*",
                BinOp::Div => "/",
                BinOp::Mod => "%",
                BinOp::MatMul => "@",
                BinOp::Eq => "==",
                BinOp::Ne => "!=",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                BinOp::And => "&&",
                BinOp::Or => "||",
                BinOp::BitAnd => "&",
                BinOp::BitOr => "|",
                BinOp::BitXor => "^",
                BinOp::Shl => "<<",
                BinOp::Shr => ">>",
                BinOp::Implies => "==>",
                BinOp::Concat => "++",
            };
            format!("{} {} {}", expr_brief(left), op_s, expr_brief(right))
        }
        ExprKind::Field { target, field } => format!("{}.{}", expr_brief(target), field),
        ExprKind::Call { callee, args } => {
            let a: Vec<String> = args.iter().map(|x| expr_brief(&x.value)).collect();
            format!("{}({})", expr_brief(callee), a.join(", "))
        }
        _ => "...".into(),
    }
}

/// Best-effort syntactic fallback type hint for `let`/`var` bindings when authoritative
/// `SemanticIndex` information is unavailable (e.g. during transient syntax errors).
pub fn infer_expr_display_type(
    expr: &Expr,
    prog: &Program,
    locals: &BTreeMap<String, String>,
) -> Option<String> {
    match &expr.kind {
        ExprKind::Int(_) => Some("Int".into()),
        ExprKind::Float(_) => Some("Float".into()),
        ExprKind::Bool(_) => Some("Bool".into()),
        ExprKind::Str(_) => Some("Text".into()),
        ExprKind::Ident(s) => locals.get(s).cloned(),
        ExprKind::RecordLit { name, .. } => Some(name.clone()),
        ExprKind::Cast { ty, .. } => Some(ty.display_name()),
        ExprKind::List(es) => {
            let elem = es
                .first()
                .and_then(|e| infer_expr_display_type(e, prog, locals))
                .unwrap_or_else(|| "Any".into());
            Some(format!("List[{}]", elem))
        }
        ExprKind::Tuple(es) => {
            let parts: Vec<String> = es
                .iter()
                .map(|e| infer_expr_display_type(e, prog, locals).unwrap_or_else(|| "_".into()))
                .collect();
            Some(format!("({})", parts.join(", ")))
        }
        ExprKind::Unary { op, expr: inner } => match op {
            UnOp::Not => Some("Bool".into()),
            _ => infer_expr_display_type(inner, prog, locals),
        },
        ExprKind::Binary { op, left, right } => match op {
            BinOp::Eq
            | BinOp::Ne
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge
            | BinOp::And
            | BinOp::Or
            | BinOp::Implies => Some("Bool".into()),
            BinOp::Concat => Some("Text".into()),
            _ => infer_expr_display_type(left, prog, locals)
                .or_else(|| infer_expr_display_type(right, prog, locals)),
        },
        ExprKind::Field { target, field } => {
            let recv_ty = infer_expr_display_type(target, prog, locals)?;
            let short_recv = recv_ty.rsplit("__").next().unwrap_or(&recv_ty);
            for item in &prog.items {
                if let Item::Record(r) = item {
                    let rshort = r.name.rsplit("__").next().unwrap_or(&r.name);
                    if r.name == recv_ty || rshort == short_recv {
                        if let Some(f) = r.fields.iter().find(|fd| fd.name == *field) {
                            return Some(f.ty.display_name());
                        }
                    }
                }
            }
            None
        }
        ExprKind::Call { callee, .. } => {
            let fname = match &callee.kind {
                ExprKind::Ident(s) => Some(s.as_str()),
                ExprKind::Field { field, .. } => Some(field.as_str()),
                _ => None,
            }?;
            match fname {
                "len" | "byte_at" | "float_to_int" | "time_now_ms" | "thread_spawn"
                | "thread_join" | "task_spawn" | "task_join" => return Some("Int".into()),
                "int_to_float" | "parse_float" => return Some("Float".into()),
                "is_finite" | "float_is_nan" => return Some("Bool".into()),
                "str_slice" | "str_concat" | "float_to_text" | "int_to_text"
                | "float_fmt_fixed" | "int_fmt_radix" => return Some("Text".into()),
                "atomic_new" => return Some("AtomicInt".into()),
                _ => {}
            }
            for item in &prog.items {
                match item {
                    Item::Fn(f) if f.name == fname || f.name.ends_with(&format!("__{}", fname)) => {
                        if let Some(rt) = &f.ret_ty {
                            return Some(rt.display_name());
                        }
                    }
                    Item::Impl(imp) => {
                        for m in &imp.methods {
                            if m.name == fname {
                                if let Some(rt) = &m.ret_ty {
                                    return Some(rt.display_name());
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            None
        }
        ExprKind::If {
            then_block,
            else_branch,
            ..
        } => then_block
            .tail
            .as_deref()
            .and_then(|e| infer_expr_display_type(e, prog, locals))
            .or_else(|| {
                else_branch
                    .as_deref()
                    .and_then(|e| infer_expr_display_type(e, prog, locals))
            }),
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => b
            .tail
            .as_deref()
            .and_then(|e| infer_expr_display_type(e, prog, locals)),
        _ => None,
    }
}

/// Collects every direct/method/generic call site `(callee_name, span)` inside an expression.
pub fn collect_call_sites_expr(expr: &Expr, out: &mut Vec<(String, Span)>) {
    match &expr.kind {
        ExprKind::Call { callee, args } => {
            match &callee.kind {
                ExprKind::Ident(name) => out.push((name.clone(), callee.span)),
                ExprKind::Field { target, field } => {
                    out.push((field.clone(), callee.span));
                    collect_call_sites_expr(target, out);
                }
                ExprKind::GenericInst { expr: inner, .. } => match &inner.kind {
                    ExprKind::Ident(name) => out.push((name.clone(), inner.span)),
                    ExprKind::Field { target, field } => {
                        out.push((field.clone(), inner.span));
                        collect_call_sites_expr(target, out);
                    }
                    _ => collect_call_sites_expr(inner, out),
                },
                _ => collect_call_sites_expr(callee, out),
            }
            for a in args {
                collect_call_sites_expr(&a.value, out);
            }
        }
        ExprKind::Binary { left, right, .. } => {
            collect_call_sites_expr(left, out);
            collect_call_sites_expr(right, out);
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Await(e) => collect_call_sites_expr(e, out),
        ExprKind::Index { target, index } => {
            collect_call_sites_expr(target, out);
            collect_call_sites_expr(index, out);
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => {
            for e in es {
                collect_call_sites_expr(e, out);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                collect_call_sites_expr(v, out);
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            collect_call_sites_expr(cond, out);
            collect_call_sites_block(then_block, out);
            if let Some(eb) = else_branch {
                collect_call_sites_expr(eb, out);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => collect_call_sites_block(b, out),
        ExprKind::Match { scrutinee, arms } => {
            collect_call_sites_expr(scrutinee, out);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    collect_call_sites_expr(g, out);
                }
                collect_call_sites_expr(&arm.body, out);
            }
        }
        ExprKind::Lambda { body, .. } => collect_call_sites_expr(body, out),
        _ => {}
    }
}

/// Collects every call site `(callee_name, span)` inside a block.
pub fn collect_call_sites_block(blk: &Block, out: &mut Vec<(String, Span)>) {
    for s in &blk.stmts {
        match s {
            Stmt::Let { value, .. } | Stmt::LetTuple { value, .. } => {
                collect_call_sites_expr(value, out);
            }
            Stmt::Assign { target, value, .. } => {
                collect_call_sites_expr(target, out);
                collect_call_sites_expr(value, out);
            }
            Stmt::Expr { expr, .. }
            | Stmt::Assert { cond: expr, .. }
            | Stmt::Return { value: Some(expr), .. } => {
                collect_call_sites_expr(expr, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_call_sites_expr(cond, out);
                collect_call_sites_block(body, out);
            }
            Stmt::For { iter, body, .. } => {
                collect_call_sites_expr(iter, out);
                collect_call_sites_block(body, out);
            }
            Stmt::Defer { body, .. }
            | Stmt::Mutate { body, .. }
            | Stmt::Phase { body, .. }
            | Stmt::Ghost { body, .. } => {
                collect_call_sites_block(body, out);
            }
            _ => {}
        }
    }
    if let Some(t) = &blk.tail {
        collect_call_sites_expr(t, out);
    }
}

/// Pushes `Stmt::Return` down through trailing `Block` / `If` / `Match` arms so every
/// tail-position call in a `@codegen.musttail` dispatcher lowers via `musttail call`.
pub fn rewrite_block_tail_return_for_musttail(body: &Block) -> Block {
    fn wrap_expr_with_return(e: Expr) -> Block {
        let sp = e.span;
        match e.kind {
            ExprKind::Block(mut b) => {
                if let Some(t) = b.tail.take() {
                    b.stmts.push(stmt_return_tail(*t));
                }
                b
            }
            other => Block {
                stmts: vec![stmt_return_tail(Expr { kind: other, span: sp, id: e.id })],
                tail: None,
                span: sp,
            },
        }
    }

    fn stmt_return_tail(e: Expr) -> Stmt {
        let sp = e.span;
        match e.kind {
            ExprKind::If { cond, mut then_block, else_branch: Some(eb) } => {
                if let Some(t) = then_block.tail.take() {
                    then_block.stmts.push(stmt_return_tail(*t));
                }
                let new_else = match eb.kind {
                    ExprKind::If { .. } => {
                        let eb_sp = eb.span;
                        Expr {
                            kind: ExprKind::Block(Block {
                                stmts: vec![stmt_return_tail(*eb)],
                                tail: None,
                                span: eb_sp,
                            }),
                            span: eb_sp,
                            id: Default::default(),
                        }
                    }
                    _ => {
                        let eb_sp = eb.span;
                        Expr {
                            kind: ExprKind::Block(wrap_expr_with_return(*eb)),
                            span: eb_sp,
                            id: Default::default(),
                        }
                    }
                };
                Stmt::Expr {
                    expr: Expr {
                        kind: ExprKind::If {
                            cond,
                            then_block,
                            else_branch: Some(Box::new(new_else)),
                        },
                        span: sp,
                        id: e.id,
                    },
                    is_discard: false,
                    span: sp,
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                let new_arms = arms
                    .into_iter()
                    .map(|mut arm| {
                        let asp = arm.body.span;
                        arm.body = Expr {
                            kind: ExprKind::Block(wrap_expr_with_return(arm.body)),
                            span: asp,
                            id: Default::default(),
                        };
                        arm
                    })
                    .collect();
                Stmt::Expr {
                    expr: Expr {
                        kind: ExprKind::Match { scrutinee, arms: new_arms },
                        span: sp,
                        id: e.id,
                    },
                    is_discard: false,
                    span: sp,
                }
            }
            ExprKind::Block(mut b) => {
                if let Some(t) = b.tail.take() {
                    b.stmts.push(stmt_return_tail(*t));
                }
                Stmt::Expr {
                    expr: Expr {
                        kind: ExprKind::Block(b),
                        span: sp,
                        id: e.id,
                    },
                    is_discard: false,
                    span: sp,
                }
            }
            other => Stmt::Return {
                value: Some(Expr { kind: other, span: sp, id: e.id }),
                span: sp,
            },
        }
    }

    let mut pushed_body = body.clone();
    if let Some(tail) = pushed_body.tail.take() {
        pushed_body.stmts.push(stmt_return_tail(*tail));
    }
    pushed_body
}

/// Returns true iff `pat` introduces a binding named `name`.
pub fn pattern_binds_name(pat: &Pattern, name: &str) -> bool {
    match pat {
        Pattern::Ident(s, _) => s == name,
        Pattern::Variant { binding: Some(b), .. } => b == name,
        Pattern::VariantMulti { patterns, .. } | Pattern::Tuple(patterns, _) => {
            patterns.iter().any(|p| pattern_binds_name(p, name))
        }
        Pattern::Record { fields, .. } => {
            fields.iter().any(|(_, p)| pattern_binds_name(p, name))
        }
        Pattern::Bind { name: bn, pat, .. } => bn == name || pattern_binds_name(pat, name),
        _ => false,
    }
}

/// Visits direct child expressions/blocks of standard compound expression forms.
///
/// - Returns `Ok(true)` if all children satisfied `on_expr`/`on_block`.
/// - Returns `Ok(false)` on short-circuit failure.
/// - Returns `Err(())` for leaf or specialized forms (`Ident`, `Call`, `Field`, `Index`, `Match`,
///   `Lambda`, `Try`, etc.) so callers handle domain-specific semantics explicitly.
pub fn visit_std_compound_expr_children<FExpr, FBlock>(
    expr: &Expr,
    mut on_expr: FExpr,
    mut on_block: FBlock,
) -> Result<bool, ()>
where
    FExpr: FnMut(&Expr) -> bool,
    FBlock: FnMut(&Block) -> bool,
{
    match &expr.kind {
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::UnitValue { .. } => Ok(true),
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::ArrayRepeat { value: e, .. }
        | ExprKind::Await(e) => Ok(on_expr(e)),
        ExprKind::Binary { left, right, .. } => Ok(on_expr(left) && on_expr(right)),
        ExprKind::RecordLit { fields, .. } => Ok(fields.iter().all(|(_, e)| on_expr(e))),
        ExprKind::List(es) | ExprKind::Tuple(es) => Ok(es.iter().all(on_expr)),
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => Ok(on_expr(cond)
            && on_block(then_block)
            && else_branch.as_deref().is_none_or(on_expr)),
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => Ok(on_block(b)),
        _ => Err(()),
    }
}

/// Extended variant of `visit_std_compound_expr_children` that also traverses `TupleIndex`,
/// `Try`, `GenericInst`, `Old`, `Range`, `MacroCall`, `ComptimeIf`, and `Comptime`.
pub fn visit_ext_compound_expr_children<FExpr, FBlock>(
    expr: &Expr,
    mut on_expr: FExpr,
    mut on_block: FBlock,
) -> Result<bool, ()>
where
    FExpr: FnMut(&Expr) -> bool,
    FBlock: FnMut(&Block) -> bool,
{
    match &expr.kind {
        ExprKind::TupleIndex { target: e, .. }
        | ExprKind::Try(e)
        | ExprKind::GenericInst { expr: e, .. }
        | ExprKind::Old(e) => Ok(on_expr(e)),
        ExprKind::Index { target: left, index: right }
        | ExprKind::Range { start: left, end: right } => Ok(on_expr(left) && on_expr(right)),
        ExprKind::MacroCall { args: es, .. } => Ok(es.iter().all(on_expr)),
        ExprKind::ComptimeIf {
            cond,
            then_block,
            else_branch,
        } => Ok(on_expr(cond)
            && on_block(then_block)
            && else_branch.as_deref().is_none_or(on_expr)),
        ExprKind::Comptime(b) => Ok(on_block(b)),
        _ => visit_std_compound_expr_children(expr, on_expr, on_block),
    }
}

/// Counts identifier occurrences of `name` inside `e` (conservatively returns `1` on unknown forms).
pub fn count_ident_occurrences_expr(e: &Expr, name: &str) -> usize {
    match &e.kind {
        ExprKind::Ident(s) => usize::from(s == name),
        ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Str(_) => 0,
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::ArrayRepeat { value: inner, .. }
        | ExprKind::Await(inner)
        | ExprKind::Field { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. } => count_ident_occurrences_expr(inner, name),
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index { target: left, index: right } => {
            count_ident_occurrences_expr(left, name) + count_ident_occurrences_expr(right, name)
        }
        ExprKind::Call { callee, args } => {
            count_ident_occurrences_expr(callee, name)
                + args
                    .iter()
                    .map(|a| count_ident_occurrences_expr(&a.value, name))
                    .sum::<usize>()
        }
        ExprKind::RecordLit { fields, .. } => fields
            .iter()
            .map(|(_, v)| count_ident_occurrences_expr(v, name))
            .sum(),
        ExprKind::List(es) | ExprKind::Tuple(es) => es
            .iter()
            .map(|v| count_ident_occurrences_expr(v, name))
            .sum(),
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            count_ident_occurrences_expr(cond, name)
                + count_ident_occurrences_block(then_block, name)
                + else_branch
                    .as_deref()
                    .map_or(0, |eb| count_ident_occurrences_expr(eb, name))
        }
        ExprKind::Match { scrutinee, arms } => {
            count_ident_occurrences_expr(scrutinee, name)
                + arms
                    .iter()
                    .map(|a| {
                        a.guard
                            .as_ref()
                            .map_or(0, |g| count_ident_occurrences_expr(g, name))
                            + count_ident_occurrences_expr(&a.body, name)
                    })
                    .sum::<usize>()
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => count_ident_occurrences_block(b, name),
        _ => 1,
    }
}

/// Counts identifier occurrences of `name` inside `blk`.
pub fn count_ident_occurrences_block(blk: &Block, name: &str) -> usize {
    let mut n = 0;
    for s in &blk.stmts {
        n += match s {
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::Expr { expr: value, .. }
            | Stmt::Assert { cond: value, .. } => count_ident_occurrences_expr(value, name),
            Stmt::Assign { target, value, .. } => {
                count_ident_occurrences_expr(target, name)
                    + count_ident_occurrences_expr(value, name)
            }
            Stmt::Return { value: Some(v), .. } => count_ident_occurrences_expr(v, name),
            Stmt::While { cond, body, .. } => {
                count_ident_occurrences_expr(cond, name)
                    + count_ident_occurrences_block(body, name)
            }
            Stmt::For { iter, body, .. } => {
                count_ident_occurrences_expr(iter, name)
                    + count_ident_occurrences_block(body, name)
            }
            Stmt::Mutate { body, .. }
            | Stmt::Phase { body, .. }
            | Stmt::Defer { body, .. }
            | Stmt::Ghost { body, .. } => count_ident_occurrences_block(body, name),
            _ => 0,
        };
    }
    if let Some(t) = &blk.tail {
        n += count_ident_occurrences_expr(t, name);
    }
    n
}

/// Returns true iff `expr` mentions identifier `name`.
pub fn expr_mentions_ident(name: &str, expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Ident(s) => s == name,
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index { target: left, index: right }
        | ExprKind::Range { start: left, end: right } => {
            expr_mentions_ident(name, left) || expr_mentions_ident(name, right)
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Await(e)
        | ExprKind::GenericInst { expr: e, .. }
        | ExprKind::Old(e)
        | ExprKind::ArrayRepeat { value: e, .. } => expr_mentions_ident(name, e),
        ExprKind::Call { callee, args } => {
            expr_mentions_ident(name, callee)
                || args.iter().any(|a| expr_mentions_ident(name, &a.value))
        }
        ExprKind::RecordLit { fields, .. } => {
            fields.iter().any(|(_, v)| expr_mentions_ident(name, v))
        }
        ExprKind::List(es) | ExprKind::Tuple(es) | ExprKind::MacroCall { args: es, .. } => {
            es.iter().any(|e| expr_mentions_ident(name, e))
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            expr_mentions_ident(name, cond)
                || block_mentions_ident(name, then_block)
                || else_branch
                    .as_deref()
                    .is_some_and(|e| expr_mentions_ident(name, e))
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
            block_mentions_ident(name, b)
        }
        ExprKind::Match { scrutinee, arms } => {
            expr_mentions_ident(name, scrutinee)
                || arms.iter().any(|a| {
                    a.guard.as_ref().is_some_and(|g| expr_mentions_ident(name, g))
                        || expr_mentions_ident(name, &a.body)
                })
        }
        ExprKind::Lambda { body, .. } => expr_mentions_ident(name, body),
        _ => false,
    }
}

/// Returns true iff `blk` mentions identifier `name`.
pub fn block_mentions_ident(name: &str, blk: &Block) -> bool {
    blk.stmts.iter().any(|s| match s {
        Stmt::Let { value, .. } | Stmt::LetTuple { value, .. } => expr_mentions_ident(name, value),
        Stmt::Assign { target, value, .. } => {
            expr_mentions_ident(name, target) || expr_mentions_ident(name, value)
        }
        Stmt::Return { value: Some(v), .. }
        | Stmt::Expr { expr: v, .. }
        | Stmt::Assert { cond: v, .. } => expr_mentions_ident(name, v),
        Stmt::While { cond, body, .. } => {
            expr_mentions_ident(name, cond) || block_mentions_ident(name, body)
        }
        Stmt::For { iter, body, .. } => {
            expr_mentions_ident(name, iter) || block_mentions_ident(name, body)
        }
        Stmt::Mutate { target, body, .. } | Stmt::Phase { target, body, .. } => {
            target == name || block_mentions_ident(name, body)
        }
        Stmt::Defer { body, .. } => block_mentions_ident(name, body),
        _ => false,
    }) || blk.tail.as_deref().is_some_and(|t| expr_mentions_ident(name, t))
}

/// Returns true iff `e` contains no `return` or `break` control transfer (fail-closed on exotic forms).
pub fn expr_has_no_return_or_break(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Ident(_)
        | ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_) => true,
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::ArrayRepeat { value: inner, .. }
        | ExprKind::Await(inner)
        | ExprKind::Field { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. } => expr_has_no_return_or_break(inner),
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index { target: left, index: right } => {
            expr_has_no_return_or_break(left) && expr_has_no_return_or_break(right)
        }
        ExprKind::Call { callee, args } => {
            expr_has_no_return_or_break(callee)
                && args.iter().all(|a| expr_has_no_return_or_break(&a.value))
        }
        ExprKind::RecordLit { fields, .. } => {
            fields.iter().all(|(_, v)| expr_has_no_return_or_break(v))
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => es.iter().all(expr_has_no_return_or_break),
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            expr_has_no_return_or_break(cond)
                && block_has_no_return_or_break(then_block)
                && else_branch
                    .as_deref()
                    .is_none_or(expr_has_no_return_or_break)
        }
        ExprKind::Match { scrutinee, arms } => {
            expr_has_no_return_or_break(scrutinee)
                && arms.iter().all(|a| {
                    a.guard.as_ref().is_none_or(expr_has_no_return_or_break)
                        && expr_has_no_return_or_break(&a.body)
                })
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => block_has_no_return_or_break(b),
        _ => false,
    }
}

/// Returns true iff `blk` contains no `return` or `break` control transfer.
pub fn block_has_no_return_or_break(blk: &Block) -> bool {
    blk.stmts.iter().all(|s| match s {
        Stmt::Return { .. } | Stmt::Break { .. } => false,
        Stmt::Continue { .. } => true,
        Stmt::Let { value, .. }
        | Stmt::LetTuple { value, .. }
        | Stmt::Expr { expr: value, .. }
        | Stmt::Assert { cond: value, .. } => expr_has_no_return_or_break(value),
        Stmt::Assign { target, value, .. } => {
            expr_has_no_return_or_break(target) && expr_has_no_return_or_break(value)
        }
        Stmt::While { cond, body, .. } => {
            expr_has_no_return_or_break(cond) && block_has_no_return_or_break(body)
        }
        Stmt::Mutate { body, .. } | Stmt::Phase { body, .. } => block_has_no_return_or_break(body),
        Stmt::For { .. } | Stmt::Defer { .. } | Stmt::Ghost { .. } => false,
    }) && blk.tail.as_deref().is_none_or(expr_has_no_return_or_break)
}

/// Collects every explicit `return` expression inside `blk` (descending into blocks/ifs/matches).
pub fn collect_fn_return_exprs<'a>(blk: &'a Block, out: &mut Vec<Option<&'a Expr>>) {
    for s in &blk.stmts {
        match s {
            Stmt::Return { value, .. } => out.push(value.as_ref()),
            Stmt::While { body, .. }
            | Stmt::For { body, .. }
            | Stmt::Mutate { body, .. }
            | Stmt::Phase { body, .. }
            | Stmt::Defer { body, .. } => collect_fn_return_exprs(body, out),
            Stmt::Expr { expr, .. } => collect_expr_return_exprs(expr, out),
            _ => {}
        }
    }
    if let Some(t) = &blk.tail {
        collect_expr_return_exprs(t, out);
    }
}

fn collect_expr_return_exprs<'a>(e: &'a Expr, out: &mut Vec<Option<&'a Expr>>) {
    match &e.kind {
        ExprKind::If {
            then_block,
            else_branch,
            ..
        } => {
            collect_fn_return_exprs(then_block, out);
            if let Some(eb) = else_branch {
                collect_expr_return_exprs(eb, out);
            }
        }
        ExprKind::Match { arms, .. } => {
            for a in arms {
                collect_expr_return_exprs(&a.body, out);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => collect_fn_return_exprs(b, out),
        _ => {}
    }
}

/// Returns true iff `f` has <= 32 AST nodes, no loops/defers, and no direct self-recursion.
pub fn fn_is_small_non_recursive_leaf(f: &FnDecl) -> bool {
    fn count_block(b: &Block, fname: &str, count: &mut usize) -> bool {
        for s in &b.stmts {
            *count += 1;
            if *count > 32 {
                return false;
            }
            match s {
                Stmt::While { .. } | Stmt::For { .. } | Stmt::Defer { .. } => return false,
                Stmt::Let { value, .. }
                | Stmt::LetTuple { value, .. }
                | Stmt::Return { value: Some(value), .. }
                | Stmt::Expr { expr: value, .. }
                | Stmt::Assert { cond: value, .. } => {
                    if !count_expr(value, fname, count) {
                        return false;
                    }
                }
                Stmt::Assign { target, value, .. } => {
                    if !count_expr(target, fname, count) || !count_expr(value, fname, count) {
                        return false;
                    }
                }
                Stmt::Mutate { body, .. } | Stmt::Phase { body, .. } => {
                    if !count_block(body, fname, count) {
                        return false;
                    }
                }
                _ => {}
            }
        }
        if let Some(t) = &b.tail {
            return count_expr(t, fname, count);
        }
        true
    }
    fn count_expr(e: &Expr, fname: &str, count: &mut usize) -> bool {
        *count += 1;
        if *count > 32 {
            return false;
        }
        match &e.kind {
            ExprKind::Call { callee, args } => {
                if matches!(&callee.kind, ExprKind::Ident(c) if c == fname) {
                    return false;
                }
                count_expr(callee, fname, count)
                    && args.iter().all(|a| count_expr(&a.value, fname, count))
            }
            ExprKind::Binary { left, right, .. }
            | ExprKind::Index { target: left, index: right } => {
                count_expr(left, fname, count) && count_expr(right, fname, count)
            }
            ExprKind::Unary { expr: inner, .. }
            | ExprKind::Field { target: inner, .. }
            | ExprKind::TupleIndex { target: inner, .. } => count_expr(inner, fname, count),
            ExprKind::RecordLit { fields, .. } => {
                fields.iter().all(|(_, v)| count_expr(v, fname, count))
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                count_expr(cond, fname, count)
                    && count_block(then_block, fname, count)
                    && else_branch
                        .as_deref()
                        .is_none_or(|eb| count_expr(eb, fname, count))
            }
            ExprKind::Block(b) => count_block(b, fname, count),
            _ => true,
        }
    }
    let mut c = 0usize;
    count_block(&f.body, &f.name, &mut c)
}

/// Shared zero-sprawl AST accessors used by backends (`H15:ast-sprawl`).
pub fn expr_as_str_lit(e: &Expr) -> Option<&str> {
    match &e.kind {
        ExprKind::Str(s) => Some(s.as_str()),
        _ => None,
    }
}

pub fn expr_as_array_repeat(e: &Expr) -> Option<(&Expr, usize)> {
    match &e.kind {
        ExprKind::ArrayRepeat { value, len } => Some((value.as_ref(), *len)),
        _ => None,
    }
}

pub fn expr_as_list_elems(e: &Expr) -> Option<&[Expr]> {
    match &e.kind {
        ExprKind::List(elems) => Some(elems.as_slice()),
        _ => None,
    }
}

pub fn expr_as_field_access(e: &Expr) -> Option<(&Expr, &str)> {
    match &e.kind {
        ExprKind::Field { target, field } => Some((target.as_ref(), field.as_str())),
        _ => None,
    }
}

/// Packed little-endian constant scalar fixed-size lookup table extracted from an immutable
/// `const` declaration (`pub const LUT [UInt8; N] = ...` or `comptime { ... }`).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct RodataArraySpec {
    pub name: String,
    pub elem_ty_name: String,
    pub elem_bytes: u8,
    pub signed: bool,
    pub is_float: bool,
    pub is_bool: bool,
    pub len: usize,
    pub raw_bytes: Vec<u8>,
}

impl RodataArraySpec {
    /// Reads element `idx` as a sign/zero-extended `i64` (for integer/bool tables).
    pub fn read_int(&self, idx: usize) -> Option<i64> {
        if idx >= self.len || self.is_float {
            return None;
        }
        let off = idx * (self.elem_bytes as usize);
        let slice = self.raw_bytes.get(off..off + self.elem_bytes as usize)?;
        Some(match (self.elem_bytes, self.signed) {
            (1, true) => (slice[0] as i8) as i64,
            (1, false) => slice[0] as i64,
            (2, true) => i16::from_le_bytes([slice[0], slice[1]]) as i64,
            (2, false) => u16::from_le_bytes([slice[0], slice[1]]) as i64,
            (4, true) => i32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]) as i64,
            (4, false) => u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]) as i64,
            (8, _) => i64::from_le_bytes([
                slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
            ]),
            _ => return None,
        })
    }

    /// Reads element `idx` as `f64` (for `Float32` / `Float64` tables).
    pub fn read_float(&self, idx: usize) -> Option<f64> {
        if idx >= self.len || !self.is_float {
            return None;
        }
        let off = idx * (self.elem_bytes as usize);
        let slice = self.raw_bytes.get(off..off + self.elem_bytes as usize)?;
        match self.elem_bytes {
            4 => Some(f32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]) as f64),
            8 => Some(f64::from_le_bytes([
                slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
            ])),
            _ => None,
        }
    }

    /// Canonical sanitized symbol suffix safe for LLVM IR and Kova KIR identifiers.
    pub fn sanitized_symbol(&self) -> String {
        self.name
            .chars()
            .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
            .collect()
    }
}

fn eval_const_scalar_int(e: &Expr) -> Option<i64> {
    match &e.kind {
        ExprKind::Int(n) => Some(*n),
        ExprKind::Bool(b) => Some(if *b { 1 } else { 0 }),
        ExprKind::Unary { op: UnOp::Neg, expr } => eval_const_scalar_int(expr).map(|v| v.wrapping_neg()),
        ExprKind::Unary { op: UnOp::BitNot, expr } => eval_const_scalar_int(expr).map(|v| !v),
        ExprKind::Cast { expr, .. } => eval_const_scalar_int(expr),
        _ => None,
    }
}

fn eval_const_scalar_float(e: &Expr) -> Option<f64> {
    match &e.kind {
        ExprKind::Float(x) => Some(*x),
        ExprKind::Int(n) => Some(*n as f64),
        ExprKind::Unary { op: UnOp::Neg, expr } => eval_const_scalar_float(expr).map(|v| -v),
        ExprKind::Cast { expr, .. } => eval_const_scalar_float(expr),
        _ => None,
    }
}

/// Extracts a packed little-endian `.rodata` array spec from an immutable `const` declaration
/// of scalar fixed-size array type (`[UInt8; N]`, `[Int32; N]`, `[Int; N]`, `[Float64; N]`, etc.).
pub fn extract_rodata_array_spec(c: &ConstDecl) -> Option<RodataArraySpec> {
    if c.is_mutable_static() {
        return None;
    }
    let TypeExpr::Array { elem, len, .. } = &c.ty else {
        return None;
    };
    if *len == 0 || *len > 65_536 {
        return None;
    }
    let TypeExpr::Named { name: elem_ty_name, args, .. } = elem.as_ref() else {
        return None;
    };
    if !args.is_empty() {
        return None;
    }
    let short = elem_ty_name.rsplit('.').next().unwrap_or(elem_ty_name.as_str());
    let (elem_bytes, signed, is_float, is_bool): (u8, bool, bool, bool) = match short {
        "Int8" => (1, true, false, false),
        "UInt8" | "Byte" => (1, false, false, false),
        "Bool" => (1, false, false, true),
        "Int16" => (2, true, false, false),
        "UInt16" => (2, false, false, false),
        "Int32" => (4, true, false, false),
        "UInt32" => (4, false, false, false),
        "Int" | "Int64" | "ISize" => (8, true, false, false),
        "UInt64" | "USize" => (8, false, false, false),
        "Float32" => (4, false, true, false),
        "Float" | "Float64" => (8, false, true, false),
        _ => return None,
    };

    let mut raw_bytes = Vec::with_capacity(*len * elem_bytes as usize);
    let mut push_elem = |e: &Expr| -> Option<()> {
        if is_float {
            let x = eval_const_scalar_float(e)?;
            if elem_bytes == 4 {
                raw_bytes.extend_from_slice(&(x as f32).to_le_bytes());
            } else {
                raw_bytes.extend_from_slice(&x.to_le_bytes());
            }
        } else {
            let n = eval_const_scalar_int(e)?;
            match elem_bytes {
                1 => raw_bytes.push((if is_bool { u8::from(n != 0) } else { n as u8 }) as u8),
                2 => raw_bytes.extend_from_slice(&(n as u16).to_le_bytes()),
                4 => raw_bytes.extend_from_slice(&(n as u32).to_le_bytes()),
                8 => raw_bytes.extend_from_slice(&(n as u64).to_le_bytes()),
                _ => return None,
            }
        }
        Some(())
    };

    match &c.value.kind {
        ExprKind::List(elems) if elems.len() == *len => {
            for e in elems {
                push_elem(e)?;
            }
        }
        ExprKind::ArrayRepeat { value, len: rlen } if *rlen == *len => {
            for _ in 0..*rlen {
                push_elem(value)?;
            }
        }
        _ => return None,
    }

    Some(RodataArraySpec {
        name: c.name.clone(),
        elem_ty_name: short.to_string(),
        elem_bytes,
        signed,
        is_float,
        is_bool,
        len: *len,
        raw_bytes,
    })
}
