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
        ExprKind::MatchPred { .. } => Some("Bool".into()),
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
        | ExprKind::Await(e)
        | ExprKind::MatchPred { scrutinee: e, .. } => collect_call_sites_expr(e, out),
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
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::LetRecord { value, .. } => {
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
        | ExprKind::Await(e)
        | ExprKind::MatchPred { scrutinee: e, .. } => Ok(on_expr(e)),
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
        | ExprKind::MatchPred { scrutinee: inner, .. }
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
            | Stmt::LetRecord { value, .. }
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
            Stmt::Phase { body, .. }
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
        | ExprKind::ArrayRepeat { value: e, .. }
        | ExprKind::MatchPred { scrutinee: e, .. } => expr_mentions_ident(name, e),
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
        Stmt::Let { value, .. }
        | Stmt::LetTuple { value, .. }
        | Stmt::LetRecord { value, .. } => expr_mentions_ident(name, value),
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
        Stmt::Phase { target, body, .. } => {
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
        | ExprKind::MatchPred { scrutinee: inner, .. }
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
        | Stmt::LetRecord { value, .. }
        | Stmt::Expr { expr: value, .. }
        | Stmt::Assert { cond: value, .. } => expr_has_no_return_or_break(value),
        Stmt::Assign { target, value, .. } => {
            expr_has_no_return_or_break(target) && expr_has_no_return_or_break(value)
        }
        Stmt::While { cond, body, .. } => {
            expr_has_no_return_or_break(cond) && block_has_no_return_or_break(body)
        }
        Stmt::Phase { body, .. } => block_has_no_return_or_break(body),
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
                | Stmt::LetRecord { value, .. }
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
                Stmt::Phase { body, .. } => {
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

/// Extracts a string or identifier literal from an attribute argument expression.
pub fn attr_str_or_ident(expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::Str(s) | ExprKind::Ident(s) => Some(s.clone()),
        _ => None,
    }
}

/// Extracts a string literal from an attribute argument expression.
pub fn attr_str_lit(expr: &Expr) -> Option<&str> {
    match &expr.kind {
        ExprKind::Str(s) => Some(s.as_str()),
        _ => None,
    }
}

/// Extracts a signed 64-bit integer literal (including negated literals) from an expression.
pub fn attr_int(expr: &Expr) -> Option<i64> {
    match &expr.kind {
        ExprKind::Int(v) => Some(*v),
        ExprKind::Unary { op: UnOp::Neg, expr } => match &expr.kind {
            ExprKind::Int(v) => v.checked_neg(),
            _ => None,
        },
        _ => None,
    }
}

fn expr_dotted_path(expr: &Expr) -> Option<Vec<String>> {
    match &expr.kind {
        ExprKind::Str(s) => Some(s.split('.').map(str::to_string).collect()),
        ExprKind::Ident(s) => Some(vec![s.clone()]),
        ExprKind::Field { target, field } => {
            let mut segs = expr_dotted_path(target)?;
            segs.push(field.clone());
            Some(segs)
        }
        ExprKind::TupleIndex { target, index } => {
            let mut segs = expr_dotted_path(target)?;
            segs.push(index.to_string());
            Some(segs)
        }
        _ => None,
    }
}

/// Extracts a string, identifier, dotted field path, or list of them from an attribute argument.
pub fn attr_str_list(expr: &Expr) -> Option<Vec<String>> {
    match &expr.kind {
        ExprKind::Str(s) | ExprKind::Ident(s) => Some(vec![s.clone()]),
        ExprKind::Field { .. } | ExprKind::TupleIndex { .. } => {
            Some(vec![expr_dotted_path(expr)?.join(".")])
        }
        ExprKind::List(es) => {
            let mut out = Vec::with_capacity(es.len());
            for e in es {
                out.push(expr_dotted_path(e)?.join("."));
            }
            Some(out)
        }
        _ => None,
    }
}

/// Formats a constant field default expression as a SQL literal (or empty string if non-constant).
pub fn default_expr_to_sql(expr: &Expr) -> String {
    match &expr.kind {
        ExprKind::Int(v) => v.to_string(),
        ExprKind::Unary { op: UnOp::Neg, expr } => match &expr.kind {
            ExprKind::Int(v) => format!("-{}", v),
            ExprKind::Float(v) => format!("-{}", v),
            _ => String::new(),
        },
        ExprKind::Float(v) => format!("{}", v),
        ExprKind::Bool(b) => if *b { "1".into() } else { "0".into() },
        ExprKind::Str(s) => format!("'{}'", s.replace('\'', "''")),
        ExprKind::Ident(s) if s == "None" => "NULL".into(),
        _ => String::new(),
    }
}

/// Integer interval bounds extracted from simple `where` refinement predicates.
#[derive(Default, Clone, Copy, Debug)]
pub struct IntRangeBounds {
    pub min: Option<i64>,
    pub max: Option<i64>,
    pub has_non_const_pred: bool,
}

impl IntRangeBounds {
    pub fn intersect_min(&mut self, v: i64) {
        self.min = Some(match self.min {
            Some(cur) => cur.max(v),
            None => v,
        });
    }
    pub fn intersect_max(&mut self, v: i64) {
        self.max = Some(match self.max {
            Some(cur) => cur.min(v),
            None => v,
        });
    }
    pub fn merge(&mut self, other: IntRangeBounds) {
        if let Some(lo) = other.min {
            self.intersect_min(lo);
        }
        if let Some(hi) = other.max {
            self.intersect_max(hi);
        }
        self.has_non_const_pred |= other.has_non_const_pred;
    }
}

/// Extracts conjunctive integer bounds on `var_name` from a refinement predicate expression.
pub fn extract_int_bounds_for_var(expr: &Expr, var_name: &str, out: &mut IntRangeBounds) {
    match &expr.kind {
        ExprKind::Binary { op: BinOp::And, left, right } => {
            extract_int_bounds_for_var(left, var_name, out);
            extract_int_bounds_for_var(right, var_name, out);
        }
        ExprKind::Binary { op, left, right } => {
            let left_is_var = matches!(&left.kind, ExprKind::Ident(s) if s == var_name);
            let right_is_var = matches!(&right.kind, ExprKind::Ident(s) if s == var_name);
            if left_is_var {
                if let Some(k) = attr_int(right) {
                    match op {
                        BinOp::Ge => { out.intersect_min(k); return; }
                        BinOp::Gt => { if let Some(v) = k.checked_add(1) { out.intersect_min(v); return; } }
                        BinOp::Le => { out.intersect_max(k); return; }
                        BinOp::Lt => { if let Some(v) = k.checked_sub(1) { out.intersect_max(v); return; } }
                        BinOp::Eq => { out.intersect_min(k); out.intersect_max(k); return; }
                        _ => {}
                    }
                }
            } else if right_is_var {
                if let Some(k) = attr_int(left) {
                    match op {
                        BinOp::Le => { out.intersect_min(k); return; }
                        BinOp::Lt => { if let Some(v) = k.checked_add(1) { out.intersect_min(v); return; } }
                        BinOp::Ge => { out.intersect_max(k); return; }
                        BinOp::Gt => { if let Some(v) = k.checked_sub(1) { out.intersect_max(v); return; } }
                        BinOp::Eq => { out.intersect_min(k); out.intersect_max(k); return; }
                        _ => {}
                    }
                }
            }
            out.has_non_const_pred = true;
        }
        _ => {
            out.has_non_const_pred = true;
        }
    }
}

/// Builds a synthetic `@derive(Eq)` attribute node.
pub fn make_derive_eq_attr() -> Attr {
    Attr {
        name: "derive".into(),
        source_name: None,
        args: vec![AttrArg {
            key: None,
            value: Expr::new(ExprKind::Ident("Eq".into()), Span::default()),
        }],
        span: Span::default(),
    }
}

/// Rewrites versioned type annotations (`Entity@v1` -> `v1_name`, `Entity@v2` -> `v2_name`).
pub fn rewrite_versioned_ty(
    ty: &mut TypeExpr,
    entity_rec: &str,
    from_ver: &str,
    to_ver: &str,
    v1_name: &str,
    v2_name: &str,
) {
    match ty {
        TypeExpr::Named { name, version, args, .. } => {
            if name == entity_rec {
                if let Some(v) = version.as_deref() {
                    if v == from_ver {
                        *name = v1_name.to_string();
                        *version = None;
                    } else if v == to_ver {
                        *name = v2_name.to_string();
                        *version = None;
                    }
                }
            }
            for a in args {
                rewrite_versioned_ty(a, entity_rec, from_ver, to_ver, v1_name, v2_name);
            }
        }
        TypeExpr::Dyn { args, .. } => {
            for a in args {
                rewrite_versioned_ty(a, entity_rec, from_ver, to_ver, v1_name, v2_name);
            }
        }
        TypeExpr::Tuple(ts, _) => {
            for t in ts {
                rewrite_versioned_ty(t, entity_rec, from_ver, to_ver, v1_name, v2_name);
            }
        }
        TypeExpr::Fn { params, ret, .. } => {
            for p in params {
                rewrite_versioned_ty(p, entity_rec, from_ver, to_ver, v1_name, v2_name);
            }
            if let Some(r) = ret {
                rewrite_versioned_ty(r, entity_rec, from_ver, to_ver, v1_name, v2_name);
            }
        }
        TypeExpr::Array { elem, .. } => {
            rewrite_versioned_ty(elem, entity_rec, from_ver, to_ver, v1_name, v2_name);
        }
    }
}

/// Rewrites versioned record types/literals and optional function renames inside a block.
pub fn rewrite_versioned_block(
    blk: &mut Block,
    entity_rec: &str,
    from_ver: &str,
    to_ver: &str,
    v1_name: &str,
    v2_name: &str,
    fn_rename: &BTreeMap<String, String>,
) {
    for stmt in &mut blk.stmts {
        match stmt {
            Stmt::Let { ty, value, .. } | Stmt::LetTuple { ty, value, .. } => {
                if let Some(t) = ty {
                    rewrite_versioned_ty(t, entity_rec, from_ver, to_ver, v1_name, v2_name);
                }
                rewrite_versioned_expr(value, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
            }
            Stmt::LetRecord { ty, value, .. } => {
                rewrite_versioned_ty(ty, entity_rec, from_ver, to_ver, v1_name, v2_name);
                rewrite_versioned_expr(value, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
            }
            Stmt::Assign { target, value, .. } => {
                rewrite_versioned_expr(target, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
                rewrite_versioned_expr(value, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
            }
            Stmt::Return { value: Some(v), .. } => {
                rewrite_versioned_expr(v, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
            }
            Stmt::Assert { cond, proof, .. } => {
                rewrite_versioned_expr(cond, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
                if let Some(pb) = proof {
                    rewrite_versioned_block(pb, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
                }
            }
            Stmt::While { cond, invariants, decreases, body, .. } => {
                rewrite_versioned_expr(cond, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
                for inv in invariants {
                    rewrite_versioned_expr(inv, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
                }
                if let Some(dec) = decreases {
                    rewrite_versioned_expr(dec, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
                }
                rewrite_versioned_block(body, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
            }
            Stmt::For { iter, step, invariants, decreases, body, .. } => {
                rewrite_versioned_expr(iter, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
                if let Some(st) = step {
                    rewrite_versioned_expr(st, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
                }
                for inv in invariants {
                    rewrite_versioned_expr(inv, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
                }
                if let Some(dec) = decreases {
                    rewrite_versioned_expr(dec, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
                }
                rewrite_versioned_block(body, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
            }
            Stmt::Phase { body, .. } | Stmt::Defer { body, .. } | Stmt::Ghost { body, .. } => {
                rewrite_versioned_block(body, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
            }
            Stmt::Break { value: Some(v), .. } => {
                rewrite_versioned_expr(v, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
            }
            Stmt::Expr { expr, .. } => {
                rewrite_versioned_expr(expr, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
            }
            _ => {}
        }
    }
    if let Some(t) = &mut blk.tail {
        rewrite_versioned_expr(t, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
    }
}

/// Rewrites versioned record types/literals and optional function renames inside an expression.
pub fn rewrite_versioned_expr(
    expr: &mut Expr,
    entity_rec: &str,
    from_ver: &str,
    to_ver: &str,
    v1_name: &str,
    v2_name: &str,
    fn_rename: &BTreeMap<String, String>,
) {
    match &mut expr.kind {
        ExprKind::Ident(s) => {
            if let Some(rep) = fn_rename.get(s) {
                *s = rep.clone();
            }
        }
        ExprKind::Binary { left, right, .. } => {
            rewrite_versioned_expr(left, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
            rewrite_versioned_expr(right, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Await(e)
        | ExprKind::Old(e)
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::ArrayRepeat { value: e, .. } => {
            rewrite_versioned_expr(e, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
        }
        ExprKind::Call { callee, args } => {
            rewrite_versioned_expr(callee, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
            for a in args {
                rewrite_versioned_expr(&mut a.value, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
            }
        }
        ExprKind::GenericInst { expr: e, type_args } => {
            rewrite_versioned_expr(e, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
            for t in type_args {
                rewrite_versioned_ty(t, entity_rec, from_ver, to_ver, v1_name, v2_name);
            }
        }
        ExprKind::Index { target, index } => {
            rewrite_versioned_expr(target, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
            rewrite_versioned_expr(index, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
        }
        ExprKind::Range { start, end } => {
            rewrite_versioned_expr(start, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
            rewrite_versioned_expr(end, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
        }
        ExprKind::RecordLit { name, version, fields } => {
            if name == entity_rec {
                if let Some(v) = version.as_deref() {
                    if v == from_ver {
                        *name = v1_name.to_string();
                        *version = None;
                    } else if v == to_ver {
                        *name = v2_name.to_string();
                        *version = None;
                    }
                }
            }
            for (_, fexpr) in fields {
                rewrite_versioned_expr(fexpr, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
            }
        }
        ExprKind::RecordUpdate { name, version, base, fields } => {
            if name == entity_rec {
                if let Some(v) = version.as_deref() {
                    if v == from_ver {
                        *name = v1_name.to_string();
                        *version = None;
                    } else if v == to_ver {
                        *name = v2_name.to_string();
                        *version = None;
                    }
                }
            }
            rewrite_versioned_expr(base, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
            for (_, fexpr) in fields {
                rewrite_versioned_expr(fexpr, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
            }
        }
        ExprKind::Tuple(es) | ExprKind::List(es) | ExprKind::MacroCall { args: es, .. } => {
            for e in es {
                rewrite_versioned_expr(e, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
            }
        }
        ExprKind::Cast { expr: e, ty, .. } | ExprKind::TryCast { expr: e, ty, .. } => {
            rewrite_versioned_expr(e, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
            rewrite_versioned_ty(ty, entity_rec, from_ver, to_ver, v1_name, v2_name);
        }
        ExprKind::MatchPred { scrutinee, .. } => {
            rewrite_versioned_expr(scrutinee, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
        }
        ExprKind::If { cond, then_block, else_branch }
        | ExprKind::ComptimeIf { cond, then_block, else_branch } => {
            rewrite_versioned_expr(cond, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
            rewrite_versioned_block(then_block, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
            if let Some(eb) = else_branch {
                rewrite_versioned_expr(eb, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            rewrite_versioned_expr(scrutinee, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
            for arm in arms {
                if let Some(g) = &mut arm.guard {
                    rewrite_versioned_expr(g, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
                }
                rewrite_versioned_expr(&mut arm.body, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
            rewrite_versioned_block(b, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
        }
        ExprKind::Lambda { params, ret_ty, body } => {
            for p in params {
                if let Some(t) = &mut p.ty {
                    rewrite_versioned_ty(t, entity_rec, from_ver, to_ver, v1_name, v2_name);
                }
            }
            if let Some(r) = ret_ty {
                rewrite_versioned_ty(r, entity_rec, from_ver, to_ver, v1_name, v2_name);
            }
            rewrite_versioned_expr(body, entity_rec, from_ver, to_ver, v1_name, v2_name, fn_rename);
        }
        _ => {}
    }
}

#[derive(Clone, Debug)]
enum LensSymVal {
    Scalar(Expr),
    Record(String, BTreeMap<String, LensSymVal>),
    Tuple(Vec<LensSymVal>),
    OptionSome(Box<LensSymVal>),
    OptionNone,
}

fn lens_expr_not(e: Expr) -> Expr {
    Expr::new(
        ExprKind::Unary {
            op: UnOp::Not,
            expr: Box::new(e),
        },
        Span::default(),
    )
}

fn lens_expr_bin(op: BinOp, l: Expr, r: Expr) -> Expr {
    Expr::new(
        ExprKind::Binary {
            op,
            left: Box::new(l),
            right: Box::new(r),
        },
        Span::default(),
    )
}

fn lens_expr_bool(b: bool) -> Expr {
    Expr::new(ExprKind::Bool(b), Span::default())
}

fn lens_val_to_expr(v: &LensSymVal) -> Option<Expr> {
    match v {
        LensSymVal::Scalar(e) => Some(e.clone()),
        LensSymVal::OptionNone => Some(Expr::new(ExprKind::Ident("None".into()), Span::default())),
        LensSymVal::OptionSome(inner) => Some(Expr::new(
            ExprKind::Call {
                callee: Box::new(Expr::new(ExprKind::Ident("Some".into()), Span::default())),
                args: vec![CallArg {
                    name: None,
                    value: lens_val_to_expr(inner)?,
                }],
            },
            Span::default(),
        )),
        LensSymVal::Record(name, fields) => {
            let mut fs = Vec::with_capacity(fields.len());
            for (k, fv) in fields {
                fs.push((k.clone(), lens_val_to_expr(fv)?));
            }
            Some(Expr::new(
                ExprKind::RecordLit {
                    name: name.clone(),
                    version: None,
                    fields: fs,
                },
                Span::default(),
            ))
        }
        LensSymVal::Tuple(es) => {
            let mut out = Vec::with_capacity(es.len());
            for e in es {
                out.push(lens_val_to_expr(e)?);
            }
            Some(Expr::new(ExprKind::Tuple(out), Span::default()))
        }
    }
}

fn lens_eval_single_scalar(expr: &Expr, env: &BTreeMap<String, LensSymVal>) -> Option<Expr> {
    let mut bs = Vec::new();
    lens_eval_expr(expr, env, &[], &mut bs);
    if bs.len() == 1 && bs[0].0.is_empty() {
        lens_val_to_expr(&bs[0].1)
    } else {
        None
    }
}

fn lens_eval_block(
    blk: &Block,
    env: &BTreeMap<String, LensSymVal>,
    conds: &[Expr],
    out: &mut Vec<(Vec<Expr>, LensSymVal)>,
) {
    let mut cur_env = env.clone();
    for stmt in &blk.stmts {
        match stmt {
            Stmt::Let { name, value, .. } => {
                let mut bs = Vec::new();
                lens_eval_expr(value, &cur_env, conds, &mut bs);
                if bs.len() == 1 {
                    cur_env.insert(name.clone(), bs.pop().unwrap().1);
                } else {
                    return;
                }
            }
            Stmt::LetTuple { names, value, .. } => {
                let mut bs = Vec::new();
                lens_eval_expr(value, &cur_env, conds, &mut bs);
                if bs.len() == 1 {
                    if let LensSymVal::Tuple(es) = bs.pop().unwrap().1 {
                        for (nm, ev) in names.iter().zip(es.into_iter()) {
                            cur_env.insert(nm.clone(), ev);
                        }
                        continue;
                    }
                }
                return;
            }
            Stmt::LetRecord { fields, value, .. } => {
                let mut bs = Vec::new();
                lens_eval_expr(value, &cur_env, conds, &mut bs);
                if bs.len() == 1 {
                    if let LensSymVal::Record(_, fmap) = bs.pop().unwrap().1 {
                        for (fname, bname, _) in fields {
                            if bname == "_" {
                                continue;
                            }
                            if let Some(fv) = fmap.get(fname).cloned() {
                                cur_env.insert(bname.clone(), fv);
                            }
                        }
                        continue;
                    }
                }
                return;
            }
            Stmt::Return { value: Some(v), .. } => {
                lens_eval_expr(v, &cur_env, conds, out);
                return;
            }
            _ => {}
        }
    }
    if let Some(tail) = &blk.tail {
        lens_eval_expr(tail, &cur_env, conds, out);
    }
}

fn lens_eval_expr(
    expr: &Expr,
    env: &BTreeMap<String, LensSymVal>,
    conds: &[Expr],
    out: &mut Vec<(Vec<Expr>, LensSymVal)>,
) {
    match &expr.kind {
        ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Str(_) => {
            out.push((conds.to_vec(), LensSymVal::Scalar(expr.clone())));
        }
        ExprKind::Ident(s) => {
            if s == "None" {
                out.push((conds.to_vec(), LensSymVal::OptionNone));
            } else if let Some(v) = env.get(s) {
                out.push((conds.to_vec(), v.clone()));
            } else {
                out.push((conds.to_vec(), LensSymVal::Scalar(expr.clone())));
            }
        }
        ExprKind::Field { target, field } => {
            let mut tbs = Vec::new();
            lens_eval_expr(target, env, conds, &mut tbs);
            for (c, tv) in tbs {
                match tv {
                    LensSymVal::Record(_, fs) => {
                        if let Some(fv) = fs.get(field) {
                            out.push((c, fv.clone()));
                        }
                    }
                    LensSymVal::Scalar(te) => {
                        out.push((
                            c,
                            LensSymVal::Scalar(Expr::new(
                                ExprKind::Field {
                                    target: Box::new(te),
                                    field: field.clone(),
                                },
                                expr.span,
                            )),
                        ));
                    }
                    _ => {}
                }
            }
        }
        ExprKind::TupleIndex { target, index } => {
            let mut tbs = Vec::new();
            lens_eval_expr(target, env, conds, &mut tbs);
            for (c, tv) in tbs {
                if let LensSymVal::Tuple(es) = tv {
                    if let Some(ev) = es.get(*index) {
                        out.push((c, ev.clone()));
                    }
                }
            }
        }
        ExprKind::Unary { op, expr: inner } => {
            if let Some(ie) = lens_eval_single_scalar(inner, env) {
                out.push((
                    conds.to_vec(),
                    LensSymVal::Scalar(Expr::new(
                        ExprKind::Unary { op: *op, expr: Box::new(ie) },
                        expr.span,
                    )),
                ));
            }
        }
        ExprKind::Binary { op, left, right } => {
            if let (Some(le), Some(re)) = (
                lens_eval_single_scalar(left, env),
                lens_eval_single_scalar(right, env),
            ) {
                out.push((conds.to_vec(), LensSymVal::Scalar(lens_expr_bin(*op, le, re))));
            }
        }
        ExprKind::RecordLit { name, fields, .. } => {
            let mut cur_branches: Vec<(Vec<Expr>, BTreeMap<String, LensSymVal>)> =
                vec![(conds.to_vec(), BTreeMap::new())];
            for (fname, fexpr) in fields {
                let mut next = Vec::new();
                for (bc, bmap) in cur_branches {
                    let mut fbs = Vec::new();
                    lens_eval_expr(fexpr, env, &bc, &mut fbs);
                    for (fc, fv) in fbs {
                        let mut m = bmap.clone();
                        m.insert(fname.clone(), fv);
                        next.push((fc, m));
                    }
                }
                cur_branches = next;
            }
            for (bc, bmap) in cur_branches {
                out.push((bc, LensSymVal::Record(name.clone(), bmap)));
            }
        }
        ExprKind::Tuple(es) => {
            let mut cur_branches: Vec<(Vec<Expr>, Vec<LensSymVal>)> = vec![(conds.to_vec(), Vec::new())];
            for e in es {
                let mut next = Vec::new();
                for (bc, bvec) in cur_branches {
                    let mut ebs = Vec::new();
                    lens_eval_expr(e, env, &bc, &mut ebs);
                    for (ec, ev) in ebs {
                        let mut v = bvec.clone();
                        v.push(ev);
                        next.push((ec, v));
                    }
                }
                cur_branches = next;
            }
            for (bc, bvec) in cur_branches {
                out.push((bc, LensSymVal::Tuple(bvec)));
            }
        }
        ExprKind::Call { callee, args } => {
            if matches!(&callee.kind, ExprKind::Ident(s) if s == "Some") && args.len() == 1 {
                let mut abs = Vec::new();
                lens_eval_expr(&args[0].value, env, conds, &mut abs);
                for (c, av) in abs {
                    out.push((c, LensSymVal::OptionSome(Box::new(av))));
                }
            } else if let Some(ce) = lens_eval_single_scalar(callee, env) {
                let mut cargs = Vec::with_capacity(args.len());
                for a in args {
                    if let Some(av) = lens_eval_single_scalar(&a.value, env) {
                        cargs.push(CallArg { name: a.name.clone(), value: av });
                    } else {
                        return;
                    }
                }
                out.push((
                    conds.to_vec(),
                    LensSymVal::Scalar(Expr::new(
                        ExprKind::Call { callee: Box::new(ce), args: cargs },
                        expr.span,
                    )),
                ));
            }
        }
        ExprKind::Block(b) => lens_eval_block(b, env, conds, out),
        ExprKind::If { cond, then_block, else_branch } => {
            let Some(ce) = lens_eval_single_scalar(cond, env) else { return };
            let mut then_c = conds.to_vec();
            then_c.push(ce.clone());
            lens_eval_block(then_block, env, &then_c, out);
            if let Some(eb) = else_branch {
                let mut else_c = conds.to_vec();
                else_c.push(lens_expr_not(ce));
                lens_eval_expr(eb, env, &else_c, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            let mut sbs = Vec::new();
            lens_eval_expr(scrutinee, env, conds, &mut sbs);
            for (sc, sv) in sbs {
                let mut rem_conds = sc;
                for arm in arms {
                    let mut matched_env: Option<BTreeMap<String, LensSymVal>> = None;
                    for pat in &arm.patterns {
                        match (pat, &sv) {
                            (Pattern::Wildcard(_), _) => {
                                matched_env = Some(env.clone());
                                break;
                            }
                            (Pattern::Ident(nm, _), _) if nm == "None" => {
                                if matches!(sv, LensSymVal::OptionNone) {
                                    matched_env = Some(env.clone());
                                    break;
                                }
                            }
                            (Pattern::Ident(nm, _), _) => {
                                let mut m = env.clone();
                                m.insert(nm.clone(), sv.clone());
                                matched_env = Some(m);
                                break;
                            }
                            (Pattern::Variant { name, binding, .. }, LensSymVal::OptionSome(inner))
                                if name == "Some" =>
                            {
                                let mut m = env.clone();
                                if let Some(b) = binding {
                                    m.insert(b.clone(), (**inner).clone());
                                }
                                matched_env = Some(m);
                                break;
                            }
                            (Pattern::Variant { name, .. }, LensSymVal::OptionNone) if name == "None" => {
                                matched_env = Some(env.clone());
                                break;
                            }
                            _ => {}
                        }
                    }
                    let Some(arm_env) = matched_env else { continue };
                    if let Some(g) = &arm.guard {
                        let Some(ge) = lens_eval_single_scalar(g, &arm_env) else { return };
                        let mut hit_c = rem_conds.clone();
                        hit_c.push(ge.clone());
                        lens_eval_expr(&arm.body, &arm_env, &hit_c, out);
                        rem_conds.push(lens_expr_not(ge));
                    } else {
                        lens_eval_expr(&arm.body, &arm_env, &rem_conds, out);
                        break;
                    }
                }
            }
        }
        _ => {}
    }
}

fn lens_vals_eq_expr(a: &LensSymVal, b: &LensSymVal) -> Option<Expr> {
    match (a, b) {
        (LensSymVal::OptionNone, LensSymVal::OptionNone) => Some(lens_expr_bool(true)),
        (LensSymVal::OptionSome(_), LensSymVal::OptionNone)
        | (LensSymVal::OptionNone, LensSymVal::OptionSome(_)) => Some(lens_expr_bool(false)),
        (LensSymVal::OptionSome(x), LensSymVal::OptionSome(y)) => lens_vals_eq_expr(x, y),
        (LensSymVal::Scalar(x), LensSymVal::Scalar(y)) => {
            if x.kind == y.kind {
                Some(lens_expr_bool(true))
            } else {
                Some(lens_expr_bin(BinOp::Eq, x.clone(), y.clone()))
            }
        }
        (LensSymVal::Record(_, fa), LensSymVal::Record(_, fb)) => {
            let mut parts = Vec::new();
            for (k, va) in fa {
                let vb = fb.get(k)?;
                let eq = lens_vals_eq_expr(va, vb)?;
                if !matches!(eq.kind, ExprKind::Bool(true)) {
                    parts.push(eq);
                }
            }
            Some(lens_conjoin(parts))
        }
        _ => None,
    }
}

fn lens_conjoin(parts: Vec<Expr>) -> Expr {
    let mut it = parts.into_iter();
    let Some(first) = it.next() else {
        return lens_expr_bool(true);
    };
    it.fold(first, |acc, e| lens_expr_bin(BinOp::And, acc, e))
}

fn lens_implication(conds: Vec<Expr>, concl: Expr) -> Expr {
    if matches!(concl.kind, ExprKind::Bool(true)) {
        return lens_expr_bool(true);
    }
    if conds.is_empty() {
        return concl;
    }
    lens_expr_bin(BinOp::Or, lens_expr_not(lens_conjoin(conds)), concl)
}

fn lens_make_record_sym(param_name: &str, rec: &RecordDecl) -> LensSymVal {
    let mut fields = BTreeMap::new();
    for f in &rec.fields {
        if f.is_ghost {
            continue;
        }
        fields.insert(
            f.name.clone(),
            LensSymVal::Scalar(Expr::new(
                ExprKind::Field {
                    target: Box::new(Expr::new(ExprKind::Ident(param_name.into()), Span::default())),
                    field: f.name.clone(),
                },
                Span::default(),
            )),
        );
    }
    LensSymVal::Record(rec.name.clone(), fields)
}

fn lens_make_bool_theorem(fn_name: &str, params: Vec<ParamDecl>, body_expr: Expr) -> FnDecl {
    FnDecl {
        attrs: Vec::new(),
        is_pub: true,
        is_pub_pkg: false,
        is_pure: true,
        is_async: false,
        is_test: false,
        is_unsafe: false,
        is_comptime: false,
        is_ghost: false,
        name: fn_name.into(),
        type_params: Vec::new(),
        type_param_bounds: BTreeMap::new(),
        type_param_where: BTreeMap::new(),
        params,
        ret_ty: Some(TypeExpr::Named {
            name: "Bool".into(),
            version: None,
            args: Vec::new(),
            span: Span::default(),
        }),
        effects: Vec::new(),
        requires: Vec::new(),
        ensures: vec![Expr::new(ExprKind::Ident("result".into()), Span::default())],
        decreases: Vec::new(),
        body: Block {
            stmts: Vec::new(),
            tail: Some(Box::new(body_expr)),
            span: Span::default(),
        },
        span: Span::default(),
    }
}

/// Beta-reduces pure `@evolve.migration` lenses (`up`, `down`, optional `reup`) into scalar
/// Z3-verifiable `Bool ensures result` theorem functions suitable for `taut_verify::check_program`.
pub fn synthesize_lens_law_theorems(
    rec1: &RecordDecl,
    rec2: &RecordDecl,
    up_fn: &FnDecl,
    down_fn: &FnDecl,
    reup_fn: Option<&FnDecl>,
    retained_fields: &[String],
) -> Option<Vec<FnDecl>> {
    let old_param_name = up_fn.params.first()?.name.as_str();
    let old_sym = lens_make_record_sym("old", rec1);
    let mut up_env = BTreeMap::new();
    up_env.insert(old_param_name.to_string(), old_sym.clone());

    let mut up_branches = Vec::new();
    lens_eval_block(&up_fn.body, &up_env, &[], &mut up_branches);
    if up_branches.is_empty() {
        return None;
    }

    let up_returns_tuple = matches!(up_fn.ret_ty, Some(TypeExpr::Tuple(ref ts, _)) if ts.len() == 2);
    let mut rt_clauses = Vec::new();
    let mut reup_clauses = Vec::new();

    for (up_conds, up_val) in &up_branches {
        let (v2_val, arch_opt) = if up_returns_tuple {
            match up_val {
                LensSymVal::Tuple(es) if es.len() == 2 => (es[0].clone(), Some(es[1].clone())),
                _ => return None,
            }
        } else {
            (up_val.clone(), None)
        };

        let mut dn_env = BTreeMap::new();
        dn_env.insert(down_fn.params.first()?.name.clone(), v2_val.clone());
        if let (Some(ap), Some(av)) = (down_fn.params.get(1), &arch_opt) {
            dn_env.insert(ap.name.clone(), av.clone());
        }
        let mut dn_branches = Vec::new();
        lens_eval_block(&down_fn.body, &dn_env, up_conds, &mut dn_branches);
        if dn_branches.is_empty() {
            return None;
        }
        for (dn_conds, back_val) in dn_branches {
            let eq = lens_vals_eq_expr(&back_val, &old_sym)?;
            rt_clauses.push(lens_implication(dn_conds.clone(), eq));

            if let Some(rf) = reup_fn {
                let mut re_args = vec![back_val];
                if let LensSymVal::Record(_, ref v2fs) = v2_val {
                    for rfld in retained_fields {
                        if let Some(rv) = v2fs.get(rfld) {
                            re_args.push(rv.clone());
                        }
                    }
                }
                if let Some(av) = &arch_opt {
                    if rf.params.len() == re_args.len() + 1 {
                        re_args.push(av.clone());
                    }
                }
                if rf.params.len() == re_args.len() {
                    let mut re_env = BTreeMap::new();
                    for (p, av) in rf.params.iter().zip(re_args.into_iter()) {
                        re_env.insert(p.name.clone(), av);
                    }
                    let mut re_branches = Vec::new();
                    lens_eval_block(&rf.body, &re_env, &dn_conds, &mut re_branches);
                    if re_branches.is_empty() {
                        return None;
                    }
                    let re_tup = matches!(rf.ret_ty, Some(TypeExpr::Tuple(ref ts, _)) if ts.len() == 2);
                    for (re_conds, re_val_raw) in re_branches {
                        let re_v2 = if re_tup {
                            match re_val_raw {
                                LensSymVal::Tuple(es) if !es.is_empty() => es[0].clone(),
                                _ => return None,
                            }
                        } else {
                            re_val_raw
                        };
                        let eq2 = lens_vals_eq_expr(&re_v2, &v2_val)?;
                        reup_clauses.push(lens_implication(re_conds, eq2));
                    }
                }
            }
        }
    }

    let old_param = ParamDecl {
        is_inout: false,
        is_comptime: false,
        is_variadic: false,
        name: "old".into(),
        ty: TypeExpr::Named {
            name: rec1.name.clone(),
            version: None,
            args: Vec::new(),
            span: Span::default(),
        },
        predicate: None,
        default: None,
        span: Span::default(),
    };
    let mut out = vec![lens_make_bool_theorem(
        "__ev_check_roundtrip",
        vec![old_param.clone()],
        lens_conjoin(rt_clauses),
    )];
    if reup_fn.is_some() && !reup_clauses.is_empty() {
        out.push(lens_make_bool_theorem(
            "__ev_check_reup",
            vec![old_param],
            lens_conjoin(reup_clauses),
        ));
    }
    let _ = rec2;
    Some(out)
}

/// Collects all named type and `dyn` interface identifiers referenced inside `ty`.
pub fn collect_type_expr_names(ty: &TypeExpr, out: &mut std::collections::BTreeSet<String>) {
    match ty {
        TypeExpr::Named { name, args, .. } => {
            out.insert(name.clone());
            args.iter().for_each(|a| collect_type_expr_names(a, out));
        }
        TypeExpr::Dyn { interface, args, .. } => {
            out.insert(interface.clone());
            args.iter().for_each(|a| collect_type_expr_names(a, out));
        }
        TypeExpr::Tuple(ts, _) => ts.iter().for_each(|t| collect_type_expr_names(t, out)),
        TypeExpr::Array { elem, .. } => collect_type_expr_names(elem, out),
        TypeExpr::Fn { params, ret, .. } => {
            params.iter().for_each(|p| collect_type_expr_names(p, out));
            if let Some(r) = ret {
                collect_type_expr_names(r, out);
            }
        }
    }
}

/// Collects all identifier, field/method name, and type/interface references inside `blk`.
pub fn collect_block_symbol_refs(
    blk: &Block,
    idents: &mut std::collections::BTreeSet<String>,
    fields: &mut std::collections::BTreeSet<String>,
    ty_names: &mut std::collections::BTreeSet<String>,
) {
    for stmt in &blk.stmts {
        match stmt {
            Stmt::Let { ty, value, .. } | Stmt::LetTuple { ty, value, .. } => {
                if let Some(t) = ty {
                    collect_type_expr_names(t, ty_names);
                }
                collect_expr_symbol_refs(value, idents, fields, ty_names);
            }
            Stmt::LetRecord { ty, fields: rfields, value, .. } => {
                collect_type_expr_names(ty, ty_names);
                for (fname, _, _) in rfields {
                    fields.insert(fname.clone());
                }
                collect_expr_symbol_refs(value, idents, fields, ty_names);
            }
            Stmt::Assign { target, value, .. } => {
                collect_expr_symbol_refs(target, idents, fields, ty_names);
                collect_expr_symbol_refs(value, idents, fields, ty_names);
            }
            Stmt::Return { value: Some(v), .. } => {
                collect_expr_symbol_refs(v, idents, fields, ty_names);
            }
            Stmt::Break { value: Some(v), .. } => {
                collect_expr_symbol_refs(v, idents, fields, ty_names);
            }
            Stmt::Assert { cond: e, .. } | Stmt::Expr { expr: e, .. } => {
                collect_expr_symbol_refs(e, idents, fields, ty_names);
            }
            Stmt::Phase { body, .. } | Stmt::Defer { body, .. } => {
                collect_block_symbol_refs(body, idents, fields, ty_names);
            }
            Stmt::While { cond, body, .. } => {
                collect_expr_symbol_refs(cond, idents, fields, ty_names);
                collect_block_symbol_refs(body, idents, fields, ty_names);
            }
            Stmt::For { iter, step, body, .. } => {
                collect_expr_symbol_refs(iter, idents, fields, ty_names);
                if let Some(s) = step {
                    collect_expr_symbol_refs(s, idents, fields, ty_names);
                }
                collect_block_symbol_refs(body, idents, fields, ty_names);
            }
            Stmt::Return { value: None, .. }
            | Stmt::Break { value: None, .. }
            | Stmt::Continue { .. }
            | Stmt::Ghost { .. } => {}
        }
    }
    if let Some(tail) = &blk.tail {
        collect_expr_symbol_refs(tail, idents, fields, ty_names);
    }
}

/// Exhaustively collects all identifier, field/method name, and type/interface references in `expr`.
pub fn collect_expr_symbol_refs(
    expr: &Expr,
    idents: &mut std::collections::BTreeSet<String>,
    fields: &mut std::collections::BTreeSet<String>,
    ty_names: &mut std::collections::BTreeSet<String>,
) {
    match &expr.kind {
        ExprKind::Ident(s) => { idents.insert(s.clone()); }
        ExprKind::Call { callee, args } => {
            collect_expr_symbol_refs(callee, idents, fields, ty_names);
            args.iter().for_each(|a| collect_expr_symbol_refs(&a.value, idents, fields, ty_names));
        }
        ExprKind::Field { target, field } => {
            collect_expr_symbol_refs(target, idents, fields, ty_names);
            fields.insert(field.clone());
        }
        ExprKind::Lambda { params, ret_ty, body } => {
            for p in params {
                if let Some(t) = &p.ty { collect_type_expr_names(t, ty_names); }
            }
            if let Some(r) = ret_ty { collect_type_expr_names(r, ty_names); }
            collect_expr_symbol_refs(body, idents, fields, ty_names);
        }
        ExprKind::RecordLit { name, fields: rfields, .. } => {
            ty_names.insert(name.clone());
            rfields.iter().for_each(|(_, v)| collect_expr_symbol_refs(v, idents, fields, ty_names));
        }
        ExprKind::RecordUpdate { name, base, fields: rfields, .. } => {
            ty_names.insert(name.clone());
            collect_expr_symbol_refs(base, idents, fields, ty_names);
            rfields.iter().for_each(|(_, v)| collect_expr_symbol_refs(v, idents, fields, ty_names));
        }
        ExprKind::Cast { expr: e, ty, .. } | ExprKind::TryCast { expr: e, ty, .. } => {
            collect_type_expr_names(ty, ty_names);
            collect_expr_symbol_refs(e, idents, fields, ty_names);
        }
        ExprKind::MatchPred { scrutinee, .. } => {
            collect_expr_symbol_refs(scrutinee, idents, fields, ty_names);
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_expr_symbol_refs(scrutinee, idents, fields, ty_names);
            for arm in arms {
                if let Some(g) = &arm.guard { collect_expr_symbol_refs(g, idents, fields, ty_names); }
                collect_expr_symbol_refs(&arm.body, idents, fields, ty_names);
            }
        }
        ExprKind::ComptimeFor { iter, body, .. } => {
            collect_expr_symbol_refs(iter, idents, fields, ty_names);
            collect_block_symbol_refs(body, idents, fields, ty_names);
        }
        ExprKind::QuoteExpr(b)
        | ExprKind::Block(b)
        | ExprKind::Unsafe(b)
        | ExprKind::Wrapping(b)
        | ExprKind::Comptime(b) => collect_block_symbol_refs(b, idents, fields, ty_names),
        ExprKind::Quantifier { var_ty, triggers, lo, hi, body, .. } => {
            if let Some(t) = var_ty { collect_type_expr_names(t, ty_names); }
            triggers.iter().for_each(|tr| collect_expr_symbol_refs(tr, idents, fields, ty_names));
            collect_expr_symbol_refs(lo, idents, fields, ty_names);
            collect_expr_symbol_refs(hi, idents, fields, ty_names);
            collect_expr_symbol_refs(body, idents, fields, ty_names);
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::ArrayRepeat { value: e, .. }
        | ExprKind::Await(e)
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::Try(e)
        | ExprKind::GenericInst { expr: e, .. }
        | ExprKind::Old(e) => collect_expr_symbol_refs(e, idents, fields, ty_names),
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index { target: left, index: right }
        | ExprKind::Range { start: left, end: right } => {
            collect_expr_symbol_refs(left, idents, fields, ty_names);
            collect_expr_symbol_refs(right, idents, fields, ty_names);
        }
        ExprKind::List(es) | ExprKind::Tuple(es) | ExprKind::MacroCall { args: es, .. } => {
            es.iter().for_each(|e| collect_expr_symbol_refs(e, idents, fields, ty_names));
        }
        ExprKind::If { cond, then_block, else_branch }
        | ExprKind::ComptimeIf { cond, then_block, else_branch } => {
            collect_expr_symbol_refs(cond, idents, fields, ty_names);
            collect_block_symbol_refs(then_block, idents, fields, ty_names);
            if let Some(eb) = else_branch { collect_expr_symbol_refs(eb, idents, fields, ty_names); }
        }
        ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Str(_)
        | ExprKind::CStr(_) | ExprKind::ByteStr(_) | ExprKind::UnitValue { .. }
        | ExprKind::QuoteItems(_) | ExprKind::QuoteMatchArms(_) => {}
    }
}
