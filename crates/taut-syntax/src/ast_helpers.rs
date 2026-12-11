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
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => b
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
        ExprKind::Block(b) | ExprKind::Unsafe(b) => collect_call_sites_block(b, out),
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
