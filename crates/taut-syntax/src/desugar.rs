//! Post-Expansion AST Closure Invariant & Canonical Frontend Desugaring Helpers (`D-03`, `D-06`).
//!
//! Enforces the hard boundary after `taut_syntax::expand_program()`:
//! - Zero `Item::{Macro, MacroCall, ComptimeBlock}` may remain in `program.items`.
//! - Zero macro/comptime-only expressions (`Comptime`, `ComptimeIf`, `ComptimeFor`, `MacroCall`,
//!   `QuoteExpr`, `QuoteItems`) and zero `RecordUpdate` expressions may remain in any concrete
//!   (non-generic) item.
//!
//! Also provides single-evaluation, `Span`- and `NodeId`-preserving desugaring primitives for
//! pure surface sugars (`AssignOp::{AddSet..ShrSet}`, `Stmt::LetTuple`) shared across MIR and
//! lowering pipelines.

use crate::ast::*;
use crate::node_id::NodeId;
use crate::span::Span;

/// Hard fail-closed post-`expand_program()` closure audit (`D-03`).
///
/// Generic templates (`type_params` non-empty) may legitimately defer `comptime if`/`comptime for`
/// until monomorphization (`eval_comptime_in_fn`); every top-level item and every concrete
/// function/method/const/record MUST be 100% free of macro/comptime/RecordUpdate nodes.
fn check_decl_name_closed(kind: &str, name: &str, span: Span) -> Result<(), String> {
    if name.starts_with(crate::UNQUOTE_IDENT_NAME_PREFIX) {
        return Err(format!(
            "post-expansion closure violation: unresolved `unquote_ident(...)` on {} `{}` leaked at {}",
            kind, name, span
        ));
    }
    Ok(())
}

pub fn assert_post_expansion_closed(program: &Program) -> Result<(), String> {
    for item in &program.items {
        match item {
            Item::Macro(m) => {
                return Err(format!(
                    "post-expansion closure violation: `Item::Macro({})` leaked into `program.items` at {}",
                    m.name, m.span
                ));
            }
            Item::MacroCall { name, span, .. } => {
                return Err(format!(
                    "post-expansion closure violation: unexpanded `Item::MacroCall({})` leaked at {}",
                    name, span
                ));
            }
            Item::ComptimeBlock(blk) => {
                return Err(format!(
                    "post-expansion closure violation: unexpanded `Item::ComptimeBlock` leaked at {}",
                    blk.span
                ));
            }
            Item::Fn(f) => {
                check_decl_name_closed("fn", &f.name, f.span)?;
                if f.type_params.is_empty() {
                    check_fn_closed(f, &f.name)?;
                }
            }
            Item::Impl(imp) => {
                for m in &imp.methods {
                    check_decl_name_closed("method", &m.name, m.span)?;
                    if imp.type_params.is_empty() && m.type_params.is_empty() {
                        check_fn_closed(m, &format!("{}::{}", imp.target_ty.display_name(), m.name))?;
                    }
                }
            }
            Item::Const(c) => {
                check_decl_name_closed("const", &c.name, c.span)?;
                check_expr_closed(&c.value, &format!("const {}", c.name))?;
            }
            Item::Record(r) => {
                check_decl_name_closed("record", &r.name, r.span)?;
                if r.type_params.is_empty() {
                    for f in &r.fields {
                        if let Some(d) = &f.default {
                            check_expr_closed(d, &format!("record {}.{}", r.name, f.name))?;
                        }
                        if let Some(p) = &f.predicate {
                            check_expr_closed(p, &format!("record {}.{} where", r.name, f.name))?;
                        }
                    }
                    for p in &r.where_clauses {
                        check_expr_closed(p, &format!("record {} where", r.name))?;
                    }
                }
            }
            Item::Enum(e) => {
                check_decl_name_closed("enum", &e.name, e.span)?;
            }
            Item::TypeAlias(ta) => {
                check_decl_name_closed("type", &ta.name, ta.span)?;
            }
            _ => {}
        }
    }
    Ok(())
}

fn check_fn_closed(f: &FnDecl, ctx: &str) -> Result<(), String> {
    for p in &f.params {
        if let Some(d) = &p.default {
            check_expr_closed(d, ctx)?;
        }
        if let Some(pr) = &p.predicate {
            check_expr_closed(pr, ctx)?;
        }
    }
    for r in &f.requires {
        check_expr_closed(r, ctx)?;
    }
    for e in &f.ensures {
        check_expr_closed(e, ctx)?;
    }
    for d in &f.decreases {
        check_expr_closed(d, ctx)?;
    }
    check_block_closed(&f.body, ctx)
}

fn check_block_closed(blk: &Block, ctx: &str) -> Result<(), String> {
    for st in &blk.stmts {
        check_stmt_closed(st, ctx)?;
    }
    if let Some(tail) = &blk.tail {
        check_expr_closed(tail, ctx)?;
    }
    Ok(())
}

fn check_stmt_closed(stmt: &Stmt, ctx: &str) -> Result<(), String> {
    match stmt {
        Stmt::Let { value, .. }
        | Stmt::LetTuple { value, .. }
        | Stmt::LetRecord { value, .. }
        | Stmt::Expr { expr: value, .. } => check_expr_closed(value, ctx),
        Stmt::Assign { target, value, .. } => {
            check_expr_closed(target, ctx)?;
            check_expr_closed(value, ctx)
        }
        Stmt::Return { value, .. } => {
            if let Some(v) = value {
                check_expr_closed(v, ctx)?;
            }
            Ok(())
        }
        Stmt::Break { value, .. } => {
            if let Some(v) = value {
                check_expr_closed(v, ctx)?;
            }
            Ok(())
        }
        Stmt::Continue { .. } => Ok(()),
        Stmt::Assert { cond, proof, .. } => {
            check_expr_closed(cond, ctx)?;
            if let Some(pb) = proof {
                check_block_closed(pb, ctx)?;
            }
            Ok(())
        }
        Stmt::While {
            cond,
            invariants,
            decreases,
            body,
            ..
        } => {
            check_expr_closed(cond, ctx)?;
            for inv in invariants {
                check_expr_closed(inv, ctx)?;
            }
            if let Some(d) = decreases {
                check_expr_closed(d, ctx)?;
            }
            check_block_closed(body, ctx)
        }
        Stmt::For {
            iter,
            step,
            invariants,
            decreases,
            body,
            ..
        } => {
            check_expr_closed(iter, ctx)?;
            if let Some(st) = step {
                check_expr_closed(st, ctx)?;
            }
            for inv in invariants {
                check_expr_closed(inv, ctx)?;
            }
            if let Some(d) = decreases {
                check_expr_closed(d, ctx)?;
            }
            check_block_closed(body, ctx)
        }
        Stmt::Defer { body, .. }
        | Stmt::Phase { body, .. }
        | Stmt::Ghost { body, .. } => check_block_closed(body, ctx),
    }
}

fn check_pat_closed(pat: &Pattern, ctx: &str) -> Result<(), String> {
    match pat {
        Pattern::ConstRange { span, .. } => Err(format!(
            "post-expansion closure violation ({}): unexpanded `ConstRange` pattern at {}",
            ctx, span
        )),
        Pattern::Ident(s, span)
            if s.starts_with(crate::UNQUOTE_PAT_PREFIX)
                || s.contains(crate::UNQUOTE_IDENT_NAME_PREFIX) =>
        {
            Err(format!(
                "post-expansion closure violation ({}): unexpanded quoted pattern `{}` at {}",
                ctx, s, span
            ))
        }
        Pattern::Variant { name, span, .. }
            if name.contains(crate::UNQUOTE_IDENT_NAME_PREFIX) =>
        {
            Err(format!(
                "post-expansion closure violation ({}): unexpanded `unquote_ident` in variant pattern `{}` at {}",
                ctx, name, span
            ))
        }
        Pattern::Tuple(ps, _) => {
            for p in ps {
                check_pat_closed(p, ctx)?;
            }
            Ok(())
        }
        Pattern::VariantMulti { name, patterns: ps, span } => {
            if name.contains(crate::UNQUOTE_IDENT_NAME_PREFIX) {
                return Err(format!(
                    "post-expansion closure violation ({}): unexpanded `unquote_ident` in variant pattern `{}` at {}",
                    ctx, name, span
                ));
            }
            for p in ps {
                check_pat_closed(p, ctx)?;
            }
            Ok(())
        }
        Pattern::Record { name, fields, span, .. } => {
            if name.contains(crate::UNQUOTE_IDENT_NAME_PREFIX) {
                return Err(format!(
                    "post-expansion closure violation ({}): unexpanded `unquote_ident` in record pattern `{}` at {}",
                    ctx, name, span
                ));
            }
            for (_, p) in fields {
                check_pat_closed(p, ctx)?;
            }
            Ok(())
        }
        Pattern::Bind { pat: inner, .. } => check_pat_closed(inner, ctx),
        _ => Ok(()),
    }
}

fn check_expr_closed(expr: &Expr, ctx: &str) -> Result<(), String> {
    match &expr.kind {
        ExprKind::Comptime(_) => Err(format!(
            "post-expansion closure violation in `{}`: unexpanded `ExprKind::Comptime` at {}",
            ctx, expr.span
        )),
        ExprKind::ComptimeIf { .. } => Err(format!(
            "post-expansion closure violation in `{}`: unexpanded `ExprKind::ComptimeIf` at {}",
            ctx, expr.span
        )),
        ExprKind::ComptimeFor { .. } => Err(format!(
            "post-expansion closure violation in `{}`: unexpanded `ExprKind::ComptimeFor` at {}",
            ctx, expr.span
        )),
        ExprKind::MacroCall { name, .. } => Err(format!(
            "post-expansion closure violation in `{}`: unexpanded `ExprKind::MacroCall({})` at {}",
            ctx, name, expr.span
        )),
        ExprKind::QuoteExpr(_) => Err(format!(
            "post-expansion closure violation in `{}`: unexpanded `ExprKind::QuoteExpr` at {}",
            ctx, expr.span
        )),
        ExprKind::QuoteItems(_) => Err(format!(
            "post-expansion closure violation in `{}`: unexpanded `ExprKind::QuoteItems` at {}",
            ctx, expr.span
        )),
        ExprKind::QuoteMatchArms(_) => Err(format!(
            "post-expansion closure violation in `{}`: unexpanded `ExprKind::QuoteMatchArms` at {}",
            ctx, expr.span
        )),
        ExprKind::RecordUpdate { name, .. } => Err(format!(
            "post-expansion closure violation in `{}`: unexpanded `ExprKind::RecordUpdate({})` at {}",
            ctx, name, expr.span
        )),
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::CStr(_)
        | ExprKind::ByteStr(_)
        | ExprKind::Ident(_)
        | ExprKind::UnitValue { .. } => Ok(()),
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Old(inner)
        | ExprKind::Await(inner)
        | ExprKind::Try(inner)
        | ExprKind::ArrayRepeat { value: inner, .. }
        | ExprKind::Field { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::GenericInst { expr: inner, .. } => check_expr_closed(inner, ctx),
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index {
            target: left,
            index: right,
        }
        | ExprKind::Range {
            start: left,
            end: right,
        } => {
            check_expr_closed(left, ctx)?;
            check_expr_closed(right, ctx)
        }
        ExprKind::Call { callee, args } => {
            check_expr_closed(callee, ctx)?;
            for a in args {
                check_expr_closed(&a.value, ctx)?;
            }
            Ok(())
        }
        ExprKind::Tuple(xs) | ExprKind::List(xs) => {
            for x in xs {
                check_expr_closed(x, ctx)?;
            }
            Ok(())
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                check_expr_closed(v, ctx)?;
            }
            Ok(())
        }
        ExprKind::Lambda { body, .. } => check_expr_closed(body, ctx),
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            check_expr_closed(cond, ctx)?;
            check_block_closed(then_block, ctx)?;
            if let Some(eb) = else_branch {
                check_expr_closed(eb, ctx)?;
            }
            Ok(())
        }
        ExprKind::Match { scrutinee, arms } => {
            check_expr_closed(scrutinee, ctx)?;
            for arm in arms {
                if arm.patterns.is_empty() {
                    return Err(format!(
                        "post-expansion closure violation in `{}`: unexpanded comptime match arm at {}",
                        ctx, arm.span
                    ));
                }
                for p in &arm.patterns {
                    check_pat_closed(p, ctx)?;
                }
                if let Some(g) = &arm.guard {
                    check_expr_closed(g, ctx)?;
                }
                check_expr_closed(&arm.body, ctx)?;
            }
            Ok(())
        }
        ExprKind::MatchPred { scrutinee, patterns } => {
            check_expr_closed(scrutinee, ctx)?;
            for p in patterns {
                check_pat_closed(p, ctx)?;
            }
            Ok(())
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => check_block_closed(b, ctx),
        ExprKind::Quantifier {
            triggers,
            lo,
            hi,
            body,
            ..
        } => {
            for t in triggers {
                check_expr_closed(t, ctx)?;
            }
            check_expr_closed(lo, ctx)?;
            check_expr_closed(hi, ctx)?;
            check_expr_closed(body, ctx)
        }
    }
}

/// Desugars a postfix pattern predicate `x.match(Pat1 | Pat2)` (`ExprKind::MatchPred`) 1:1 into
/// `match x { Pat1 | Pat2 => true, _ => false }`, preserving exact source `Span` and `NodeId`.
pub fn desugar_match_pred(scrutinee: &Expr, patterns: &[Pattern], span: Span, id: NodeId) -> Expr {
    Expr {
        kind: ExprKind::Match {
            scrutinee: Box::new(scrutinee.clone()),
            arms: vec![
                MatchArm {
                    patterns: patterns.to_vec(),
                    guard: None,
                    body: Expr {
                        kind: ExprKind::Bool(true),
                        span,
                        id: NodeId::DUMMY,
                    },
                    span,
                },
                MatchArm {
                    patterns: vec![Pattern::Wildcard(span)],
                    guard: None,
                    body: Expr {
                        kind: ExprKind::Bool(false),
                        span,
                        id: NodeId::DUMMY,
                    },
                    span,
                },
            ],
        },
        span,
        id,
    }
}

/// Maps a compound assignment operator to its underlying binary operator.
#[inline]
pub const fn compound_assign_binop(op: AssignOp) -> Option<BinOp> {
    match op {
        AssignOp::Set => None,
        AssignOp::AddSet => Some(BinOp::Add),
        AssignOp::SubSet => Some(BinOp::Sub),
        AssignOp::MulSet => Some(BinOp::Mul),
        AssignOp::DivSet => Some(BinOp::Div),
        AssignOp::BitAndSet => Some(BinOp::BitAnd),
        AssignOp::BitOrSet => Some(BinOp::BitOr),
        AssignOp::BitXorSet => Some(BinOp::BitXor),
        AssignOp::ShlSet => Some(BinOp::Shl),
        AssignOp::ShrSet => Some(BinOp::Shr),
    }
}

fn is_atomic_pure_expr(e: &Expr) -> bool {
    matches!(
        e.kind,
        ExprKind::Ident(_) | ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Float(_)
    )
}

/// Desugars a compound assignment (`target op= value`) into canonical `AssignOp::Set` statement(s)
/// while guaranteeing single evaluation of every index subexpression and preserving exact source
/// `Span` and `NodeId` proof identity (`assign_id` on the synthesized arithmetic `Binary` node).
pub fn desugar_compound_assign(
    assign_id: NodeId,
    target: &Expr,
    op: AssignOp,
    value: &Expr,
    span: Span,
    counter: &mut usize,
) -> Vec<Stmt> {
    let Some(bin_op) = compound_assign_binop(op) else {
        return vec![Stmt::Assign {
            id: assign_id,
            target: target.clone(),
            op,
            value: value.clone(),
            span,
        }];
    };

    let mut prelude = Vec::new();
    let canonical_target = match &target.kind {
        ExprKind::Index { target: base, index } if !is_atomic_pure_expr(index) => {
            let idx_tmp = format!("__ca_idx_{}", *counter);
            *counter += 1;
            let idx_span = index.span;
            prelude.push(Stmt::Let {
                name: idx_tmp.clone(),
                ty: None,
                value: (**index).clone(),
                is_mut: false,
                span: idx_span,
            });
            Expr {
                kind: ExprKind::Index {
                    target: base.clone(),
                    index: Box::new(Expr {
                        kind: ExprKind::Ident(idx_tmp),
                        span: idx_span,
                        id: index.id,
                    }),
                },
                span: target.span,
                id: target.id,
            }
        }
        _ => target.clone(),
    };

    let rhs_expr = Expr {
        kind: ExprKind::Binary {
            op: bin_op,
            left: Box::new(canonical_target.clone()),
            right: Box::new(value.clone()),
        },
        span,
        id: assign_id,
    };

    prelude.push(Stmt::Assign {
        id: assign_id,
        target: canonical_target,
        op: AssignOp::Set,
        value: rhs_expr,
        span,
    });
    prelude
}

/// Desugars `let [var] (a, b, ...) [: (T0, T1, ...)] = value` into single-evaluation
/// `let __tup_N = value; let [var] a = __tup_N.0; ...` preserving exact source `Span`s.
pub fn desugar_let_tuple(
    names: &[String],
    ty: &Option<TypeExpr>,
    value: &Expr,
    is_mut: bool,
    span: Span,
    counter: &mut usize,
) -> Vec<Stmt> {
    let tmp = format!("__tup_ds_{}", *counter);
    *counter += 1;
    let elem_tys: Option<&[TypeExpr]> = match ty {
        Some(TypeExpr::Tuple(ts, _)) if ts.len() == names.len() => Some(ts.as_slice()),
        _ => None,
    };
    let mut out = Vec::with_capacity(names.len() + 1);
    out.push(Stmt::Let {
        name: tmp.clone(),
        ty: ty.clone(),
        value: value.clone(),
        is_mut: false,
        span: value.span,
    });
    for (idx, name) in names.iter().enumerate() {
        if name == "_" {
            continue;
        }
        out.push(Stmt::Let {
            name: name.clone(),
            ty: elem_tys.map(|ts| ts[idx].clone()),
            value: Expr {
                kind: ExprKind::TupleIndex {
                    target: Box::new(Expr {
                        kind: ExprKind::Ident(tmp.clone()),
                        span,
                        id: NodeId::DUMMY,
                    }),
                    index: idx,
                },
                span,
                id: NodeId::DUMMY,
            },
            is_mut,
            span,
        });
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{DesugarOrigin, expand_program, parse};

    #[test]
    fn retired_loop_syntax_rejected_with_guidance_while_ident_allowed() {
        let err1 = parse("pub fn f() Int { loop { break } }\n").unwrap_err();
        assert!(
            err1.message.contains("while true"),
            "expected D-02 guidance toward `while true`, got: {}",
            err1.message
        );
        let err2 = parse("pub fn f() Int { 'outer: loop { break 'outer } }\n").unwrap_err();
        assert!(
            err2.message.contains("while true"),
            "expected labeled D-02 guidance toward `while true`, got: {}",
            err2.message
        );
        // `loop` is NOT a hard keyword — ordinary identifiers remain valid.
        let ok = parse("pub pure fn f(loop Int) Int { let x = loop + 1; x }\n");
        assert!(ok.is_ok(), "expected `loop` as ordinary identifier to parse, got {:?}", ok);
    }

    #[test]
    fn retired_mutate_syntax_rejected_with_guidance_while_ident_allowed() {
        let err = parse("pub fn f() { var x = 1\n mutate x { x = 2 } }\n").unwrap_err();
        assert!(
            err.message.contains("D-65"),
            "expected D-65 guidance on retired `mutate x {{ ... }}`, got: {}",
            err.message
        );
        // `mutate` is NOT a hard keyword (`36 -> 35` core keywords) — ordinary identifiers remain valid.
        let ok = parse("pub pure fn mutate(mutate Int) Int { let x = mutate + 1; x }\n");
        assert!(
            ok.is_ok(),
            "expected `mutate` as ordinary identifier to parse, got {:?}",
            ok
        );
    }

    #[test]
    fn expand_program_enforces_post_expansion_closure_and_records_desugar_origin() {
        let mut prog = parse(
            r#"
pub record Point { x Int, y Int }
pub pure fn shift(p Point, dx Int) Point {
    Point { ..p, x = p.x + dx }
}
"#,
        )
        .expect("parse");
        expand_program(&mut prog).expect("expand_program + closure");
        assert!(assert_post_expansion_closed(&prog).is_ok());
        assert!(
            prog.node_provenance
                .values()
                .any(|p| p.desugar_origin == Some(DesugarOrigin::RecordUpdate)),
            "expected DesugarOrigin::RecordUpdate in node_provenance, got {:?}",
            prog.node_provenance
        );

        // Synthetic leaked macro/comptime/RecordUpdate nodes MUST be rejected fail-closed.
        let mut leaked_macro = prog.clone();
        leaked_macro.items.push(Item::Macro(MacroDecl {
            attrs: vec![],
            is_pub: false,
            is_pub_pkg: false,
            name: "m".into(),
            params: vec![],
            body: Expr {
                kind: ExprKind::Int(1),
                span: Span::new(0, 1, 1, 1),
                id: NodeId::DUMMY,
            },
            span: Span::new(0, 1, 1, 1),
        }));
        assert!(assert_post_expansion_closed(&leaked_macro).is_err());

        let mut leaked_comptime = prog.clone();
        leaked_comptime.items.push(Item::ComptimeBlock(Block {
            stmts: vec![],
            tail: None,
            span: Span::new(0, 1, 1, 1),
        }));
        assert!(assert_post_expansion_closed(&leaked_comptime).is_err());

        let mut leaked_upd = parse("pub pure fn g(p Int) Int { p }\n").unwrap();
        if let Item::Fn(ref mut f) = leaked_upd.items[0] {
            f.body.tail = Some(Box::new(Expr {
                kind: ExprKind::RecordUpdate {
                    name: "Point".into(),
                    version: None,
                    base: Box::new(Expr {
                        kind: ExprKind::Ident("p".into()),
                        span: Span::new(0, 1, 1, 1),
                        id: NodeId::DUMMY,
                    }),
                    fields: vec![],
                },
                span: Span::new(0, 1, 1, 1),
                id: NodeId::DUMMY,
            }));
        }
        assert!(assert_post_expansion_closed(&leaked_upd).is_err());
    }

    #[test]
    fn desugar_compound_assign_evaluates_complex_index_once_and_preserves_id_and_span() {
        let sp = Span::new(10, 25, 3, 5);
        let idx_sp = Span::new(13, 20, 3, 8);
        let assign_id = NodeId(42);
        let target_id = NodeId(41);
        let target = Expr {
            kind: ExprKind::Index {
                target: Box::new(Expr {
                    kind: ExprKind::Ident("xs".into()),
                    span: Span::new(10, 12, 3, 5),
                    id: NodeId(40),
                }),
                index: Box::new(Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr {
                            kind: ExprKind::Ident("next_idx".into()),
                            span: idx_sp,
                            id: NodeId(39),
                        }),
                        args: vec![],
                    },
                    span: idx_sp,
                    id: NodeId(38),
                }),
            },
            span: Span::new(10, 21, 3, 5),
            id: target_id,
        };
        let rhs = Expr {
            kind: ExprKind::Int(7),
            span: Span::new(24, 25, 3, 19),
            id: NodeId(43),
        };
        let mut counter = 0;
        let stmts = desugar_compound_assign(assign_id, &target, AssignOp::AddSet, &rhs, sp, &mut counter);
        assert_eq!(stmts.len(), 2, "complex index must hoist into single-eval temp");
        assert!(matches!(&stmts[0], Stmt::Let { name, span, .. } if name == "__ca_idx_0" && *span == idx_sp));
        match &stmts[1] {
            Stmt::Assign { id, op, value, span, .. } => {
                assert_eq!(*id, assign_id);
                assert_eq!(*op, AssignOp::Set);
                assert_eq!(*span, sp);
                assert_eq!(value.id, assign_id);
                assert!(matches!(value.kind, ExprKind::Binary { op: BinOp::Add, .. }));
            }
            other => panic!("expected canonical Set assign, got {:?}", other),
        }
    }

    #[test]
    fn desugar_let_tuple_evaluates_rhs_once_and_preserves_spans() {
        let sp = Span::new(5, 22, 2, 5);
        let val_sp = Span::new(15, 22, 2, 15);
        let val = Expr {
            kind: ExprKind::Ident("pair".into()),
            span: val_sp,
            id: NodeId(10),
        };
        let ty = Some(TypeExpr::Tuple(
            vec![
                TypeExpr::Named { name: "Int".into(), version: None, args: vec![], span: sp },
                TypeExpr::Named { name: "Bool".into(), version: None, args: vec![], span: sp },
            ],
            sp,
        ));
        let mut counter = 0;
        let stmts = desugar_let_tuple(
            &["a".into(), "_".into()],
            &ty,
            &val,
            true,
            sp,
            &mut counter,
        );
        assert_eq!(stmts.len(), 2);
        assert!(matches!(&stmts[0], Stmt::Let { name, span, .. } if name == "__tup_ds_0" && *span == val_sp));
        assert!(matches!(&stmts[1], Stmt::Let { name, is_mut: true, span, .. } if name == "a" && *span == sp));
    }

    #[test]
    fn d27_quote_match_arms_and_pack_bits_closure_guards() {
        // 1. Leaked `ExprKind::QuoteMatchArms` MUST be rejected by post-expansion closure audit.
        let mut leaked_qma = crate::parser::parse_with_file_id("pub fn f() Int { 0 }\n", 0).unwrap();
        if let Item::Fn(f) = &mut leaked_qma.items[0] {
            f.body.tail = Some(Box::new(Expr {
                kind: ExprKind::QuoteMatchArms(Vec::new()),
                span: Span::default(),
                id: Default::default(),
            }));
        }
        assert!(
            assert_post_expansion_closed(&leaked_qma).is_err(),
            "leaked ExprKind::QuoteMatchArms must fail post-expansion closure"
        );

        // 2. Leaked unexpanded match-arm splice (`arm.patterns.is_empty()`) MUST be rejected.
        let mut leaked_arm = crate::parser::parse_with_file_id("pub fn f(x Int) Int { match x { _ => 0 } }\n", 0).unwrap();
        if let Item::Fn(f) = &mut leaked_arm.items[0]
            && let Some(tail) = &mut f.body.tail
            && let ExprKind::Match { arms, .. } = &mut tail.kind
        {
            arms[0].patterns.clear();
        }
        assert!(
            assert_post_expansion_closed(&leaked_arm).is_err(),
            "leaked empty match-arm splice must fail post-expansion closure"
        );

        // 3. Leaked `$unquote_pat$` / `$unquote_ident$` in pattern MUST be rejected.
        let mut leaked_pat = crate::parser::parse_with_file_id("pub fn f(x Int) Int { match x { a => 0 } }\n", 0).unwrap();
        if let Item::Fn(f) = &mut leaked_pat.items[0]
            && let Some(tail) = &mut f.body.tail
            && let ExprKind::Match { arms, .. } = &mut tail.kind
        {
            arms[0].patterns[0] = Pattern::Ident(format!("{}row.0", crate::UNQUOTE_PAT_PREFIX), Span::default());
        }
        assert!(
            assert_post_expansion_closed(&leaked_pat).is_err(),
            "leaked $unquote_pat$ pattern must fail post-expansion closure"
        );

        // 4. Overlapping `pack_bits` ranges MUST fail closed at parse time.
        let overlap_err = crate::parser::parse_with_file_id(
            "pub pure fn bad(a Int, b Int) UInt32 { pack_bits[UInt32](31..24: a, 24..20: b) }\n",
            0,
        );
        assert!(
            overlap_err.is_err() && overlap_err.unwrap_err().message.contains("overlaps"),
            "overlapping pack_bits fields must fail closed at parse time"
        );
    }
}

