//! Identifier, Var-Ref, Closure-Capture & Const-Inlining Helpers for `taut-verify`.
//! Split from `helpers.rs` (`H15`).

use super::*;
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

pub(super) fn is_reserved_verifier_local(name: &str) -> bool {
    matches!(name, "result" | "self") || name.contains("__")
}

pub(super) fn collect_all_idents_pattern(pat: &Pattern, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::Ident(s, _) => {
            out.insert(s.clone());
        }
        Pattern::Variant { binding: Some(b), .. } => {
            out.insert(b.clone());
        }
        Pattern::VariantMulti { patterns, .. } | Pattern::Tuple(patterns, _) => {
            for p in patterns {
                collect_all_idents_pattern(p, out);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_all_idents_pattern(p, out);
            }
        }
        Pattern::Bind { name, pat, .. } => {
            out.insert(name.clone());
            collect_all_idents_pattern(pat, out);
        }
        _ => {}
    }
}

pub(super) fn collect_all_idents_block(blk: &Block, out: &mut BTreeSet<String>) {
    for stmt in &blk.stmts {
        match stmt {
            Stmt::Let { name, value, .. } => {
                out.insert(name.clone());
                collect_all_idents_expr(value, out);
            }
            Stmt::LetTuple { names, value, .. } => {
                for n in names {
                    out.insert(n.clone());
                }
                collect_all_idents_expr(value, out);
            }
            Stmt::Assign { target, value, .. } => {
                collect_all_idents_expr(target, out);
                collect_all_idents_expr(value, out);
            }
            Stmt::Return { value: Some(e), .. }
            | Stmt::Assert { cond: e, .. }
            | Stmt::Expr { expr: e, .. } => {
                collect_all_idents_expr(e, out);
            }
            Stmt::Phase { target, body, .. } => {
                out.insert(target.clone());
                collect_all_idents_block(body, out);
            }
            Stmt::While {
                cond,
                invariants,
                decreases,
                body,
                ..
            } => {
                collect_all_idents_expr(cond, out);
                for inv in invariants {
                    collect_all_idents_expr(inv, out);
                }
                if let Some(dec) = decreases {
                    collect_all_idents_expr(dec, out);
                }
                collect_all_idents_block(body, out);
            }
            Stmt::For { binding, iter, body, .. } => {
                match binding {
                    ForBinding::Ident(v) => {
                        out.insert(v.clone());
                    }
                    ForBinding::Tuple(vs) => {
                        for v in vs {
                            out.insert(v.clone());
                        }
                    }
                }
                collect_all_idents_expr(iter, out);
                collect_all_idents_block(body, out);
            }
            Stmt::Defer { body, .. } | Stmt::Ghost { body, .. } => {
                collect_all_idents_block(body, out);
            }
            Stmt::Return { value: None, .. } | Stmt::Break { .. } | Stmt::Continue { .. } => {}
        }
    }
    if let Some(tail) = &blk.tail {
        collect_all_idents_expr(tail, out);
    }
}

pub(super) fn collect_all_idents_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match &expr.kind {
        ExprKind::Ident(s) => {
            out.insert(s.clone());
        }
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index { target: left, index: right }
        | ExprKind::Range { start: left, end: right } => {
            collect_all_idents_expr(left, out);
            collect_all_idents_expr(right, out);
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::Try(inner)
        | ExprKind::Await(inner)
        | ExprKind::Old(inner)
        | ExprKind::Field { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::ArrayRepeat { value: inner, .. }
        | ExprKind::GenericInst { expr: inner, .. } => {
            collect_all_idents_expr(inner, out);
        }
        ExprKind::Call { callee, args } => {
            collect_all_idents_expr(callee, out);
            for a in args {
                collect_all_idents_expr(&a.value, out);
            }
        }
        ExprKind::Lambda { params, body, .. } => {
            for p in params {
                out.insert(p.name.clone());
            }
            collect_all_idents_expr(body, out);
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, e) in fields {
                collect_all_idents_expr(e, out);
            }
        }
        ExprKind::Tuple(es) | ExprKind::List(es) | ExprKind::MacroCall { args: es, .. } => {
            for e in es {
                collect_all_idents_expr(e, out);
            }
        }
        ExprKind::If { cond, then_block, else_branch }
        | ExprKind::ComptimeIf { cond, then_block, else_branch } => {
            collect_all_idents_expr(cond, out);
            collect_all_idents_block(then_block, out);
            if let Some(eb) = else_branch {
                collect_all_idents_expr(eb, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_all_idents_expr(scrutinee, out);
            for a in arms {
                for p in &a.patterns {
                    collect_all_idents_pattern(p, out);
                }
                if let Some(g) = &a.guard {
                    collect_all_idents_expr(g, out);
                }
                collect_all_idents_expr(&a.body, out);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
            collect_all_idents_block(b, out);
        }
        ExprKind::ComptimeFor { binding, iter, body } => {
            out.insert(binding.clone());
            collect_all_idents_expr(iter, out);
            collect_all_idents_block(body, out);
        }
        ExprKind::Quantifier { var, lo, hi, body, .. } => {
            out.insert(var.clone());
            collect_all_idents_expr(lo, out);
            collect_all_idents_expr(hi, out);
            collect_all_idents_expr(body, out);
        }
        _ => {}
    }
}

pub(super) fn premise_mentions_target(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
    target: &str,
) -> bool {
    let mut pvars = BTreeSet::new();
    collect_expr_var_refs(expr, subst, &mut pvars);
    pvars.iter().any(|k| crate::l0::key_matches_var(k, target))
}

pub(super) fn insert_var_and_root(v: &str, out: &mut BTreeSet<String>) {
    out.insert(v.to_string());
    if let Some((root, _)) = v.split_once('.') {
        out.insert(root.to_string());
    }
    for pfx in ["__len__", "__arr__", "__set__"] {
        if let Some(rest) = v.strip_prefix(pfx) {
            out.insert(rest.to_string());
            if let Some((root, _)) = rest.split_once("__") {
                if !root.is_empty() {
                    out.insert(root.to_string());
                }
            }
        }
    }
}

pub(super) fn collect_expr_var_refs_block(
    blk: &Block,
    subst: &BTreeMap<String, String>,
    out: &mut BTreeSet<String>,
) {
    for s in &blk.stmts {
        match s {
            Stmt::Let { value, .. } | Stmt::LetTuple { value, .. } => {
                collect_expr_var_refs(value, subst, out);
            }
            Stmt::Assign { target, value, .. } => {
                collect_expr_var_refs(target, subst, out);
                collect_expr_var_refs(value, subst, out);
            }
            Stmt::Return { value: Some(e), .. }
            | Stmt::Assert { cond: e, .. }
            | Stmt::Expr { expr: e, .. } => {
                collect_expr_var_refs(e, subst, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_expr_var_refs(cond, subst, out);
                collect_expr_var_refs_block(body, subst, out);
            }
            Stmt::For { iter, body, .. } => {
                collect_expr_var_refs(iter, subst, out);
                collect_expr_var_refs_block(body, subst, out);
            }
            Stmt::Phase { target, body, .. } => {
                insert_var_and_root(target, out);
                collect_expr_var_refs_block(body, subst, out);
            }
            Stmt::Defer { body, .. } | Stmt::Ghost { body, .. } => {
                collect_expr_var_refs_block(body, subst, out);
            }
            _ => {}
        }
    }
    if let Some(t) = &blk.tail {
        collect_expr_var_refs(t, subst, out);
    }
}

pub(super) fn collect_expr_var_refs(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
    out: &mut BTreeSet<String>,
) {
    match &expr.kind {
        ExprKind::Ident(s) => {
            if let Some(rep) = subst.get(s) {
                insert_var_and_root(rep, out);
            } else {
                insert_var_and_root(s, out);
            }
        }
        ExprKind::Field { target, field } => {
            if let ExprKind::Ident(b) = &target.kind {
                let base = subst.get(b).map(|s| s.as_str()).unwrap_or(b.as_str());
                insert_var_and_root(&format!("{}.{}", base, field), out);
                insert_var_and_root(base, out);
            } else {
                collect_expr_var_refs(target, subst, out);
            }
        }
        ExprKind::Old(inner) => {
            if let Some(p) = expr_simple_path(inner) {
                out.insert(format!("old__{}", p.replace('.', "__")));
            }
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::Try(inner)
        | ExprKind::Await(inner)
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::ArrayRepeat { value: inner, .. }
        | ExprKind::GenericInst { expr: inner, .. } => {
            collect_expr_var_refs(inner, subst, out);
        }
        ExprKind::Binary { left, right, .. }
        | ExprKind::Range {
            start: left,
            end: right,
        } => {
            collect_expr_var_refs(left, subst, out);
            collect_expr_var_refs(right, subst, out);
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, fexpr) in fields {
                collect_expr_var_refs(fexpr, subst, out);
            }
        }
        ExprKind::Tuple(elems) | ExprKind::List(elems) | ExprKind::MacroCall { args: elems, .. } => {
            for e in elems {
                collect_expr_var_refs(e, subst, out);
            }
        }
        ExprKind::Call { callee, args } => {
            if matches!(&callee.kind, ExprKind::Ident(f) if f == "len") && args.len() == 1 {
                if let Some(lp) = expr_simple_path(&args[0].value) {
                    out.insert(format!("__len__{}", lp.replace('.', "__")));
                }
            } else if let ExprKind::Field { target, field } = &callee.kind {
                if matches!(field.as_str(), "len" | "byte_len") && args.is_empty() {
                    if let Some(lp) = expr_simple_path(target) {
                        out.insert(format!("__len__{}", lp.replace('.', "__")));
                    }
                } else if matches!(
                    field.as_str(),
                    "read_u16_le"
                        | "read_u16_be"
                        | "read_u32_le"
                        | "read_u32_be"
                        | "read_u64_le"
                        | "read_u64_be"
                        | "get"
                ) && args.len() == 1
                {
                    if let Some(lp) = expr_simple_path(target) {
                        let flat = lp.replace('.', "__");
                        out.insert(format!("__arr__{}", flat));
                        out.insert(format!("__len__{}", flat));
                    }
                }
                collect_expr_var_refs(callee, subst, out);
            } else if !matches!(&callee.kind, ExprKind::Ident(_)) {
                collect_expr_var_refs(callee, subst, out);
            }
            for a in args {
                collect_expr_var_refs(&a.value, subst, out);
            }
        }
        ExprKind::Index { target, index } => {
            if let Some(lp) = expr_simple_path(target) {
                let ak = if lp.starts_with("__arr__") {
                    lp
                } else {
                    format!("__arr__{}", lp.replace('.', "__"))
                };
                out.insert(ak);
            }
            collect_expr_var_refs(target, subst, out);
            collect_expr_var_refs(index, subst, out);
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        }
        | ExprKind::ComptimeIf {
            cond,
            then_block,
            else_branch,
        } => {
            collect_expr_var_refs(cond, subst, out);
            collect_expr_var_refs_block(then_block, subst, out);
            if let Some(eb) = else_branch {
                collect_expr_var_refs(eb, subst, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_expr_var_refs(scrutinee, subst, out);
            for a in arms {
                if let Some(g) = &a.guard {
                    collect_expr_var_refs(g, subst, out);
                }
                collect_expr_var_refs(&a.body, subst, out);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
            collect_expr_var_refs_block(b, subst, out);
        }
        ExprKind::ComptimeFor { iter, body, .. } => {
            collect_expr_var_refs(iter, subst, out);
            collect_expr_var_refs_block(body, subst, out);
        }
        ExprKind::Quantifier { lo, hi, body, .. } => {
            collect_expr_var_refs(lo, subst, out);
            collect_expr_var_refs(hi, subst, out);
            collect_expr_var_refs(body, subst, out);
        }
        ExprKind::Lambda { body, .. } => {
            collect_expr_var_refs(body, subst, out);
        }
        _ => {}
    }
}

pub(super) fn is_untyped_int_expr(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Int(_) => true,
        ExprKind::Unary {
            op: UnOp::Neg | UnOp::BitNot,
            expr: inner,
        } => is_untyped_int_expr(inner),
        ExprKind::Binary { op, left, right }
            if matches!(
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
            ) =>
        {
            is_untyped_int_expr(left) && is_untyped_int_expr(right)
        }
        _ => false,
    }
}

pub(super) fn is_untyped_float_expr(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Float(_) => true,
        ExprKind::Unary {
            op: UnOp::Neg,
            expr: inner,
        } => is_untyped_float_expr(inner),
        _ => false,
    }
}

pub(super) fn strip_pkg_prefix(name: &str) -> &str {
    if let Some(rest) = name.strip_prefix("__p") {
        if let Some(idx) = rest.find("__") {
            if idx > 0 && rest[..idx].bytes().all(|b| b.is_ascii_digit()) {
                return &rest[idx + 2..];
            }
        }
    }
    name
}

pub(super) fn root_assign_ident(expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::Ident(s) => Some(s.clone()),
        ExprKind::Field { target, .. }
        | ExprKind::Index { target, .. }
        | ExprKind::TupleIndex { target, .. } => root_assign_ident(target),
        _ => None,
    }
}

pub(super) fn collect_mutated_captured_idents_expr(
    expr: &Expr,
    bound: &mut BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    match &expr.kind {
        ExprKind::Binary { left, right, .. } => {
            collect_mutated_captured_idents_expr(left, bound, out);
            collect_mutated_captured_idents_expr(right, bound, out);
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Await(e) => collect_mutated_captured_idents_expr(e, bound, out),
        ExprKind::Call { callee, args } => {
            collect_mutated_captured_idents_expr(callee, bound, out);
            for a in args {
                collect_mutated_captured_idents_expr(&a.value, bound, out);
            }
        }
        ExprKind::Index { target, index } => {
            collect_mutated_captured_idents_expr(target, bound, out);
            collect_mutated_captured_idents_expr(index, bound, out);
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => {
            for e in es {
                collect_mutated_captured_idents_expr(e, bound, out);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                collect_mutated_captured_idents_expr(v, bound, out);
            }
        }
        ExprKind::If { cond, then_block, else_branch } => {
            collect_mutated_captured_idents_expr(cond, bound, out);
            collect_mutated_captured_idents_block(then_block, bound, out);
            if let Some(eb) = else_branch {
                collect_mutated_captured_idents_expr(eb, bound, out);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
            collect_mutated_captured_idents_block(b, bound, out);
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_mutated_captured_idents_expr(scrutinee, bound, out);
            for arm in arms {
                let mut arm_bound = bound.clone();
                for p in &arm.patterns {
                    collect_pattern_bindings(p, &mut arm_bound);
                }
                if let Some(g) = &arm.guard {
                    collect_mutated_captured_idents_expr(g, &mut arm_bound, out);
                }
                collect_mutated_captured_idents_expr(&arm.body, &mut arm_bound, out);
            }
        }
        ExprKind::Lambda { params, body, .. } => {
            let mut inner_bound = bound.clone();
            for p in params {
                inner_bound.insert(p.name.clone());
            }
            collect_mutated_captured_idents_expr(body, &mut inner_bound, out);
        }
        _ => {}
    }
}

pub(super) fn collect_mutated_captured_idents_block(
    blk: &Block,
    bound: &mut BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    let saved = bound.clone();
    for s in &blk.stmts {
        match s {
            Stmt::Let { name, value, .. } => {
                collect_mutated_captured_idents_expr(value, bound, out);
                bound.insert(name.clone());
            }
            Stmt::LetTuple { names, value, .. } => {
                collect_mutated_captured_idents_expr(value, bound, out);
                for n in names {
                    bound.insert(n.clone());
                }
            }
            Stmt::Assign { target, value, .. } => {
                if let Some(root) = root_assign_ident(target) {
                    if !bound.contains(&root) {
                        out.insert(root);
                    }
                }
                collect_mutated_captured_idents_expr(target, bound, out);
                collect_mutated_captured_idents_expr(value, bound, out);
            }
            Stmt::Expr { expr, .. }
            | Stmt::Assert { cond: expr, .. }
            | Stmt::Return { value: Some(expr), .. } => {
                collect_mutated_captured_idents_expr(expr, bound, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_mutated_captured_idents_expr(cond, bound, out);
                collect_mutated_captured_idents_block(body, bound, out);
            }
            Stmt::For { binding, iter, body, .. } => {
                collect_mutated_captured_idents_expr(iter, bound, out);
                let mut fb = bound.clone();
                match binding {
                    ForBinding::Ident(v) => {
                        fb.insert(v.clone());
                    }
                    ForBinding::Tuple(vs) => {
                        for v in vs {
                            fb.insert(v.clone());
                        }
                    }
                }
                collect_mutated_captured_idents_block(body, &mut fb, out);
            }
            Stmt::Defer { body, .. }
           
            | Stmt::Phase { body, .. }
            | Stmt::Ghost { body, .. } => {
                collect_mutated_captured_idents_block(body, bound, out);
            }
            _ => {}
        }
    }
    if let Some(t) = &blk.tail {
        collect_mutated_captured_idents_expr(t, bound, out);
    }
    *bound = saved;
}

pub(super) fn collect_captured_idents_expr(
    expr: &Expr,
    bound: &mut BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    match &expr.kind {
        ExprKind::Ident(s) => {
            if !bound.contains(s) {
                out.insert(s.clone());
            }
        }
        ExprKind::Binary { left, right, .. } => {
            collect_captured_idents_expr(left, bound, out);
            collect_captured_idents_expr(right, bound, out);
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Await(e) => collect_captured_idents_expr(e, bound, out),
        ExprKind::Call { callee, args } => {
            collect_captured_idents_expr(callee, bound, out);
            for a in args {
                collect_captured_idents_expr(&a.value, bound, out);
            }
        }
        ExprKind::Index { target, index } => {
            collect_captured_idents_expr(target, bound, out);
            collect_captured_idents_expr(index, bound, out);
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => {
            for e in es {
                collect_captured_idents_expr(e, bound, out);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                collect_captured_idents_expr(v, bound, out);
            }
        }
        ExprKind::If { cond, then_block, else_branch } => {
            collect_captured_idents_expr(cond, bound, out);
            collect_captured_idents_block(then_block, bound, out);
            if let Some(eb) = else_branch {
                collect_captured_idents_expr(eb, bound, out);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => collect_captured_idents_block(b, bound, out),
        ExprKind::Match { scrutinee, arms } => {
            collect_captured_idents_expr(scrutinee, bound, out);
            for arm in arms {
                let mut arm_bound = bound.clone();
                for p in &arm.patterns {
                    collect_pattern_bindings(p, &mut arm_bound);
                }
                if let Some(g) = &arm.guard {
                    collect_captured_idents_expr(g, &mut arm_bound, out);
                }
                collect_captured_idents_expr(&arm.body, &mut arm_bound, out);
            }
        }
        _ => {}
    }
}

pub(super) fn collect_captured_idents_block(
    blk: &Block,
    bound: &mut BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    let saved = bound.clone();
    for s in &blk.stmts {
        match s {
            Stmt::Let { name, value, .. } => {
                collect_captured_idents_expr(value, bound, out);
                bound.insert(name.clone());
            }
            Stmt::Assign { target, value, .. } => {
                collect_captured_idents_expr(target, bound, out);
                collect_captured_idents_expr(value, bound, out);
            }
            Stmt::Expr { expr, .. }
            | Stmt::Assert { cond: expr, .. }
            | Stmt::Return { value: Some(expr), .. } => {
                collect_captured_idents_expr(expr, bound, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_captured_idents_expr(cond, bound, out);
                collect_captured_idents_block(body, bound, out);
            }
            Stmt::For { iter, body, .. } => {
                collect_captured_idents_expr(iter, bound, out);
                collect_captured_idents_block(body, bound, out);
            }
            Stmt::Defer { body, .. }
           
            | Stmt::Phase { body, .. }
            | Stmt::Ghost { body, .. } => {
                collect_captured_idents_block(body, bound, out);
            }
            _ => {}
        }
    }
    if let Some(t) = &blk.tail {
        collect_captured_idents_expr(t, bound, out);
    }
    *bound = saved;
}

pub(super) fn inline_int_consts_in_block(
    blk: &mut Block,
    consts: &BTreeMap<String, (ConstDecl, Option<i64>, Option<f64>)>,
    bound: &BTreeSet<String>,
) {
    let mut local_bound = bound.clone();
    for s in &mut blk.stmts {
        match s {
            Stmt::Let { name, value, .. } => {
                inline_int_consts_in_expr(value, consts, &local_bound);
                if name != "_" {
                    local_bound.insert(name.clone());
                }
            }
            Stmt::LetTuple { names, value, .. } => {
                inline_int_consts_in_expr(value, consts, &local_bound);
                for n in names {
                    if n != "_" {
                        local_bound.insert(n.clone());
                    }
                }
            }
            Stmt::Return { value: Some(e), .. }
            | Stmt::Expr { expr: e, .. }
            | Stmt::Assert { cond: e, .. } => {
                inline_int_consts_in_expr(e, consts, &local_bound);
            }
            Stmt::Assign { value, .. } => {
                inline_int_consts_in_expr(value, consts, &local_bound);
            }
            Stmt::While {
                cond,
                invariants,
                decreases,
                body,
                ..
            } => {
                inline_int_consts_in_expr(cond, consts, &local_bound);
                for inv in invariants {
                    inline_int_consts_in_expr(inv, consts, &local_bound);
                }
                if let Some(dec) = decreases {
                    inline_int_consts_in_expr(dec, consts, &local_bound);
                }
                inline_int_consts_in_block(body, consts, &local_bound);
            }
            Stmt::For { binding, iter, body, .. } => {
                inline_int_consts_in_expr(iter, consts, &local_bound);
                let mut loop_bound = local_bound.clone();
                match binding {
                    ForBinding::Ident(v) => {
                        if v != "_" {
                            loop_bound.insert(v.clone());
                        }
                    }
                    ForBinding::Tuple(vs) => {
                        for v in vs {
                            if v != "_" {
                                loop_bound.insert(v.clone());
                            }
                        }
                    }
                }
                inline_int_consts_in_block(body, consts, &loop_bound);
            }
            _ => {}
        }
    }
    if let Some(t) = &mut blk.tail {
        inline_int_consts_in_expr(t, consts, &local_bound);
    }
}

pub(super) fn inline_int_consts_in_expr(
    expr: &mut Expr,
    consts: &BTreeMap<String, (ConstDecl, Option<i64>, Option<f64>)>,
    bound: &BTreeSet<String>,
) {
    if let ExprKind::Ident(name) = &expr.kind {
        if !bound.contains(name) {
            if let Some((_, Some(iv), _)) = consts.get(name) {
                expr.kind = ExprKind::Int(*iv);
                return;
            }
        }
    }
    match &mut expr.kind {
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index { target: left, index: right }
        | ExprKind::Range { start: left, end: right } => {
            inline_int_consts_in_expr(left, consts, bound);
            inline_int_consts_in_expr(right, consts, bound);
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Await(e) => inline_int_consts_in_expr(e, consts, bound),
        ExprKind::Call { args, .. } => {
            for a in args {
                inline_int_consts_in_expr(&mut a.value, consts, bound);
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            inline_int_consts_in_expr(cond, consts, bound);
            inline_int_consts_in_block(then_block, consts, bound);
            if let Some(eb) = else_branch {
                inline_int_consts_in_expr(eb, consts, bound);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            inline_int_consts_in_expr(scrutinee, consts, bound);
            for a in arms {
                let mut arm_bound = bound.clone();
                for p in &a.patterns {
                    collect_pattern_bindings(p, &mut arm_bound);
                }
                if let Some(g) = &mut a.guard {
                    inline_int_consts_in_expr(g, consts, &arm_bound);
                }
                inline_int_consts_in_expr(&mut a.body, consts, &arm_bound);
            }
        }
        ExprKind::Block(b) => inline_int_consts_in_block(b, consts, bound),
        ExprKind::Lambda { params, body, .. } => {
            let mut lam_bound = bound.clone();
            for p in params {
                if p.name != "_" {
                    lam_bound.insert(p.name.clone());
                }
            }
            inline_int_consts_in_expr(body, consts, &lam_bound);
        }
        ExprKind::Quantifier { var, lo, hi, body, .. } => {
            inline_int_consts_in_expr(lo, consts, bound);
            inline_int_consts_in_expr(hi, consts, bound);
            let mut q_bound = bound.clone();
            q_bound.insert(var.clone());
            inline_int_consts_in_expr(body, consts, &q_bound);
        }
        _ => {}
    }
}

pub(super) fn expr_simple_path(expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::Ident(s) => Some(s.clone()),
        ExprKind::Field { target, field } => {
            let base = expr_simple_path(target)?;
            Some(format!("{}.{}", base, field))
        }
        _ => None,
    }
}

pub(super) fn expr_mentions_self_field(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Field { target, .. } => {
            matches!(&target.kind, ExprKind::Ident(s) if s == "self") || expr_mentions_self_field(target)
        }
        ExprKind::Binary { left, right, .. } => {
            expr_mentions_self_field(left) || expr_mentions_self_field(right)
        }
        ExprKind::Unary { expr: inner, .. } | ExprKind::Cast { expr: inner, .. } => {
            expr_mentions_self_field(inner)
        }
        ExprKind::Call { callee, args } => {
            expr_mentions_self_field(callee) || args.iter().any(|a| expr_mentions_self_field(&a.value))
        }
        ExprKind::Index { target, index } => {
            expr_mentions_self_field(target) || expr_mentions_self_field(index)
        }
        _ => false,
    }
}

pub(super) fn substitute_self_fields_from_lit(expr: &Expr, fields: &[(String, Expr)]) -> Expr {
    let kind = match &expr.kind {
        ExprKind::Field { target, field } => {
            if matches!(&target.kind, ExprKind::Ident(s) if s == "self") {
                if let Some((_, fval)) = fields.iter().find(|(k, _)| k == field) {
                    return fval.clone();
                }
            }
            ExprKind::Field {
                target: Box::new(substitute_self_fields_from_lit(target, fields)),
                field: field.clone(),
            }
        }
        ExprKind::Binary { op, left, right } => ExprKind::Binary {
            op: *op,
            left: Box::new(substitute_self_fields_from_lit(left, fields)),
            right: Box::new(substitute_self_fields_from_lit(right, fields)),
        },
        ExprKind::Unary { op, expr: inner } => ExprKind::Unary {
            op: *op,
            expr: Box::new(substitute_self_fields_from_lit(inner, fields)),
        },
        ExprKind::Call { callee, args } => ExprKind::Call {
            callee: Box::new(substitute_self_fields_from_lit(callee, fields)),
            args: args
                .iter()
                .map(|a| CallArg {
                    name: a.name.clone(),
                    value: substitute_self_fields_from_lit(&a.value, fields),
                })
                .collect(),
        },
        _ => expr.kind.clone(),
    };
    Expr { kind, span: expr.span , id: Default::default() }
}

fn collect_idents_in_pattern(pat: &Pattern, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::Ident(v, _) => {
            out.insert(v.clone());
        }
        Pattern::Variant { binding: Some(b), .. } => {
            out.insert(b.clone());
        }
        Pattern::VariantMulti { patterns, .. } | Pattern::Tuple(patterns, _) => {
            for p in patterns {
                collect_idents_in_pattern(p, out);
            }
        }
        Pattern::Bind { name, pat, .. } => {
            out.insert(name.clone());
            collect_idents_in_pattern(pat, out);
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_idents_in_pattern(p, out);
            }
        }
        _ => {}
    }
}

fn collect_idents_in_expr(e: &Expr, out: &mut BTreeSet<String>) {
    match &e.kind {
        ExprKind::Ident(s) => {
            out.insert(s.clone());
        }
        ExprKind::Field { target, .. }
        | ExprKind::TupleIndex { target, .. }
        | ExprKind::Unary { expr: target, .. }
        | ExprKind::Old(target)
        | ExprKind::Cast { expr: target, .. }
        | ExprKind::TryCast { expr: target, .. }
        | ExprKind::Try(target)
        | ExprKind::Await(target)
        | ExprKind::ArrayRepeat { value: target, .. }
        | ExprKind::GenericInst { expr: target, .. } => collect_idents_in_expr(target, out),
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index { target: left, index: right }
        | ExprKind::Range { start: left, end: right } => {
            collect_idents_in_expr(left, out);
            collect_idents_in_expr(right, out);
        }
        ExprKind::Call { callee, args } => {
            collect_idents_in_expr(callee, out);
            for a in args {
                collect_idents_in_expr(&a.value, out);
            }
        }
        ExprKind::Quantifier {
            var: qv,
            triggers: trs,
            lo: qlo,
            hi: qhi,
            body: qb,
            ..
        } => {
            out.insert(qv.clone());
            collect_idents_in_expr(qlo, out);
            collect_idents_in_expr(qhi, out);
            for t in trs {
                collect_idents_in_expr(t, out);
            }
            collect_idents_in_expr(qb, out);
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        }
        | ExprKind::ComptimeIf {
            cond,
            then_block,
            else_branch,
        } => {
            collect_idents_in_expr(cond, out);
            collect_idents_in_block(then_block, out);
            if let Some(eb) = else_branch {
                collect_idents_in_expr(eb, out);
            }
        }
        ExprKind::ComptimeFor {
            binding,
            iter,
            body,
        } => {
            out.insert(binding.clone());
            collect_idents_in_expr(iter, out);
            collect_idents_in_block(body, out);
        }
        ExprKind::Block(b)
        | ExprKind::Wrapping(b)
        | ExprKind::Unsafe(b)
        | ExprKind::Comptime(b)
        | ExprKind::QuoteExpr(b) => {
            collect_idents_in_block(b, out);
        }
        ExprKind::List(es) | ExprKind::Tuple(es) | ExprKind::MacroCall { args: es, .. } => {
            for item in es {
                collect_idents_in_expr(item, out);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, fv) in fields {
                collect_idents_in_expr(fv, out);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            collect_idents_in_expr(base, out);
            for (_, fv) in fields {
                collect_idents_in_expr(fv, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_idents_in_expr(scrutinee, out);
            for arm in arms {
                for p in &arm.patterns {
                    collect_idents_in_pattern(p, out);
                }
                if let Some(g) = &arm.guard {
                    collect_idents_in_expr(g, out);
                }
                collect_idents_in_expr(&arm.body, out);
            }
        }
        ExprKind::Lambda { params, body, .. } => {
            for p in params {
                out.insert(p.name.clone());
            }
            collect_idents_in_expr(body, out);
        }
        _ => {}
    }
}

fn collect_idents_in_stmt(st: &Stmt, out: &mut BTreeSet<String>) {
    match st {
        Stmt::Let { name, value, .. } => {
            out.insert(name.clone());
            collect_idents_in_expr(value, out);
        }
        Stmt::LetTuple { names, value, .. } => {
            for n in names {
                out.insert(n.clone());
            }
            collect_idents_in_expr(value, out);
        }
        Stmt::Assign { target, value, .. } => {
            collect_idents_in_expr(target, out);
            collect_idents_in_expr(value, out);
        }
        Stmt::Expr { expr, .. } => collect_idents_in_expr(expr, out),
        Stmt::Assert { cond, proof, .. } => {
            collect_idents_in_expr(cond, out);
            if let Some(p) = proof {
                collect_idents_in_block(p, out);
            }
        }
        Stmt::Return { value: Some(e), .. } => collect_idents_in_expr(e, out),
        Stmt::Break { value: Some(e), .. } => collect_idents_in_expr(e, out),
        Stmt::Phase { target, body, .. } => {
            out.insert(target.clone());
            collect_idents_in_block(body, out);
        }
        Stmt::Defer { body, .. } | Stmt::Ghost { body, .. } => {
            collect_idents_in_block(body, out);
        }
        Stmt::While {
            cond,
            invariants,
            decreases,
            body,
            ..
        } => {
            collect_idents_in_expr(cond, out);
            for inv in invariants {
                collect_idents_in_expr(inv, out);
            }
            if let Some(d) = decreases {
                collect_idents_in_expr(d, out);
            }
            collect_idents_in_block(body, out);
        }
        Stmt::For {
            binding,
            iter,
            step,
            invariants,
            decreases,
            body,
            ..
        } => {
            match binding {
                ForBinding::Ident(v) => {
                    out.insert(v.clone());
                }
                ForBinding::Tuple(vs) => {
                    for v in vs {
                        out.insert(v.clone());
                    }
                }
            }
            collect_idents_in_expr(iter, out);
            if let Some(s) = step {
                collect_idents_in_expr(s, out);
            }
            for inv in invariants {
                collect_idents_in_expr(inv, out);
            }
            if let Some(d) = decreases {
                collect_idents_in_expr(d, out);
            }
            collect_idents_in_block(body, out);
        }
        Stmt::Return { value: None, .. }
        | Stmt::Break { value: None, .. }
        | Stmt::Continue { .. } => {}
    }
}

fn collect_idents_in_block(b: &Block, out: &mut BTreeSet<String>) {
    for st in &b.stmts {
        collect_idents_in_stmt(st, out);
    }
    if let Some(t) = &b.tail {
        collect_idents_in_expr(t, out);
    }
}

fn pick_fresh_alpha(var: &str, avoid: &mut BTreeSet<String>) -> String {
    let mut k = 0usize;
    loop {
        let cand = format!("__alpha_{}_{}", var, k);
        if avoid.insert(cand.clone()) {
            return cand;
        }
        k += 1;
    }
}

fn type_expr_is_definitely_non_callable(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { name, .. } => matches!(
            name.as_str(),
            "Int" | "Int8" | "Int16" | "Int32" | "Int64" | "ISize"
                | "UInt8" | "UInt16" | "UInt32" | "UInt64" | "USize" | "CSize"
                | "Byte" | "CInt" | "CUInt"
                | "Float" | "Float16" | "BFloat16" | "Float32" | "Float64"
                | "Bool" | "Char" | "Text" | "Unit"
                | "List" | "Option" | "Result" | "Map" | "Set" | "Bytes" | "Range"
        ),
        TypeExpr::Tuple(_, _) | TypeExpr::Array { .. } => true,
        _ => false,
    }
}

fn expr_is_definitely_non_callable(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::CStr(_)
        | ExprKind::ByteStr(_)
        | ExprKind::List(_)
        | ExprKind::Tuple(_)
        | ExprKind::ArrayRepeat { .. }
        | ExprKind::Binary { .. }
        | ExprKind::Unary { .. }
        | ExprKind::Range { .. }
        | ExprKind::Quantifier { .. } => true,
        ExprKind::Cast { ty, .. } => type_expr_is_definitely_non_callable(ty),
        _ => false,
    }
}

fn bind_capture_avoiding_batch(
    names: &[String],
    callable_flags: &[bool],
    span: Span,
    rest_stmts: &[Stmt],
    rest_tail: Option<&Expr>,
    extra_exprs: &[&Expr],
    cur_map: &mut BTreeMap<String, Expr>,
    binder_renames: &mut BTreeMap<String, String>,
) -> Vec<String> {
    for n in names {
        cur_map.remove(n);
        binder_renames.remove(n);
    }
    let mut repl_idents = BTreeSet::new();
    for val in cur_map.values() {
        collect_idents_in_expr(val, &mut repl_idents);
    }
    for renamed in binder_renames.values() {
        repl_idents.insert(renamed.clone());
    }
    let mut avoid = repl_idents.clone();
    for n in names {
        avoid.insert(n.clone());
    }
    for st in rest_stmts {
        collect_idents_in_stmt(st, &mut avoid);
    }
    if let Some(t) = rest_tail {
        collect_idents_in_expr(t, &mut avoid);
    }
    for e in extra_exprs {
        collect_idents_in_expr(e, &mut avoid);
    }
    let mut out = Vec::with_capacity(names.len());
    for (idx, n) in names.iter().enumerate() {
        if n != "_" && repl_idents.contains(n) {
            let fresh = pick_fresh_alpha(n, &mut avoid);
            cur_map.insert(
                n.clone(),
                Expr {
                    kind: ExprKind::Ident(fresh.clone()),
                    span,
                    id: Default::default(),
                },
            );
            if callable_flags.get(idx).copied().unwrap_or(false) {
                binder_renames.insert(n.clone(), fresh.clone());
            }
            out.push(fresh);
        } else {
            out.push(n.clone());
        }
    }
    out
}

fn collect_pattern_binders_with_callability(
    pat: &Pattern,
    scrutinee: Option<&Expr>,
    names: &mut Vec<String>,
    callables: &mut Vec<bool>,
) {
    let mut push_binder = |name: &str, callable: bool| {
        if name == "_" {
            return;
        }
        if let Some(pos) = names.iter().position(|n| n == name) {
            callables[pos] |= callable;
        } else {
            names.push(name.to_string());
            callables.push(callable);
        }
    };
    match pat {
        Pattern::Ident(v, _) => {
            let callable = scrutinee.is_none_or(|s| !expr_is_definitely_non_callable(s));
            push_binder(v, callable);
        }
        Pattern::Variant { binding: Some(b), .. } => {
            push_binder(b, true);
        }
        Pattern::Tuple(patterns, _) => {
            let elems = scrutinee.and_then(|s| match &s.kind {
                ExprKind::Tuple(es) if es.len() == patterns.len() => Some(es.as_slice()),
                _ => None,
            });
            for (idx, p) in patterns.iter().enumerate() {
                collect_pattern_binders_with_callability(
                    p,
                    elems.and_then(|es| es.get(idx)),
                    names,
                    callables,
                );
            }
        }
        Pattern::VariantMulti { patterns, .. } => {
            for p in patterns {
                collect_pattern_binders_with_callability(p, None, names, callables);
            }
        }
        Pattern::Bind { name, pat, .. } => {
            let callable = scrutinee.is_none_or(|s| !expr_is_definitely_non_callable(s));
            push_binder(name, callable);
            collect_pattern_binders_with_callability(pat, scrutinee, names, callables);
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_pattern_binders_with_callability(p, None, names, callables);
            }
        }
        _ => {}
    }
}

fn rename_pattern_binders(pat: &Pattern, renames: &BTreeMap<String, String>) -> Pattern {
    match pat {
        Pattern::Ident(v, sp) => {
            Pattern::Ident(renames.get(v).cloned().unwrap_or_else(|| v.clone()), *sp)
        }
        Pattern::Variant { name, binding, span } => Pattern::Variant {
            name: name.clone(),
            binding: binding
                .as_ref()
                .map(|b| renames.get(b).cloned().unwrap_or_else(|| b.clone())),
            span: *span,
        },
        Pattern::VariantMulti {
            name,
            patterns,
            span,
        } => Pattern::VariantMulti {
            name: name.clone(),
            patterns: patterns
                .iter()
                .map(|p| rename_pattern_binders(p, renames))
                .collect(),
            span: *span,
        },
        Pattern::Bind { name, pat, span } => Pattern::Bind {
            name: renames.get(name).cloned().unwrap_or_else(|| name.clone()),
            pat: Box::new(rename_pattern_binders(pat, renames)),
            span: *span,
        },
        Pattern::Tuple(ps, sp) => Pattern::Tuple(
            ps.iter().map(|p| rename_pattern_binders(p, renames)).collect(),
            *sp,
        ),
        Pattern::Record {
            name,
            fields,
            has_rest,
            span,
        } => Pattern::Record {
            name: name.clone(),
            fields: fields
                .iter()
                .map(|(fname, p)| (fname.clone(), rename_pattern_binders(p, renames)))
                .collect(),
            has_rest: *has_rest,
            span: *span,
        },
        other => other.clone(),
    }
}

fn substitute_block_idents_inner(
    blk: &Block,
    map: &BTreeMap<String, Expr>,
    binder_renames: &BTreeMap<String, String>,
) -> Block {
    let mut cur_map = map.clone();
    let mut cur_renames = binder_renames.clone();
    let mut out_stmts = Vec::with_capacity(blk.stmts.len());
    for (idx, st) in blk.stmts.iter().enumerate() {
        let rest_stmts = &blk.stmts[idx + 1..];
        let rest_tail = blk.tail.as_deref();
        let new_st = match st {
            Stmt::Let {
                name,
                ty,
                value,
                is_mut,
                span,
            } => {
                let new_val = substitute_expr_idents_inner(value, &cur_map, &cur_renames);
                let is_callable = if let Some(t) = ty {
                    !type_expr_is_definitely_non_callable(t)
                } else {
                    !expr_is_definitely_non_callable(value)
                };
                let new_name = bind_capture_avoiding_batch(
                    std::slice::from_ref(name),
                    &[is_callable],
                    *span,
                    rest_stmts,
                    rest_tail,
                    &[],
                    &mut cur_map,
                    &mut cur_renames,
                )
                .pop()
                .unwrap();
                Stmt::Let {
                    name: new_name,
                    ty: ty.clone(),
                    value: new_val,
                    is_mut: *is_mut,
                    span: *span,
                }
            }
            Stmt::LetTuple {
                names,
                ty,
                value,
                is_mut,
                span,
            } => {
                let new_val = substitute_expr_idents_inner(value, &cur_map, &cur_renames);
                let callable_flags: Vec<bool> = match &value.kind {
                    ExprKind::Tuple(elems) => (0..names.len())
                        .map(|i| elems.get(i).is_none_or(|e| !expr_is_definitely_non_callable(e)))
                        .collect(),
                    _ => vec![true; names.len()],
                };
                let new_names = bind_capture_avoiding_batch(
                    names,
                    &callable_flags,
                    *span,
                    rest_stmts,
                    rest_tail,
                    &[],
                    &mut cur_map,
                    &mut cur_renames,
                );
                Stmt::LetTuple {
                    names: new_names,
                    ty: ty.clone(),
                    value: new_val,
                    is_mut: *is_mut,
                    span: *span,
                }
            }
            Stmt::Assign {
                id,
                target,
                op,
                value,
                span,
            } => Stmt::Assign {
                id: *id,
                target: substitute_expr_idents_inner(target, &cur_map, &cur_renames),
                op: *op,
                value: substitute_expr_idents_inner(value, &cur_map, &cur_renames),
                span: *span,
            },
            Stmt::Return { value, span } => Stmt::Return {
                value: value
                    .as_ref()
                    .map(|e| substitute_expr_idents_inner(e, &cur_map, &cur_renames)),
                span: *span,
            },
            Stmt::Assert { cond, proof, span } => Stmt::Assert {
                cond: substitute_expr_idents_inner(cond, &cur_map, &cur_renames),
                proof: proof
                    .as_ref()
                    .map(|p| substitute_block_idents_inner(p, &cur_map, &cur_renames)),
                span: *span,
            },
            Stmt::Phase { target, body, span } => {
                let new_target = match cur_map.get(target) {
                    Some(Expr {
                        kind: ExprKind::Ident(new_t),
                        ..
                    }) => new_t.clone(),
                    _ => target.clone(),
                };
                Stmt::Phase {
                    target: new_target,
                    body: substitute_block_idents_inner(body, &cur_map, &cur_renames),
                    span: *span,
                }
            }
            Stmt::While {
                label,
                cond,
                invariants,
                decreases,
                body,
                span,
            } => Stmt::While {
                label: label.clone(),
                cond: substitute_expr_idents_inner(cond, &cur_map, &cur_renames),
                invariants: invariants
                    .iter()
                    .map(|inv| substitute_expr_idents_inner(inv, &cur_map, &cur_renames))
                    .collect(),
                decreases: decreases
                    .as_deref()
                    .map(|d| Box::new(substitute_expr_idents_inner(d, &cur_map, &cur_renames))),
                body: substitute_block_idents_inner(body, &cur_map, &cur_renames),
                span: *span,
            },
            Stmt::For {
                label,
                binding,
                iter,
                step,
                invariants,
                decreases,
                body,
                span,
            } => {
                let new_iter = substitute_expr_idents_inner(iter, &cur_map, &cur_renames);
                let new_step = step
                    .as_deref()
                    .map(|s| Box::new(substitute_expr_idents_inner(s, &cur_map, &cur_renames)));
                let mut loop_map = cur_map.clone();
                let mut loop_renames = cur_renames.clone();
                let mut extra_exprs: Vec<&Expr> = invariants.iter().collect();
                if let Some(d) = decreases.as_deref() {
                    extra_exprs.push(d);
                }
                let iter_is_range = matches!(iter.kind, ExprKind::Range { .. });
                let new_binding = match binding {
                    ForBinding::Ident(v) => ForBinding::Ident(
                        bind_capture_avoiding_batch(
                            std::slice::from_ref(v),
                            &[!iter_is_range],
                            *span,
                            &body.stmts,
                            body.tail.as_deref(),
                            &extra_exprs,
                            &mut loop_map,
                            &mut loop_renames,
                        )
                        .pop()
                        .unwrap(),
                    ),
                    ForBinding::Tuple(vs) => ForBinding::Tuple(bind_capture_avoiding_batch(
                        vs,
                        &vec![!iter_is_range; vs.len()],
                        *span,
                        &body.stmts,
                        body.tail.as_deref(),
                        &extra_exprs,
                        &mut loop_map,
                        &mut loop_renames,
                    )),
                };
                Stmt::For {
                    label: label.clone(),
                    binding: new_binding,
                    iter: new_iter,
                    step: new_step,
                    invariants: invariants
                        .iter()
                        .map(|inv| substitute_expr_idents_inner(inv, &loop_map, &loop_renames))
                        .collect(),
                    decreases: decreases.as_deref().map(|d| {
                        Box::new(substitute_expr_idents_inner(d, &loop_map, &loop_renames))
                    }),
                    body: substitute_block_idents_inner(body, &loop_map, &loop_renames),
                    span: *span,
                }
            }
            Stmt::Break { label, value, span } => Stmt::Break {
                label: label.clone(),
                value: value
                    .as_deref()
                    .map(|e| Box::new(substitute_expr_idents_inner(e, &cur_map, &cur_renames))),
                span: *span,
            },
            Stmt::Continue { label, span } => Stmt::Continue {
                label: label.clone(),
                span: *span,
            },
            Stmt::Defer { body, span } => Stmt::Defer {
                body: substitute_block_idents_inner(body, &cur_map, &cur_renames),
                span: *span,
            },
            Stmt::Ghost {
                body,
                proof_steps,
                span,
            } => Stmt::Ghost {
                body: substitute_block_idents_inner(body, &cur_map, &cur_renames),
                proof_steps: proof_steps.clone(),
                span: *span,
            },
            Stmt::Expr {
                expr,
                is_discard,
                span,
            } => Stmt::Expr {
                expr: substitute_expr_idents_inner(expr, &cur_map, &cur_renames),
                is_discard: *is_discard,
                span: *span,
            },
        };
        out_stmts.push(new_st);
    }
    Block {
        stmts: out_stmts,
        tail: blk
            .tail
            .as_ref()
            .map(|t| Box::new(substitute_expr_idents_inner(t, &cur_map, &cur_renames))),
        span: blk.span,
    }
}

#[cfg(test)]
fn substitute_block_idents(blk: &Block, map: &BTreeMap<String, Expr>) -> Block {
    substitute_block_idents_inner(blk, map, &BTreeMap::new())
}

pub(super) fn substitute_expr_idents(expr: &Expr, map: &BTreeMap<String, Expr>) -> Expr {
    substitute_expr_idents_inner(expr, map, &BTreeMap::new())
}

fn substitute_expr_idents_inner(
    expr: &Expr,
    map: &BTreeMap<String, Expr>,
    binder_renames: &BTreeMap<String, String>,
) -> Expr {
    let kind = match &expr.kind {
        ExprKind::Ident(s) => {
            if let Some(repl) = map.get(s) {
                return repl.clone();
            }
            expr.kind.clone()
        }
        ExprKind::Field { target, field } => ExprKind::Field {
            target: Box::new(substitute_expr_idents_inner(target, map, binder_renames)),
            field: field.clone(),
        },
        ExprKind::Binary { op, left, right } => ExprKind::Binary {
            op: *op,
            left: Box::new(substitute_expr_idents_inner(left, map, binder_renames)),
            right: Box::new(substitute_expr_idents_inner(right, map, binder_renames)),
        },
        ExprKind::Unary { op, expr: inner } => ExprKind::Unary {
            op: *op,
            expr: Box::new(substitute_expr_idents_inner(inner, map, binder_renames)),
        },
        ExprKind::Old(inner) => {
            ExprKind::Old(Box::new(substitute_expr_idents_inner(inner, map, binder_renames)))
        }
        ExprKind::Cast { expr: inner, ty } => ExprKind::Cast {
            expr: Box::new(substitute_expr_idents_inner(inner, map, binder_renames)),
            ty: ty.clone(),
        },
        ExprKind::Index { target, index } => ExprKind::Index {
            target: Box::new(substitute_expr_idents_inner(target, map, binder_renames)),
            index: Box::new(substitute_expr_idents_inner(index, map, binder_renames)),
        },
        ExprKind::Quantifier {
            is_forall,
            var,
            var_ty,
            triggers,
            lo,
            hi,
            body,
        } => {
            let mut inner_map = map.clone();
            let mut inner_renames = binder_renames.clone();
            let mut extra: Vec<&Expr> = triggers.iter().collect();
            extra.push(body.as_ref());
            let new_var = bind_capture_avoiding_batch(
                std::slice::from_ref(var),
                &[false],
                expr.span,
                &[],
                None,
                &extra,
                &mut inner_map,
                &mut inner_renames,
            )
            .pop()
            .unwrap();
            ExprKind::Quantifier {
                is_forall: *is_forall,
                var: new_var,
                var_ty: var_ty.clone(),
                triggers: triggers
                    .iter()
                    .map(|t| substitute_expr_idents_inner(t, &inner_map, &inner_renames))
                    .collect(),
                lo: Box::new(substitute_expr_idents_inner(lo, map, binder_renames)),
                hi: Box::new(substitute_expr_idents_inner(hi, map, binder_renames)),
                body: Box::new(substitute_expr_idents_inner(body, &inner_map, &inner_renames)),
            }
        }
        ExprKind::Lambda {
            params,
            ret_ty,
            body,
        } => {
            let mut lam_map = map.clone();
            let mut lam_renames = binder_renames.clone();
            let pnames: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
            let pcallable: Vec<bool> = params
                .iter()
                .map(|p| p.ty.as_ref().is_none_or(|t| !type_expr_is_definitely_non_callable(t)))
                .collect();
            let new_names = bind_capture_avoiding_batch(
                &pnames,
                &pcallable,
                expr.span,
                &[],
                Some(body.as_ref()),
                &[],
                &mut lam_map,
                &mut lam_renames,
            );
            let new_params = params
                .iter()
                .zip(new_names)
                .map(|(p, nm)| LambdaParam {
                    name: nm,
                    ty: p.ty.clone(),
                    span: p.span,
                })
                .collect();
            ExprKind::Lambda {
                params: new_params,
                ret_ty: ret_ty.clone(),
                body: Box::new(substitute_expr_idents_inner(body, &lam_map, &lam_renames)),
            }
        }
        ExprKind::Call { callee, args } => {
            // DEF-87 + R7/R8 P0-2: Preserve direct free-function `Ident` callees and ALL
            // `GenericInst` callees (`n[Int](x)` always resolves to a generic free function!)
            // against ordinary parameter substitutions and non-callable local binders (`let n = 0`),
            // while applying `binder_renames` ONLY for genuinely callable lexical binders!
            let new_callee = match &callee.kind {
                ExprKind::Ident(cname) => {
                    if let Some(renamed) = binder_renames.get(cname) {
                        Box::new(Expr {
                            kind: ExprKind::Ident(renamed.clone()),
                            span: callee.span,
                            id: Default::default(),
                        })
                    } else {
                        callee.clone()
                    }
                }
                ExprKind::GenericInst {
                    expr: inner,
                    type_args,
                } => match &inner.kind {
                    ExprKind::Ident(_) => callee.clone(),
                    _ => Box::new(Expr {
                        kind: ExprKind::GenericInst {
                            expr: Box::new(substitute_expr_idents_inner(inner, map, binder_renames)),
                            type_args: type_args.clone(),
                        },
                        span: callee.span,
                        id: Default::default(),
                    }),
                },
                _ => Box::new(substitute_expr_idents_inner(callee, map, binder_renames)),
            };
            ExprKind::Call {
                callee: new_callee,
                args: args
                    .iter()
                    .map(|a| CallArg {
                        name: a.name.clone(),
                        value: substitute_expr_idents_inner(&a.value, map, binder_renames),
                    })
                    .collect(),
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => ExprKind::If {
            cond: Box::new(substitute_expr_idents_inner(cond, map, binder_renames)),
            then_block: substitute_block_idents_inner(then_block, map, binder_renames),
            else_branch: else_branch
                .as_ref()
                .map(|eb| Box::new(substitute_expr_idents_inner(eb, map, binder_renames))),
        },
        ExprKind::Match { scrutinee, arms } => ExprKind::Match {
            scrutinee: Box::new(substitute_expr_idents_inner(scrutinee, map, binder_renames)),
            arms: arms
                .iter()
                .map(|arm| {
                    let mut arm_map = map.clone();
                    let mut arm_renames = binder_renames.clone();
                    let mut pat_binders = Vec::new();
                    let mut pat_callable = Vec::new();
                    for p in &arm.patterns {
                        collect_pattern_binders_with_callability(
                            p,
                            Some(scrutinee.as_ref()),
                            &mut pat_binders,
                            &mut pat_callable,
                        );
                    }
                    let mut extra: Vec<&Expr> = vec![&arm.body];
                    if let Some(g) = &arm.guard {
                        extra.push(g);
                    }
                    let new_binders = bind_capture_avoiding_batch(
                        &pat_binders,
                        &pat_callable,
                        arm.span,
                        &[],
                        None,
                        &extra,
                        &mut arm_map,
                        &mut arm_renames,
                    );
                    let mut renames = BTreeMap::new();
                    for (old_b, new_b) in pat_binders.into_iter().zip(new_binders) {
                        if old_b != new_b {
                            renames.insert(old_b, new_b);
                        }
                    }
                    let new_patterns = if renames.is_empty() {
                        arm.patterns.clone()
                    } else {
                        arm.patterns
                            .iter()
                            .map(|p| rename_pattern_binders(p, &renames))
                            .collect()
                    };
                    MatchArm {
                        patterns: new_patterns,
                        guard: arm
                            .guard
                            .as_ref()
                            .map(|g| substitute_expr_idents_inner(g, &arm_map, &arm_renames)),
                        body: substitute_expr_idents_inner(&arm.body, &arm_map, &arm_renames),
                        span: arm.span,
                    }
                })
                .collect(),
        },
        ExprKind::Block(blk) => {
            ExprKind::Block(substitute_block_idents_inner(blk, map, binder_renames))
        }
        ExprKind::Wrapping(blk) => {
            ExprKind::Wrapping(substitute_block_idents_inner(blk, map, binder_renames))
        }
        ExprKind::Unsafe(blk) => {
            ExprKind::Unsafe(substitute_block_idents_inner(blk, map, binder_renames))
        }
        ExprKind::Comptime(blk) => {
            ExprKind::Comptime(substitute_block_idents_inner(blk, map, binder_renames))
        }
        ExprKind::ComptimeIf {
            cond,
            then_block,
            else_branch,
        } => ExprKind::ComptimeIf {
            cond: Box::new(substitute_expr_idents_inner(cond, map, binder_renames)),
            then_block: substitute_block_idents_inner(then_block, map, binder_renames),
            else_branch: else_branch
                .as_ref()
                .map(|eb| Box::new(substitute_expr_idents_inner(eb, map, binder_renames))),
        },
        ExprKind::ComptimeFor {
            binding,
            iter,
            body,
        } => {
            let new_iter = substitute_expr_idents_inner(iter, map, binder_renames);
            let mut loop_map = map.clone();
            let mut loop_renames = binder_renames.clone();
            let new_binding = bind_capture_avoiding_batch(
                std::slice::from_ref(binding),
                &[false],
                expr.span,
                &body.stmts,
                body.tail.as_deref(),
                &[],
                &mut loop_map,
                &mut loop_renames,
            )
            .pop()
            .unwrap();
            ExprKind::ComptimeFor {
                binding: new_binding,
                iter: Box::new(new_iter),
                body: substitute_block_idents_inner(body, &loop_map, &loop_renames),
            }
        }
        ExprKind::ArrayRepeat { value, len } => ExprKind::ArrayRepeat {
            value: Box::new(substitute_expr_idents_inner(value, map, binder_renames)),
            len: *len,
        },
        ExprKind::GenericInst {
            expr: inner,
            type_args,
        } => match &inner.kind {
            ExprKind::Ident(_) => expr.kind.clone(),
            _ => ExprKind::GenericInst {
                expr: Box::new(substitute_expr_idents_inner(inner, map, binder_renames)),
                type_args: type_args.clone(),
            },
        },
        ExprKind::MacroCall { name, args } => ExprKind::MacroCall {
            name: name.clone(),
            args: args
                .iter()
                .map(|a| substitute_expr_idents_inner(a, map, binder_renames))
                .collect(),
        },
        ExprKind::TupleIndex { target, index } => ExprKind::TupleIndex {
            target: Box::new(substitute_expr_idents_inner(target, map, binder_renames)),
            index: *index,
        },
        ExprKind::Range { start, end } => ExprKind::Range {
            start: Box::new(substitute_expr_idents_inner(start, map, binder_renames)),
            end: Box::new(substitute_expr_idents_inner(end, map, binder_renames)),
        },
        ExprKind::TryCast { expr: inner, ty } => ExprKind::TryCast {
            expr: Box::new(substitute_expr_idents_inner(inner, map, binder_renames)),
            ty: ty.clone(),
        },
        ExprKind::Try(inner) => {
            ExprKind::Try(Box::new(substitute_expr_idents_inner(inner, map, binder_renames)))
        }
        ExprKind::Await(inner) => {
            ExprKind::Await(Box::new(substitute_expr_idents_inner(inner, map, binder_renames)))
        }
        ExprKind::RecordLit {
            name,
            fields,
            version,
        } => ExprKind::RecordLit {
            name: name.clone(),
            version: version.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), substitute_expr_idents_inner(v, map, binder_renames)))
                .collect(),
        },
        ExprKind::RecordUpdate {
            name,
            base,
            fields,
            version,
        } => ExprKind::RecordUpdate {
            name: name.clone(),
            version: version.clone(),
            base: Box::new(substitute_expr_idents_inner(base, map, binder_renames)),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), substitute_expr_idents_inner(v, map, binder_renames)))
                .collect(),
        },
        ExprKind::List(es) => ExprKind::List(
            es.iter()
                .map(|e| substitute_expr_idents_inner(e, map, binder_renames))
                .collect(),
        ),
        ExprKind::Tuple(es) => ExprKind::Tuple(
            es.iter()
                .map(|e| substitute_expr_idents_inner(e, map, binder_renames))
                .collect(),
        ),
        other => other.clone(),
    };
    Expr {
        kind,
        span: expr.span,
        id: Default::default(),
    }
}

#[cfg(test)]
mod subst_capture_tests {
    use super::*;

    #[test]
    fn substitute_alpha_renames_match_pattern_phase_and_for_invariants() {
        // 1. Match pattern capture: substituting `x -> n` into `{ let y = match 0 { n => x }; y }`
        //    MUST alpha-rename pattern binder `n` to `__alpha_n_0` so `x` becomes free `n`, NOT 0!
        let p = taut_syntax::parse("fn t(x Int) Int { let y = match 0 { n => x }\n y }").unwrap();
        let Item::Fn(f) = &p.items[0] else { unreachable!() };
        let blk_expr = Expr::new(ExprKind::Block(f.body.clone()), Span::default());
        let mut map = BTreeMap::new();
        map.insert("x".into(), Expr::new(ExprKind::Ident("n".into()), Span::default()));
        let sub = substitute_expr_idents(&blk_expr, &map);
        let ExprKind::Block(sb) = &sub.kind else { unreachable!() };
        let Stmt::Let { value, .. } = &sb.stmts[0] else { unreachable!() };
        let ExprKind::Match { arms, .. } = &value.kind else { unreachable!() };
        assert!(
            matches!(&arms[0].patterns[0], Pattern::Ident(b, _) if b != "n" && b.starts_with("__alpha_n_")),
            "R6 #4: match pattern binder `n` MUST be alpha-renamed under `x -> n`, got: {:?}",
            arms[0].patterns[0]
        );
        assert!(
            matches!(&arms[0].body.kind, ExprKind::Ident(s) if s == "n"),
            "R6 #4: substituted body `x` MUST refer to free caller `n`, got: {:?}",
            arms[0].body.kind
        );

        // 2. `Stmt::Phase` target substitution: `x -> y` MUST rename `Phase.target` too!
        let phase_blk = Block {
            stmts: vec![Stmt::Phase {
                target: "x".into(),
                body: Block { stmts: vec![], tail: None, span: Span::default() },
                span: Span::default(),
            }],
            tail: None,
            span: Span::default(),
        };
        let mut pmap = BTreeMap::new();
        pmap.insert("x".into(), Expr::new(ExprKind::Ident("y".into()), Span::default()));
        let sub_phase = substitute_block_idents(&phase_blk, &pmap);
        assert!(
            matches!(&sub_phase.stmts[0], Stmt::Phase { target, .. } if target == "y"),
            "R6 #4: `Stmt::Phase` target MUST substitute `x -> y`, got: {:?}",
            sub_phase.stmts[0]
        );

        // 3. `Stmt::For` freshness MUST avoid identifiers already present in `invariants`/`decreases`!
        let for_blk = Block {
            stmts: vec![Stmt::For {
                label: None,
                binding: ForBinding::Ident("n".into()),
                iter: Expr::new(ExprKind::Int(0), Span::default()),
                step: None,
                invariants: vec![Expr::new(ExprKind::Ident("__alpha_n_0".into()), Span::default())],
                decreases: Some(Box::new(Expr::new(ExprKind::Ident("x".into()), Span::default()))),
                body: Block { stmts: vec![], tail: None, span: Span::default() },
                span: Span::default(),
            }],
            tail: None,
            span: Span::default(),
        };
        let sub_for = substitute_block_idents(&for_blk, &map);
        let Stmt::For { binding, decreases, .. } = &sub_for.stmts[0] else { unreachable!() };
        assert!(
            matches!(binding, ForBinding::Ident(b) if b != "n" && b != "__alpha_n_0"),
            "R6 #4: `Stmt::For` alpha-renaming MUST avoid `__alpha_n_0` in invariants, got: {:?}",
            binding
        );
        assert!(
            matches!(decreases.as_deref().map(|e| &e.kind), Some(ExprKind::Ident(s)) if s == "n"),
            "R6 #4: `Stmt::For` decreases `x` MUST substitute to free `n`, got: {:?}",
            decreases
        );

        // 4. Round-7 P0-2: Alpha-renaming a callable lambda param / pattern / local binder MUST
        //    also rename direct identifier callees (`|n fn(Int) Int| n(x)` with `x -> n` MUST
        //    produce `|__alpha_n_0 fn(Int) Int| __alpha_n_0(n)`!), while leaving free functions
        //    unchanged by ordinary parameter substitutions.
        let p_lam = taut_syntax::parse(
            "fn f(x Int) fn(fn(Int) Int) Int { |n fn(Int) Int| n(x) }",
        )
        .unwrap();
        let Item::Fn(flam) = &p_lam.items[0] else { unreachable!() };
        let lam_expr = flam.body.tail.as_deref().unwrap();
        let sub_lam = substitute_expr_idents(lam_expr, &map);
        let ExprKind::Lambda { params, body, .. } = &sub_lam.kind else { unreachable!() };
        let renamed_param = &params[0].name;
        assert!(
            renamed_param != "n" && renamed_param.starts_with("__alpha_n_"),
            "R7 P0-2: lambda param `n` MUST be alpha-renamed under `x -> n`, got: {:?}",
            params
        );
        let ExprKind::Call { callee, args } = &body.kind else { unreachable!() };
        assert!(
            matches!(&callee.kind, ExprKind::Ident(c) if c == renamed_param),
            "R7 P0-2: callable lambda binder callee `n(...)` MUST be renamed to `{}`, got: {:?}",
            renamed_param,
            callee.kind
        );
        assert!(
            matches!(&args[0].value.kind, ExprKind::Ident(a) if a == "n"),
            "R7 P0-2: call arg `x` MUST substitute to free `n`, got: {:?}",
            args[0].value.kind
        );

        // 5. Round-7 P0-2: Callable local `let n = g; n(x)` with `x -> n` MUST rename `n(x)` to
        //    `__alpha_n_0(n)` while leaving un-bound free function call `free_fn(x)` intact!
        let p_loc = taut_syntax::parse(
            "fn f(x Int, g fn(Int) Int) Int { let n = g\n n(x) + free_fn(x) }",
        )
        .unwrap();
        let Item::Fn(floc) = &p_loc.items[0] else { unreachable!() };
        let loc_blk = substitute_block_idents(&floc.body, &map);
        let Stmt::Let { name: loc_n, .. } = &loc_blk.stmts[0] else { unreachable!() };
        assert!(
            loc_n != "n" && loc_n.starts_with("__alpha_n_"),
            "R7 P0-2: local `let n` MUST be alpha-renamed under `x -> n`, got: {}",
            loc_n
        );
        let ExprKind::Binary { left, right, .. } = &loc_blk.tail.as_deref().unwrap().kind else {
            unreachable!()
        };
        assert!(
            matches!(&left.kind, ExprKind::Call { callee, args } if matches!(&callee.kind, ExprKind::Ident(c) if c == loc_n) && matches!(&args[0].value.kind, ExprKind::Ident(a) if a == "n")),
            "R7 P0-2: callable local `n(x)` MUST become `{}(n)`, got: {:?}",
            loc_n,
            left.kind
        );
        assert!(
            matches!(&right.kind, ExprKind::Call { callee, args } if matches!(&callee.kind, ExprKind::Ident(c) if c == "free_fn") && matches!(&args[0].value.kind, ExprKind::Ident(a) if a == "n")),
            "R7 P0-2: free function `free_fn(x)` MUST remain `free_fn(n)`, got: {:?}",
            right.kind
        );

        // 6. Round-7 P0-2: Callable match pattern binder `match g { n => n(x) }` under `x -> n`!
        let p_pat = taut_syntax::parse(
            "fn f(x Int, g fn(Int) Int) Int { match g { n => n(x) } }",
        )
        .unwrap();
        let Item::Fn(fpat) = &p_pat.items[0] else { unreachable!() };
        let sub_pat = substitute_expr_idents(fpat.body.tail.as_deref().unwrap(), &map);
        let ExprKind::Match { arms, .. } = &sub_pat.kind else { unreachable!() };
        let Pattern::Ident(pat_n, _) = &arms[0].patterns[0] else { unreachable!() };
        assert!(
            pat_n != "n" && pat_n.starts_with("__alpha_n_"),
            "R7 P0-2: callable pattern binder `n` MUST be alpha-renamed, got: {}",
            pat_n
        );
        assert!(
            matches!(&arms[0].body.kind, ExprKind::Call { callee, args } if matches!(&callee.kind, ExprKind::Ident(c) if c == pat_n) && matches!(&args[0].value.kind, ExprKind::Ident(a) if a == "n")),
            "R7 P0-2: callable pattern `n(x)` MUST become `{}(n)`, got: {:?}",
            pat_n,
            arms[0].body.kind
        );

        // 7. Round-8 P0-2: Non-callable local `let n = 0; n(x) + n` and generic free call
        //    `let n = g; n[Int](x)` MUST NOT rewrite the free function callee `n`!
        let p_free_same = taut_syntax::parse(
            "fn f(x Int) Int { let n = 0\n n(x) + n }",
        )
        .unwrap();
        let Item::Fn(ffree) = &p_free_same.items[0] else { unreachable!() };
        let free_blk = substitute_block_idents(&ffree.body, &map);
        let Stmt::Let { name: free_loc_n, .. } = &free_blk.stmts[0] else { unreachable!() };
        assert!(
            free_loc_n != "n" && free_loc_n.starts_with("__alpha_n_"),
            "R8 P0-2: non-callable `let n = 0` MUST still alpha-rename its binder, got: {}",
            free_loc_n
        );
        let ExprKind::Binary { left: f_lhs, right: f_rhs, .. } = &free_blk.tail.as_deref().unwrap().kind else {
            unreachable!()
        };
        assert!(
            matches!(&f_lhs.kind, ExprKind::Call { callee, args } if matches!(&callee.kind, ExprKind::Ident(c) if c == "n") && matches!(&args[0].value.kind, ExprKind::Ident(a) if a == "n")),
            "R8 P0-2: same-name free function call `n(x)` after non-callable `let n = 0` MUST stay `n(n)`, got: {:?}",
            f_lhs.kind
        );
        assert!(
            matches!(&f_rhs.kind, ExprKind::Ident(v) if v == free_loc_n),
            "R8 P0-2: value use of `n` after `let n = 0` MUST still rename to `{}`, got: {:?}",
            free_loc_n,
            f_rhs.kind
        );

        let p_gen = taut_syntax::parse(
            "fn f(x Int, g fn(Int) Int) Int { let n = g\n n[Int](x) }",
        )
        .unwrap();
        let Item::Fn(fgen) = &p_gen.items[0] else { unreachable!() };
        let gen_blk = substitute_block_idents(&fgen.body, &map);
        let ExprKind::Call { callee: gen_callee, args: gen_args } = &gen_blk.tail.as_deref().unwrap().kind else {
            unreachable!()
        };
        assert!(
            matches!(&gen_callee.kind, ExprKind::GenericInst { expr, .. } if matches!(&expr.kind, ExprKind::Ident(c) if c == "n")),
            "R8 P0-2: generic free call `n[Int](x)` MUST NEVER rename callee `n`, got: {:?}",
            gen_callee.kind
        );
        assert!(
            matches!(&gen_args[0].value.kind, ExprKind::Ident(a) if a == "n"),
            "R8 P0-2: generic call arg `x` MUST substitute to `n`, got: {:?}",
            gen_args[0].value.kind
        );

        // 8. Round-9 P0-3: Tuple-pattern callable binder `match (g, 0) { (n, _) => n(x) }` MUST
        //    keep `n` callable (`__alpha_n_0(n)`), AND `let n = 0usize; n(x) + n` MUST keep free `n(n)`!
        let p_tup = taut_syntax::parse(
            "fn f(x Int, g fn(Int) Int) Int { match (g, 0) { (n, _) => n(x) } }",
        )
        .unwrap();
        let Item::Fn(ftup) = &p_tup.items[0] else { unreachable!() };
        let tup_blk = substitute_block_idents(&ftup.body, &map);
        let ExprKind::Match { arms: tarms, .. } = &tup_blk.tail.as_deref().unwrap().kind else {
            unreachable!()
        };
        let Pattern::Tuple(tpats, _) = &tarms[0].patterns[0] else { unreachable!() };
        let Pattern::Ident(tup_n, _) = &tpats[0] else { unreachable!() };
        assert!(
            tup_n != "n" && tup_n.starts_with("__alpha_n_"),
            "R9 P0-3: tuple pattern binder `n` MUST alpha-rename, got: {}",
            tup_n
        );
        assert!(
            matches!(&tarms[0].body.kind, ExprKind::Call { callee, args }
                if matches!(&callee.kind, ExprKind::Ident(c) if c == tup_n)
                && matches!(&args[0].value.kind, ExprKind::Ident(a) if a == "n")),
            "R9 P0-3: callable tuple pattern binder `n(x)` MUST become `{}(n)`, got: {:?}",
            tup_n,
            tarms[0].body.kind
        );
        let p_usz = taut_syntax::parse("fn f(x Int) Int { let n = 0usize\n n(x) }").unwrap();
        let Item::Fn(fusz) = &p_usz.items[0] else { unreachable!() };
        let usz_blk = substitute_block_idents(&fusz.body, &map);
        assert!(
            matches!(&usz_blk.tail.as_deref().unwrap().kind, ExprKind::Call { callee, args }
                if matches!(&callee.kind, ExprKind::Ident(c) if c == "n")
                && matches!(&args[0].value.kind, ExprKind::Ident(a) if a == "n")),
            "R9 P0-3: `let n = 0usize; n(x)` MUST preserve free callee `n(n)`, got: {:?}",
            usz_blk.tail
        );
    }
}

