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
            Stmt::Mutate { target, body, .. } | Stmt::Phase { target, body, .. } => {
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
            Stmt::Mutate { target, body, .. } | Stmt::Phase { target, body, .. } => {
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
            | Stmt::Mutate { body, .. }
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
            | Stmt::Mutate { body, .. }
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

