//! Call-dependency & type-reference collection for Lean 4 package export.
//!
//! Rejects expressions referencing unmodeled host/stdlib methods or unexported pure callees
//! so generated `TautSpec.lean` files never contain dangling undefined identifiers.

use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

use super::pkg_export::{
    is_supported_lean_builtin_method, resolve_expr_type_name, short_named_type,
    static_type_target_name,
};
use super::{
    disambiguate_fn_key, map_lean_ctor_name, parse_oop_bytes_write_stmt, target_distinct_name,
};

pub(super) struct CallDepCtx<'a> {
    pub(super) known_globals: &'a BTreeSet<String>,
    pub(super) overloaded: &'a BTreeSet<String>,
    pub(super) layout: Option<&'a LayoutEngine>,
    pub(super) local_types: &'a BTreeMap<String, String>,
    pub(super) record_field_types: &'a BTreeMap<(String, String), String>,
    pub(super) repr_tag_fns: &'a BTreeMap<String, String>,
    pub(super) repr_from_tag_fns: &'a BTreeMap<String, String>,
    pub(super) lifted_method_fns: &'a BTreeMap<(String, String), String>,
}

/// Collects direct function call dependencies and rejects expressions using unmodeled host/stdlib
/// methods (e.g. `Float32.from_bits`, `.to_bits`, `.display`, `.to_text`, unmapped intrinsics)
/// so unrelated transitive helper functions never break Lean 4 compilation.
pub(super) fn collect_expr_call_deps(
    expr: &Expr,
    dctx: &CallDepCtx<'_>,
    locals: &BTreeSet<String>,
    deps: &mut BTreeSet<String>,
) -> bool {
    if super::eval_layout_expr(expr, dctx.layout).is_some() {
        return true;
    }
    let known_globals = dctx.known_globals;
    let overloaded = dctx.overloaded;
    match &expr.kind {
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::CStr(_)
        | ExprKind::ByteStr(_) => true,
        ExprKind::Ident(s) => {
            let trimmed = s.strip_prefix('.').unwrap_or(s);
            if locals.contains(s)
                || known_globals.contains(s)
                || known_globals.contains(trimmed)
                || map_lean_ctor_name(trimmed).is_some()
                || matches!(s.as_str(), "result" | "self" | "value")
            {
                true
            } else if s.starts_with('.') {
                false
            } else {
                deps.insert(disambiguate_fn_key(s, 0, overloaded));
                true
            }
        }
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index {
            target: left,
            index: right,
        } => {
            collect_expr_call_deps(left, dctx, locals, deps)
                && collect_expr_call_deps(right, dctx, locals, deps)
        }
        ExprKind::Cast {
            expr: e, ty, mode, ..
        } => {
            if *mode == CastMode::Wrapping {
                let is_fixed_int = matches!(
                    ty,
                    TypeExpr::Named { name, args, .. }
                        if args.is_empty()
                            && matches!(
                                name.rsplit('.').next().unwrap_or(name.as_str()),
                                "UInt8"
                                    | "Byte"
                                    | "UInt16"
                                    | "UInt32"
                                    | "UInt64"
                                    | "Int8"
                                    | "Int16"
                                    | "Int32"
                                    | "Int64"
                                    | "Int"
                            )
                );
                if !is_fixed_int {
                    return false;
                }
            }
            collect_expr_call_deps(e, dctx, locals, deps)
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Old(e)
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::GenericInst { expr: e, .. }
        | ExprKind::TupleIndex { target: e, .. } => collect_expr_call_deps(e, dctx, locals, deps),
        ExprKind::Field { target, field } => {
            if let ExprKind::Ident(tname) = &target.kind
                && matches!(
                    tname.as_str(),
                    "Float" | "Float32" | "Float64" | "Int" | "Bytes" | "Text"
                )
            {
                return false;
            }
            if matches!(
                field.as_str(),
                "from_bits" | "to_bits" | "display" | "to_text" | "parse_int" | "slice" | "byte_at"
            ) {
                return false;
            }
            collect_expr_call_deps(target, dctx, locals, deps)
        }
        ExprKind::Call { callee, args } => {
            if let ExprKind::Field { target, field } = &callee.kind {
                if field == "raw" && args.is_empty() {
                    return collect_expr_call_deps(target, dctx, locals, deps);
                }
                if (field == "from" || field == "new")
                    && args.len() == 1
                    && target_distinct_name(target).is_some_and(|n| {
                        let short = n.rsplit('.').next().unwrap_or(n);
                        known_globals.contains(n) || known_globals.contains(short)
                    })
                {
                    return collect_expr_call_deps(&args[0].value, dctx, locals, deps);
                }
                if field == "from_tag" && args.len() == 1 {
                    if let Some(tname) = static_type_target_name(target) {
                        let short = tname.rsplit('.').next().unwrap_or(tname);
                        if let Some(ft_fn) = dctx
                            .repr_from_tag_fns
                            .get(tname)
                            .or_else(|| dctx.repr_from_tag_fns.get(short))
                        {
                            deps.insert(ft_fn.clone());
                            return collect_expr_call_deps(&args[0].value, dctx, locals, deps);
                        }
                    }
                    return false;
                }
                if field == "empty"
                    && args.is_empty()
                    && static_type_target_name(target) == Some("GhostSeq")
                {
                    return true;
                }
                if field == "from_raw" && args.len() == 1 {
                    let is_bf = static_type_target_name(target).is_some_and(|tn| {
                        let short = tn.rsplit('.').next().unwrap_or(tn);
                        dctx.layout.is_some_and(|l| {
                            l.bitfields.contains_key(tn)
                                || l.bitfields
                                    .keys()
                                    .any(|k| k.rsplit('.').next() == Some(short))
                        })
                    });
                    if is_bf {
                        return collect_expr_call_deps(&args[0].value, dctx, locals, deps);
                    }
                    return false;
                }
                let target_ty = resolve_expr_type_name(
                    target,
                    dctx.local_types,
                    dctx.record_field_types,
                    dctx.repr_tag_fns,
                );
                if field == "tag" && args.is_empty() {
                    if let Some(enum_ty) = target_ty.as_deref() {
                        if let Some(tag_fn) = dctx.repr_tag_fns.get(enum_ty) {
                            deps.insert(tag_fn.clone());
                            return collect_expr_call_deps(target, dctx, locals, deps);
                        }
                        if let Some(lifted) =
                            dctx.lifted_method_fns.get(&(enum_ty.to_string(), "tag".to_string()))
                        {
                            deps.insert(lifted.clone());
                            return collect_expr_call_deps(target, dctx, locals, deps);
                        }
                    }
                    return false;
                }
                if !is_supported_lean_builtin_method(
                    field.as_str(),
                    args.len(),
                    target_ty.as_deref(),
                    dctx.layout,
                ) {
                    if let Some(ty_name) = target_ty.as_deref()
                        && let Some(lifted) =
                            dctx.lifted_method_fns.get(&(ty_name.to_string(), field.clone()))
                    {
                        deps.insert(lifted.clone());
                        return collect_expr_call_deps(target, dctx, locals, deps)
                            && args
                                .iter()
                                .all(|a| collect_expr_call_deps(&a.value, dctx, locals, deps));
                    }
                    return false;
                }
                return collect_expr_call_deps(target, dctx, locals, deps)
                    && args
                        .iter()
                        .all(|a| collect_expr_call_deps(&a.value, dctx, locals, deps));
            }
            if let ExprKind::GenericInst { expr: inner, .. } = &callee.kind
                && let ExprKind::Ident(cname) = &inner.kind
                && matches!(cname.as_str(), "size_of" | "align_of" | "offset_of")
            {
                return true;
            }
            if let ExprKind::Ident(cname) = &callee.kind {
                let trimmed = cname.strip_prefix('.').unwrap_or(cname);
                if !matches!(
                    trimmed,
                    "len"
                        | "bytes_len"
                        | "bytes_read_u16_le"
                        | "bytes_read_u32_le"
                        | "bytes_read_u64_le"
                        | "bytes_write_u16_le"
                        | "bytes_write_u32_le"
                        | "bytes_write_u64_le"
                        | "implies"
                        | "size_of"
                        | "align_of"
                        | "offset_of"
                ) && map_lean_ctor_name(trimmed).is_none()
                    && !known_globals.contains(cname)
                    && !known_globals.contains(trimmed)
                    && !locals.contains(cname)
                {
                    if cname.starts_with('.') {
                        return false;
                    }
                    deps.insert(disambiguate_fn_key(cname, args.len(), overloaded));
                }
            } else if !collect_expr_call_deps(callee, dctx, locals, deps) {
                return false;
            }
            args.iter()
                .all(|a| collect_expr_call_deps(&a.value, dctx, locals, deps))
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            collect_expr_call_deps(cond, dctx, locals, deps)
                && collect_block_call_deps(then_block, dctx, locals, deps)
                && else_branch
                    .as_deref()
                    .is_none_or(|e| collect_expr_call_deps(e, dctx, locals, deps))
        }
        ExprKind::MatchPred { scrutinee, .. } => collect_expr_call_deps(scrutinee, dctx, locals, deps),
        ExprKind::Match { scrutinee, arms } => {
            if !collect_expr_call_deps(scrutinee, dctx, locals, deps) {
                return false;
            }
            for arm in arms {
                let mut arm_locals = locals.clone();
                for pat in &arm.patterns {
                    collect_pattern_bindings(pat, &mut arm_locals);
                }
                if let Some(g) = &arm.guard
                    && !collect_expr_call_deps(g, dctx, &arm_locals, deps)
                {
                    return false;
                }
                if !collect_expr_call_deps(&arm.body, dctx, &arm_locals, deps) {
                    return false;
                }
            }
            true
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
            collect_block_call_deps(b, dctx, locals, deps)
        }
        ExprKind::Quantifier {
            var, lo, hi, body, ..
        } => {
            let mut q_locals = locals.clone();
            q_locals.insert(var.clone());
            collect_expr_call_deps(lo, dctx, locals, deps)
                && collect_expr_call_deps(hi, dctx, locals, deps)
                && collect_expr_call_deps(body, dctx, &q_locals, deps)
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => {
            es.iter().all(|e| collect_expr_call_deps(e, dctx, locals, deps))
        }
        ExprKind::RecordLit { fields, .. } => fields
            .iter()
            .all(|(_, v)| collect_expr_call_deps(v, dctx, locals, deps)),
        ExprKind::RecordUpdate { base, fields, .. } => {
            collect_expr_call_deps(base, dctx, locals, deps)
                && fields
                    .iter()
                    .all(|(_, v)| collect_expr_call_deps(v, dctx, locals, deps))
        }
        _ => false,
    }
}

pub(super) fn collect_pattern_bindings(pat: &Pattern, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::Ident(s, _) => {
            if map_lean_ctor_name(s).is_none()
                && s.chars().next().is_some_and(|c| c.is_ascii_lowercase())
            {
                out.insert(s.clone());
            }
        }
        Pattern::Variant { binding: Some(b), .. } if b != "_" => {
            out.insert(b.clone());
        }
        Pattern::VariantMulti { patterns, .. } | Pattern::Tuple(patterns, _) => {
            for p in patterns {
                collect_pattern_bindings(p, out);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_pattern_bindings(p, out);
            }
        }
        _ => {}
    }
}

pub(super) fn collect_block_call_deps(
    blk: &Block,
    dctx: &CallDepCtx<'_>,
    locals: &BTreeSet<String>,
    deps: &mut BTreeSet<String>,
) -> bool {
    let mut cur_locals = locals.clone();
    let mut cur_types = dctx.local_types.clone();
    for st in &blk.stmts {
        let step_ctx = CallDepCtx {
            local_types: &cur_types,
            ..*dctx
        };
        match st {
            Stmt::Let { name, ty, value, .. } => {
                if !collect_expr_call_deps(value, &step_ctx, &cur_locals, deps) {
                    return false;
                }
                cur_locals.insert(name.clone());
                let resolved = ty.as_ref().and_then(short_named_type).or_else(|| {
                    resolve_expr_type_name(
                        value,
                        &cur_types,
                        dctx.record_field_types,
                        dctx.repr_tag_fns,
                    )
                });
                if let Some(t) = resolved {
                    cur_types.insert(name.clone(), t);
                }
            }
            Stmt::LetRecord { fields, value, .. } => {
                if !collect_expr_call_deps(value, &step_ctx, &cur_locals, deps) {
                    return false;
                }
                for (_, bname, _) in fields {
                    if bname != "_" {
                        cur_locals.insert(bname.clone());
                    }
                }
            }
            Stmt::Return { value: Some(v), .. } => {
                if !collect_expr_call_deps(v, &step_ctx, &cur_locals, deps) {
                    return false;
                }
            }
            Stmt::Expr { expr, .. } => {
                if let Some((bname, _, off, val)) = parse_oop_bytes_write_stmt(expr) {
                    if !cur_locals.contains(bname)
                        || !collect_expr_call_deps(off, &step_ctx, &cur_locals, deps)
                        || !collect_expr_call_deps(val, &step_ctx, &cur_locals, deps)
                    {
                        return false;
                    }
                } else {
                    return false;
                }
            }
            Stmt::Ghost { .. } | Stmt::Assert { .. } | Stmt::Return { value: None, .. } => {}
            _ => return false,
        }
    }
    let tail_ctx = CallDepCtx {
        local_types: &cur_types,
        ..*dctx
    };
    blk.tail
        .as_deref()
        .is_none_or(|t| collect_expr_call_deps(t, &tail_ctx, &cur_locals, deps))
}

pub(super) fn collect_type_named_refs(ty: &TypeExpr, out: &mut BTreeSet<String>) {
    match ty {
        TypeExpr::Named { name, args, .. } => {
            let short = name.rsplit('.').next().unwrap_or(name.as_str());
            out.insert(short.to_string());
            for a in args {
                collect_type_named_refs(a, out);
            }
        }
        TypeExpr::Tuple(es, _) => {
            for e in es {
                collect_type_named_refs(e, out);
            }
        }
        TypeExpr::Array { elem, .. } => collect_type_named_refs(elem, out),
        TypeExpr::Fn { params, ret, .. } => {
            for p in params {
                collect_type_named_refs(p, out);
            }
            if let Some(r) = ret {
                collect_type_named_refs(r, out);
            }
        }
        TypeExpr::Dyn { interface, .. } => {
            out.insert(interface.clone());
        }
    }
}

pub(super) fn type_contains_fn_or_dyn(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Fn { .. } | TypeExpr::Dyn { .. } => true,
        TypeExpr::Named { args, .. } => args.iter().any(type_contains_fn_or_dyn),
        TypeExpr::Tuple(es, _) => es.iter().any(type_contains_fn_or_dyn),
        TypeExpr::Array { elem, .. } => type_contains_fn_or_dyn(elem),
    }
}
