//! Target-aware `T.type.{size, align, name, offset_of(field)}` pre-evaluation
//! for standalone MIR lowering (e.g., `@verify.model_check` in `taut-prove`).

use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::ast::*;
use taut_syntax::comptime::expr_as_type_expr;
use taut_syntax::layout::LayoutEngine;
use taut_syntax::{ComptimeTypePropVal, NodeId};

type VarTypeScope = BTreeMap<String, Option<TypeExpr>>;

struct PropEvalCtx<'a> {
    layout: &'a LayoutEngine,
    const_types: &'a BTreeMap<String, TypeExpr>,
    record_fields: &'a BTreeMap<String, BTreeMap<String, TypeExpr>>,
    type_params: &'a BTreeSet<String>,
}

fn unwrap_dot_type_operand(expr: &Expr) -> Option<&Expr> {
    if let ExprKind::Field { target, field } = &expr.kind
        && field == "type"
    {
        return Some(target);
    }
    None
}

fn type_mentions_type_param(ty: &TypeExpr, type_params: &BTreeSet<String>) -> bool {
    if type_params.is_empty() {
        return false;
    }
    match ty {
        TypeExpr::Named { name, args, .. } => {
            (args.is_empty() && type_params.contains(name))
                || args.iter().any(|a| type_mentions_type_param(a, type_params))
        }
        TypeExpr::Tuple(elems, _) => elems.iter().any(|e| type_mentions_type_param(e, type_params)),
        TypeExpr::Array { elem, .. } => type_mentions_type_param(elem, type_params),
        TypeExpr::Fn { params, ret, .. } => {
            params.iter().any(|p| type_mentions_type_param(p, type_params))
                || ret.as_deref().is_some_and(|r| type_mentions_type_param(r, type_params))
        }
        TypeExpr::Dyn { args, .. } => args.iter().any(|a| type_mentions_type_param(a, type_params)),
    }
}

fn has_unresolved_type_param(ty: &TypeExpr, ctx: &PropEvalCtx<'_>) -> bool {
    if ctx.type_params.is_empty() {
        return false;
    }
    type_mentions_type_param(ty, ctx.type_params)
        || type_mentions_type_param(&ctx.layout.resolve_alias(ty), ctx.type_params)
}

fn collect_pattern_bindings(pat: &Pattern, out: &mut Vec<String>) {
    match pat {
        Pattern::Ident(name, _) if name != "_" => out.push(name.clone()),
        Pattern::Variant { binding: Some(b), .. } if b != "_" => out.push(b.clone()),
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
        Pattern::Bind { name, pat, .. } => {
            if name != "_" {
                out.push(name.clone());
            }
            collect_pattern_bindings(pat, out);
        }
        _ => {}
    }
}

fn resolve_type_prop_operand(
    operand: &Expr,
    var_types: &VarTypeScope,
    ctx: &PropEvalCtx<'_>,
) -> Option<TypeExpr> {
    if let ExprKind::Ident(name) = &operand.kind {
        // `Some(None)` denotes a local binding that shadowed an outer typed binding/const
        // with an untyped binding — fail closed instead of inheriting outer type.
        if let Some(vt_opt) = var_types.get(name) {
            return vt_opt.clone();
        }
        if let Some(ct) = ctx.const_types.get(name) {
            return Some(ct.clone());
        }
    }
    if let ExprKind::Field { target, field } = &operand.kind
        && let Some(recv_ty) = resolve_type_prop_operand(target, var_types, ctx)
    {
        let resolved_recv = ctx.layout.resolve_alias(&recv_ty);
        if let TypeExpr::Named { name: rname, .. } = &resolved_recv {
            let short = rname.rsplit('.').next().unwrap_or(rname.as_str());
            if let Some(fmap) = ctx
                .record_fields
                .get(rname)
                .or_else(|| ctx.record_fields.get(short))
                && let Some(fty) = fmap.get(field)
            {
                return Some(fty.clone());
            }
        }
    }
    expr_as_type_expr(operand)
}

fn collect_props_expr(
    expr: &Expr,
    var_types: &VarTypeScope,
    ctx: &PropEvalCtx<'_>,
    out: &mut BTreeMap<NodeId, ComptimeTypePropVal>,
) {
    match &expr.kind {
        ExprKind::Field { target, field } => {
            if let Some(operand) = unwrap_dot_type_operand(target)
                && expr.id.is_valid()
                && let Some(ty) = resolve_type_prop_operand(operand, var_types, ctx)
                && !has_unresolved_type_param(&ty, ctx)
            {
                match field.as_str() {
                    "size" | "size_bytes" => {
                        out.insert(
                            expr.id,
                            ComptimeTypePropVal::Int(ctx.layout.size_and_align(&ty).0 as i64),
                        );
                        return;
                    }
                    "align" | "align_bytes" => {
                        out.insert(
                            expr.id,
                            ComptimeTypePropVal::Int(ctx.layout.size_and_align(&ty).1 as i64),
                        );
                        return;
                    }
                    "name" => {
                        out.insert(expr.id, ComptimeTypePropVal::Text(ty.display_name()));
                        return;
                    }
                    _ => {}
                }
            }
            collect_props_expr(target, var_types, ctx, out);
        }
        ExprKind::Call { callee, args } => {
            if let ExprKind::Field { target, field } = &callee.kind
                && field == "offset_of"
                && args.len() == 1
                && let Some(operand) = unwrap_dot_type_operand(target)
                && expr.id.is_valid()
                && let Some(ty) = resolve_type_prop_operand(operand, var_types, ctx)
                && !has_unresolved_type_param(&ty, ctx)
            {
                let fname = match &args[0].value.kind {
                    ExprKind::Ident(s) | ExprKind::Str(s) => Some(s.as_str()),
                    _ => None,
                };
                if let Some(fname) = fname {
                    let resolved = ctx.layout.resolve_alias(&ty);
                    if let TypeExpr::Named { name, .. } = &resolved {
                        let short = name.rsplit('.').next().unwrap_or(name.as_str());
                        if let Some(off) = ctx
                            .layout
                            .offset_of(name, fname)
                            .or_else(|| ctx.layout.offset_of(short, fname))
                        {
                            out.insert(expr.id, ComptimeTypePropVal::Int(off as i64));
                            return;
                        }
                    }
                }
            }
            collect_props_expr(callee, var_types, ctx, out);
            for a in args {
                collect_props_expr(&a.value, var_types, ctx, out);
            }
        }
        ExprKind::Binary { left, right, .. }
        | ExprKind::Range { start: left, end: right }
        | ExprKind::Index { target: left, index: right } => {
            collect_props_expr(left, var_types, ctx, out);
            collect_props_expr(right, var_types, ctx, out);
        }
        ExprKind::Unary { expr: i, .. }
        | ExprKind::Try(i)
        | ExprKind::Await(i)
        | ExprKind::Cast { expr: i, .. }
        | ExprKind::TryCast { expr: i, .. }
        | ExprKind::TupleIndex { target: i, .. }
        | ExprKind::GenericInst { expr: i, .. }
        | ExprKind::Old(i)
        | ExprKind::MatchPred { scrutinee: i, .. } => {
            collect_props_expr(i, var_types, ctx, out);
        }
        ExprKind::If { cond, then_block, else_branch } => {
            collect_props_expr(cond, var_types, ctx, out);
            collect_props_block(then_block, var_types, ctx, out);
            if let Some(eb) = else_branch {
                collect_props_expr(eb, var_types, ctx, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_props_expr(scrutinee, var_types, ctx, out);
            for a in arms {
                let mut arm_vars = var_types.clone();
                let mut bound = Vec::new();
                for pat in &a.patterns {
                    collect_pattern_bindings(pat, &mut bound);
                }
                for b in bound {
                    arm_vars.insert(b, None);
                }
                if let Some(g) = &a.guard {
                    collect_props_expr(g, &arm_vars, ctx, out);
                }
                collect_props_expr(&a.body, &arm_vars, ctx, out);
            }
        }
        ExprKind::Block(b)
        | ExprKind::Unsafe(b)
        | ExprKind::Wrapping(b)
        | ExprKind::Comptime(b) => {
            collect_props_block(b, var_types, ctx, out);
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => {
            for e in es {
                collect_props_expr(e, var_types, ctx, out);
            }
        }
        ExprKind::ArrayRepeat { value, .. } => collect_props_expr(value, var_types, ctx, out),
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                collect_props_expr(v, var_types, ctx, out);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            collect_props_expr(base, var_types, ctx, out);
            for (_, v) in fields {
                collect_props_expr(v, var_types, ctx, out);
            }
        }
        ExprKind::Lambda { params, body, .. } => {
            let mut lam_vars = var_types.clone();
            for p in params {
                if p.name != "_" {
                    lam_vars.insert(p.name.clone(), p.ty.clone());
                }
            }
            collect_props_expr(body, &lam_vars, ctx, out);
        }
        ExprKind::Quantifier { var, lo, hi, body, .. } => {
            collect_props_expr(lo, var_types, ctx, out);
            collect_props_expr(hi, var_types, ctx, out);
            let mut q_vars = var_types.clone();
            q_vars.insert(var.clone(), None);
            collect_props_expr(body, &q_vars, ctx, out);
        }
        _ => {}
    }
}

fn collect_props_block(
    blk: &Block,
    outer_var_types: &VarTypeScope,
    ctx: &PropEvalCtx<'_>,
    out: &mut BTreeMap<NodeId, ComptimeTypePropVal>,
) {
    let mut var_types = outer_var_types.clone();
    for st in &blk.stmts {
        match st {
            Stmt::Let { name, ty, value, .. } => {
                collect_props_expr(value, &var_types, ctx, out);
                if name != "_" {
                    // Always overwrite (with `None` if untyped) so shadowed locals never
                    // inherit an outer binding's or constant's type.
                    var_types.insert(name.clone(), ty.clone());
                }
            }
            Stmt::LetTuple { names, ty, value, .. } => {
                collect_props_expr(value, &var_types, ctx, out);
                let elem_tys = match ty {
                    Some(TypeExpr::Tuple(ts, _)) if ts.len() == names.len() => Some(ts.as_slice()),
                    _ => None,
                };
                for (i, n) in names.iter().enumerate() {
                    if n != "_" {
                        var_types.insert(n.clone(), elem_tys.map(|ts| ts[i].clone()));
                    }
                }
            }
            Stmt::LetRecord { fields, value, .. } => {
                collect_props_expr(value, &var_types, ctx, out);
                for (_, bind_name, _) in fields {
                    if bind_name != "_" {
                        var_types.insert(bind_name.clone(), None);
                    }
                }
            }
            Stmt::Assign { target, value, .. } => {
                collect_props_expr(target, &var_types, ctx, out);
                collect_props_expr(value, &var_types, ctx, out);
            }
            Stmt::Return { value: Some(v), .. } | Stmt::Expr { expr: v, .. } => {
                collect_props_expr(v, &var_types, ctx, out);
            }
            Stmt::Assert { cond, .. } => collect_props_expr(cond, &var_types, ctx, out),
            Stmt::While { cond, invariants, decreases, body, .. } => {
                collect_props_expr(cond, &var_types, ctx, out);
                for inv in invariants {
                    collect_props_expr(inv, &var_types, ctx, out);
                }
                if let Some(dec) = decreases {
                    collect_props_expr(dec, &var_types, ctx, out);
                }
                collect_props_block(body, &var_types, ctx, out);
            }
            Stmt::For { binding, iter, step, invariants, decreases, body, .. } => {
                collect_props_expr(iter, &var_types, ctx, out);
                if let Some(s) = step {
                    collect_props_expr(s, &var_types, ctx, out);
                }
                let mut loop_vars = var_types.clone();
                match binding {
                    ForBinding::Ident(n) if n != "_" => {
                        loop_vars.insert(n.clone(), None);
                    }
                    ForBinding::Tuple(ns) => {
                        for n in ns {
                            if n != "_" {
                                loop_vars.insert(n.clone(), None);
                            }
                        }
                    }
                    _ => {}
                }
                for inv in invariants {
                    collect_props_expr(inv, &loop_vars, ctx, out);
                }
                if let Some(dec) = decreases {
                    collect_props_expr(dec, &loop_vars, ctx, out);
                }
                collect_props_block(body, &loop_vars, ctx, out);
            }
            Stmt::Phase { body, .. } | Stmt::Defer { body, .. } | Stmt::Ghost { body, .. } => {
                collect_props_block(body, &var_types, ctx, out);
            }
            _ => {}
        }
    }
    if let Some(tail) = &blk.tail {
        collect_props_expr(tail, &var_types, ctx, out);
    }
}

/// Evaluates target-aware `T.type.{size, align, name, offset_of(field)}` expressions across
/// `program` so standalone MIR lowering (e.g. `@verify.model_check` in `taut-prove`) receives
/// the exact same compile-time layout constants as `taut-verify` and codegen.
pub fn collect_comptime_type_props(program: &Program) -> BTreeMap<NodeId, ComptimeTypePropVal> {
    let layout = LayoutEngine::from_program(program);
    collect_comptime_type_props_with_layout(program, &layout)
}

/// Same as [`collect_comptime_type_props`] with an explicit [`LayoutEngine`].
pub fn collect_comptime_type_props_with_layout(
    program: &Program,
    layout: &LayoutEngine,
) -> BTreeMap<NodeId, ComptimeTypePropVal> {
    let mut const_types: BTreeMap<String, TypeExpr> = BTreeMap::new();
    let mut record_fields: BTreeMap<String, BTreeMap<String, TypeExpr>> = BTreeMap::new();
    for item in &program.items {
        match item {
            Item::Const(c) => {
                const_types.insert(c.name.clone(), c.ty.clone());
            }
            Item::Record(r) => {
                let mut flds = BTreeMap::new();
                for f in &r.fields {
                    flds.insert(f.name.clone(), f.ty.clone());
                }
                let short = r.name.rsplit('.').next().unwrap_or(r.name.as_str());
                record_fields.insert(r.name.clone(), flds.clone());
                if short != r.name {
                    record_fields.entry(short.to_string()).or_insert(flds);
                }
            }
            _ => {}
        }
    }

    let empty_vars = VarTypeScope::new();
    let empty_tparams = BTreeSet::new();
    let mut out = BTreeMap::new();
    let collect_fn = |f: &FnDecl,
                      self_ty: Option<&TypeExpr>,
                      outer_type_params: &[String],
                      out: &mut BTreeMap<NodeId, ComptimeTypePropVal>| {
        let mut type_params: BTreeSet<String> = outer_type_params.iter().cloned().collect();
        for tp in &f.type_params {
            type_params.insert(tp.clone());
        }
        let ctx = PropEvalCtx {
            layout,
            const_types: &const_types,
            record_fields: &record_fields,
            type_params: &type_params,
        };
        let mut var_types = VarTypeScope::new();
        for p in &f.params {
            let eff_ty = if p.name == "self"
                && let Some(st) = self_ty
            {
                st.clone()
            } else {
                p.effective_type()
            };
            var_types.insert(p.name.clone(), Some(eff_ty));
        }
        for req in &f.requires {
            collect_props_expr(req, &var_types, &ctx, out);
        }
        for ens in &f.ensures {
            collect_props_expr(ens, &var_types, &ctx, out);
        }
        for dec in &f.decreases {
            collect_props_expr(dec, &var_types, &ctx, out);
        }
        collect_props_block(&f.body, &var_types, &ctx, out);
    };

    for item in &program.items {
        match item {
            Item::Fn(f) => collect_fn(f, None, &[], &mut out),
            Item::Impl(imp) => {
                for m in &imp.methods {
                    collect_fn(m, Some(&imp.target_ty), &imp.type_params, &mut out);
                }
            }
            Item::Const(c) => {
                let ctx = PropEvalCtx {
                    layout,
                    const_types: &const_types,
                    record_fields: &record_fields,
                    type_params: &empty_tparams,
                };
                collect_props_expr(&c.value, &empty_vars, &ctx, &mut out);
            }
            Item::Record(r) => {
                let r_tparams: BTreeSet<String> = r.type_params.iter().cloned().collect();
                let ctx = PropEvalCtx {
                    layout,
                    const_types: &const_types,
                    record_fields: &record_fields,
                    type_params: &r_tparams,
                };
                let mut var_types = VarTypeScope::new();
                for f in &r.fields {
                    var_types.insert(f.name.clone(), Some(f.ty.clone()));
                    if let Some(def) = &f.default {
                        collect_props_expr(def, &empty_vars, &ctx, &mut out);
                    }
                }
                for w in &r.where_clauses {
                    collect_props_expr(w, &var_types, &ctx, &mut out);
                }
            }
            _ => {}
        }
    }
    out
}
