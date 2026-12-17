//! Target-aware `T.type.{size, align, name, offset_of(field)}` pre-evaluation
//! for standalone MIR lowering (e.g., `@verify.model_check` in `taut-prove`).

use std::collections::BTreeMap;
use taut_syntax::ast::*;
use taut_syntax::comptime::expr_as_type_expr;
use taut_syntax::layout::LayoutEngine;
use taut_syntax::{ComptimeTypePropVal, NodeId};

fn unwrap_dot_type_operand(expr: &Expr) -> Option<&Expr> {
    if let ExprKind::Field { target, field } = &expr.kind
        && field == "type"
    {
        return Some(target);
    }
    None
}

fn resolve_type_prop_operand(
    operand: &Expr,
    var_types: &BTreeMap<String, TypeExpr>,
    const_types: &BTreeMap<String, TypeExpr>,
    record_fields: &BTreeMap<String, BTreeMap<String, TypeExpr>>,
    layout: &LayoutEngine,
) -> Option<TypeExpr> {
    if let ExprKind::Ident(name) = &operand.kind {
        if let Some(vt) = var_types.get(name) {
            return Some(vt.clone());
        }
        if let Some(ct) = const_types.get(name) {
            return Some(ct.clone());
        }
    }
    if let ExprKind::Field { target, field } = &operand.kind
        && let Some(recv_ty) =
            resolve_type_prop_operand(target, var_types, const_types, record_fields, layout)
    {
        let resolved_recv = layout.resolve_alias(&recv_ty);
        if let TypeExpr::Named { name: rname, .. } = &resolved_recv {
            let short = rname.rsplit('.').next().unwrap_or(rname.as_str());
            if let Some(fmap) = record_fields
                .get(rname)
                .or_else(|| record_fields.get(short))
                && let Some(fty) = fmap.get(field)
            {
                return Some(fty.clone());
            }
        }
    }
    expr_as_type_expr(operand)
}

#[allow(clippy::too_many_arguments)]
fn collect_props_expr(
    expr: &Expr,
    layout: &LayoutEngine,
    var_types: &BTreeMap<String, TypeExpr>,
    const_types: &BTreeMap<String, TypeExpr>,
    record_fields: &BTreeMap<String, BTreeMap<String, TypeExpr>>,
    out: &mut BTreeMap<NodeId, ComptimeTypePropVal>,
) {
    match &expr.kind {
        ExprKind::Field { target, field } => {
            if let Some(operand) = unwrap_dot_type_operand(target)
                && expr.id.is_valid()
                && let Some(ty) =
                    resolve_type_prop_operand(operand, var_types, const_types, record_fields, layout)
            {
                match field.as_str() {
                    "size" | "size_bytes" => {
                        let sz = layout.size_and_align(&ty).0 as i64;
                        out.insert(expr.id, ComptimeTypePropVal::Int(sz));
                        return;
                    }
                    "align" | "align_bytes" => {
                        let al = layout.size_and_align(&ty).1 as i64;
                        out.insert(expr.id, ComptimeTypePropVal::Int(al));
                        return;
                    }
                    "name" => {
                        out.insert(expr.id, ComptimeTypePropVal::Text(ty.display_name()));
                        return;
                    }
                    _ => {}
                }
            }
            collect_props_expr(target, layout, var_types, const_types, record_fields, out);
        }
        ExprKind::Call { callee, args } => {
            if let ExprKind::Field { target, field } = &callee.kind
                && field == "offset_of"
                && args.len() == 1
                && let Some(operand) = unwrap_dot_type_operand(target)
                && expr.id.is_valid()
                && let Some(ty) =
                    resolve_type_prop_operand(operand, var_types, const_types, record_fields, layout)
            {
                let fname = match &args[0].value.kind {
                    ExprKind::Ident(s) | ExprKind::Str(s) => Some(s.as_str()),
                    _ => None,
                };
                if let Some(fname) = fname {
                    let resolved = layout.resolve_alias(&ty);
                    if let TypeExpr::Named { name, .. } = &resolved {
                        let short = name.rsplit('.').next().unwrap_or(name.as_str());
                        if let Some(off) = layout
                            .offset_of(name, fname)
                            .or_else(|| layout.offset_of(short, fname))
                        {
                            out.insert(expr.id, ComptimeTypePropVal::Int(off as i64));
                            return;
                        }
                    }
                }
            }
            collect_props_expr(callee, layout, var_types, const_types, record_fields, out);
            for a in args {
                collect_props_expr(&a.value, layout, var_types, const_types, record_fields, out);
            }
        }
        ExprKind::Binary { left, right, .. }
        | ExprKind::Range {
            start: left,
            end: right,
        }
        | ExprKind::Index {
            target: left,
            index: right,
        } => {
            collect_props_expr(left, layout, var_types, const_types, record_fields, out);
            collect_props_expr(right, layout, var_types, const_types, record_fields, out);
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
            collect_props_expr(i, layout, var_types, const_types, record_fields, out);
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            collect_props_expr(cond, layout, var_types, const_types, record_fields, out);
            collect_props_block(then_block, layout, var_types, const_types, record_fields, out);
            if let Some(eb) = else_branch {
                collect_props_expr(eb, layout, var_types, const_types, record_fields, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_props_expr(scrutinee, layout, var_types, const_types, record_fields, out);
            for a in arms {
                if let Some(g) = &a.guard {
                    collect_props_expr(g, layout, var_types, const_types, record_fields, out);
                }
                collect_props_expr(&a.body, layout, var_types, const_types, record_fields, out);
            }
        }
        ExprKind::Block(b)
        | ExprKind::Unsafe(b)
        | ExprKind::Wrapping(b)
        | ExprKind::Comptime(b) => {
            collect_props_block(b, layout, var_types, const_types, record_fields, out);
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => {
            for e in es {
                collect_props_expr(e, layout, var_types, const_types, record_fields, out);
            }
        }
        ExprKind::ArrayRepeat { value, .. } => {
            collect_props_expr(value, layout, var_types, const_types, record_fields, out);
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                collect_props_expr(v, layout, var_types, const_types, record_fields, out);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            collect_props_expr(base, layout, var_types, const_types, record_fields, out);
            for (_, v) in fields {
                collect_props_expr(v, layout, var_types, const_types, record_fields, out);
            }
        }
        ExprKind::Lambda { body, .. } => {
            collect_props_expr(body, layout, var_types, const_types, record_fields, out);
        }
        ExprKind::Quantifier { lo, hi, body, .. } => {
            collect_props_expr(lo, layout, var_types, const_types, record_fields, out);
            collect_props_expr(hi, layout, var_types, const_types, record_fields, out);
            collect_props_expr(body, layout, var_types, const_types, record_fields, out);
        }
        _ => {}
    }
}

fn collect_props_block(
    blk: &Block,
    layout: &LayoutEngine,
    outer_var_types: &BTreeMap<String, TypeExpr>,
    const_types: &BTreeMap<String, TypeExpr>,
    record_fields: &BTreeMap<String, BTreeMap<String, TypeExpr>>,
    out: &mut BTreeMap<NodeId, ComptimeTypePropVal>,
) {
    let mut var_types = outer_var_types.clone();
    for st in &blk.stmts {
        match st {
            Stmt::Let { name, ty, value, .. } => {
                collect_props_expr(value, layout, &var_types, const_types, record_fields, out);
                if let Some(t) = ty {
                    var_types.insert(name.clone(), t.clone());
                }
            }
            Stmt::LetTuple { value, .. } | Stmt::LetRecord { value, .. } => {
                collect_props_expr(value, layout, &var_types, const_types, record_fields, out);
            }
            Stmt::Assign { target, value, .. } => {
                collect_props_expr(target, layout, &var_types, const_types, record_fields, out);
                collect_props_expr(value, layout, &var_types, const_types, record_fields, out);
            }
            Stmt::Return { value: Some(v), .. } | Stmt::Expr { expr: v, .. } => {
                collect_props_expr(v, layout, &var_types, const_types, record_fields, out);
            }
            Stmt::Assert { cond, .. } => {
                collect_props_expr(cond, layout, &var_types, const_types, record_fields, out);
            }
            Stmt::While {
                cond,
                invariants,
                decreases,
                body,
                ..
            } => {
                collect_props_expr(cond, layout, &var_types, const_types, record_fields, out);
                for inv in invariants {
                    collect_props_expr(inv, layout, &var_types, const_types, record_fields, out);
                }
                if let Some(dec) = decreases {
                    collect_props_expr(dec, layout, &var_types, const_types, record_fields, out);
                }
                collect_props_block(body, layout, &var_types, const_types, record_fields, out);
            }
            Stmt::For { iter, body, .. } => {
                collect_props_expr(iter, layout, &var_types, const_types, record_fields, out);
                collect_props_block(body, layout, &var_types, const_types, record_fields, out);
            }
            Stmt::Phase { body, .. } | Stmt::Defer { body, .. } | Stmt::Ghost { body, .. } => {
                collect_props_block(body, layout, &var_types, const_types, record_fields, out);
            }
            _ => {}
        }
    }
    if let Some(tail) = &blk.tail {
        collect_props_expr(tail, layout, &var_types, const_types, record_fields, out);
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

    let mut out = BTreeMap::new();
    let collect_fn = |f: &FnDecl,
                      self_ty: Option<&TypeExpr>,
                      out: &mut BTreeMap<NodeId, ComptimeTypePropVal>| {
        let mut var_types = BTreeMap::new();
        for p in &f.params {
            let eff_ty = if p.name == "self"
                && let Some(st) = self_ty
            {
                st.clone()
            } else {
                p.effective_type()
            };
            var_types.insert(p.name.clone(), eff_ty);
        }
        for req in &f.requires {
            collect_props_expr(req, layout, &var_types, &const_types, &record_fields, out);
        }
        for ens in &f.ensures {
            collect_props_expr(ens, layout, &var_types, &const_types, &record_fields, out);
        }
        for dec in &f.decreases {
            collect_props_expr(dec, layout, &var_types, &const_types, &record_fields, out);
        }
        collect_props_block(&f.body, layout, &var_types, &const_types, &record_fields, out);
    };

    for item in &program.items {
        match item {
            Item::Fn(f) => collect_fn(f, None, &mut out),
            Item::Impl(imp) => {
                for m in &imp.methods {
                    collect_fn(m, Some(&imp.target_ty), &mut out);
                }
            }
            Item::Const(c) => {
                collect_props_expr(
                    &c.value,
                    layout,
                    &BTreeMap::new(),
                    &const_types,
                    &record_fields,
                    &mut out,
                );
            }
            Item::Record(r) => {
                let mut var_types = BTreeMap::new();
                for f in &r.fields {
                    var_types.insert(f.name.clone(), f.ty.clone());
                    if let Some(def) = &f.default {
                        collect_props_expr(
                            def,
                            layout,
                            &BTreeMap::new(),
                            &const_types,
                            &record_fields,
                            &mut out,
                        );
                    }
                }
                for w in &r.where_clauses {
                    collect_props_expr(w, layout, &var_types, &const_types, &record_fields, &mut out);
                }
            }
            _ => {}
        }
    }
    out
}
