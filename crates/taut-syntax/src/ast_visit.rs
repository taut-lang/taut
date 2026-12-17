//! Single canonical exhaustive AST traversal trait (`AstVisitor`) and pattern binder helper.
//!
//! Every `walk_*` routine matches ALL variants of `Item`, `Stmt`, `ExprKind`, `Pattern`, and
//! `TypeExpr` explicitly (zero `_ =>` wildcards) so adding a new AST variant triggers a
//! compile-time error until handled everywhere.

use crate::ast::*;

pub use crate::ast_subst::{
    strip_type_expr_spans, subst_ident_in_expr, subst_ident_with_expr, subst_type_expr,
    type_expr_contains_any_name,
};

/// Exhaustive read-only AST visitor trait.
///
/// Implementors override only the hooks they care about and delegate to `walk_*` to descend.
pub trait AstVisitor {
    fn visit_item(&mut self, item: &Item) {
        walk_item(self, item);
    }
    fn visit_fn_decl(&mut self, f: &FnDecl) {
        walk_fn_decl(self, f);
    }
    fn visit_block(&mut self, block: &Block) {
        walk_block(self, block);
    }
    fn visit_stmt(&mut self, stmt: &Stmt) {
        walk_stmt(self, stmt);
    }
    fn visit_expr(&mut self, expr: &Expr) {
        walk_expr(self, expr);
    }
    fn visit_pattern(&mut self, pat: &Pattern) {
        walk_pattern(self, pat);
    }
    fn visit_type_expr(&mut self, ty: &TypeExpr) {
        walk_type_expr(self, ty);
    }
}

fn walk_attrs<V: AstVisitor + ?Sized>(v: &mut V, attrs: &[Attr]) {
    for a in attrs {
        for arg in &a.args {
            v.visit_expr(&arg.value);
        }
    }
}

fn walk_params<V: AstVisitor + ?Sized>(v: &mut V, params: &[ParamDecl]) {
    for p in params {
        v.visit_type_expr(&p.ty);
        if let Some(pred) = &p.predicate {
            v.visit_expr(pred);
        }
        if let Some(def) = &p.default {
            v.visit_expr(def);
        }
    }
}

fn walk_fields<V: AstVisitor + ?Sized>(v: &mut V, fields: &[FieldDecl]) {
    for f in fields {
        walk_attrs(v, &f.attrs);
        v.visit_type_expr(&f.ty);
        if let Some(pred) = &f.predicate {
            v.visit_expr(pred);
        }
        if let Some(def) = &f.default {
            v.visit_expr(def);
        }
    }
}

pub fn walk_fn_decl<V: AstVisitor + ?Sized>(v: &mut V, f: &FnDecl) {
    walk_attrs(v, &f.attrs);
    for w in f.type_param_where.values() {
        v.visit_expr(w);
    }
    walk_params(v, &f.params);
    if let Some(rt) = &f.ret_ty {
        v.visit_type_expr(rt);
    }
    for r in &f.requires {
        v.visit_expr(r);
    }
    for e in &f.ensures {
        v.visit_expr(e);
    }
    for d in &f.decreases {
        v.visit_expr(d);
    }
    v.visit_block(&f.body);
}

pub fn walk_item<V: AstVisitor + ?Sized>(v: &mut V, item: &Item) {
    match item {
        Item::Import { .. } => {}
        Item::Macro(m) => {
            walk_attrs(v, &m.attrs);
            v.visit_expr(&m.body);
        }
        Item::AttrDecl(a) => {
            walk_attrs(v, &a.attrs);
            walk_params(v, &a.params);
        }
        Item::ComptimeBlock(b) => v.visit_block(b),
        Item::MacroCall { args, .. } => {
            for a in args {
                v.visit_expr(a);
            }
        }
        Item::TypeAlias(t) => {
            walk_attrs(v, &t.attrs);
            for d in t.type_param_defaults.values() {
                v.visit_type_expr(d);
            }
            for w in t.type_param_where.values() {
                v.visit_expr(w);
            }
            v.visit_type_expr(&t.base);
            if let Some(pred) = &t.predicate {
                v.visit_expr(pred);
            }
        }
        Item::Record(r) => {
            walk_attrs(v, &r.attrs);
            for d in r.type_param_defaults.values() {
                v.visit_type_expr(d);
            }
            for w in r.type_param_where.values() {
                v.visit_expr(w);
            }
            walk_fields(v, &r.fields);
            for w in &r.where_clauses {
                v.visit_expr(w);
            }
        }
        Item::Enum(e) => {
            walk_attrs(v, &e.attrs);
            for d in e.type_param_defaults.values() {
                v.visit_type_expr(d);
            }
            for w in e.type_param_where.values() {
                v.visit_expr(w);
            }
            for var in &e.variants {
                walk_fields(v, &var.fields);
                if let Some(pred) = &var.predicate {
                    v.visit_expr(pred);
                }
            }
        }
        Item::Interface(i) => {
            walk_attrs(v, &i.attrs);
            for w in i.type_param_where.values() {
                v.visit_expr(w);
            }
            for st in &i.supertraits {
                v.visit_type_expr(st);
            }
            for m in &i.methods {
                walk_attrs(v, &m.attrs);
                for w in m.type_param_where.values() {
                    v.visit_expr(w);
                }
                walk_params(v, &m.params);
                if let Some(rt) = &m.ret_ty {
                    v.visit_type_expr(rt);
                }
                for r in &m.requires {
                    v.visit_expr(r);
                }
                for e in &m.ensures {
                    v.visit_expr(e);
                }
                if let Some(b) = &m.default_body {
                    v.visit_block(b);
                }
            }
        }
        Item::Impl(imp) => {
            walk_attrs(v, &imp.attrs);
            for w in imp.type_param_where.values() {
                v.visit_expr(w);
            }
            if let Some(iface) = &imp.interface {
                v.visit_type_expr(iface);
            }
            v.visit_type_expr(&imp.target_ty);
            for (_, ty) in &imp.assoc_bindings {
                v.visit_type_expr(ty);
            }
            for m in &imp.methods {
                v.visit_fn_decl(m);
            }
        }
        Item::Fn(f) => v.visit_fn_decl(f),
        Item::ExternFn(ef) => {
            walk_attrs(v, &ef.attrs);
            walk_params(v, &ef.params);
            if let Some(rt) = &ef.ret_ty {
                v.visit_type_expr(rt);
            }
        }
        Item::Bitfield(bf) => {
            walk_attrs(v, &bf.attrs);
            v.visit_type_expr(&bf.backing_ty);
            for f in &bf.fields {
                if let Some(ty) = &f.ty {
                    v.visit_type_expr(ty);
                }
                if let Some(pred) = &f.predicate {
                    v.visit_expr(pred);
                }
                if let Some(def) = &f.default {
                    v.visit_expr(def);
                }
            }
        }
        Item::Union(u) => {
            walk_attrs(v, &u.attrs);
            walk_fields(v, &u.fields);
        }
        Item::Const(c) => {
            walk_attrs(v, &c.attrs);
            v.visit_type_expr(&c.ty);
            v.visit_expr(&c.value);
        }
    }
}

pub fn walk_block<V: AstVisitor + ?Sized>(v: &mut V, block: &Block) {
    for stmt in &block.stmts {
        v.visit_stmt(stmt);
    }
    if let Some(tail) = &block.tail {
        v.visit_expr(tail);
    }
}

pub fn walk_stmt<V: AstVisitor + ?Sized>(v: &mut V, stmt: &Stmt) {
    match stmt {
        Stmt::Let { ty, value, .. } | Stmt::LetTuple { ty, value, .. } => {
            if let Some(t) = ty {
                v.visit_type_expr(t);
            }
            v.visit_expr(value);
        }
        Stmt::LetRecord { ty, value, .. } => {
            v.visit_type_expr(ty);
            v.visit_expr(value);
        }
        Stmt::Assign { target, value, .. } => {
            v.visit_expr(target);
            v.visit_expr(value);
        }
        Stmt::Return { value, .. } => {
            if let Some(e) = value {
                v.visit_expr(e);
            }
        }
        Stmt::Assert { cond, proof, .. } => {
            v.visit_expr(cond);
            if let Some(b) = proof {
                v.visit_block(b);
            }
        }
        Stmt::Phase { body, .. } | Stmt::Defer { body, .. } | Stmt::Ghost { body, .. } => {
            v.visit_block(body);
        }
        Stmt::While {
            cond,
            invariants,
            decreases,
            body,
            ..
        } => {
            v.visit_expr(cond);
            for inv in invariants {
                v.visit_expr(inv);
            }
            if let Some(dec) = decreases {
                v.visit_expr(dec);
            }
            v.visit_block(body);
        }
        Stmt::For {
            iter,
            step,
            invariants,
            decreases,
            body,
            ..
        } => {
            v.visit_expr(iter);
            if let Some(s) = step {
                v.visit_expr(s);
            }
            for inv in invariants {
                v.visit_expr(inv);
            }
            if let Some(dec) = decreases {
                v.visit_expr(dec);
            }
            v.visit_block(body);
        }
        Stmt::Break { value, .. } => {
            if let Some(e) = value {
                v.visit_expr(e);
            }
        }
        Stmt::Continue { .. } => {}
        Stmt::Expr { expr, .. } => v.visit_expr(expr),
    }
}

pub fn walk_expr<V: AstVisitor + ?Sized>(v: &mut V, expr: &Expr) {
    match &expr.kind {
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::CStr(_)
        | ExprKind::ByteStr(_)
        | ExprKind::Ident(_)
        | ExprKind::UnitValue { .. } => {}
        ExprKind::Binary { left, right, .. } => {
            v.visit_expr(left);
            v.visit_expr(right);
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Try(inner)
        | ExprKind::Await(inner)
        | ExprKind::Old(inner)
        | ExprKind::Field { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::ArrayRepeat { value: inner, .. } => v.visit_expr(inner),
        ExprKind::Call { callee, args } => {
            v.visit_expr(callee);
            for a in args {
                v.visit_expr(&a.value);
            }
        }
        ExprKind::GenericInst { expr: inner, type_args } => {
            v.visit_expr(inner);
            for ta in type_args {
                v.visit_type_expr(ta);
            }
        }
        ExprKind::Index { target, index } => {
            v.visit_expr(target);
            v.visit_expr(index);
        }
        ExprKind::Range { start, end } => {
            v.visit_expr(start);
            v.visit_expr(end);
        }
        ExprKind::Lambda { params, ret_ty, body } => {
            for p in params {
                if let Some(t) = &p.ty {
                    v.visit_type_expr(t);
                }
            }
            if let Some(rt) = ret_ty {
                v.visit_type_expr(rt);
            }
            v.visit_expr(body);
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, e) in fields {
                v.visit_expr(e);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            v.visit_expr(base);
            for (_, e) in fields {
                v.visit_expr(e);
            }
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => {
            for e in es {
                v.visit_expr(e);
            }
        }
        ExprKind::Cast { expr: inner, ty, .. } | ExprKind::TryCast { expr: inner, ty } => {
            v.visit_expr(inner);
            v.visit_type_expr(ty);
        }
        ExprKind::Unsafe(b)
        | ExprKind::Wrapping(b)
        | ExprKind::Comptime(b)
        | ExprKind::QuoteExpr(b)
        | ExprKind::Block(b) => v.visit_block(b),
        ExprKind::ComptimeIf { cond, then_block, else_branch }
        | ExprKind::If { cond, then_block, else_branch } => {
            v.visit_expr(cond);
            v.visit_block(then_block);
            if let Some(eb) = else_branch {
                v.visit_expr(eb);
            }
        }
        ExprKind::ComptimeFor { iter, body, .. } => {
            v.visit_expr(iter);
            v.visit_block(body);
        }
        ExprKind::MacroCall { args, .. } => {
            for a in args {
                v.visit_expr(a);
            }
        }
        ExprKind::QuoteItems(items) => {
            for it in items {
                v.visit_item(it);
            }
        }
        ExprKind::QuoteMatchArms(arms) => {
            for arm in arms {
                for p in &arm.patterns {
                    v.visit_pattern(p);
                }
                if let Some(g) = &arm.guard {
                    v.visit_expr(g);
                }
                v.visit_expr(&arm.body);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            v.visit_expr(scrutinee);
            for arm in arms {
                for p in &arm.patterns {
                    v.visit_pattern(p);
                }
                if let Some(g) = &arm.guard {
                    v.visit_expr(g);
                }
                v.visit_expr(&arm.body);
            }
        }
        ExprKind::MatchPred { scrutinee, patterns } => {
            v.visit_expr(scrutinee);
            for p in patterns {
                v.visit_pattern(p);
            }
        }
        ExprKind::Quantifier { var_ty, triggers, lo, hi, body, .. } => {
            if let Some(vt) = var_ty {
                v.visit_type_expr(vt);
            }
            for t in triggers {
                v.visit_expr(t);
            }
            v.visit_expr(lo);
            v.visit_expr(hi);
            v.visit_expr(body);
        }
    }
}

pub fn walk_pattern<V: AstVisitor + ?Sized>(v: &mut V, pat: &Pattern) {
    match pat {
        Pattern::Wildcard(_)
        | Pattern::Int(_, _)
        | Pattern::Bool(_, _)
        | Pattern::Str(_, _)
        | Pattern::Ident(_, _)
        | Pattern::Variant { .. }
        | Pattern::Range { .. }
        | Pattern::ConstRange { .. } => {}
        Pattern::VariantMulti { patterns, .. } | Pattern::Tuple(patterns, _) => {
            for p in patterns {
                v.visit_pattern(p);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                v.visit_pattern(p);
            }
        }
        Pattern::Bind { pat: inner, .. } => v.visit_pattern(inner),
    }
}

pub fn walk_type_expr<V: AstVisitor + ?Sized>(v: &mut V, ty: &TypeExpr) {
    match ty {
        TypeExpr::Named { args, .. } | TypeExpr::Dyn { args, .. } => {
            for a in args {
                v.visit_type_expr(a);
            }
        }
        TypeExpr::Tuple(elems, _) => {
            for e in elems {
                v.visit_type_expr(e);
            }
        }
        TypeExpr::Fn { params, ret, contract, .. } => {
            for p in params {
                v.visit_type_expr(p);
            }
            if let Some(r) = ret {
                v.visit_type_expr(r);
            }
            if let Some(c) = contract {
                for r in &c.requires {
                    v.visit_expr(r);
                }
                for e in &c.ensures {
                    v.visit_expr(e);
                }
            }
        }
        TypeExpr::Array { elem, .. } => v.visit_type_expr(elem),
    }
}

/// Collects every non-wildcard (`"_"`) identifier bound by `pat` in left-to-right order.
pub fn collect_pattern_bound_vars(pat: &Pattern, out: &mut Vec<String>) {
    match pat {
        Pattern::Wildcard(_)
        | Pattern::Int(_, _)
        | Pattern::Bool(_, _)
        | Pattern::Str(_, _)
        | Pattern::Range { .. }
        | Pattern::ConstRange { .. } => {}
        Pattern::Ident(name, _) => {
            if name != "_" {
                out.push(name.clone());
            }
        }
        Pattern::Variant { binding, .. } => {
            if let Some(b) = binding
                && b != "_"
            {
                out.push(b.clone());
            }
        }
        Pattern::VariantMulti { patterns, .. } | Pattern::Tuple(patterns, _) => {
            for p in patterns {
                collect_pattern_bound_vars(p, out);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_pattern_bound_vars(p, out);
            }
        }
        Pattern::Bind { name, pat: inner, .. } => {
            if name != "_" {
                out.push(name.clone());
            }
            collect_pattern_bound_vars(inner, out);
        }
    }
}
