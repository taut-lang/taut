//! Single canonical exhaustive AST traversal traits (`AstVisitor<'ast>`, `AstMutVisitor`),
//! pattern binder extraction, and canonical identifier collectors.
//!
//! Every `walk_*` / `walk_*_mut` routine matches ALL variants of `Item`, `Stmt`, `ExprKind`,
//! `Pattern`, and `TypeExpr` explicitly (zero `_ =>` wildcards) so adding a new AST variant
//! triggers a compile-time error until handled everywhere.

use crate::ast::*;
use std::collections::BTreeSet;

pub use crate::ast_subst::{
    rename_idents_in_block, rename_idents_in_expr, rename_idents_in_stmt, strip_type_expr_spans,
    subst_block_map, subst_expr_map, subst_ident_in_expr, subst_ident_with_expr, subst_type_expr,
    type_expr_contains_any_name,
};

/// Exhaustive read-only AST visitor trait parameterized by `'ast` so callers can borrow
/// `&'ast Expr` / `&'ast Stmt` / `&'ast TypeExpr` directly without cloning.
///
/// Implementors override only the hooks they care about and delegate to `walk_*` to descend.
pub trait AstVisitor<'ast> {
    fn visit_program(&mut self, program: &'ast Program) {
        walk_program(self, program);
    }
    fn visit_item(&mut self, item: &'ast Item) {
        walk_item(self, item);
    }
    fn visit_fn_decl(&mut self, f: &'ast FnDecl) {
        walk_fn_decl(self, f);
    }
    fn visit_block(&mut self, block: &'ast Block) {
        walk_block(self, block);
    }
    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        walk_stmt(self, stmt);
    }
    fn visit_expr(&mut self, expr: &'ast Expr) {
        walk_expr(self, expr);
    }
    fn visit_pattern(&mut self, pat: &'ast Pattern) {
        walk_pattern(self, pat);
    }
    fn visit_type_expr(&mut self, ty: &'ast TypeExpr) {
        walk_type_expr(self, ty);
    }
}

/// Exhaustive in-place mutable AST visitor trait mirroring `AstVisitor<'ast>` in exact field order.
pub trait AstMutVisitor {
    fn visit_program_mut(&mut self, program: &mut Program) {
        walk_program_mut(self, program);
    }
    fn visit_item_mut(&mut self, item: &mut Item) {
        walk_item_mut(self, item);
    }
    fn visit_fn_mut(&mut self, f: &mut FnDecl) {
        walk_fn_mut(self, f);
    }
    fn visit_block_mut(&mut self, block: &mut Block) {
        walk_block_mut(self, block);
    }
    fn visit_stmt_mut(&mut self, stmt: &mut Stmt) {
        walk_stmt_mut(self, stmt);
    }
    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        walk_expr_mut(self, expr);
    }
    fn visit_pattern_mut(&mut self, pat: &mut Pattern) {
        walk_pattern_mut(self, pat);
    }
    fn visit_type_expr_mut(&mut self, ty: &mut TypeExpr) {
        walk_type_expr_mut(self, ty);
    }
}

pub fn walk_program<'ast, V: AstVisitor<'ast> + ?Sized>(v: &mut V, program: &'ast Program) {
    for item in &program.items {
        v.visit_item(item);
    }
}

fn walk_attrs<'ast, V: AstVisitor<'ast> + ?Sized>(v: &mut V, attrs: &'ast [Attr]) {
    for a in attrs {
        for arg in &a.args {
            v.visit_expr(&arg.value);
        }
    }
}

fn walk_params<'ast, V: AstVisitor<'ast> + ?Sized>(v: &mut V, params: &'ast [ParamDecl]) {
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

fn walk_fields<'ast, V: AstVisitor<'ast> + ?Sized>(v: &mut V, fields: &'ast [FieldDecl]) {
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

pub fn walk_fn_decl<'ast, V: AstVisitor<'ast> + ?Sized>(v: &mut V, f: &'ast FnDecl) {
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

pub fn walk_item<'ast, V: AstVisitor<'ast> + ?Sized>(v: &mut V, item: &'ast Item) {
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

pub fn walk_block<'ast, V: AstVisitor<'ast> + ?Sized>(v: &mut V, block: &'ast Block) {
    for stmt in &block.stmts {
        v.visit_stmt(stmt);
    }
    if let Some(tail) = &block.tail {
        v.visit_expr(tail);
    }
}

pub fn walk_stmt<'ast, V: AstVisitor<'ast> + ?Sized>(v: &mut V, stmt: &'ast Stmt) {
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
        Stmt::While { cond, invariants, decreases, body, .. } => {
            v.visit_expr(cond);
            for inv in invariants {
                v.visit_expr(inv);
            }
            if let Some(dec) = decreases {
                v.visit_expr(dec);
            }
            v.visit_block(body);
        }
        Stmt::For { iter, step, invariants, decreases, body, .. } => {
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

pub fn walk_expr<'ast, V: AstVisitor<'ast> + ?Sized>(v: &mut V, expr: &'ast Expr) {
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

pub fn walk_pattern<'ast, V: AstVisitor<'ast> + ?Sized>(v: &mut V, pat: &'ast Pattern) {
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

pub fn walk_type_expr<'ast, V: AstVisitor<'ast> + ?Sized>(v: &mut V, ty: &'ast TypeExpr) {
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

// ============================================================================
// Exhaustive mutable AST walkers (`walk_*_mut`) — exact mirror of `walk_*`.
// ============================================================================

pub fn walk_program_mut<V: AstMutVisitor + ?Sized>(v: &mut V, program: &mut Program) {
    for item in &mut program.items {
        v.visit_item_mut(item);
    }
}

fn walk_attrs_mut<V: AstMutVisitor + ?Sized>(v: &mut V, attrs: &mut [Attr]) {
    for a in attrs {
        for arg in &mut a.args {
            v.visit_expr_mut(&mut arg.value);
        }
    }
}

fn walk_params_mut<V: AstMutVisitor + ?Sized>(v: &mut V, params: &mut [ParamDecl]) {
    for p in params {
        v.visit_type_expr_mut(&mut p.ty);
        if let Some(pred) = &mut p.predicate {
            v.visit_expr_mut(pred);
        }
        if let Some(def) = &mut p.default {
            v.visit_expr_mut(def);
        }
    }
}

fn walk_fields_mut<V: AstMutVisitor + ?Sized>(v: &mut V, fields: &mut [FieldDecl]) {
    for f in fields {
        walk_attrs_mut(v, &mut f.attrs);
        v.visit_type_expr_mut(&mut f.ty);
        if let Some(pred) = &mut f.predicate {
            v.visit_expr_mut(pred);
        }
        if let Some(def) = &mut f.default {
            v.visit_expr_mut(def);
        }
    }
}

pub fn walk_fn_mut<V: AstMutVisitor + ?Sized>(v: &mut V, f: &mut FnDecl) {
    walk_attrs_mut(v, &mut f.attrs);
    for w in f.type_param_where.values_mut() {
        v.visit_expr_mut(w);
    }
    walk_params_mut(v, &mut f.params);
    if let Some(rt) = &mut f.ret_ty {
        v.visit_type_expr_mut(rt);
    }
    for r in &mut f.requires {
        v.visit_expr_mut(r);
    }
    for e in &mut f.ensures {
        v.visit_expr_mut(e);
    }
    for d in &mut f.decreases {
        v.visit_expr_mut(d);
    }
    v.visit_block_mut(&mut f.body);
}

pub fn walk_item_mut<V: AstMutVisitor + ?Sized>(v: &mut V, item: &mut Item) {
    match item {
        Item::Import { .. } => {}
        Item::Macro(m) => {
            walk_attrs_mut(v, &mut m.attrs);
            v.visit_expr_mut(&mut m.body);
        }
        Item::AttrDecl(a) => {
            walk_attrs_mut(v, &mut a.attrs);
            walk_params_mut(v, &mut a.params);
        }
        Item::ComptimeBlock(b) => v.visit_block_mut(b),
        Item::MacroCall { args, .. } => {
            for a in args {
                v.visit_expr_mut(a);
            }
        }
        Item::TypeAlias(t) => {
            walk_attrs_mut(v, &mut t.attrs);
            for d in t.type_param_defaults.values_mut() {
                v.visit_type_expr_mut(d);
            }
            for w in t.type_param_where.values_mut() {
                v.visit_expr_mut(w);
            }
            v.visit_type_expr_mut(&mut t.base);
            if let Some(pred) = &mut t.predicate {
                v.visit_expr_mut(pred);
            }
        }
        Item::Record(r) => {
            walk_attrs_mut(v, &mut r.attrs);
            for d in r.type_param_defaults.values_mut() {
                v.visit_type_expr_mut(d);
            }
            for w in r.type_param_where.values_mut() {
                v.visit_expr_mut(w);
            }
            walk_fields_mut(v, &mut r.fields);
            for w in &mut r.where_clauses {
                v.visit_expr_mut(w);
            }
        }
        Item::Enum(e) => {
            walk_attrs_mut(v, &mut e.attrs);
            for d in e.type_param_defaults.values_mut() {
                v.visit_type_expr_mut(d);
            }
            for w in e.type_param_where.values_mut() {
                v.visit_expr_mut(w);
            }
            for var in &mut e.variants {
                walk_fields_mut(v, &mut var.fields);
                if let Some(pred) = &mut var.predicate {
                    v.visit_expr_mut(pred);
                }
            }
        }
        Item::Interface(i) => {
            walk_attrs_mut(v, &mut i.attrs);
            for w in i.type_param_where.values_mut() {
                v.visit_expr_mut(w);
            }
            for st in &mut i.supertraits {
                v.visit_type_expr_mut(st);
            }
            for m in &mut i.methods {
                walk_attrs_mut(v, &mut m.attrs);
                for w in m.type_param_where.values_mut() {
                    v.visit_expr_mut(w);
                }
                walk_params_mut(v, &mut m.params);
                if let Some(rt) = &mut m.ret_ty {
                    v.visit_type_expr_mut(rt);
                }
                for r in &mut m.requires {
                    v.visit_expr_mut(r);
                }
                for e in &mut m.ensures {
                    v.visit_expr_mut(e);
                }
                if let Some(b) = &mut m.default_body {
                    v.visit_block_mut(b);
                }
            }
        }
        Item::Impl(imp) => {
            walk_attrs_mut(v, &mut imp.attrs);
            for w in imp.type_param_where.values_mut() {
                v.visit_expr_mut(w);
            }
            if let Some(iface) = &mut imp.interface {
                v.visit_type_expr_mut(iface);
            }
            v.visit_type_expr_mut(&mut imp.target_ty);
            for (_, ty) in &mut imp.assoc_bindings {
                v.visit_type_expr_mut(ty);
            }
            for m in &mut imp.methods {
                v.visit_fn_mut(m);
            }
        }
        Item::Fn(f) => v.visit_fn_mut(f),
        Item::ExternFn(ef) => {
            walk_attrs_mut(v, &mut ef.attrs);
            walk_params_mut(v, &mut ef.params);
            if let Some(rt) = &mut ef.ret_ty {
                v.visit_type_expr_mut(rt);
            }
        }
        Item::Bitfield(bf) => {
            walk_attrs_mut(v, &mut bf.attrs);
            v.visit_type_expr_mut(&mut bf.backing_ty);
            for f in &mut bf.fields {
                if let Some(ty) = &mut f.ty {
                    v.visit_type_expr_mut(ty);
                }
                if let Some(pred) = &mut f.predicate {
                    v.visit_expr_mut(pred);
                }
                if let Some(def) = &mut f.default {
                    v.visit_expr_mut(def);
                }
            }
        }
        Item::Union(u) => {
            walk_attrs_mut(v, &mut u.attrs);
            walk_fields_mut(v, &mut u.fields);
        }
        Item::Const(c) => {
            walk_attrs_mut(v, &mut c.attrs);
            v.visit_type_expr_mut(&mut c.ty);
            v.visit_expr_mut(&mut c.value);
        }
    }
}

pub fn walk_block_mut<V: AstMutVisitor + ?Sized>(v: &mut V, block: &mut Block) {
    for stmt in &mut block.stmts {
        v.visit_stmt_mut(stmt);
    }
    if let Some(tail) = &mut block.tail {
        v.visit_expr_mut(tail);
    }
}

pub fn walk_stmt_mut<V: AstMutVisitor + ?Sized>(v: &mut V, stmt: &mut Stmt) {
    match stmt {
        Stmt::Let { ty, value, .. } | Stmt::LetTuple { ty, value, .. } => {
            if let Some(t) = ty {
                v.visit_type_expr_mut(t);
            }
            v.visit_expr_mut(value);
        }
        Stmt::LetRecord { ty, value, .. } => {
            v.visit_type_expr_mut(ty);
            v.visit_expr_mut(value);
        }
        Stmt::Assign { target, value, .. } => {
            v.visit_expr_mut(target);
            v.visit_expr_mut(value);
        }
        Stmt::Return { value, .. } => {
            if let Some(e) = value {
                v.visit_expr_mut(e);
            }
        }
        Stmt::Assert { cond, proof, .. } => {
            v.visit_expr_mut(cond);
            if let Some(b) = proof {
                v.visit_block_mut(b);
            }
        }
        Stmt::Phase { body, .. } | Stmt::Defer { body, .. } | Stmt::Ghost { body, .. } => {
            v.visit_block_mut(body);
        }
        Stmt::While { cond, invariants, decreases, body, .. } => {
            v.visit_expr_mut(cond);
            for inv in invariants {
                v.visit_expr_mut(inv);
            }
            if let Some(dec) = decreases {
                v.visit_expr_mut(dec);
            }
            v.visit_block_mut(body);
        }
        Stmt::For { iter, step, invariants, decreases, body, .. } => {
            v.visit_expr_mut(iter);
            if let Some(s) = step {
                v.visit_expr_mut(s);
            }
            for inv in invariants {
                v.visit_expr_mut(inv);
            }
            if let Some(dec) = decreases {
                v.visit_expr_mut(dec);
            }
            v.visit_block_mut(body);
        }
        Stmt::Break { value, .. } => {
            if let Some(e) = value {
                v.visit_expr_mut(e);
            }
        }
        Stmt::Continue { .. } => {}
        Stmt::Expr { expr, .. } => v.visit_expr_mut(expr),
    }
}

pub fn walk_expr_mut<V: AstMutVisitor + ?Sized>(v: &mut V, expr: &mut Expr) {
    match &mut expr.kind {
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::CStr(_)
        | ExprKind::ByteStr(_)
        | ExprKind::Ident(_)
        | ExprKind::UnitValue { .. } => {}
        ExprKind::Binary { left, right, .. } => {
            v.visit_expr_mut(left);
            v.visit_expr_mut(right);
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Try(inner)
        | ExprKind::Await(inner)
        | ExprKind::Old(inner)
        | ExprKind::Field { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::ArrayRepeat { value: inner, .. } => v.visit_expr_mut(inner),
        ExprKind::Call { callee, args } => {
            v.visit_expr_mut(callee);
            for a in args {
                v.visit_expr_mut(&mut a.value);
            }
        }
        ExprKind::GenericInst { expr: inner, type_args } => {
            v.visit_expr_mut(inner);
            for ta in type_args {
                v.visit_type_expr_mut(ta);
            }
        }
        ExprKind::Index { target, index } => {
            v.visit_expr_mut(target);
            v.visit_expr_mut(index);
        }
        ExprKind::Range { start, end } => {
            v.visit_expr_mut(start);
            v.visit_expr_mut(end);
        }
        ExprKind::Lambda { params, ret_ty, body } => {
            for p in params {
                if let Some(t) = &mut p.ty {
                    v.visit_type_expr_mut(t);
                }
            }
            if let Some(rt) = ret_ty {
                v.visit_type_expr_mut(rt);
            }
            v.visit_expr_mut(body);
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, e) in fields {
                v.visit_expr_mut(e);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            v.visit_expr_mut(base);
            for (_, e) in fields {
                v.visit_expr_mut(e);
            }
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => {
            for e in es {
                v.visit_expr_mut(e);
            }
        }
        ExprKind::Cast { expr: inner, ty, .. } | ExprKind::TryCast { expr: inner, ty } => {
            v.visit_expr_mut(inner);
            v.visit_type_expr_mut(ty);
        }
        ExprKind::Unsafe(b)
        | ExprKind::Wrapping(b)
        | ExprKind::Comptime(b)
        | ExprKind::QuoteExpr(b)
        | ExprKind::Block(b) => v.visit_block_mut(b),
        ExprKind::ComptimeIf { cond, then_block, else_branch }
        | ExprKind::If { cond, then_block, else_branch } => {
            v.visit_expr_mut(cond);
            v.visit_block_mut(then_block);
            if let Some(eb) = else_branch {
                v.visit_expr_mut(eb);
            }
        }
        ExprKind::ComptimeFor { iter, body, .. } => {
            v.visit_expr_mut(iter);
            v.visit_block_mut(body);
        }
        ExprKind::MacroCall { args, .. } => {
            for a in args {
                v.visit_expr_mut(a);
            }
        }
        ExprKind::QuoteItems(items) => {
            for it in items {
                v.visit_item_mut(it);
            }
        }
        ExprKind::QuoteMatchArms(arms) => {
            for arm in arms {
                for p in &mut arm.patterns {
                    v.visit_pattern_mut(p);
                }
                if let Some(g) = &mut arm.guard {
                    v.visit_expr_mut(g);
                }
                v.visit_expr_mut(&mut arm.body);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            v.visit_expr_mut(scrutinee);
            for arm in arms {
                for p in &mut arm.patterns {
                    v.visit_pattern_mut(p);
                }
                if let Some(g) = &mut arm.guard {
                    v.visit_expr_mut(g);
                }
                v.visit_expr_mut(&mut arm.body);
            }
        }
        ExprKind::MatchPred { scrutinee, patterns } => {
            v.visit_expr_mut(scrutinee);
            for p in patterns {
                v.visit_pattern_mut(p);
            }
        }
        ExprKind::Quantifier { var_ty, triggers, lo, hi, body, .. } => {
            if let Some(vt) = var_ty {
                v.visit_type_expr_mut(vt);
            }
            for t in triggers {
                v.visit_expr_mut(t);
            }
            v.visit_expr_mut(lo);
            v.visit_expr_mut(hi);
            v.visit_expr_mut(body);
        }
    }
}

pub fn walk_pattern_mut<V: AstMutVisitor + ?Sized>(v: &mut V, pat: &mut Pattern) {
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
                v.visit_pattern_mut(p);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                v.visit_pattern_mut(p);
            }
        }
        Pattern::Bind { pat: inner, .. } => v.visit_pattern_mut(inner),
    }
}

pub fn walk_type_expr_mut<V: AstMutVisitor + ?Sized>(v: &mut V, ty: &mut TypeExpr) {
    match ty {
        TypeExpr::Named { args, .. } | TypeExpr::Dyn { args, .. } => {
            for a in args {
                v.visit_type_expr_mut(a);
            }
        }
        TypeExpr::Tuple(elems, _) => {
            for e in elems {
                v.visit_type_expr_mut(e);
            }
        }
        TypeExpr::Fn { params, ret, contract, .. } => {
            for p in params {
                v.visit_type_expr_mut(p);
            }
            if let Some(r) = ret {
                v.visit_type_expr_mut(r);
            }
            if let Some(c) = contract {
                for r in &mut c.requires {
                    v.visit_expr_mut(r);
                }
                for e in &mut c.ensures {
                    v.visit_expr_mut(e);
                }
            }
        }
        TypeExpr::Array { elem, .. } => v.visit_type_expr_mut(elem),
    }
}

// ============================================================================
// Canonical Pattern Binder & Identifier Collectors
// ============================================================================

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

struct AllIdentsCollector<'a>(&'a mut BTreeSet<String>);

impl<'ast> AstVisitor<'ast> for AllIdentsCollector<'_> {
    fn visit_type_expr(&mut self, ty: &'ast TypeExpr) {
        if let Some((_, val)) = ty.as_named_arg() {
            self.visit_type_expr(val);
            return;
        }
        match ty {
            TypeExpr::Named { name, .. } => {
                self.0.insert(name.clone());
            }
            TypeExpr::Dyn { interface, .. } => {
                self.0.insert(interface.clone());
            }
            TypeExpr::Tuple(_, _) | TypeExpr::Fn { .. } | TypeExpr::Array { .. } => {}
        }
        walk_type_expr(self, ty);
    }

    fn visit_pattern(&mut self, pat: &'ast Pattern) {
        match pat {
            Pattern::Ident(s, _) => {
                self.0.insert(s.clone());
            }
            Pattern::Variant { name, binding, .. } => {
                self.0.insert(name.clone());
                if let Some(b) = binding {
                    self.0.insert(b.clone());
                }
            }
            Pattern::VariantMulti { name, .. } => {
                self.0.insert(name.clone());
            }
            Pattern::Record { name, fields, .. } => {
                self.0.insert(name.clone());
                for (fname, _) in fields {
                    self.0.insert(fname.clone());
                }
            }
            Pattern::ConstRange { start_const, end_const, .. } => {
                if let Some(s) = start_const {
                    self.0.insert(s.clone());
                }
                if let Some(e) = end_const {
                    self.0.insert(e.clone());
                }
            }
            Pattern::Bind { name, .. } => {
                self.0.insert(name.clone());
            }
            Pattern::Wildcard(_)
            | Pattern::Int(_, _)
            | Pattern::Bool(_, _)
            | Pattern::Str(_, _)
            | Pattern::Tuple(_, _)
            | Pattern::Range { .. } => {}
        }
        walk_pattern(self, pat);
    }

    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        match stmt {
            Stmt::Let { name, .. } => {
                self.0.insert(name.clone());
            }
            Stmt::LetTuple { names, .. } => {
                for n in names {
                    self.0.insert(n.clone());
                }
            }
            Stmt::LetRecord { fields, .. } => {
                for (_, b, _) in fields {
                    self.0.insert(b.clone());
                }
            }
            Stmt::Phase { target, .. } => {
                self.0.insert(target.clone());
            }
            Stmt::For { binding, .. } => match binding {
                ForBinding::Ident(v) => {
                    self.0.insert(v.clone());
                }
                ForBinding::Tuple(vs) => {
                    for v in vs {
                        self.0.insert(v.clone());
                    }
                }
            },
            Stmt::Assign { .. }
            | Stmt::Return { .. }
            | Stmt::Assert { .. }
            | Stmt::While { .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::Defer { .. }
            | Stmt::Ghost { .. }
            | Stmt::Expr { .. } => {}
        }
        walk_stmt(self, stmt);
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        match &expr.kind {
            ExprKind::Ident(s) => {
                self.0.insert(s.clone());
            }
            ExprKind::Field { field, .. } => {
                self.0.insert(field.clone());
            }
            ExprKind::RecordLit { name, .. } | ExprKind::RecordUpdate { name, .. } => {
                self.0.insert(name.clone());
            }
            ExprKind::ComptimeFor { binding, .. } => {
                self.0.insert(binding.clone());
            }
            ExprKind::Lambda { params, .. } => {
                for p in params {
                    self.0.insert(p.name.clone());
                }
            }
            ExprKind::Quantifier { var, .. } => {
                self.0.insert(var.clone());
            }
            ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::CStr(_)
            | ExprKind::ByteStr(_)
            | ExprKind::Binary { .. }
            | ExprKind::Unary { .. }
            | ExprKind::Call { .. }
            | ExprKind::GenericInst { .. }
            | ExprKind::TupleIndex { .. }
            | ExprKind::Index { .. }
            | ExprKind::Try(_)
            | ExprKind::Range { .. }
            | ExprKind::Tuple(_)
            | ExprKind::List(_)
            | ExprKind::ArrayRepeat { .. }
            | ExprKind::Cast { .. }
            | ExprKind::TryCast { .. }
            | ExprKind::Unsafe(_)
            | ExprKind::Wrapping(_)
            | ExprKind::Comptime(_)
            | ExprKind::ComptimeIf { .. }
            | ExprKind::MacroCall { .. }
            | ExprKind::QuoteExpr(_)
            | ExprKind::QuoteItems(_)
            | ExprKind::QuoteMatchArms(_)
            | ExprKind::If { .. }
            | ExprKind::Match { .. }
            | ExprKind::MatchPred { .. }
            | ExprKind::Block(_)
            | ExprKind::Await(_)
            | ExprKind::Old(_)
            | ExprKind::UnitValue { .. } => {}
        }
        walk_expr(self, expr);
    }
}

/// Collects every identifier (variables, binders, field names, record/type/variant names) in `block`.
pub fn collect_all_idents_block(block: &Block, out: &mut BTreeSet<String>) {
    AllIdentsCollector(out).visit_block(block);
}

/// Collects every identifier in `stmt`.
pub fn collect_all_idents_stmt(stmt: &Stmt, out: &mut BTreeSet<String>) {
    AllIdentsCollector(out).visit_stmt(stmt);
}

/// Collects every identifier in `expr`.
pub fn collect_all_idents_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    AllIdentsCollector(out).visit_expr(expr);
}

/// Collects every identifier in `pat`.
pub fn collect_all_idents_pattern(pat: &Pattern, out: &mut BTreeSet<String>) {
    AllIdentsCollector(out).visit_pattern(pat);
}

/// Collects every identifier in `ty`.
pub fn collect_all_idents_type_expr(ty: &TypeExpr, out: &mut BTreeSet<String>) {
    AllIdentsCollector(out).visit_type_expr(ty);
}

struct FreeIdentsVisitor<'a> {
    bound: BTreeSet<String>,
    out: &'a mut BTreeSet<String>,
}

impl<'ast> AstVisitor<'ast> for FreeIdentsVisitor<'_> {
    fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
    fn visit_pattern(&mut self, _pat: &'ast Pattern) {}

    fn visit_block(&mut self, block: &'ast Block) {
        let saved = self.bound.clone();
        walk_block(self, block);
        self.bound = saved;
    }

    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        match stmt {
            Stmt::Let { name, value, .. } => {
                self.visit_expr(value);
                if name != "_" {
                    self.bound.insert(name.clone());
                }
            }
            Stmt::LetTuple { names, value, .. } => {
                self.visit_expr(value);
                for n in names {
                    if n != "_" {
                        self.bound.insert(n.clone());
                    }
                }
            }
            Stmt::LetRecord { fields, value, .. } => {
                self.visit_expr(value);
                for (_, b, _) in fields {
                    if b != "_" {
                        self.bound.insert(b.clone());
                    }
                }
            }
            Stmt::Phase { target, body, .. } => {
                if !self.bound.contains(target) {
                    self.out.insert(target.clone());
                }
                self.visit_block(body);
            }
            Stmt::For { binding, iter, step, invariants, decreases, body, .. } => {
                self.visit_expr(iter);
                if let Some(s) = step {
                    self.visit_expr(s);
                }
                let saved = self.bound.clone();
                match binding {
                    ForBinding::Ident(v) => {
                        if v != "_" {
                            self.bound.insert(v.clone());
                        }
                    }
                    ForBinding::Tuple(vs) => {
                        for v in vs {
                            if v != "_" {
                                self.bound.insert(v.clone());
                            }
                        }
                    }
                }
                for inv in invariants {
                    self.visit_expr(inv);
                }
                if let Some(d) = decreases {
                    self.visit_expr(d);
                }
                self.visit_block(body);
                self.bound = saved;
            }
            Stmt::Assign { .. }
            | Stmt::Return { .. }
            | Stmt::Assert { .. }
            | Stmt::While { .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::Defer { .. }
            | Stmt::Ghost { .. }
            | Stmt::Expr { .. } => walk_stmt(self, stmt),
        }
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        match &expr.kind {
            ExprKind::Ident(s) => {
                if !self.bound.contains(s) {
                    self.out.insert(s.clone());
                }
            }
            ExprKind::ComptimeFor { binding, iter, body } => {
                self.visit_expr(iter);
                let saved = self.bound.clone();
                if binding != "_" {
                    self.bound.insert(binding.clone());
                }
                self.visit_block(body);
                self.bound = saved;
            }
            ExprKind::Lambda { params, body, .. } => {
                let saved = self.bound.clone();
                for p in params {
                    if p.name != "_" {
                        self.bound.insert(p.name.clone());
                    }
                }
                self.visit_expr(body);
                self.bound = saved;
            }
            ExprKind::Quantifier { var, triggers, lo, hi, body, .. } => {
                self.visit_expr(lo);
                self.visit_expr(hi);
                let saved = self.bound.clone();
                if var != "_" {
                    self.bound.insert(var.clone());
                }
                for t in triggers {
                    self.visit_expr(t);
                }
                self.visit_expr(body);
                self.bound = saved;
            }
            ExprKind::Match { scrutinee, arms } => {
                self.visit_expr(scrutinee);
                for arm in arms {
                    let saved = self.bound.clone();
                    let mut pat_vars = Vec::new();
                    for p in &arm.patterns {
                        collect_pattern_bound_vars(p, &mut pat_vars);
                    }
                    self.bound.extend(pat_vars);
                    if let Some(g) = &arm.guard {
                        self.visit_expr(g);
                    }
                    self.visit_expr(&arm.body);
                    self.bound = saved;
                }
            }
            ExprKind::QuoteExpr(b) => self.visit_block(b),
            ExprKind::QuoteMatchArms(arms) => {
                for arm in arms {
                    let saved = self.bound.clone();
                    let mut pat_vars = Vec::new();
                    for p in &arm.patterns {
                        collect_pattern_bound_vars(p, &mut pat_vars);
                    }
                    self.bound.extend(pat_vars);
                    if let Some(g) = &arm.guard {
                        self.visit_expr(g);
                    }
                    self.visit_expr(&arm.body);
                    self.bound = saved;
                }
            }
            ExprKind::QuoteItems(_) => {}
            ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::CStr(_)
            | ExprKind::ByteStr(_)
            | ExprKind::Binary { .. }
            | ExprKind::Unary { .. }
            | ExprKind::Call { .. }
            | ExprKind::GenericInst { .. }
            | ExprKind::Field { .. }
            | ExprKind::TupleIndex { .. }
            | ExprKind::Index { .. }
            | ExprKind::Try(_)
            | ExprKind::Range { .. }
            | ExprKind::RecordLit { .. }
            | ExprKind::RecordUpdate { .. }
            | ExprKind::Tuple(_)
            | ExprKind::List(_)
            | ExprKind::ArrayRepeat { .. }
            | ExprKind::Cast { .. }
            | ExprKind::TryCast { .. }
            | ExprKind::Unsafe(_)
            | ExprKind::Wrapping(_)
            | ExprKind::Comptime(_)
            | ExprKind::ComptimeIf { .. }
            | ExprKind::MacroCall { .. }
            | ExprKind::If { .. }
            | ExprKind::MatchPred { .. }
            | ExprKind::Block(_)
            | ExprKind::Await(_)
            | ExprKind::Old(_)
            | ExprKind::UnitValue { .. } => walk_expr(self, expr),
        }
    }
}

/// Collects free value-level identifiers referenced in `block` (excluding names in `bound`
/// and respecting lexical shadowing for `let`, `let (..)`, `let Rec { .. }`, `for`, `match`
/// arms, lambdas, `comptime for`, and `forall`/`exists` quantifiers).
pub fn collect_free_idents_block(
    block: &Block,
    bound: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    let mut v = FreeIdentsVisitor { bound: bound.clone(), out };
    v.visit_block(block);
}

/// Collects free value-level identifiers referenced in `stmt`, updating `cur_bound` in place
/// with any bindings introduced by `Let`, `LetTuple`, or `LetRecord`.
pub fn collect_free_idents_stmt(
    stmt: &Stmt,
    cur_bound: &mut BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    let mut v = FreeIdentsVisitor { bound: std::mem::take(cur_bound), out };
    v.visit_stmt(stmt);
    *cur_bound = v.bound;
}

/// Collects free value-level identifiers referenced in `expr` (excluding names in `bound`).
pub fn collect_free_idents_expr(
    expr: &Expr,
    bound: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    let mut v = FreeIdentsVisitor { bound: bound.clone(), out };
    v.visit_expr(expr);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::{parse, parse_expr_str};

    #[test]
    fn ast_visitor_borrows_ast_refs_without_cloning() {
        struct IntLitCollector<'ast>(Vec<&'ast Expr>);
        impl<'ast> AstVisitor<'ast> for IntLitCollector<'ast> {
            fn visit_expr(&mut self, expr: &'ast Expr) {
                if matches!(expr.kind, ExprKind::Int(_)) {
                    self.0.push(expr);
                }
                walk_expr(self, expr);
            }
        }
        let prog = parse("fn f(x Int) Int { if x > 1 { x + 2 } else { 3 } }").unwrap();
        let mut c = IntLitCollector(Vec::new());
        c.visit_program(&prog);
        assert_eq!(c.0.len(), 3);
    }

    #[test]
    fn ast_mut_visitor_rewrites_nested_exprs_and_types() {
        struct BumpInts(i64);
        impl AstMutVisitor for BumpInts {
            fn visit_expr_mut(&mut self, expr: &mut Expr) {
                if let ExprKind::Int(n) = &mut expr.kind {
                    *n += self.0;
                }
                walk_expr_mut(self, expr);
            }
        }
        let mut prog = parse("fn f() Int { let a = 1; a + 2 }").unwrap();
        BumpInts(10).visit_program_mut(&mut prog);
        let Item::Fn(f) = &prog.items[0] else { panic!() };
        let Stmt::Let { value, .. } = &f.body.stmts[0] else { panic!() };
        assert!(matches!(value.kind, ExprKind::Int(11)));
        let tail = f.body.tail.as_ref().unwrap();
        assert!(matches!(
            &tail.kind,
            ExprKind::Binary { right, .. } if matches!(right.kind, ExprKind::Int(12))
        ));
    }

    #[test]
    fn collect_free_idents_respects_all_shadowing_forms() {
        let e = parse_expr_str(
            r#"{
                let a = free1 + 1
                let (b, c) = (a, free2)
                for i in 0..free3 {
                    let k = i + b + free4
                    discard k
                }
                let f = |p| p + c + free5
                let m = match free6 {
                    Some(v) if v > free7 => v + free8
                    _ => a
                }
                discard f(m)
                forall q in 0..free9: q + free10 >= 0
            }"#,
            0,
        )
        .unwrap();
        let mut bound = BTreeSet::new();
        bound.insert("free1".to_string());
        let mut out = BTreeSet::new();
        collect_free_idents_expr(&e, &bound, &mut out);
        // Bound variables must NOT appear in `out`:
        for shadowed in ["free1", "a", "b", "c", "i", "k", "f", "p", "m", "v", "q"] {
            assert!(!out.contains(shadowed), "unexpected bound ident `{shadowed}` in {out:?}");
        }
        // Free variables MUST appear in `out`:
        for free in [
            "free2", "free3", "free4", "free5", "free6", "free7", "free8", "free9", "free10",
        ] {
            assert!(out.contains(free), "missing free ident `{free}` in {out:?}");
        }
    }
}
