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

struct CallDepVisitor<'a, 'b> {
    dctx: &'a CallDepCtx<'a>,
    locals: BTreeSet<String>,
    local_types: BTreeMap<String, String>,
    deps: &'b mut BTreeSet<String>,
    ok: bool,
}

impl<'ast> AstVisitor<'ast> for CallDepVisitor<'_, '_> {
    fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
    fn visit_pattern(&mut self, _: &'ast Pattern) {}

    fn visit_block(&mut self, blk: &'ast Block) {
        if !self.ok {
            return;
        }
        let saved_locals = self.locals.clone();
        let saved_types = self.local_types.clone();
        for st in &blk.stmts {
            self.visit_stmt(st);
            if !self.ok {
                break;
            }
        }
        if self.ok
            && let Some(t) = &blk.tail
        {
            self.visit_expr(t);
        }
        self.locals = saved_locals;
        self.local_types = saved_types;
    }

    fn visit_stmt(&mut self, st: &'ast Stmt) {
        if !self.ok {
            return;
        }
        match st {
            Stmt::Let { name, ty, value, .. } => {
                self.visit_expr(value);
                if !self.ok {
                    return;
                }
                self.locals.insert(name.clone());
                let resolved = ty.as_ref().and_then(short_named_type).or_else(|| {
                    resolve_expr_type_name(
                        value,
                        &self.local_types,
                        self.dctx.record_field_types,
                        self.dctx.repr_tag_fns,
                    )
                });
                if let Some(t) = resolved {
                    self.local_types.insert(name.clone(), t);
                }
            }
            Stmt::LetRecord { fields, value, .. } => {
                self.visit_expr(value);
                if !self.ok {
                    return;
                }
                for (_, bname, _) in fields {
                    if bname != "_" {
                        self.locals.insert(bname.clone());
                    }
                }
            }
            Stmt::Return { value: Some(v), .. } => self.visit_expr(v),
            Stmt::Expr { expr, .. } => {
                if let Some((bname, _, off, val)) = parse_oop_bytes_write_stmt(expr)
                    && self.locals.contains(bname)
                {
                    self.visit_expr(off);
                    self.visit_expr(val);
                } else {
                    self.ok = false;
                }
            }
            Stmt::Ghost { .. } | Stmt::Assert { .. } | Stmt::Return { value: None, .. } => {}
            _ => self.ok = false,
        }
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        if !self.ok || super::eval_layout_expr(expr, self.dctx.layout).is_some() {
            return;
        }
        let known_globals = self.dctx.known_globals;
        let overloaded = self.dctx.overloaded;
        match &expr.kind {
            ExprKind::Ident(s) => {
                let trimmed = s.strip_prefix('.').unwrap_or(s);
                if self.locals.contains(s)
                    || known_globals.contains(s)
                    || known_globals.contains(trimmed)
                    || map_lean_ctor_name(trimmed).is_some()
                    || matches!(s.as_str(), "result" | "self" | "value")
                {
                } else if s.starts_with('.') {
                    self.ok = false;
                } else {
                    self.deps.insert(disambiguate_fn_key(s, 0, overloaded));
                }
            }
            ExprKind::Cast { expr: e, ty, mode, .. } => {
                if *mode == CastMode::Wrapping {
                    let is_fixed_int = matches!(
                        ty,
                        TypeExpr::Named { name, args, .. }
                            if args.is_empty()
                                && matches!(
                                    name.rsplit('.').next().unwrap_or(name.as_str()),
                                    "UInt8" | "Byte" | "UInt16" | "UInt32" | "UInt64"
                                        | "Int8" | "Int16" | "Int32" | "Int64" | "Int"
                                )
                    );
                    if !is_fixed_int {
                        self.ok = false;
                        return;
                    }
                }
                self.visit_expr(e);
            }
            ExprKind::Field { target, field } => {
                if matches!(
                    &target.kind,
                    ExprKind::Ident(t)
                        if matches!(t.as_str(), "Float" | "Float32" | "Float64" | "Int" | "Bytes" | "Text")
                ) || matches!(
                    field.as_str(),
                    "from_bits" | "to_bits" | "display" | "to_text" | "parse_int" | "slice" | "byte_at"
                ) {
                    self.ok = false;
                    return;
                }
                self.visit_expr(target);
            }
            ExprKind::Call { callee, args } => {
                if let ExprKind::Field { target, field } = &callee.kind {
                    if field == "raw" && args.is_empty() {
                        self.visit_expr(target);
                        return;
                    }
                    if (field == "from" || field == "new")
                        && args.len() == 1
                        && target_distinct_name(target).is_some_and(|n| {
                            let short = n.rsplit('.').next().unwrap_or(n);
                            known_globals.contains(n) || known_globals.contains(short)
                        })
                    {
                        self.visit_expr(&args[0].value);
                        return;
                    }
                    if field == "from_tag" && args.len() == 1 {
                        if let Some(tname) = static_type_target_name(target)
                            && let Some(ft_fn) = self
                                .dctx
                                .repr_from_tag_fns
                                .get(tname)
                                .or_else(|| self.dctx.repr_from_tag_fns.get(tname.rsplit('.').next().unwrap_or(tname)))
                        {
                            self.deps.insert(ft_fn.clone());
                            self.visit_expr(&args[0].value);
                            return;
                        }
                        self.ok = false;
                        return;
                    }
                    if field == "list_view" && args.len() == 1 {
                        self.visit_expr(&args[0].value);
                        return;
                    }
                    if field == "empty" && args.is_empty() && static_type_target_name(target) == Some("GhostSeq") {
                        return;
                    }
                    if field == "from_raw" && args.len() == 1 {
                        let is_bf = static_type_target_name(target).is_some_and(|tn| {
                            let short = tn.rsplit('.').next().unwrap_or(tn);
                            self.dctx.layout.is_some_and(|l| {
                                l.bitfields.contains_key(tn)
                                    || l.bitfields.keys().any(|k| k.rsplit('.').next() == Some(short))
                            })
                        });
                        if is_bf {
                            self.visit_expr(&args[0].value);
                        } else {
                            self.ok = false;
                        }
                        return;
                    }
                    let target_ty = resolve_expr_type_name(
                        target,
                        &self.local_types,
                        self.dctx.record_field_types,
                        self.dctx.repr_tag_fns,
                    );
                    if field == "tag" && args.is_empty() {
                        if let Some(enum_ty) = target_ty.as_deref()
                            && let Some(fn_key) = self
                                .dctx
                                .repr_tag_fns
                                .get(enum_ty)
                                .or_else(|| self.dctx.lifted_method_fns.get(&(enum_ty.to_string(), "tag".to_string())))
                        {
                            self.deps.insert(fn_key.clone());
                            self.visit_expr(target);
                            return;
                        }
                        self.ok = false;
                        return;
                    }
                    if !is_supported_lean_builtin_method(
                        field.as_str(),
                        args.len(),
                        target_ty.as_deref(),
                        self.dctx.layout,
                    ) {
                        if let Some(ty_name) = target_ty.as_deref()
                            && let Some(lifted) = self.dctx.lifted_method_fns.get(&(ty_name.to_string(), field.clone()))
                        {
                            self.deps.insert(lifted.clone());
                        } else if target_ty.is_none()
                            && let Some(tn) = static_type_target_name(target)
                            && let Some(lifted) = self.dctx.lifted_method_fns.get(&(
                                tn.rsplit('.').next().unwrap_or(tn).to_string(),
                                field.clone(),
                            ))
                        {
                            self.deps.insert(lifted.clone());
                            for a in args {
                                self.visit_expr(&a.value);
                            }
                            return;
                        } else if args.is_empty()
                            && target_ty.is_none()
                            && matches!(field.as_str(), "min_value" | "max_value" | "zero" | "one")
                            && static_type_target_name(target).is_some()
                        {
                            return;
                        } else if args.len() == 1 && matches!(field.as_str(), "eq" | "cmp") {
                            // Generic typeclass dispatch (`TautEq.eq` / `TautOrd.cmp`) is only valid
                            // for generic type parameters, NOT concrete records/enums/bitfields that
                            // lack a lifted `<Type>_eq` / `<Type>_cmp` def.
                            let is_concrete_nominal = target_ty.as_deref().is_some_and(|ty| {
                                let short = ty.rsplit('.').next().unwrap_or(ty);
                                self.dctx.layout.is_some_and(|l| {
                                    l.records.contains_key(ty)
                                        || l.records.contains_key(short)
                                        || l.bitfields.contains_key(ty)
                                        || l.bitfields.contains_key(short)
                                }) || self.dctx.repr_tag_fns.contains_key(short)
                            });
                            if is_concrete_nominal {
                                self.ok = false;
                                return;
                            }
                        } else {
                            self.ok = false;
                            return;
                        }
                    }
                    self.visit_expr(target);
                    for a in args {
                        self.visit_expr(&a.value);
                    }
                    return;
                }
                if let ExprKind::GenericInst { expr: inner, .. } = &callee.kind
                    && let ExprKind::Ident(cname) = &inner.kind
                    && matches!(cname.as_str(), "size_of" | "align_of" | "offset_of" | "list_view")
                {
                    if cname == "list_view" && args.len() == 1 {
                        self.visit_expr(&args[0].value);
                    }
                    return;
                }
                if let ExprKind::Ident(cname) = &callee.kind {
                    let trimmed = cname.strip_prefix('.').unwrap_or(cname);
                    if !matches!(
                        trimmed,
                        "len" | "bytes_len" | "bytes_read_u16_le" | "bytes_read_u32_le" | "bytes_read_u64_le"
                            | "bytes_write_u16_le" | "bytes_write_u32_le" | "bytes_write_u64_le"
                            | "implies" | "size_of" | "align_of" | "offset_of"
                            | "is_finite" | "float_is_finite" | "is_nan" | "float_is_nan"
                            | "is_infinite" | "float_is_inf" | "list_view"
                    ) && map_lean_ctor_name(trimmed).is_none()
                        && !known_globals.contains(cname)
                        && !known_globals.contains(trimmed)
                        && !self.locals.contains(cname)
                    {
                        if cname.starts_with('.') {
                            self.ok = false;
                            return;
                        }
                        self.deps.insert(disambiguate_fn_key(cname, args.len(), overloaded));
                    }
                } else {
                    self.visit_expr(callee);
                }
                for a in args {
                    self.visit_expr(&a.value);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.visit_expr(scrutinee);
                for arm in arms {
                    if !self.ok {
                        break;
                    }
                    let saved = self.locals.clone();
                    for pat in &arm.patterns {
                        collect_pattern_bindings(pat, &mut self.locals);
                    }
                    if let Some(g) = &arm.guard {
                        self.visit_expr(g);
                    }
                    self.visit_expr(&arm.body);
                    self.locals = saved;
                }
            }
            ExprKind::Quantifier { var, lo, hi, body, .. } => {
                self.visit_expr(lo);
                self.visit_expr(hi);
                let saved = self.locals.clone();
                self.locals.insert(var.clone());
                self.visit_expr(body);
                self.locals = saved;
            }
            ExprKind::Lambda { params, body, .. } => {
                if params.iter().any(|p| p.is_inout) {
                    self.ok = false;
                    return;
                }
                let saved_locals = self.locals.clone();
                let saved_types = self.local_types.clone();
                for lp in params {
                    self.locals.insert(lp.name.clone());
                    if let Some(ty) = &lp.ty
                        && let Some(short) = short_named_type(ty)
                    {
                        self.local_types.insert(lp.name.clone(), short);
                    }
                }
                self.visit_expr(body);
                self.locals = saved_locals;
                self.local_types = saved_types;
            }
            ExprKind::UnitValue { .. }
            | ExprKind::Try(_)
            | ExprKind::Await(_)
            | ExprKind::Range { .. }
            | ExprKind::ArrayRepeat { .. }
            | ExprKind::ComptimeIf { .. }
            | ExprKind::ComptimeFor { .. }
            | ExprKind::MacroCall { .. }
            | ExprKind::QuoteExpr(_)
            | ExprKind::QuoteItems(_)
            | ExprKind::QuoteMatchArms(_) => self.ok = false,
            _ => walk_expr(self, expr),
        }
    }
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
    let mut v = CallDepVisitor {
        dctx,
        locals: locals.clone(),
        local_types: dctx.local_types.clone(),
        deps,
        ok: true,
    };
    v.visit_expr(expr);
    v.ok
}

pub(super) fn collect_pattern_bindings(pat: &Pattern, out: &mut BTreeSet<String>) {
    let mut vars = Vec::new();
    taut_syntax::collect_pattern_bound_vars(pat, &mut vars);
    for s in vars {
        if map_lean_ctor_name(&s).is_none()
            && s.chars().next().is_some_and(|c| c.is_ascii_lowercase())
        {
            out.insert(s);
        }
    }
}

pub(super) fn collect_block_call_deps(
    blk: &Block,
    dctx: &CallDepCtx<'_>,
    locals: &BTreeSet<String>,
    deps: &mut BTreeSet<String>,
) -> bool {
    let mut v = CallDepVisitor {
        dctx,
        locals: locals.clone(),
        local_types: dctx.local_types.clone(),
        deps,
        ok: true,
    };
    v.visit_block(blk);
    v.ok
}

pub(super) fn collect_type_named_refs(ty: &TypeExpr, out: &mut BTreeSet<String>) {
    let mut raw = BTreeSet::new();
    taut_syntax::ast_helpers::collect_type_expr_names(ty, &mut raw);
    for name in raw {
        out.insert(name.rsplit('.').next().unwrap_or(name.as_str()).to_string());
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
