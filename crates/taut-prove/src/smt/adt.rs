//! Algebraic Datatype (ADT) SMT-LIB2 Encoding (`declare-datatypes` + constructor-triggered axioms).
//!
//! Enables sound, non-looping structural induction over arbitrary user-defined non-generic `enum`s
//! (including recursive & mutually recursive datatypes such as lists, trees, ASTs, and stack-machine
//! instruction streams) using Dafny/Verus-style constructor-triggered defining equations.

use super::encode::{
    encode_block_with_float_env_and_aliases, encode_expr_with_mode, resolve_alias_base_name,
    smt_ident, type_to_smt_sort_enum_with_aliases, BlockMode,
};
use super::SmtSort;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use taut_syntax::*;

#[derive(Debug, Clone)]
pub struct SmtAdtVariant {
    pub enum_name: String,
    pub variant_name: String,
    pub ctor_sym: String,
    pub field_sorts: Vec<String>,
    pub field_enum_refs: Vec<Option<String>>,
    pub field_type_names: Vec<Option<String>>,
    pub field_selectors: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct SmtAdtDecl {
    pub enum_name: String,
    pub sort_sym: String,
    pub variants: Vec<SmtAdtVariant>,
    /// Underlying integer scalar when declared with `@ffi.repr(UInt8|Int32|...)` on a unit enum.
    pub repr_scalar: Option<taut_syntax::ScalarKind>,
    /// Exact per-variant discriminants (1:1 with `variants`) for unit enums (`enum_variant_discriminants`).
    pub variant_discriminants: Vec<i64>,
}

impl SmtAdtDecl {
    /// Encodes `target.tag()` as an inline SMT `ite` chain mapping each unit-enum constructor
    /// to its exact integer discriminant, preserving single evaluation via a `let` binding.
    pub fn encode_tag_smt(&self, target_smt: &str) -> Option<String> {
        if self.variants.is_empty() || self.variant_discriminants.len() != self.variants.len() {
            return None;
        }
        if !self.variants.iter().all(|v| v.field_sorts.is_empty()) {
            return None;
        }
        let fmt_d = |d: i64| -> String {
            if d < 0 {
                format!("(- {})", (d as i128).unsigned_abs())
            } else {
                d.to_string()
            }
        };
        if self.variants.len() == 1 {
            // Mention `target_smt` inside an equality against the sole constructor so Z3 always
            // enforces sort compatibility (defense-in-depth against wrong-enum resolution).
            let c0 = &self.variants[0].ctor_sym;
            let d0 = fmt_d(self.variant_discriminants[0]);
            return Some(format!(
                "(let ((__tn_tag_v {})) (ite (= __tn_tag_v {}) {} {}))",
                target_smt, c0, d0, d0
            ));
        }
        let mut acc = fmt_d(*self.variant_discriminants.last().unwrap());
        for (v, &d) in self
            .variants
            .iter()
            .zip(self.variant_discriminants.iter())
            .rev()
            .skip(1)
        {
            acc = format!("(ite (= __tn_tag_v {}) {} {})", v.ctor_sym, fmt_d(d), acc);
        }
        Some(format!("(let ((__tn_tag_v {})) {})", target_smt, acc))
    }
}

#[derive(Debug, Clone, Default)]
pub struct SmtAdtRegistry {
    pub enums: BTreeMap<String, SmtAdtDecl>,
    /// Unqualified variant lookup (`Nil` -> `Some(("IList", "Nil"))`; `None` if ambiguous).
    pub short_ctors: BTreeMap<String, Option<(String, String)>>,
    /// Qualified `(enum_name, variant_name)` -> variant metadata.
    pub variants: BTreeMap<(String, String), SmtAdtVariant>,
    /// Distinct `(type_name, ctor_name)` pairs (`from`/`new`) overridden by user-defined `impl`
    /// methods so SMT encoding never treats a custom constructor as an identity cast.
    pub overridden_distinct_ctors: BTreeSet<(String, String)>,
}

thread_local! {
    static ACTIVE_ADT_REG: RefCell<Option<Arc<SmtAdtRegistry>>> = const { RefCell::new(None) };
    static ACTIVE_ADT_VARS: RefCell<Option<BTreeMap<String, String>>> = const { RefCell::new(None) };
    static ACTIVE_BOUND_VARS: RefCell<Option<BTreeSet<String>>> = const { RefCell::new(None) };
}

struct ActiveAdtGuard(Option<Arc<SmtAdtRegistry>>);

impl Drop for ActiveAdtGuard {
    fn drop(&mut self) {
        ACTIVE_ADT_REG.with(|cell| {
            *cell.borrow_mut() = self.0.take();
        });
    }
}

struct ActiveAdtVarsGuard(Option<BTreeMap<String, String>>);

impl Drop for ActiveAdtVarsGuard {
    fn drop(&mut self) {
        ACTIVE_ADT_VARS.with(|cell| {
            *cell.borrow_mut() = self.0.take();
        });
    }
}

struct ActiveBoundVarsGuard(Option<BTreeSet<String>>);

impl Drop for ActiveBoundVarsGuard {
    fn drop(&mut self) {
        ACTIVE_BOUND_VARS.with(|cell| {
            *cell.borrow_mut() = self.0.take();
        });
    }
}

pub fn with_active_adt_registry<R>(
    reg: &Arc<SmtAdtRegistry>,
    f: impl FnOnce() -> R,
) -> R {
    let prev = ACTIVE_ADT_REG.with(|cell| cell.borrow_mut().replace(Arc::clone(reg)));
    let _guard = ActiveAdtGuard(prev);
    f()
}

pub fn with_active_adt_vars<R>(
    vars: &BTreeMap<String, String>,
    f: impl FnOnce() -> R,
) -> R {
    let prev = ACTIVE_ADT_VARS.with(|cell| cell.borrow_mut().replace(vars.clone()));
    let _guard = ActiveAdtVarsGuard(prev);
    f()
}

pub fn with_active_bound_vars<R>(
    vars: &BTreeSet<String>,
    f: impl FnOnce() -> R,
) -> R {
    let prev = ACTIVE_BOUND_VARS.with(|cell| cell.borrow_mut().replace(vars.clone()));
    let _guard = ActiveBoundVarsGuard(prev);
    f()
}

pub(crate) fn active_adt_registry() -> Option<Arc<SmtAdtRegistry>> {
    ACTIVE_ADT_REG.with(|cell| cell.borrow().clone())
}

pub(crate) fn active_adt_var(name: &str) -> Option<String> {
    ACTIVE_ADT_VARS.with(|cell| cell.borrow().as_ref().and_then(|m| m.get(name).cloned()))
}

pub(crate) fn is_active_bound_var(name: &str) -> bool {
    ACTIVE_BOUND_VARS.with(|cell| cell.borrow().as_ref().is_some_and(|s| s.contains(name)))
}

fn sanitize_adt_sym(s: &str) -> String {
    s.chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect()
}

fn scalar_field_sort(
    ty: &TypeExpr,
    aliases: &BTreeMap<String, TypeAliasDecl>,
    valid_enums: &BTreeSet<String>,
) -> Option<(String, Option<String>)> {
    let base = resolve_alias_base_name(ty, aliases)?;
    match base.as_str() {
        "Int" | "Int8" | "Int16" | "Int32" | "Int64" | "ISize" | "UInt8" | "UInt16" | "UInt32"
        | "UInt64" | "USize" | "Byte" | "Text" => Some(("Int".into(), None)),
        "Bool" => Some(("Bool".into(), None)),
        other if valid_enums.contains(other) => {
            Some((format!("TautAdt_{}", sanitize_adt_sym(other)), Some(other.to_string())))
        }
        _ => None,
    }
}

impl SmtAdtRegistry {
    pub fn from_enums(
        enums: &BTreeMap<String, EnumDecl>,
        aliases: &BTreeMap<String, TypeAliasDecl>,
    ) -> Arc<Self> {
        // Greatest fixed point: start with all non-generic, non-empty user enums (excluding Option/Result)
        // and prune any enum whose variant fields reference an unsupported sort.
        let mut valid: BTreeSet<String> = enums
            .iter()
            .filter(|(name, ed)| {
                ed.type_params.is_empty()
                    && !ed.variants.is_empty()
                    && !matches!(name.as_str(), "Option" | "Result")
            })
            .map(|(n, _)| n.clone())
            .collect();

        loop {
            let mut changed = false;
            let cur = valid.clone();
            valid.retain(|ename| {
                let Some(ed) = enums.get(ename) else {
                    return false;
                };
                let ok = ed.variants.iter().all(|v| {
                    v.fields
                        .iter()
                        .all(|f| scalar_field_sort(&f.ty, aliases, &cur).is_some())
                });
                if !ok {
                    changed = true;
                }
                ok
            });
            if !changed {
                break;
            }
        }

        let mut reg = SmtAdtRegistry::default();
        for ename in &valid {
            let ed = &enums[ename];
            let esym = sanitize_adt_sym(ename);
            let sort_sym = format!("TautAdt_{}", esym);
            let mut vlist = Vec::with_capacity(ed.variants.len());
            for v in &ed.variants {
                let vsym = sanitize_adt_sym(&v.name);
                let ctor_sym = format!("TautCtor_{}_{}", esym, vsym);
                let mut field_sorts = Vec::with_capacity(v.fields.len());
                let mut field_enum_refs = Vec::with_capacity(v.fields.len());
                let mut field_type_names = Vec::with_capacity(v.fields.len());
                let mut field_selectors = Vec::with_capacity(v.fields.len());
                for (i, f) in v.fields.iter().enumerate() {
                    let (fsort, eref) = scalar_field_sort(&f.ty, aliases, &valid).unwrap();
                    let raw_ty_name = match &f.ty {
                        TypeExpr::Named { name, args, .. } if args.is_empty() => Some(name.clone()),
                        _ => None,
                    };
                    field_sorts.push(fsort);
                    field_type_names.push(eref.clone().or(raw_ty_name));
                    field_enum_refs.push(eref);
                    field_selectors.push(format!("tn_f_{}_{}_{}", esym, vsym, i));
                }
                let info = SmtAdtVariant {
                    enum_name: ename.clone(),
                    variant_name: v.name.clone(),
                    ctor_sym,
                    field_sorts,
                    field_enum_refs,
                    field_type_names,
                    field_selectors,
                };
                reg.short_ctors
                    .entry(v.name.clone())
                    .and_modify(|slot| {
                        if slot.as_ref() != Some(&(ename.clone(), v.name.clone())) {
                            *slot = None;
                        }
                    })
                    .or_insert_with(|| Some((ename.clone(), v.name.clone())));
                reg.variants.insert((ename.clone(), v.name.clone()), info.clone());
                vlist.push(info);
            }
            let repr_scalar = taut_syntax::layout::explicit_int_repr_attr(&ed.attrs)
                .and_then(|t| match t {
                    TypeExpr::Named { name, args, .. } if args.is_empty() => {
                        taut_syntax::ScalarKind::from_name(&name)
                    }
                    _ => None,
                });
            let variant_discriminants: Vec<i64> = if ed.variants.iter().all(|v| v.fields.is_empty())
            {
                taut_syntax::layout::enum_variant_discriminants(ed)
                    .map(|pairs| pairs.into_iter().map(|(_, d)| d).collect())
                    .unwrap_or_default()
            } else {
                Vec::new()
            };
            reg.enums.insert(
                ename.clone(),
                SmtAdtDecl {
                    enum_name: ename.clone(),
                    sort_sym,
                    variants: vlist,
                    repr_scalar,
                    variant_discriminants,
                },
            );
        }
        Arc::new(reg)
    }

    pub fn with_overridden_distinct_ctors(
        self: Arc<Self>,
        overridden: BTreeSet<(String, String)>,
    ) -> Arc<Self> {
        let mut reg = (*self).clone();
        reg.overridden_distinct_ctors = overridden;
        Arc::new(reg)
    }

    pub fn is_distinct_ctor_overridden(&self, type_name: &str, field: &str) -> bool {
        self.overridden_distinct_ctors
            .contains(&(type_name.to_string(), field.to_string()))
    }

    pub fn is_empty(&self) -> bool {
        self.enums.is_empty()
    }

    pub fn lookup_variant(&self, name: &str) -> Option<&SmtAdtVariant> {
        if let Some((e, v)) = name.split_once('.') {
            return self.variants.get(&(e.to_string(), v.to_string()));
        }
        let (e, v) = self.short_ctors.get(name)?.as_ref()?;
        self.variants.get(&(e.clone(), v.clone()))
    }

    pub fn lookup_qualified(&self, enum_name: &str, variant_name: &str) -> Option<&SmtAdtVariant> {
        self.variants
            .get(&(enum_name.to_string(), variant_name.to_string()))
    }

    pub fn discriminant_of_variant(&self, enum_name: &str, variant_name: &str) -> Option<i64> {
        let decl = self.enums.get(enum_name)?;
        if decl.variant_discriminants.len() != decl.variants.len() {
            return None;
        }
        decl.variants
            .iter()
            .zip(decl.variant_discriminants.iter())
            .find_map(|(v, &d)| (v.variant_name == variant_name).then_some(d))
    }

    pub fn discriminant_of_short(&self, variant_name: &str) -> Option<(String, i64)> {
        let (e, v) = self.short_ctors.get(variant_name)?.as_ref()?;
        let d = self.discriminant_of_variant(e, v)?;
        Some((e.clone(), d))
    }

    /// Resolves the ADT enum name of an expression (used for transparent `.tag()` encoding in SMT).
    pub fn resolve_expr_adt_enum(
        &self,
        expr: &Expr,
        subst: &BTreeMap<String, String>,
    ) -> Option<String> {
        match &expr.kind {
            ExprKind::Ident(s) => {
                if let Some(mapped) = subst.get(s) {
                    // Soundness guard (#8): `s` is shadowed by `subst[s]` (e.g. a match-arm payload
                    // binder or let-binding). Resolve the ADT enum EXCLUSIVELY from `mapped` and
                    // NEVER fall back to `active_adt_var(s)` (the shadowed outer variable)!
                    let trimmed = mapped.trim();
                    if let Some(en) = active_adt_var(trimmed)
                        .or_else(|| active_adt_var(trimmed.trim_start_matches('|').trim_end_matches('|')))
                    {
                        return Some(en);
                    }
                    // Selector application `(<sel_sym> <scrut>)`: look up payload enum type directly.
                    if let Some(inner) = trimmed.strip_prefix('(').and_then(|t| t.strip_suffix(')'))
                        && let Some(head) = inner.split_whitespace().next()
                    {
                        for vi in self.variants.values() {
                            if let Some(pos) = vi.field_selectors.iter().position(|fs| fs == head) {
                                return vi.field_enum_refs.get(pos).cloned().flatten();
                            }
                        }
                    }
                    // Nullary constructor symbol `E__A`.
                    for vi in self.variants.values() {
                        if vi.ctor_sym == trimmed {
                            return Some(vi.enum_name.clone());
                        }
                    }
                    return None;
                }
                if let Some(en) = active_adt_var(s) {
                    return Some(en);
                }
                if is_active_bound_var(s) {
                    return None;
                }
                if let Some(vi) = self.lookup_variant(s) {
                    return Some(vi.enum_name.clone());
                }
                None
            }
            ExprKind::Field { target, field } => {
                if matches!(&target.kind, ExprKind::Index { .. })
                    && let Some(super::SmtArrayElemSort::Adt(en)) =
                        super::encode::resolve_active_expr_array_elem_sort(expr, subst)
                {
                    return Some(en);
                }
                if let ExprKind::Ident(en) = &target.kind
                    && self.lookup_qualified(en, field).is_some()
                {
                    return Some(en.clone());
                }
                fn simple_path(e: &Expr) -> Option<String> {
                    match &e.kind {
                        ExprKind::Ident(s) => Some(s.clone()),
                        ExprKind::Field { target, field } => Some(format!("{}.{}", simple_path(target)?, field)),
                        _ => None,
                    }
                }
                if let Some(p) = simple_path(expr) {
                    if let Some(en) = active_adt_var(&p) {
                        return Some(en);
                    }
                }
                None
            }
            ExprKind::Index { .. } => {
                if let Some(super::SmtArrayElemSort::Adt(en)) =
                    super::encode::resolve_active_expr_array_elem_sort(expr, subst)
                {
                    return Some(en);
                }
                None
            }
            ExprKind::Call { callee, .. }
                if matches!(&callee.kind, ExprKind::Ident(f) if f == "__smt_list_get") =>
            {
                if let Some(super::SmtArrayElemSort::Adt(en)) =
                    super::encode::resolve_active_expr_array_elem_sort(expr, subst)
                {
                    return Some(en);
                }
                None
            }
            ExprKind::Cast { expr: inner, .. }
            | ExprKind::TryCast { expr: inner, .. }
            | ExprKind::GenericInst { expr: inner, .. } => self.resolve_expr_adt_enum(inner, subst),
            ExprKind::Block(b) | ExprKind::Wrapping(b) | ExprKind::Unsafe(b) => b
                .tail
                .as_deref()
                .and_then(|t| self.resolve_expr_adt_enum(t, subst)),
            ExprKind::If { then_block, else_branch, .. } => then_block
                .tail
                .as_deref()
                .and_then(|t| self.resolve_expr_adt_enum(t, subst))
                .or_else(|| else_branch.as_deref().and_then(|e| self.resolve_expr_adt_enum(e, subst))),
            ExprKind::Match { arms, .. } => arms
                .iter()
                .find_map(|a| self.resolve_expr_adt_enum(&a.body, subst)),
            _ => None,
        }
    }

    pub fn adt_name_for_type(
        &self,
        ty: &TypeExpr,
        aliases: &BTreeMap<String, TypeAliasDecl>,
    ) -> Option<String> {
        let base = resolve_alias_base_name(ty, aliases)?;
        if self.enums.contains_key(&base) {
            Some(base)
        } else {
            None
        }
    }

    pub fn smt_sort_str_for_type(
        &self,
        ty: &TypeExpr,
        aliases: &BTreeMap<String, TypeAliasDecl>,
    ) -> Result<String, String> {
        if let Some(ename) = self.adt_name_for_type(ty, aliases) {
            return Ok(self.enums[&ename].sort_sym.clone());
        }
        let s = type_to_smt_sort_enum_with_aliases(ty, aliases)?;
        Ok(s.as_str().to_string())
    }

    pub fn fn_uses_adt(&self, f: &FnDecl, aliases: &BTreeMap<String, TypeAliasDecl>) -> bool {
        if self.enums.is_empty() {
            return false;
        }
        if f.params
            .iter()
            .any(|p| self.adt_name_for_type(&p.ty, aliases).is_some())
        {
            return true;
        }
        f.ret_ty
            .as_ref()
            .is_some_and(|rt| self.adt_name_for_type(rt, aliases).is_some())
    }

    pub fn collect_referenced_enums_in_str(&self, s: &str, out: &mut BTreeSet<String>) {
        for (ename, decl) in &self.enums {
            if s.contains(&decl.sort_sym)
                || decl
                    .variants
                    .iter()
                    .any(|v| s.contains(&v.ctor_sym))
            {
                out.insert(ename.clone());
            }
        }
    }

    pub fn render_declare_datatypes(&self, seeds: &BTreeSet<String>) -> String {
        if seeds.is_empty() {
            return String::new();
        }
        // Transitively include any ADT referenced by payload fields of `seeds`.
        let mut needed = BTreeSet::new();
        let mut stack: Vec<String> = seeds.iter().cloned().collect();
        while let Some(ename) = stack.pop() {
            if !needed.insert(ename.clone()) {
                continue;
            }
            if let Some(decl) = self.enums.get(&ename) {
                for v in &decl.variants {
                    for eref in v.field_enum_refs.iter().flatten() {
                        if !needed.contains(eref) {
                            stack.push(eref.clone());
                        }
                    }
                }
            }
        }
        if needed.is_empty() {
            return String::new();
        }
        let mut sort_decls = Vec::new();
        let mut ctor_groups = Vec::new();
        for ename in &needed {
            let Some(decl) = self.enums.get(ename) else {
                continue;
            };
            sort_decls.push(format!("({} 0)", decl.sort_sym));
            let mut vstrs = Vec::new();
            for v in &decl.variants {
                if v.field_sorts.is_empty() {
                    vstrs.push(format!("({})", v.ctor_sym));
                } else {
                    let fields: Vec<String> = v
                        .field_selectors
                        .iter()
                        .zip(v.field_sorts.iter())
                        .map(|(sel, fs)| format!("({} {})", sel, fs))
                        .collect();
                    vstrs.push(format!("({} {})", v.ctor_sym, fields.join(" ")));
                }
            }
            ctor_groups.push(format!("({})", vstrs.join(" ")));
        }
        format!(
            "(declare-datatypes ({}) ({}))\n",
            sort_decls.join(" "),
            ctor_groups.join(" ")
        )
    }

    /// Encodes a pure function whose signature mentions user ADTs:
    /// - Non-recursive: emits `(define-fun <name> (...) <ret> <body>)`
    /// - Recursive with top-level `match <adt_param> { ... }`: emits `(declare-fun ...)` plus
    ///   one constructor-triggered defining axiom per arm (sound, non-looping Dafny/Verus style).
    pub fn encode_adt_pure_fn(
        &self,
        f: &FnDecl,
        is_rec: bool,
        float_fns: &BTreeMap<String, SmtSort>,
        fn_param_sorts: &BTreeMap<String, Vec<SmtSort>>,
        aliases: &BTreeMap<String, TypeAliasDecl>,
    ) -> Result<String, String> {
        let mut param_sorts = Vec::with_capacity(f.params.len());
        let mut param_decls = Vec::with_capacity(f.params.len());
        let mut param_floats = BTreeMap::new();
        let mut param_adts = BTreeMap::new();
        for p in &f.params {
            let s = self.smt_sort_str_for_type(&p.ty, aliases)?;
            param_sorts.push(s.clone());
            param_decls.push(format!("({} {})", smt_ident(&p.name), s));
            if let Some(ename) = self.adt_name_for_type(&p.ty, aliases) {
                param_adts.insert(p.name.clone(), ename);
            }
            if let Ok(se) = type_to_smt_sort_enum_with_aliases(&p.ty, aliases) {
                if se.is_float_like() || se.is_ghost_view() {
                    param_floats.insert(p.name.clone(), se);
                }
            }
        }
        let ret_ty = f
            .ret_ty
            .as_ref()
            .ok_or_else(|| format!("ADT pure fn `{}` has no return type", f.name))?;
        let ret_sort = self.smt_sort_str_for_type(ret_ty, aliases)?;
        let fname_smt = smt_ident(&f.name);

        let param_bound_vars: BTreeSet<String> = f.params.iter().map(|p| p.name.clone()).collect();
        if !is_rec {
            let body = with_active_adt_vars(&param_adts, || {
                with_active_bound_vars(&param_bound_vars, || {
                    encode_block_with_float_env_and_aliases(
                        &f.body,
                        &BTreeMap::new(),
                        &param_floats,
                        float_fns,
                        fn_param_sorts,
                        aliases,
                        None,
                    )
                })
            })?;
            return Ok(format!(
                "(define-fun {} ({}) {} {})",
                fname_smt,
                param_decls.join(" "),
                ret_sort,
                body
            ));
        }

        // Recursive ADT function: emit `(declare-fun ...)` + constructor-triggered arm axioms!
        let Some(tail) = f.body.tail.as_deref() else {
            return Err(format!("recursive ADT pure fn `{}` needs tail match", f.name));
        };
        if !f.body.stmts.is_empty() {
            return Err(format!("recursive ADT pure fn `{}` must be a top-level match", f.name));
        }
        let ExprKind::Match { scrutinee, arms } = &tail.kind else {
            return Err(format!("recursive ADT pure fn `{}` must match an ADT param", f.name));
        };
        let ExprKind::Ident(sc_param_name) = &scrutinee.kind else {
            return Err(format!("recursive ADT pure fn `{}` match scrutinee must be a param", f.name));
        };
        let Some((sc_idx, sc_param)) = f
            .params
            .iter()
            .enumerate()
            .find(|(_, p)| &p.name == sc_param_name)
        else {
            return Err(format!("match scrutinee `{}` is not a parameter of `{}`", sc_param_name, f.name));
        };
        let Some(sc_enum_name) = self.adt_name_for_type(&sc_param.ty, aliases) else {
            return Err(format!("match scrutinee `{}` is not an ADT enum", sc_param_name));
        };

        let mut out = format!(
            "(declare-fun {} ({}) {})\n",
            fname_smt,
            param_sorts.join(" "),
            ret_sort
        );

        let mut covered_variants: BTreeSet<String> = BTreeSet::new();
        for arm in arms {
            if arm.guard.is_some() || arm.patterns.len() != 1 {
                return Err(format!("complex match arm in recursive ADT fn `{}`", f.name));
            }
            let pat = &arm.patterns[0];
            let (vname, field_bind_names): (String, Vec<Option<String>>) = match pat {
                Pattern::Ident(v, _) => {
                    if let Some(vi) = self.lookup_qualified(&sc_enum_name, v) {
                        if !vi.field_sorts.is_empty() {
                            return Err("nullary pattern for payload variant".into());
                        }
                        (v.clone(), vec![])
                    } else {
                        return Err(format!("wildcard/catchall arm `{}` in recursive ADT fn `{}`", v, f.name));
                    }
                }
                Pattern::Variant { name, binding, .. } => {
                    let short = name.rsplit('.').next().unwrap_or(name).to_string();
                    let binds = match binding {
                        Some(b) if b != "_" => vec![Some(b.clone())],
                        Some(_) => vec![None],
                        None => vec![],
                    };
                    (short, binds)
                }
                Pattern::VariantMulti { name, patterns, .. } => {
                    let short = name.rsplit('.').next().unwrap_or(name).to_string();
                    let mut binds = Vec::with_capacity(patterns.len());
                    for sp in patterns {
                        match sp {
                            Pattern::Ident(b, _) if b != "_" => binds.push(Some(b.clone())),
                            Pattern::Wildcard(_) | Pattern::Ident(_, _) => binds.push(None),
                            _ => return Err("nested pattern in top-level recursive ADT match arm".into()),
                        }
                    }
                    (short, binds)
                }
                _ => return Err(format!("unsupported pattern in recursive ADT fn `{}`", f.name)),
            };
            let Some(vi) = self.lookup_qualified(&sc_enum_name, &vname) else {
                return Err(format!("unknown variant `{}.{}`", sc_enum_name, vname));
            };
            if field_bind_names.len() != vi.field_sorts.len() {
                return Err(format!(
                    "variant `{}.{}` arity mismatch in SMT axiom",
                    sc_enum_name, vname
                ));
            }
            covered_variants.insert(vname.clone());

            let mut qvars: Vec<String> = Vec::new();
            let mut ctor_arg_syms: Vec<String> = Vec::new();
            let mut arm_subst: BTreeMap<String, String> = BTreeMap::new();
            let mut shadowed_params: BTreeSet<String> = BTreeSet::new();
            let mut arm_adt_vars = param_adts.clone();
            let mut arm_bound_vars = param_bound_vars.clone();
            for (idx, (fsort, bopt)) in vi
                .field_sorts
                .iter()
                .zip(field_bind_names.iter())
                .enumerate()
            {
                let sym = match bopt {
                    Some(b) => {
                        shadowed_params.insert(b.clone());
                        // If a pattern payload binder shares the name of ANY parameter of `f`
                        // (including `sc_param_name`), allocate a fresh SMT symbol so `qvars`
                        // never duplicates a binder and `arm_subst` keeps the payload shadowed
                        // over the outer parameter.
                        let s = if f.params.iter().any(|p| p.name == *b) {
                            format!("__tn_adt_p_{}_{}", idx, sanitize_adt_sym(b))
                        } else {
                            smt_ident(b)
                        };
                        arm_subst.insert(b.clone(), s.clone());
                        arm_bound_vars.insert(b.clone());
                        arm_adt_vars.remove(b);
                        if let Some(Some(en)) = vi.field_enum_refs.get(idx) {
                            arm_adt_vars.insert(b.clone(), en.clone());
                            arm_adt_vars.insert(s.clone(), en.clone());
                        }
                        s
                    }
                    None => format!("__tn_adt_w_{}", idx),
                };
                qvars.push(format!("({} {})", sym, fsort));
                ctor_arg_syms.push(sym);
            }
            let ctor_term = if ctor_arg_syms.is_empty() {
                vi.ctor_sym.clone()
            } else {
                format!("({} {})", vi.ctor_sym, ctor_arg_syms.join(" "))
            };
            // Soundness guard (R3 #1): NEVER overwrite a pattern payload binding that shadowed
            // `sc_param_name` (otherwise `Step(t, e) => !f(t)` would rewrite to `!f(Step(t, e))`!).
            if !shadowed_params.contains(sc_param_name) {
                arm_subst.insert(sc_param_name.clone(), ctor_term.clone());
            }

            let mut call_args = Vec::with_capacity(f.params.len());
            for (pidx, p) in f.params.iter().enumerate() {
                if pidx == sc_idx {
                    call_args.push(ctor_term.clone());
                } else {
                    let psym = smt_ident(&p.name);
                    qvars.push(format!("({} {})", psym, param_sorts[pidx]));
                    call_args.push(psym);
                }
            }
            let lhs = format!("({} {})", fname_smt, call_args.join(" "));
            let rhs = with_active_adt_vars(&arm_adt_vars, || {
                with_active_bound_vars(&arm_bound_vars, || {
                    encode_expr_with_mode(
                        &arm.body,
                        &arm_subst,
                        &param_floats,
                        float_fns,
                        fn_param_sorts,
                        aliases,
                        None,
                        BlockMode::ValueExpr,
                    )
                })
            })?;
            if qvars.is_empty() {
                out.push_str(&format!("(assert (= {} {}))\n", lhs, rhs));
            } else {
                out.push_str(&format!(
                    "(assert (forall ({}) (! (= {} {}) :pattern ({}))))\n",
                    qvars.join(" "),
                    lhs,
                    rhs,
                    lhs
                ));
            }
        }
        if covered_variants.is_empty() {
            return Err(format!("no arms encoded for recursive ADT fn `{}`", f.name));
        }
        Ok(out)
    }
}
