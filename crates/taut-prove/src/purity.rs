//! Single-source automatic private purity inference shared across `taut-verify` and
//! `taut-prove::lean4` (`D-78` Phase 3A.1).
//!
//! Module-local private functions (`!is_pub`, non-`async`, non-`inout`, no declared effects,
//! no impure builtins/externs/`unsafe`/`await`) are inferred pure via a conservative call-graph
//! fixed point using `AstVisitor<'ast>` and `taut_syntax::builtins::lookup_builtin_decl`.
//! Public (`pub fn`) functions without `pure` preserve their explicit API purity boundary.

use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::builtins::lookup_builtin_decl;
use taut_syntax::*;

const BUILTIN_PURE_METHODS: &[&str] = &[
    "len",
    "is_empty",
    "is_some",
    "is_none",
    "is_ok",
    "is_err",
    "unwrap_or",
    "byte_at",
    "to_bytes",
    "ok",
    "err",
    "ok_or",
    "abs",
    "min",
    "max",
    "clamp",
    "sqrt",
    "floor",
    "ceil",
    "round",
    "contains",
    "has",
    "get",
    "get_or",
    "peek",
];

/// Pre-indexed AST/checker symbol tables consumed by [`infer_private_pure_fns_with_tables`].
pub struct PurityTables<'a> {
    pub fn_is_pure: &'a BTreeMap<String, bool>,
    pub overloaded_fns: &'a BTreeSet<String>,
    pub extern_fn_names: &'a BTreeSet<String>,
    pub record_names: &'a BTreeSet<String>,
    pub enum_variant_names: &'a BTreeSet<String>,
    pub pure_method_names: &'a BTreeSet<String>,
}

/// Builds the canonical pure-method name set from `BUILTIN_PURE_METHODS` and a sequence of
/// `(method_name, is_pure_and_non_inout)` declarations. A method name is pure iff at least one
/// known declaration (or builtin entry) is pure and NO known declaration with that name is impure
/// or takes `inout self`.
pub fn build_pure_method_name_set<'a>(
    methods: impl IntoIterator<Item = (&'a str, bool)>,
) -> BTreeSet<String> {
    let mut pure_names: BTreeSet<String> = BUILTIN_PURE_METHODS
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    let mut impure_names: BTreeSet<String> = BTreeSet::new();
    for (mname, is_pure) in methods {
        if is_pure {
            pure_names.insert(mname.to_string());
        } else {
            impure_names.insert(mname.to_string());
        }
    }
    for bad in &impure_names {
        pure_names.remove(bad);
    }
    pure_names
}

/// Standalone fixed-point private purity inference directly from a [`Program`] AST.
/// Used by `taut-prove::lean4` when invoked without a precomputed `taut-verify` set.
pub fn infer_private_pure_fns(program: &Program) -> BTreeSet<String> {
    let mut fn_is_pure: BTreeMap<String, bool> = BTreeMap::new();
    let mut fn_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut extern_fn_names: BTreeSet<String> = BTreeSet::new();
    let mut record_names: BTreeSet<String> = BTreeSet::new();
    let mut enum_variant_names: BTreeSet<String> = BTreeSet::new();
    let mut method_flags: Vec<(&str, bool)> = Vec::new();

    for item in &program.items {
        match item {
            Item::Fn(f) => {
                *fn_counts.entry(f.name.clone()).or_insert(0) += 1;
                fn_is_pure.entry(f.name.clone()).or_insert(f.is_pure);
            }
            Item::ExternFn(ef) => {
                extern_fn_names.insert(ef.name.clone());
            }
            Item::Record(r) => {
                record_names.insert(r.name.clone());
                if let Some(short) = r.name.rsplit('.').next() {
                    record_names.insert(short.to_string());
                }
            }
            Item::Enum(en) => {
                let short_en = en.name.rsplit('.').next().unwrap_or(en.name.as_str());
                for v in &en.variants {
                    enum_variant_names.insert(v.name.clone());
                    enum_variant_names.insert(format!("{}.{}", en.name, v.name));
                    enum_variant_names.insert(format!("{}.{}", short_en, v.name));
                }
            }
            Item::Impl(imp) => {
                for m in &imp.methods {
                    let ok = m.is_pure && !m.params.first().is_some_and(|p| p.is_inout);
                    method_flags.push((m.name.as_str(), ok));
                }
            }
            Item::Interface(iface) => {
                for m in &iface.methods {
                    let ok = m.is_pure && !m.params.first().is_some_and(|p| p.is_inout);
                    method_flags.push((m.name.as_str(), ok));
                }
            }
            _ => {}
        }
    }

    let overloaded_fns: BTreeSet<String> = fn_counts
        .into_iter()
        .filter_map(|(k, n)| (n > 1).then_some(k))
        .collect();
    let pure_method_names = build_pure_method_name_set(method_flags);
    let tables = PurityTables {
        fn_is_pure: &fn_is_pure,
        overloaded_fns: &overloaded_fns,
        extern_fn_names: &extern_fn_names,
        record_names: &record_names,
        enum_variant_names: &enum_variant_names,
        pure_method_names: &pure_method_names,
    };
    infer_private_pure_fns_with_tables(program, &tables)
}

/// Fixed-point private purity inference parameterized by pre-indexed symbol tables.
/// Called directly by `taut-verify::checker::purity_ghost` and [`infer_private_pure_fns`].
pub fn infer_private_pure_fns_with_tables(
    program: &Program,
    tables: &PurityTables<'_>,
) -> BTreeSet<String> {
    let mut candidates: BTreeSet<String> = BTreeSet::new();
    let mut cand_decls: BTreeMap<String, &FnDecl> = BTreeMap::new();
    for item in &program.items {
        if let Item::Fn(f) = item {
            if f.is_pub
                || f.is_pure
                || f.is_async
                || f.is_ghost
                || f.name == "main"
                || !f.effects.is_empty()
                || f.params.iter().any(|p| p.is_inout)
                || tables.overloaded_fns.contains(&f.name)
                || f.attrs.iter().any(|a| {
                    matches!(
                        a.name.as_str(),
                        "test" | "bench" | "gpu.kernel" | "ffi.export" | "proof.fn"
                    )
                })
            {
                continue;
            }
            candidates.insert(f.name.clone());
            cand_decls.insert(f.name.clone(), f);
        }
    }

    if candidates.is_empty() {
        return candidates;
    }

    loop {
        let mut removed = Vec::new();
        for name in &candidates {
            if let Some(f) = cand_decls.get(name)
                && !block_is_pure(&f.body, &candidates, tables)
            {
                removed.push(name.clone());
            }
        }
        if removed.is_empty() {
            break;
        }
        for r in removed {
            candidates.remove(&r);
        }
    }
    candidates
}

struct PurityVisitor<'a> {
    candidates: &'a BTreeSet<String>,
    tables: &'a PurityTables<'a>,
    cur_impl_type: Option<&'a str>,
    method_candidates: Option<&'a BTreeSet<(String, String)>>,
    ok: bool,
}

impl<'ast> AstVisitor<'ast> for PurityVisitor<'_> {
    fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
    fn visit_pattern(&mut self, _pat: &'ast Pattern) {}

    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        if !self.ok {
            return;
        }
        match stmt {
            Stmt::Defer { .. } => self.ok = false,
            Stmt::Continue { .. } | Stmt::Ghost { .. } => {}
            Stmt::Assert { cond, .. } => self.visit_expr(cond),
            Stmt::While { cond, body, .. } => {
                self.visit_expr(cond);
                self.visit_block(body);
            }
            Stmt::For {
                iter, step, body, ..
            } => {
                self.visit_expr(iter);
                if let Some(s) = step {
                    self.visit_expr(s);
                }
                self.visit_block(body);
            }
            _ => walk_stmt(self, stmt),
        }
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        if !self.ok {
            return;
        }
        match &expr.kind {
            ExprKind::Call { callee, args } => {
                for a in args {
                    self.visit_expr(&a.value);
                    if !self.ok {
                        return;
                    }
                }
                let base_callee = match &callee.kind {
                    ExprKind::GenericInst { expr: inner, .. } => inner.as_ref(),
                    _ => callee.as_ref(),
                };
                match &base_callee.kind {
                    ExprKind::Ident(fname) => {
                        if self.tables.extern_fn_names.contains(fname)
                            || matches!(fname.as_str(), "print" | "println" | "eprintln")
                        {
                            self.ok = false;
                            return;
                        }
                        if matches!(fname.as_str(), "Some" | "Ok" | "Err")
                            || self.tables.enum_variant_names.contains(fname)
                            || self.tables.record_names.contains(fname)
                        {
                            return;
                        }
                        if let Some(&target_is_pure) = self.tables.fn_is_pure.get(fname) {
                            if !(target_is_pure || self.candidates.contains(fname)) {
                                self.ok = false;
                            }
                            return;
                        }
                        if !lookup_builtin_decl(fname).is_some_and(|b| b.is_pure) {
                            self.ok = false;
                        }
                    }
                    ExprKind::Field { target, field } => {
                        if let ExprKind::Ident(tname) = &target.kind {
                            let q = format!("{}.{}", tname, field);
                            if self.tables.enum_variant_names.contains(&q) {
                                return;
                            }
                            if tname == "self"
                                && let Some(imp_ty) = self.cur_impl_type
                                && let Some(mcands) = self.method_candidates
                                && mcands.contains(&(imp_ty.to_string(), field.clone()))
                            {
                                return;
                            }
                        }
                        self.visit_expr(target);
                        if !self.tables.pure_method_names.contains(field) {
                            self.ok = false;
                        }
                    }
                    _ => self.ok = false,
                }
            }
            ExprKind::Quantifier { lo, hi, body, .. } => {
                self.visit_expr(lo);
                self.visit_expr(hi);
                self.visit_expr(body);
            }
            ExprKind::Unsafe(_)
            | ExprKind::Await(_)
            | ExprKind::Comptime(_)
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

fn block_is_pure(blk: &Block, candidates: &BTreeSet<String>, tables: &PurityTables<'_>) -> bool {
    let mut v = PurityVisitor {
        candidates,
        tables,
        cur_impl_type: None,
        method_candidates: None,
        ok: true,
    };
    v.visit_block(blk);
    v.ok
}

fn impl_target_head_name(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Named { name, .. } => name.clone(),
        _ => ty.display_name(),
    }
}

/// Fixed-point purity inference for module-local private (`!is_pub`) non-`inout` inherent `impl`
/// methods, complementing [`infer_private_pure_fns_with_tables`].
pub fn infer_private_pure_methods_with_tables(
    program: &Program,
    tables: &PurityTables<'_>,
    inferred_pure_fns: &BTreeSet<String>,
) -> BTreeSet<(String, String)> {
    let mut method_counts: BTreeMap<(String, String), usize> = BTreeMap::new();
    for item in &program.items {
        if let Item::Impl(imp) = item
            && imp.interface.is_none()
        {
            let tname = impl_target_head_name(&imp.target_ty);
            for m in &imp.methods {
                *method_counts.entry((tname.clone(), m.name.clone())).or_insert(0) += 1;
            }
        }
    }
    let mut candidates: BTreeSet<(String, String)> = BTreeSet::new();
    let mut cand_decls: BTreeMap<(String, String), &FnDecl> = BTreeMap::new();
    for item in &program.items {
        if let Item::Impl(imp) = item
            && imp.interface.is_none()
        {
            let tname = impl_target_head_name(&imp.target_ty);
            for m in &imp.methods {
                let key = (tname.clone(), m.name.clone());
                if m.is_pub
                    || m.is_pure
                    || m.is_async
                    || m.is_ghost
                    || !m.effects.is_empty()
                    || m.params.iter().any(|p| p.is_inout)
                    || method_counts.get(&key).copied().unwrap_or(0) > 1
                    || m.attrs.iter().any(|a| {
                        matches!(
                            a.name.as_str(),
                            "test" | "bench" | "gpu.kernel" | "ffi.export" | "proof.fn"
                        )
                    })
                {
                    continue;
                }
                candidates.insert(key.clone());
                cand_decls.insert(key, m);
            }
        }
    }
    if candidates.is_empty() {
        return candidates;
    }
    loop {
        let mut removed = Vec::new();
        for key in &candidates {
            if let Some(m) = cand_decls.get(key) {
                let mut v = PurityVisitor {
                    candidates: inferred_pure_fns,
                    tables,
                    cur_impl_type: Some(key.0.as_str()),
                    method_candidates: Some(&candidates),
                    ok: true,
                };
                v.visit_block(&m.body);
                if !v.ok {
                    removed.push(key.clone());
                }
            }
        }
        if removed.is_empty() {
            break;
        }
        for r in removed {
            candidates.remove(&r);
        }
    }
    candidates
}

/// Standalone private pure inherent-method inference directly from a [`Program`] AST.
pub fn infer_private_pure_methods(program: &Program) -> BTreeSet<(String, String)> {
    let inferred_fns = infer_private_pure_fns(program);
    let mut fn_is_pure: BTreeMap<String, bool> = BTreeMap::new();
    let mut fn_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut extern_fn_names: BTreeSet<String> = BTreeSet::new();
    let mut record_names: BTreeSet<String> = BTreeSet::new();
    let mut enum_variant_names: BTreeSet<String> = BTreeSet::new();
    let mut method_flags: Vec<(&str, bool)> = Vec::new();
    for item in &program.items {
        match item {
            Item::Fn(f) => {
                *fn_counts.entry(f.name.clone()).or_insert(0) += 1;
                fn_is_pure.entry(f.name.clone()).or_insert(f.is_pure);
            }
            Item::ExternFn(ef) => {
                extern_fn_names.insert(ef.name.clone());
            }
            Item::Record(r) => {
                record_names.insert(r.name.clone());
                if let Some(short) = r.name.rsplit('.').next() {
                    record_names.insert(short.to_string());
                }
            }
            Item::Enum(en) => {
                let short_en = en.name.rsplit('.').next().unwrap_or(en.name.as_str());
                for v in &en.variants {
                    enum_variant_names.insert(v.name.clone());
                    enum_variant_names.insert(format!("{}.{}", en.name, v.name));
                    enum_variant_names.insert(format!("{}.{}", short_en, v.name));
                }
            }
            Item::Impl(imp) => {
                for m in &imp.methods {
                    let ok = m.is_pure && !m.params.first().is_some_and(|p| p.is_inout);
                    method_flags.push((m.name.as_str(), ok));
                }
            }
            Item::Interface(iface) => {
                for m in &iface.methods {
                    let ok = m.is_pure && !m.params.first().is_some_and(|p| p.is_inout);
                    method_flags.push((m.name.as_str(), ok));
                }
            }
            _ => {}
        }
    }
    let overloaded_fns: BTreeSet<String> = fn_counts
        .into_iter()
        .filter_map(|(k, n)| (n > 1).then_some(k))
        .collect();
    let pure_method_names = build_pure_method_name_set(method_flags);
    let tables = PurityTables {
        fn_is_pure: &fn_is_pure,
        overloaded_fns: &overloaded_fns,
        extern_fn_names: &extern_fn_names,
        record_names: &record_names,
        enum_variant_names: &enum_variant_names,
        pure_method_names: &pure_method_names,
    };
    infer_private_pure_methods_with_tables(program, &tables, &inferred_fns)
}
