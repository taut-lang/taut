//! Compositional `old(...)` expression rewriting & scoped validation for SMT encoding (`D-78` Phase 3A.3).
//!
//! Translates arbitrary pure expressions inside `old(e)` (`old(x)`, `old(x.field)`,
//! `old(len(self.files))`, `old(self.a + self.b)`, `old(self.items[i])`, `old(f(self.x))`,
//! `old(if c { a } else { b })`, etc.) by rewriting every free `inout` root variable `v` to its
//! entry-state snapshot `old__v`, while keeping locally bound variables, immutable parameters /
//! constants, pure function names, and type/constructor names intact, and failing closed on
//! impure expressions, `result`, or missing entry snapshots.

use super::*;
use std::cell::RefCell;

#[derive(Clone, Default)]
pub(in crate::smt) struct ActiveOldScope {
    pub(in crate::smt) old_roots: BTreeSet<String>,
    pub(in crate::smt) immutable_vars: BTreeSet<String>,
    pub(in crate::smt) declared_vars: BTreeSet<String>,
}

thread_local! {
    static ACTIVE_OLD_SCOPE: RefCell<Option<ActiveOldScope>> = const { RefCell::new(None) };
    static ACTIVE_LOCAL_BINDERS: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
}

pub(in crate::smt) fn with_active_old_scope<R>(
    old_roots: &BTreeSet<String>,
    immutable_vars: &BTreeSet<String>,
    declared_vars: &BTreeSet<String>,
    f: impl FnOnce() -> R,
) -> R {
    struct Reset(Option<ActiveOldScope>);
    impl Drop for Reset {
        fn drop(&mut self) {
            ACTIVE_OLD_SCOPE.with(|cell| {
                *cell.borrow_mut() = self.0.take();
            });
        }
    }
    let next = ActiveOldScope {
        old_roots: old_roots.clone(),
        immutable_vars: immutable_vars.clone(),
        declared_vars: declared_vars.clone(),
    };
    let prev = ACTIVE_OLD_SCOPE.with(|cell| cell.borrow_mut().replace(next));
    let _reset = Reset(prev);
    f()
}

pub(in crate::smt) fn with_active_local_binders<R>(binders: &[String], f: impl FnOnce() -> R) -> R {
    if binders.is_empty() {
        return f();
    }
    struct Pop(usize);
    impl Drop for Pop {
        fn drop(&mut self) {
            ACTIVE_LOCAL_BINDERS.with(|cell| {
                let mut v = cell.borrow_mut();
                let new_len = v.len().saturating_sub(self.0);
                v.truncate(new_len);
            });
        }
    }
    ACTIVE_LOCAL_BINDERS.with(|cell| {
        cell.borrow_mut().extend(binders.iter().cloned());
    });
    let _pop = Pop(binders.len());
    f()
}

/// Extracts `inout` root variable names from explicit `old_roots` plus any declared entry-state
/// snapshot symbols (`old__*`, `__len__old__*`, `__arr__old__*`, `__set__old__*`).
pub(in crate::smt) fn derive_old_roots(
    explicit_roots: &BTreeSet<String>,
    vars: &BTreeMap<String, SmtSort>,
    adt_vars: &BTreeMap<String, String>,
) -> BTreeSet<String> {
    let mut roots = explicit_roots.clone();
    let mut add_from_rest = |rest: &str| {
        if rest.is_empty() {
            return;
        }
        roots.insert(rest.to_string());
        if let Some(after_up) = rest.strip_prefix("__up_") {
            let digits_len = after_up
                .bytes()
                .take_while(|b| b.is_ascii_digit())
                .count();
            if digits_len > 0 {
                roots.insert(format!("__up_{}", &after_up[..digits_len]));
            }
        } else if !rest.starts_with("__") {
            if let Some((head, _)) = rest.split_once('.') {
                if !head.is_empty() {
                    roots.insert(head.to_string());
                }
            } else if let Some((head, _)) = rest.split_once("__") {
                if !head.is_empty() {
                    roots.insert(head.to_string());
                }
            }
        }
    };
    for k in vars.keys().chain(adt_vars.keys()) {
        for pfx in [
            "__len__old__",
            "__arr__old__",
            "__set__old__",
            "__view__old__",
            "old__",
        ] {
            if let Some(rest) = k.strip_prefix(pfx) {
                add_from_rest(rest);
                break;
            }
        }
    }
    roots
}

fn scope_has_declared(scope: &ActiveOldScope, key: &str) -> bool {
    scope.declared_vars.contains(key) || scope.declared_vars.contains(&smt_ident(key))
}

fn is_static_type_or_ctor_call(
    target: &Expr,
    field: &str,
    arg_count: usize,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
) -> bool {
    if is_ghost_view_ctor_target(target, field, arg_count) {
        return true;
    }
    if (field == "from" || field == "new") && arg_count == 1 {
        let dname = match &target.kind {
            ExprKind::Ident(n) => Some(n.as_str()),
            ExprKind::GenericInst { expr: inner, .. } => match &inner.kind {
                ExprKind::Ident(n) => Some(n.as_str()),
                _ => None,
            },
            _ => None,
        };
        if let Some(n) = dname
            && type_aliases.get(n).is_some_and(|ta| ta.is_distinct)
        {
            return true;
        }
    }
    if field == "from_raw" && arg_count == 1 && matches!(&target.kind, ExprKind::Ident(n) if n.chars().next().is_some_and(|c| c.is_ascii_uppercase())) {
        return true;
    }
    if let ExprKind::Ident(ename) = &target.kind
        && super::adt::active_adt_registry()
            .is_some_and(|reg| reg.lookup_qualified(ename, field).is_some())
    {
        return true;
    }
    false
}

fn collect_pat_bound_names(pat: &Pattern, out: &mut Vec<String>) {
    match pat {
        Pattern::Ident(s, _) => {
            if s != "_" {
                out.push(s.clone());
            }
        }
        Pattern::Variant {
            binding: Some(b), ..
        } => {
            if b != "_" {
                out.push(b.clone());
            }
        }
        Pattern::VariantMulti { patterns, .. } | Pattern::Tuple(patterns, _) => {
            for p in patterns {
                collect_pat_bound_names(p, out);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_pat_bound_names(p, out);
            }
        }
        Pattern::Bind { name, pat, .. } => {
            if name != "_" {
                out.push(name.clone());
            }
            collect_pat_bound_names(pat, out);
        }
        _ => {}
    }
}

/// Rewrites the inner expression of `old(inner)` into an equivalent pure AST expression whose
/// `inout` root references point to their entry-state `old__*` snapshot symbols.
///
/// Fails closed with a descriptive `Err(...)` whenever `inner` contains:
/// - `result`,
/// - an impure or unsupported expression/statement (assignments, loops, `await`, `?`, closures, etc.),
/// - a mutable variable or field/length/array whose entry-state snapshot was not seeded in the active `SmtQuery`.
pub(in crate::smt) fn rewrite_old_inner_expr(
    inner: &Expr,
    subst: &BTreeMap<String, String>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
) -> Result<Expr, String> {
    let scope = ACTIVE_OLD_SCOPE.with(|cell| cell.borrow().clone());
    let mut local_bound: BTreeSet<String> = ACTIVE_LOCAL_BINDERS.with(|cell| {
        cell.borrow().iter().cloned().collect()
    });
    let rewritten = rewrite_expr_rec(inner, subst, type_aliases, scope.as_ref(), &mut local_bound)?;
    if let Some(ref sc) = scope {
        validate_rewritten_old_snapshots(&rewritten, subst, sc)?;
    }
    Ok(rewritten)
}

fn rewrite_expr_rec(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
    scope: Option<&ActiveOldScope>,
    local_bound: &mut BTreeSet<String>,
) -> Result<Expr, String> {
    let sp = expr.span;
    let id = expr.id;
    let mk = |kind: ExprKind| Expr { kind, span: sp, id };
    match &expr.kind {
        ExprKind::Int(_)
        | ExprKind::UnitValue { .. }
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::CStr(_)
        | ExprKind::ByteStr(_) => Ok(expr.clone()),
        ExprKind::Old(nested) => {
            // Nested `old(old(e))` is idempotent.
            rewrite_expr_rec(nested, subst, type_aliases, scope, local_bound)
        }
        ExprKind::Ident(s) => {
            if s == "result" {
                return Err("`result` cannot appear inside `old(...)` in SMT".into());
            }
            if s == "None"
                || local_bound.contains(s)
                || s.starts_with("old__")
                || s.starts_with("__len__old__")
                || s.starts_with("__arr__old__")
                || s.starts_with("__set__old__")
                || s.starts_with("__view__old__")
            {
                return Ok(expr.clone());
            }
            let eff = subst.get(s).map(String::as_str).unwrap_or(s.as_str());
            if eff.starts_with('(') || eff.starts_with("__tn_") {
                return Ok(expr.clone());
            }
            if let Some(sc) = scope {
                if sc.old_roots.contains(eff) {
                    return Ok(mk(ExprKind::Ident(format!("old__{}", eff))));
                }
                if sc.old_roots.contains(s) {
                    return Ok(mk(ExprKind::Ident(format!("old__{}", s))));
                }
                if sc.immutable_vars.contains(s) || sc.immutable_vars.contains(eff) {
                    return Ok(expr.clone());
                }
                if super::adt::active_adt_registry()
                    .is_some_and(|r| r.lookup_variant(s).is_some_and(|vi| vi.field_sorts.is_empty()))
                {
                    return Ok(expr.clone());
                }
                Err(format!(
                    "variable `{}` has no `old(...)` entry-state snapshot in SMT",
                    s
                ))
            } else {
                if super::adt::active_adt_registry()
                    .is_some_and(|r| r.lookup_variant(s).is_some_and(|vi| vi.field_sorts.is_empty()))
                {
                    return Ok(expr.clone());
                }
                Ok(mk(ExprKind::Ident(format!("old__{}", eff))))
            }
        }
        ExprKind::Field { target, field } => {
            if let ExprKind::Ident(ename) = &target.kind
                && super::adt::active_adt_registry().is_some_and(|reg| {
                    reg.lookup_qualified(ename, field)
                        .is_some_and(|vi| vi.field_sorts.is_empty())
                })
            {
                return Ok(expr.clone());
            }
            let nt = rewrite_expr_rec(target, subst, type_aliases, scope, local_bound)?;
            Ok(mk(ExprKind::Field {
                target: Box::new(nt),
                field: field.clone(),
            }))
        }
        ExprKind::TupleIndex { target, index } => {
            let nt = rewrite_expr_rec(target, subst, type_aliases, scope, local_bound)?;
            Ok(mk(ExprKind::TupleIndex {
                target: Box::new(nt),
                index: *index,
            }))
        }
        ExprKind::Index { target, index } => {
            let nt = rewrite_expr_rec(target, subst, type_aliases, scope, local_bound)?;
            let ni = rewrite_expr_rec(index, subst, type_aliases, scope, local_bound)?;
            Ok(mk(ExprKind::Index {
                target: Box::new(nt),
                index: Box::new(ni),
            }))
        }
        ExprKind::Unary { op, expr: inner_e } => {
            let ni = rewrite_expr_rec(inner_e, subst, type_aliases, scope, local_bound)?;
            Ok(mk(ExprKind::Unary {
                op: *op,
                expr: Box::new(ni),
            }))
        }
        ExprKind::Binary { op, left, right } => {
            let nl = rewrite_expr_rec(left, subst, type_aliases, scope, local_bound)?;
            let nr = rewrite_expr_rec(right, subst, type_aliases, scope, local_bound)?;
            Ok(mk(ExprKind::Binary {
                op: *op,
                left: Box::new(nl),
                right: Box::new(nr),
            }))
        }
        ExprKind::Cast {
            expr: inner_e,
            ty,
            mode,
        } => {
            let ni = rewrite_expr_rec(inner_e, subst, type_aliases, scope, local_bound)?;
            Ok(mk(ExprKind::Cast {
                expr: Box::new(ni),
                ty: ty.clone(),
                mode: *mode,
            }))
        }
        ExprKind::MatchPred {
            scrutinee,
            patterns,
        } => {
            let ns = rewrite_expr_rec(scrutinee, subst, type_aliases, scope, local_bound)?;
            Ok(mk(ExprKind::MatchPred {
                scrutinee: Box::new(ns),
                patterns: patterns.clone(),
            }))
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            let Some(eb) = else_branch.as_deref() else {
                return Err("`if` without `else` is unsupported inside `old(...)` in SMT".into());
            };
            let nc = rewrite_expr_rec(cond, subst, type_aliases, scope, local_bound)?;
            let nt = rewrite_pure_block_rec(then_block, subst, type_aliases, scope, local_bound)?;
            let ne = rewrite_expr_rec(eb, subst, type_aliases, scope, local_bound)?;
            Ok(mk(ExprKind::If {
                cond: Box::new(nc),
                then_block: nt,
                else_branch: Some(Box::new(ne)),
            }))
        }
        ExprKind::Match { scrutinee, arms } => {
            let ns = rewrite_expr_rec(scrutinee, subst, type_aliases, scope, local_bound)?;
            let mut narms = Vec::with_capacity(arms.len());
            for arm in arms {
                let mut binds = Vec::new();
                for p in &arm.patterns {
                    collect_pat_bound_names(p, &mut binds);
                }
                let mut inserted = Vec::new();
                for b in binds {
                    if local_bound.insert(b.clone()) {
                        inserted.push(b);
                    }
                }
                let ng = arm
                    .guard
                    .as_ref()
                    .map(|g| rewrite_expr_rec(g, subst, type_aliases, scope, local_bound))
                    .transpose();
                let nb = ng.and_then(|g| {
                    rewrite_expr_rec(&arm.body, subst, type_aliases, scope, local_bound)
                        .map(|b| (g, b))
                });
                for b in inserted {
                    local_bound.remove(&b);
                }
                let (ng, nb) = nb?;
                narms.push(MatchArm {
                    patterns: arm.patterns.clone(),
                    guard: ng,
                    body: nb,
                    span: arm.span,
                });
            }
            Ok(mk(ExprKind::Match {
                scrutinee: Box::new(ns),
                arms: narms,
            }))
        }
        ExprKind::Block(blk) => {
            let nb = rewrite_pure_block_rec(blk, subst, type_aliases, scope, local_bound)?;
            Ok(mk(ExprKind::Block(nb)))
        }
        ExprKind::Wrapping(blk) => {
            let nb = rewrite_pure_block_rec(blk, subst, type_aliases, scope, local_bound)?;
            Ok(mk(ExprKind::Wrapping(nb)))
        }
        ExprKind::Quantifier {
            is_forall,
            var,
            var_ty,
            triggers,
            lo,
            hi,
            body,
        } => {
            let nlo = if var_ty.is_none() {
                rewrite_expr_rec(lo, subst, type_aliases, scope, local_bound)?
            } else {
                (**lo).clone()
            };
            let nhi = if var_ty.is_none() {
                rewrite_expr_rec(hi, subst, type_aliases, scope, local_bound)?
            } else {
                (**hi).clone()
            };
            let inserted = local_bound.insert(var.clone());
            let res = (|| -> Result<(Vec<Expr>, Expr), String> {
                let mut ntrigs = Vec::with_capacity(triggers.len());
                for t in triggers {
                    ntrigs.push(rewrite_expr_rec(t, subst, type_aliases, scope, local_bound)?);
                }
                let nbody = rewrite_expr_rec(body, subst, type_aliases, scope, local_bound)?;
                Ok((ntrigs, nbody))
            })();
            if inserted {
                local_bound.remove(var);
            }
            let (ntrigs, nbody) = res?;
            Ok(mk(ExprKind::Quantifier {
                is_forall: *is_forall,
                var: var.clone(),
                var_ty: var_ty.clone(),
                triggers: ntrigs,
                lo: Box::new(nlo),
                hi: Box::new(nhi),
                body: Box::new(nbody),
            }))
        }
        ExprKind::Call { callee, args } => {
            let new_callee = if is_list_view_call(callee, args.len()) {
                (**callee).clone()
            } else {
                match &callee.kind {
                    ExprKind::Ident(_) => (**callee).clone(),
                    ExprKind::Field { target, field } => {
                        if is_static_type_or_ctor_call(target, field, args.len(), type_aliases) {
                            (**callee).clone()
                        } else {
                            let nt = rewrite_expr_rec(target, subst, type_aliases, scope, local_bound)?;
                            Expr {
                                kind: ExprKind::Field {
                                    target: Box::new(nt),
                                    field: field.clone(),
                                },
                                span: callee.span,
                                id: callee.id,
                            }
                        }
                    }
                    _ => {
                        return Err("unsupported indirect call inside `old(...)` in SMT".into());
                    }
                }
            };
            let mut nargs = Vec::with_capacity(args.len());
            for a in args {
                let nv = rewrite_expr_rec(&a.value, subst, type_aliases, scope, local_bound)?;
                nargs.push(CallArg {
                    name: a.name.clone(),
                    value: nv,
                });
            }
            Ok(mk(ExprKind::Call {
                callee: Box::new(new_callee),
                args: nargs,
            }))
        }
        ExprKind::RecordLit {
            name,
            version,
            fields,
        } => {
            let mut nfields = Vec::with_capacity(fields.len());
            for (k, v) in fields {
                nfields.push((
                    k.clone(),
                    rewrite_expr_rec(v, subst, type_aliases, scope, local_bound)?,
                ));
            }
            Ok(mk(ExprKind::RecordLit {
                name: name.clone(),
                version: version.clone(),
                fields: nfields,
            }))
        }
        ExprKind::Tuple(es) => {
            let mut nes = Vec::with_capacity(es.len());
            for e in es {
                nes.push(rewrite_expr_rec(e, subst, type_aliases, scope, local_bound)?);
            }
            Ok(mk(ExprKind::Tuple(nes)))
        }
        ExprKind::List(es) => {
            let mut nes = Vec::with_capacity(es.len());
            for e in es {
                nes.push(rewrite_expr_rec(e, subst, type_aliases, scope, local_bound)?);
            }
            Ok(mk(ExprKind::List(nes)))
        }
        ExprKind::GenericInst { expr: inner_e, type_args } => {
            let ni = rewrite_expr_rec(inner_e, subst, type_aliases, scope, local_bound)?;
            Ok(mk(ExprKind::GenericInst {
                expr: Box::new(ni),
                type_args: type_args.clone(),
            }))
        }
        _ => Err("unsupported or impure expression inside `old(...)` in SMT".into()),
    }
}

fn rewrite_pure_block_rec(
    blk: &Block,
    subst: &BTreeMap<String, String>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
    scope: Option<&ActiveOldScope>,
    local_bound: &mut BTreeSet<String>,
) -> Result<Block, String> {
    let mut nstmts = Vec::with_capacity(blk.stmts.len());
    let mut inserted = Vec::new();
    let res = (|| -> Result<Block, String> {
        for st in &blk.stmts {
            match st {
                Stmt::Let {
                    name,
                    ty,
                    value,
                    is_mut: false,
                    span,
                } => {
                    let nv = rewrite_expr_rec(value, subst, type_aliases, scope, local_bound)?;
                    if name != "_" && local_bound.insert(name.clone()) {
                        inserted.push(name.clone());
                    }
                    nstmts.push(Stmt::Let {
                        name: name.clone(),
                        ty: ty.clone(),
                        value: nv,
                        is_mut: false,
                        span: *span,
                    });
                }
                _ => {
                    return Err(
                        "impure or stateful statement unsupported inside `old(...)` in SMT".into(),
                    );
                }
            }
        }
        let Some(tail) = blk.tail.as_deref() else {
            return Err("block without value tail unsupported inside `old(...)` in SMT".into());
        };
        let nt = rewrite_expr_rec(tail, subst, type_aliases, scope, local_bound)?;
        Ok(Block {
            stmts: nstmts,
            tail: Some(Box::new(nt)),
            span: blk.span,
        })
    })();
    for b in inserted {
        local_bound.remove(&b);
    }
    res
}

/// Validates that every entry-state snapshot symbol (`old__*`, `__len__old__*`, `__arr__old__*`)
/// referenced by a rewritten `old(...)` expression is actually declared in the active `SmtQuery`.
fn validate_rewritten_old_snapshots(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
    scope: &ActiveOldScope,
) -> Result<(), String> {
    match &expr.kind {
        ExprKind::Int(_)
        | ExprKind::UnitValue { .. }
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::CStr(_)
        | ExprKind::ByteStr(_) => Ok(()),
        ExprKind::Ident(s) => {
            if s.starts_with("old__")
                || s.starts_with("__len__old__")
                || s.starts_with("__arr__old__")
                || s.starts_with("__set__old__")
                || s.starts_with("__view__old__")
            {
                if !scope_has_declared(scope, s) {
                    return Err(format!(
                        "missing entry-state snapshot `{}` for `old(...)` in SMT",
                        s
                    ));
                }
            }
            Ok(())
        }
        ExprKind::Field { target, field } => {
            if let ExprKind::Index { target: arr_t, index } = &target.kind {
                if let Some(flat) = flatten_smt_field_path(arr_t, subst)
                    && flat.starts_with("old__")
                {
                    let fak = format!("__arr__{}__f_{}", flat, field);
                    let lk = format!("__len__{}", flat);
                    if !scope_has_declared(scope, &fak) || !scope_has_declared(scope, &lk) {
                        return Err(format!(
                            "missing entry-state SoA array snapshot `{}`/`{}` for `old(...)` in SMT",
                            fak, lk
                        ));
                    }
                    return validate_rewritten_old_snapshots(index, subst, scope);
                }
                validate_rewritten_old_snapshots(arr_t, subst, scope)?;
                return validate_rewritten_old_snapshots(index, subst, scope);
            }
            if let Some(flat) = flatten_smt_field_path(expr, subst)
                && flat.starts_with("old__")
                && !scope_has_declared(scope, &flat)
            {
                return Err(format!(
                    "missing entry-state field snapshot `{}` for `old(...)` in SMT",
                    flat
                ));
            }
            Ok(())
        }
        ExprKind::TupleIndex { .. } => {
            if let Some(flat) = flatten_smt_field_path(expr, subst)
                && flat.starts_with("old__")
                && !scope_has_declared(scope, &flat)
            {
                return Err(format!(
                    "missing entry-state field snapshot `{}` for `old(...)` in SMT",
                    flat
                ));
            }
            Ok(())
        }
        ExprKind::Index { target, index } => {
            if let Some(flat) = flatten_smt_field_path(target, subst)
                && flat.starts_with("old__")
            {
                let ak = format!("__arr__{}", flat);
                let lk = format!("__len__{}", flat);
                if !scope_has_declared(scope, &ak) || !scope_has_declared(scope, &lk) {
                    return Err(format!(
                        "missing entry-state array snapshot `{}`/`{}` for `old(...)` in SMT",
                        ak, lk
                    ));
                }
            } else {
                validate_rewritten_old_snapshots(target, subst, scope)?;
            }
            validate_rewritten_old_snapshots(index, subst, scope)
        }
        ExprKind::Call { callee, args } => {
            if is_list_view_call(callee, args.len()) {
                if let Some(flat) = flatten_smt_field_path(&args[0].value, subst)
                    && flat.starts_with("old__")
                {
                    let vk = format!("__view__{}", flat);
                    if !scope_has_declared(scope, &vk) {
                        return Err(format!(
                            "missing entry-state view snapshot `{}` for `old(...)` in SMT",
                            vk
                        ));
                    }
                    return Ok(());
                }
                return validate_rewritten_old_snapshots(&args[0].value, subst, scope);
            }
            // Handle `len(old__x)`, `old__x.len()`, `old__x.is_empty()`, `old__x.read_u*`, `old__x.get(...)`
            // without falsely requiring a bare scalar `old__x` declaration for container targets.
            if let ExprKind::Ident(fname) = &callee.kind
                && (fname == "len" || fname == "bytes_len")
                && args.len() == 1
            {
                if let Some(flat) = flatten_smt_field_path(&args[0].value, subst)
                    && flat.starts_with("old__")
                {
                    let lk = format!("__len__{}", flat);
                    if !scope_has_declared(scope, &lk) && !scope_has_declared(scope, &flat) {
                        return Err(format!(
                            "missing entry-state length snapshot `{}` for `old(...)` in SMT",
                            lk
                        ));
                    }
                    return Ok(());
                }
                return validate_rewritten_old_snapshots(&args[0].value, subst, scope);
            }
            if let ExprKind::Ident(fname) = &callee.kind
                && matches!(
                    fname.as_str(),
                    "bytes_read_u16_le"
                        | "bytes_read_u16_be"
                        | "bytes_read_u32_le"
                        | "bytes_read_u32_be"
                        | "bytes_read_u64_le"
                        | "bytes_read_u64_be"
                        | "bytes_get"
                        | "bytes_write_u16_le"
                        | "bytes_write_u16_be"
                        | "bytes_write_u32_le"
                        | "bytes_write_u32_be"
                        | "bytes_write_u64_le"
                        | "bytes_write_u64_be"
                        | "bytes_set"
                )
                && !args.is_empty()
            {
                if let Some(flat) = flatten_smt_field_path(&args[0].value, subst)
                    && flat.starts_with("old__")
                {
                    let ak = format!("__arr__{}", flat);
                    let lk = format!("__len__{}", flat);
                    if !scope_has_declared(scope, &ak) || !scope_has_declared(scope, &lk) {
                        return Err(format!(
                            "missing entry-state bytes snapshot `{}`/`{}` for `old(...)` in SMT",
                            ak, lk
                        ));
                    }
                    for a in args.iter().skip(1) {
                        validate_rewritten_old_snapshots(&a.value, subst, scope)?;
                    }
                    return Ok(());
                }
            }
            if let ExprKind::Field { target, field } = &callee.kind {
                if matches!(field.as_str(), "len" | "byte_len" | "is_empty") && args.is_empty() {
                    if let Some(flat) = flatten_smt_field_path(target, subst)
                        && flat.starts_with("old__")
                    {
                        let lk = format!("__len__{}", flat);
                        if !scope_has_declared(scope, &lk) && !scope_has_declared(scope, &flat) {
                            return Err(format!(
                                "missing entry-state length snapshot `{}` for `old(...)` in SMT",
                                lk
                            ));
                        }
                        return Ok(());
                    }
                    return validate_rewritten_old_snapshots(target, subst, scope);
                }
                if (parse_bytes_read_name(field).is_some() || field == "get") && args.len() == 1 {
                    if let Some(flat) = flatten_smt_field_path(target, subst)
                        && flat.starts_with("old__")
                    {
                        let ak = format!("__arr__{}", flat);
                        let lk = format!("__len__{}", flat);
                        let is_ghost = scope_has_declared(scope, &flat);
                        if !is_ghost
                            && (!scope_has_declared(scope, &ak) || !scope_has_declared(scope, &lk))
                        {
                            return Err(format!(
                                "missing entry-state container snapshot `{}` for `old(...)` in SMT",
                                ak
                            ));
                        }
                        return validate_rewritten_old_snapshots(&args[0].value, subst, scope);
                    }
                }
                if !matches!(&target.kind, ExprKind::Ident(n) if !n.starts_with("old__")) {
                    validate_rewritten_old_snapshots(target, subst, scope)?;
                }
            }
            for a in args {
                validate_rewritten_old_snapshots(&a.value, subst, scope)?;
            }
            Ok(())
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::MatchPred {
            scrutinee: inner, ..
        }
        | ExprKind::GenericInst { expr: inner, .. } => {
            validate_rewritten_old_snapshots(inner, subst, scope)
        }
        ExprKind::Binary { left, right, .. } => {
            validate_rewritten_old_snapshots(left, subst, scope)?;
            validate_rewritten_old_snapshots(right, subst, scope)
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            validate_rewritten_old_snapshots(cond, subst, scope)?;
            validate_rewritten_old_block(then_block, subst, scope)?;
            if let Some(eb) = else_branch.as_deref() {
                validate_rewritten_old_snapshots(eb, subst, scope)?;
            }
            Ok(())
        }
        ExprKind::Match { scrutinee, arms } => {
            validate_rewritten_old_snapshots(scrutinee, subst, scope)?;
            for arm in arms {
                if let Some(g) = &arm.guard {
                    validate_rewritten_old_snapshots(g, subst, scope)?;
                }
                validate_rewritten_old_snapshots(&arm.body, subst, scope)?;
            }
            Ok(())
        }
        ExprKind::Block(blk) | ExprKind::Wrapping(blk) => {
            validate_rewritten_old_block(blk, subst, scope)
        }
        ExprKind::Quantifier {
            var_ty,
            triggers,
            lo,
            hi,
            body,
            ..
        } => {
            if var_ty.is_none() {
                validate_rewritten_old_snapshots(lo, subst, scope)?;
                validate_rewritten_old_snapshots(hi, subst, scope)?;
            }
            for t in triggers {
                validate_rewritten_old_snapshots(t, subst, scope)?;
            }
            validate_rewritten_old_snapshots(body, subst, scope)
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                validate_rewritten_old_snapshots(v, subst, scope)?;
            }
            Ok(())
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => {
            for e in es {
                validate_rewritten_old_snapshots(e, subst, scope)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

fn validate_rewritten_old_block(
    blk: &Block,
    subst: &BTreeMap<String, String>,
    scope: &ActiveOldScope,
) -> Result<(), String> {
    for st in &blk.stmts {
        if let Stmt::Let { value, .. } = st {
            validate_rewritten_old_snapshots(value, subst, scope)?;
        }
    }
    if let Some(t) = blk.tail.as_deref() {
        validate_rewritten_old_snapshots(t, subst, scope)?;
    }
    Ok(())
}
