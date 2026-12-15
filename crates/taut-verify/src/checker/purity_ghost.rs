//! Automatic purity and ghost-only inference passes (Milestone M1).
//!
//! Design invariants:
//! - **Private Purity Inference (`infer_private_pure_fns`)**: Module-local private functions
//!   (`!is_pub`, non-`async`, non-`inout`, no declared effects, no impure builtins/externs/`unsafe`/`await`)
//!   are inferred pure via a conservative call-graph fixed point, so everyday helper functions can be
//!   used directly in `requires`/`ensures`/`where`/`assert` without boilerplate `pure` annotations.
//!   Public (`pub fn`) functions without `pure` keep their explicit API purity boundary (`E0610`).
//! - **Automatic Ghost-Only Classification (`infer_ghost_only_fns`)**: Functions whose signature uses
//!   ghost types (`GhostSeq`/`GhostMap`/`GhostSet`/`GhostMultiset`/`ghost record`) or whose body is
//!   purely a tactic proof block (`proof { ... }` / `by { ... }`) are automatically classified as
//!   ghost-only (0-byte erased at runtime, `E0703` if called from runtime code), eliminating
//!   redundant `ghost fn` / `proof fn` boilerplate.

use std::collections::{BTreeMap, BTreeSet};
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

/// Fixed-point purity inference for private (`!is_pub`) top-level functions.
#[allow(clippy::too_many_arguments)]
pub(super) fn infer_private_pure_fns(
    program: &Program,
    all_fns: &BTreeMap<String, FnDecl>,
    fn_overloads: &BTreeMap<String, Vec<FnDecl>>,
    extern_fns: &BTreeMap<String, ExternFnDecl>,
    records: &BTreeMap<String, RecordDecl>,
    enum_variants: &BTreeMap<String, super::VariantInfo>,
    inherent_methods: &BTreeMap<(String, String), Vec<FnDecl>>,
    impl_methods: &BTreeMap<(String, String), Vec<(String, FnDecl)>>,
) -> BTreeSet<String> {
    // Index method purity by method name: a method name is pure iff at least one known declaration
    // exists (or it is in `BUILTIN_PURE_METHODS`) and every known declaration with that name is
    // pure and does not take `inout self`.
    let mut pure_method_names: BTreeSet<String> = BUILTIN_PURE_METHODS
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    let mut impure_method_names: BTreeSet<String> = BTreeSet::new();
    for ((_, mname), cands) in inherent_methods {
        for m in cands {
            if !m.is_pure || m.params.first().is_some_and(|p| p.is_inout) {
                impure_method_names.insert(mname.clone());
            } else {
                pure_method_names.insert(mname.clone());
            }
        }
    }
    for ((_, mname), cands) in impl_methods {
        for (_, m) in cands {
            if !m.is_pure || m.params.first().is_some_and(|p| p.is_inout) {
                impure_method_names.insert(mname.clone());
            } else {
                pure_method_names.insert(mname.clone());
            }
        }
    }
    for bad in &impure_method_names {
        pure_method_names.remove(bad);
    }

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
                || fn_overloads.get(&f.name).is_some_and(|v| v.len() > 1)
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
            if let Some(f) = cand_decls.get(name) {
                if !block_is_pure(
                    &f.body,
                    &candidates,
                    all_fns,
                    extern_fns,
                    records,
                    enum_variants,
                    &pure_method_names,
                ) {
                    removed.push(name.clone());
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

fn block_is_pure(
    blk: &Block,
    candidates: &BTreeSet<String>,
    all_fns: &BTreeMap<String, FnDecl>,
    extern_fns: &BTreeMap<String, ExternFnDecl>,
    records: &BTreeMap<String, RecordDecl>,
    enum_variants: &BTreeMap<String, super::VariantInfo>,
    pure_method_names: &BTreeSet<String>,
) -> bool {
    for stmt in &blk.stmts {
        if !stmt_is_pure(
            stmt,
            candidates,
            all_fns,
            extern_fns,
            records,
            enum_variants,
            pure_method_names,
        ) {
            return false;
        }
    }
    if let Some(tail) = &blk.tail {
        if !expr_is_pure(
            tail,
            candidates,
            all_fns,
            extern_fns,
            records,
            enum_variants,
            pure_method_names,
        ) {
            return false;
        }
    }
    true
}

fn stmt_is_pure(
    stmt: &Stmt,
    candidates: &BTreeSet<String>,
    all_fns: &BTreeMap<String, FnDecl>,
    extern_fns: &BTreeMap<String, ExternFnDecl>,
    records: &BTreeMap<String, RecordDecl>,
    enum_variants: &BTreeMap<String, super::VariantInfo>,
    pure_method_names: &BTreeSet<String>,
) -> bool {
    match stmt {
        Stmt::Let { value, .. } | Stmt::LetTuple { value, .. } => expr_is_pure(
            value,
            candidates,
            all_fns,
            extern_fns,
            records,
            enum_variants,
            pure_method_names,
        ),
        Stmt::Assign { target, value, .. } => {
            expr_is_pure(
                target,
                candidates,
                all_fns,
                extern_fns,
                records,
                enum_variants,
                pure_method_names,
            ) && expr_is_pure(
                value,
                candidates,
                all_fns,
                extern_fns,
                records,
                enum_variants,
                pure_method_names,
            )
        }
        Stmt::Return { value, .. } => value.as_ref().is_none_or(|v| {
            expr_is_pure(
                v,
                candidates,
                all_fns,
                extern_fns,
                records,
                enum_variants,
                pure_method_names,
            )
        }),
        Stmt::Assert { cond, .. } => expr_is_pure(
            cond,
            candidates,
            all_fns,
            extern_fns,
            records,
            enum_variants,
            pure_method_names,
        ),
        Stmt::Phase { body, .. } => block_is_pure(
            body,
            candidates,
            all_fns,
            extern_fns,
            records,
            enum_variants,
            pure_method_names,
        ),
        Stmt::While { cond, body, .. } => {
            expr_is_pure(
                cond,
                candidates,
                all_fns,
                extern_fns,
                records,
                enum_variants,
                pure_method_names,
            ) && block_is_pure(
                body,
                candidates,
                all_fns,
                extern_fns,
                records,
                enum_variants,
                pure_method_names,
            )
        }
        Stmt::For {
            iter, step, body, ..
        } => {
            expr_is_pure(
                iter,
                candidates,
                all_fns,
                extern_fns,
                records,
                enum_variants,
                pure_method_names,
            ) && step.as_deref().is_none_or(|s| {
                expr_is_pure(
                    s,
                    candidates,
                    all_fns,
                    extern_fns,
                    records,
                    enum_variants,
                    pure_method_names,
                )
            }) && block_is_pure(
                body,
                candidates,
                all_fns,
                extern_fns,
                records,
                enum_variants,
                pure_method_names,
            )
        }
        Stmt::Break { value, .. } => value.as_deref().is_none_or(|v| {
            expr_is_pure(
                v,
                candidates,
                all_fns,
                extern_fns,
                records,
                enum_variants,
                pure_method_names,
            )
        }),
        Stmt::Continue { .. } | Stmt::Ghost { .. } => true,
        Stmt::Defer { .. } => false,
        Stmt::Expr { expr, .. } => expr_is_pure(
            expr,
            candidates,
            all_fns,
            extern_fns,
            records,
            enum_variants,
            pure_method_names,
        ),
    }
}

fn expr_is_pure(
    expr: &Expr,
    candidates: &BTreeSet<String>,
    all_fns: &BTreeMap<String, FnDecl>,
    extern_fns: &BTreeMap<String, ExternFnDecl>,
    records: &BTreeMap<String, RecordDecl>,
    enum_variants: &BTreeMap<String, super::VariantInfo>,
    pure_method_names: &BTreeSet<String>,
) -> bool {
    match &expr.kind {
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::CStr(_)
        | ExprKind::ByteStr(_)
        | ExprKind::Ident(_)
        | ExprKind::UnitValue { .. } => true,
        ExprKind::Binary { left, right, .. } | ExprKind::Range { start: left, end: right } => {
            expr_is_pure(
                left,
                candidates,
                all_fns,
                extern_fns,
                records,
                enum_variants,
                pure_method_names,
            ) && expr_is_pure(
                right,
                candidates,
                all_fns,
                extern_fns,
                records,
                enum_variants,
                pure_method_names,
            )
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Try(inner)
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::Old(inner)
        | ExprKind::Field { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::GenericInst { expr: inner, .. }
        | ExprKind::ArrayRepeat { value: inner, .. } => expr_is_pure(
            inner,
            candidates,
            all_fns,
            extern_fns,
            records,
            enum_variants,
            pure_method_names,
        ),
        ExprKind::Index { target, index } => {
            expr_is_pure(
                target,
                candidates,
                all_fns,
                extern_fns,
                records,
                enum_variants,
                pure_method_names,
            ) && expr_is_pure(
                index,
                candidates,
                all_fns,
                extern_fns,
                records,
                enum_variants,
                pure_method_names,
            )
        }
        ExprKind::Tuple(elems) | ExprKind::List(elems) => elems.iter().all(|e| {
            expr_is_pure(
                e,
                candidates,
                all_fns,
                extern_fns,
                records,
                enum_variants,
                pure_method_names,
            )
        }),
        ExprKind::RecordLit { fields, .. } => fields.iter().all(|(_, e)| {
            expr_is_pure(
                e,
                candidates,
                all_fns,
                extern_fns,
                records,
                enum_variants,
                pure_method_names,
            )
        }),
        ExprKind::RecordUpdate { base, fields, .. } => {
            expr_is_pure(
                base,
                candidates,
                all_fns,
                extern_fns,
                records,
                enum_variants,
                pure_method_names,
            ) && fields.iter().all(|(_, e)| {
                expr_is_pure(
                    e,
                    candidates,
                    all_fns,
                    extern_fns,
                    records,
                    enum_variants,
                    pure_method_names,
                )
            })
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            expr_is_pure(
                cond,
                candidates,
                all_fns,
                extern_fns,
                records,
                enum_variants,
                pure_method_names,
            ) && block_is_pure(
                then_block,
                candidates,
                all_fns,
                extern_fns,
                records,
                enum_variants,
                pure_method_names,
            ) && else_branch.as_deref().is_none_or(|eb| {
                expr_is_pure(
                    eb,
                    candidates,
                    all_fns,
                    extern_fns,
                    records,
                    enum_variants,
                    pure_method_names,
                )
            })
        }
        ExprKind::Match { scrutinee, arms } => {
            expr_is_pure(
                scrutinee,
                candidates,
                all_fns,
                extern_fns,
                records,
                enum_variants,
                pure_method_names,
            ) && arms.iter().all(|a| {
                a.guard.as_ref().is_none_or(|g| {
                    expr_is_pure(
                        g,
                        candidates,
                        all_fns,
                        extern_fns,
                        records,
                        enum_variants,
                        pure_method_names,
                    )
                }) && expr_is_pure(
                    &a.body,
                    candidates,
                    all_fns,
                    extern_fns,
                    records,
                    enum_variants,
                    pure_method_names,
                )
            })
        }
        ExprKind::Block(b) | ExprKind::Wrapping(b) => block_is_pure(
            b,
            candidates,
            all_fns,
            extern_fns,
            records,
            enum_variants,
            pure_method_names,
        ),
        ExprKind::Lambda { body, .. } => expr_is_pure(
            body,
            candidates,
            all_fns,
            extern_fns,
            records,
            enum_variants,
            pure_method_names,
        ),
        ExprKind::Quantifier { lo, hi, body, .. } => {
            expr_is_pure(
                lo,
                candidates,
                all_fns,
                extern_fns,
                records,
                enum_variants,
                pure_method_names,
            ) && expr_is_pure(
                hi,
                candidates,
                all_fns,
                extern_fns,
                records,
                enum_variants,
                pure_method_names,
            ) && expr_is_pure(
                body,
                candidates,
                all_fns,
                extern_fns,
                records,
                enum_variants,
                pure_method_names,
            )
        }
        ExprKind::Call { callee, args } => {
            if !args.iter().all(|a| {
                expr_is_pure(
                    &a.value,
                    candidates,
                    all_fns,
                    extern_fns,
                    records,
                    enum_variants,
                    pure_method_names,
                )
            }) {
                return false;
            }
            let base_callee = match &callee.kind {
                ExprKind::GenericInst { expr: inner, .. } => inner.as_ref(),
                _ => callee.as_ref(),
            };
            match &base_callee.kind {
                ExprKind::Ident(fname) => {
                    if extern_fns.contains_key(fname)
                        || matches!(fname.as_str(), "print" | "println" | "eprintln")
                    {
                        return false;
                    }
                    if matches!(fname.as_str(), "Some" | "Ok" | "Err")
                        || enum_variants.contains_key(fname)
                        || records.contains_key(fname)
                    {
                        return true;
                    }
                    if let Some(target_fn) = all_fns.get(fname) {
                        return target_fn.is_pure || candidates.contains(fname);
                    }
                    if let Some(b) = super::lookup_builtin(fname) {
                        return b.is_pure;
                    }
                    false
                }
                ExprKind::Field { target, field } => {
                    // Qualified enum variant constructor (`Enum.Variant(...)`)
                    if let ExprKind::Ident(tname) = &target.kind {
                        let q = format!("{}.{}", tname, field);
                        if enum_variants.contains_key(&q) {
                            return true;
                        }
                    }
                    expr_is_pure(
                        target,
                        candidates,
                        all_fns,
                        extern_fns,
                        records,
                        enum_variants,
                        pure_method_names,
                    ) && pure_method_names.contains(field)
                }
                _ => false,
            }
        }
        ExprKind::Unsafe(_)
        | ExprKind::Await(_)
        | ExprKind::Comptime(_)
        | ExprKind::ComptimeIf { .. }
        | ExprKind::ComptimeFor { .. }
        | ExprKind::MacroCall { .. }
        | ExprKind::QuoteExpr(_)
        | ExprKind::QuoteItems(_)
        | ExprKind::QuoteMatchArms(_) => false,
    }
}

/// Returns `true` when `body` consists solely of tactic proof blocks (`proof { ... }` / `by { ... }`)
/// with zero runtime statements and no tail expression.
pub(crate) fn body_is_pure_tactic_proof(body: &Block) -> bool {
    body.tail.is_none()
        && !body.stmts.is_empty()
        && body
            .stmts
            .iter()
            .all(|s| matches!(s, Stmt::Ghost { proof_steps: Some(_), .. }))
}

/// Returns `true` when `body` contains ANY Layer-3 tactic proof block (`proof { ... }` / `by { ... }`)
/// anywhere inside its statements or nested sub-blocks (used to enforce `E0750` `import std.proof`
/// gating without misclassifying an ordinary runtime function as an erased proof function).
pub(crate) fn block_contains_tactic_proof(body: &Block) -> bool {
    fn expr_has_tactic_proof(expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Block(b)
            | ExprKind::Unsafe(b)
            | ExprKind::Wrapping(b)
            | ExprKind::Comptime(b) => block_contains_tactic_proof(b),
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
                expr_has_tactic_proof(cond)
                    || block_contains_tactic_proof(then_block)
                    || else_branch
                        .as_deref()
                        .is_some_and(expr_has_tactic_proof)
            }
            ExprKind::Match { scrutinee, arms } => {
                expr_has_tactic_proof(scrutinee)
                    || arms.iter().any(|a| expr_has_tactic_proof(&a.body))
            }
            ExprKind::Lambda { body, .. } => expr_has_tactic_proof(body),
            _ => false,
        }
    }

    for st in &body.stmts {
        match st {
            Stmt::Ghost {
                proof_steps: Some(_),
                ..
            } => return true,
            Stmt::Ghost { body: b, .. }
            | Stmt::Phase { body: b, .. }
            | Stmt::Defer { body: b, .. }
            | Stmt::While { body: b, .. }
            | Stmt::For { body: b, .. } => {
                if block_contains_tactic_proof(b) {
                    return true;
                }
            }
            Stmt::Assert { proof: Some(p), .. } => {
                if block_contains_tactic_proof(p) {
                    return true;
                }
            }
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::Assign { value, .. }
            | Stmt::Expr { expr: value, .. } => {
                if expr_has_tactic_proof(value) {
                    return true;
                }
            }
            Stmt::Return { value: Some(v), .. } => {
                if expr_has_tactic_proof(v) {
                    return true;
                }
            }
            _ => {}
        }
    }
    body.tail.as_deref().is_some_and(expr_has_tactic_proof)
}

/// Returns `true` iff `f` is a Layer-3 proof function whose entire definition is erased to 0 bytes
/// at runtime (`proof fn` attribute or a body composed strictly of tactic proof blocks).
pub(crate) fn is_erased_layer3_proof_fn(f: &FnDecl) -> bool {
    f.attrs.iter().any(|a| a.name == "proof.fn") || body_is_pure_tactic_proof(&f.body)
}

/// Automatically infers functions that are ghost-only (0-byte erased at runtime, `E0703` if called
/// from runtime code) so users do not need to write `ghost fn` or `proof fn` on tactic theorems
/// or pure ghost-only helpers.
pub(super) fn infer_ghost_only_fns(
    program: &Program,
    records: &BTreeMap<String, RecordDecl>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
) -> BTreeSet<String> {
    let _ = (records, type_aliases);
    let mut out = BTreeSet::new();
    for item in &program.items {
        if let Item::Fn(f) = item {
            if f.is_ghost || body_is_pure_tactic_proof(&f.body) {
                out.insert(f.name.clone());
            }
        }
    }
    out
}
