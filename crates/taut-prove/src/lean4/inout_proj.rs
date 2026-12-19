//! Sequential Single-`inout` State-Transition Lean 4 Projection (`D-78` Phase 3A.3).
//!
//! Projects eligible sequential single-`inout` functions and `impl` methods into pure
//! functional state-transition definitions in Lean 4:
//!
//!   `f : S → A₁ → ... → Aₙ → S × R`
//!
//! using Lean 4 `structure` record updates (`{ s with field := val }`), automatically
//! generating machine-checkable Lean 4 theorems for:
//!   1. Record `where` (or refined-scalar) invariant preservation (`taut_obl_<fn>_inv`),
//!   2. Exact untouched-field frame preservation (`taut_obl_<fn>_frame`),
//!   3. Postconditions (`taut_obl_<fn>_ensures_k`) with exact `old(e)` -> input state `s_in`,
//!      un-`old` references -> output state `s_out = (f ...).1`, and `result` -> `(f ...).2`.
//!
//! Strictly fail-closed: refuses multi-`inout` functions, loops, `unsafe`, `async`, raw pointers,
//! FFI/I/O, atomics/concurrency, aliasing/reference types, or unexported impure callees cleanly
//! with an explicit `InoutRejectReason` — NEVER emits unsound unconstrained Lean stubs.

pub(super) use super::inout_proj_emit::{
    collect_inout_body_pure_deps, try_emit_single_inout_projection,
};
pub use super::inout_proj_emit::check_single_inout_lean_eligibility;

use super::deps::{CallDepCtx, collect_expr_call_deps, type_contains_fn_or_dyn};
use super::{
    RefinedAliasMap, TypeDomainResolver, block_has_unsafe_or_raw_ptr, is_layer3_proof_fn,
    render_lean_type_erased, sanitize_lean_ident,
};
use crate::type_domain::ResolvedTypeDomain;
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

pub(super) const MAX_CONT_BRANCH_BUDGET: usize = 6;

/// Explicit fail-closed rejection reason when a function with `inout` parameter(s) falls
/// outside the Phase 3A.3 sequential single-`inout` Lean 4 state-transition boundary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InoutRejectReason {
    /// Zero `inout` parameters (handled by pure/loop exporter).
    NoInoutParam,
    /// More than 1 `inout` parameter (potential mutable aliasing / joint mutation).
    MultipleInoutParams(usize),
    /// Function carries a forbidden effect/modifier (`unsafe`, `async`, `ghost`, `@verify.opaque`, etc.).
    UnsupportedFnModifier(&'static str),
    /// Generic type parameters on an `inout` function are outside Phase 3A.3 monomorphic scope.
    GenericInoutFn,
    /// Self-recursive `inout` function.
    SelfRecursive,
    /// The single `inout` parameter type is not a value `record` or scalar/nominal type.
    UnsupportedStateType(String),
    /// Body contains loops, local `var`, raw writes, or unsupported statements.
    UnsupportedStmt(String),
    /// Body or contract contains unsupported/impure expressions (`unsafe`, `await`, `?`, closures).
    UnsupportedExpr(String),
    /// Body or contract calls an unexported/impure/FFI/other-`inout` function.
    UnexportedOrImpureCallee(String),
    /// Control-flow continuation splitting exceeded the bounded duplication budget.
    BranchBudgetExceeded,
}

impl std::fmt::Display for InoutRejectReason {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NoInoutParam => write!(f, "no `inout` parameter"),
            Self::MultipleInoutParams(n) => {
                write!(f, "multiple `inout` parameters ({}) outside single-inout scope", n)
            }
            Self::UnsupportedFnModifier(m) => {
                write!(f, "unsupported function modifier/attribute `{}`", m)
            }
            Self::GenericInoutFn => write!(f, "generic `inout` function unsupported"),
            Self::SelfRecursive => write!(f, "recursive `inout` function unsupported"),
            Self::UnsupportedStateType(ty) => {
                write!(f, "unsupported `inout` state type `{}`", ty)
            }
            Self::UnsupportedStmt(st) => write!(f, "unsupported statement `{}` in single-inout body", st),
            Self::UnsupportedExpr(ex) => write!(f, "unsupported expression `{}` in single-inout body", ex),
            Self::UnexportedOrImpureCallee(c) => {
                write!(f, "references unexported or impure callee `{}`", c)
            }
            Self::BranchBudgetExceeded => {
                write!(f, "branch continuation budget exceeded")
            }
        }
    }
}

pub(super) enum InoutStateKind<'a> {
    Record {
        decl: &'a RecordDecl,
        short_name: String,
        lean_name: String,
        field_names: BTreeSet<String>,
        list_fields: BTreeSet<String>,
        has_inv: bool,
    },
    Scalar {
        lean_ty: String,
        domain: ResolvedTypeDomain,
    },
    /// Single-`inout` sequential value slice (`List[T]` where `T` is a scalar/value type).
    List {
        lean_ty: String,
    },
}

fn is_forbidden_state_field_ty(ty: &TypeExpr) -> bool {
    if type_contains_fn_or_dyn(ty) {
        return true;
    }
    match ty {
        TypeExpr::Named { name, args, .. } => {
            let short = name.rsplit('.').next().unwrap_or(name.as_str());
            if matches!(
                short,
                "Ptr"
                    | "MutPtr"
                    | "CStr"
                    | "AtomicInt"
                    | "Mutex"
                    | "Channel"
                    | "Weak"
                    | "File"
                    | "TcpStream"
                    | "HttpStream"
                    | "Span"
                    | "MutSpan"
                    | "Volatile"
                    | "ScratchArena"
            ) {
                return true;
            }
            args.iter().any(is_forbidden_state_field_ty)
        }
        TypeExpr::Array { elem, .. } => is_forbidden_state_field_ty(elem),
        TypeExpr::Tuple(es, _) => es.iter().any(is_forbidden_state_field_ty),
        _ => true,
    }
}

fn is_list_field_ty(ty: &TypeExpr) -> bool {
    matches!(
        ty,
        TypeExpr::Named { name, args, .. }
            if args.len() == 1 && name.rsplit('.').next().unwrap_or(name.as_str()) == "List"
    )
}

pub(super) fn resolve_inout_state_kind<'a>(
    param_ty: &TypeExpr,
    records_by_name: &'a BTreeMap<String, &'a RecordDecl>,
    refined_aliases: &RefinedAliasMap,
    domain_resolver: &TypeDomainResolver,
) -> Result<InoutStateKind<'a>, InoutRejectReason> {
    if is_forbidden_state_field_ty(param_ty) {
        return Err(InoutRejectReason::UnsupportedStateType(
            param_ty.display_name(),
        ));
    }
    let dom = domain_resolver.resolve(param_ty);
    if let TypeExpr::Named { name, args, .. } = &dom.base_ty {
        let short = name.rsplit('.').next().unwrap_or(name.as_str());
        if args.is_empty()
            && let Some(&rec) = records_by_name
                .get(name.as_str())
                .or_else(|| records_by_name.get(short))
        {
            if !rec.type_params.is_empty() {
                return Err(InoutRejectReason::UnsupportedStateType(
                    param_ty.display_name(),
                ));
            }
            if rec.fields.iter().any(|f| is_forbidden_state_field_ty(&f.ty)) {
                return Err(InoutRejectReason::UnsupportedStateType(format!(
                    "record `{}` contains raw/aliasing/concurrency field",
                    short
                )));
            }
            let field_names: BTreeSet<String> =
                rec.fields.iter().map(|f| f.name.clone()).collect();
            let list_fields: BTreeSet<String> = rec
                .fields
                .iter()
                .filter(|f| is_list_field_ty(&f.ty))
                .map(|f| f.name.clone())
                .collect();
            return Ok(InoutStateKind::Record {
                decl: rec,
                short_name: short.to_string(),
                lean_name: sanitize_lean_ident(short),
                field_names,
                list_fields,
                has_inv: !rec.where_clauses.is_empty(),
            });
        }
        if args.is_empty()
            && matches!(
                short,
                "Int"
                    | "Int8"
                    | "Int16"
                    | "Int32"
                    | "Int64"
                    | "ISize"
                    | "UInt8"
                    | "UInt16"
                    | "UInt32"
                    | "UInt64"
                    | "USize"
                    | "Byte"
                    | "Bool"
            )
        {
            return Ok(InoutStateKind::Scalar {
                lean_ty: render_lean_type_erased(param_ty, refined_aliases),
                domain: dom,
            });
        }
        if short == "List" && args.len() == 1 {
            let elem_dom = domain_resolver.resolve(&args[0]);
            if let TypeExpr::Named {
                name: en,
                args: eargs,
                ..
            } = &elem_dom.base_ty
            {
                let eshort = en.rsplit('.').next().unwrap_or(en.as_str());
                if eargs.is_empty()
                    && matches!(
                        eshort,
                        "Int"
                            | "Int8"
                            | "Int16"
                            | "Int32"
                            | "Int64"
                            | "ISize"
                            | "UInt8"
                            | "UInt16"
                            | "UInt32"
                            | "UInt64"
                            | "USize"
                            | "Byte"
                            | "Bool"
                    )
                {
                    return Ok(InoutStateKind::List {
                        lean_ty: render_lean_type_erased(param_ty, refined_aliases),
                    });
                }
                if eargs.is_empty()
                    && let Some(&erec) = records_by_name
                        .get(en.as_str())
                        .or_else(|| records_by_name.get(eshort))
                    && erec.type_params.is_empty()
                    && !erec.fields.iter().any(|f| is_forbidden_state_field_ty(&f.ty))
                {
                    return Ok(InoutStateKind::List {
                        lean_ty: render_lean_type_erased(param_ty, refined_aliases),
                    });
                }
            }
        }
    }
    Err(InoutRejectReason::UnsupportedStateType(
        param_ty.display_name(),
    ))
}

pub(super) fn check_fn_modifiers_eligible(f: &FnDecl) -> Result<(), InoutRejectReason> {
    if f.is_unsafe {
        return Err(InoutRejectReason::UnsupportedFnModifier("unsafe"));
    }
    if f.is_async {
        return Err(InoutRejectReason::UnsupportedFnModifier("async"));
    }
    if f.is_ghost {
        return Err(InoutRejectReason::UnsupportedFnModifier("ghost"));
    }
    if is_layer3_proof_fn(f) {
        return Err(InoutRejectReason::UnsupportedFnModifier("proof fn"));
    }
    if !f.type_params.is_empty() {
        return Err(InoutRejectReason::GenericInoutFn);
    }
    for a in &f.attrs {
        let n = a.name.as_str();
        if matches!(
            n,
            "verify.lemma"
                | "verify.induct"
                | "verify.model_check"
                | "verify.opaque"
                | "opaque"
                | "gpu.kernel"
                | "gpu.device"
                | "ffi.export"
        ) || n.ends_with(".opaque")
        {
            return Err(InoutRejectReason::UnsupportedFnModifier(match n {
                "verify.lemma" => "verify.lemma",
                "verify.induct" => "verify.induct",
                "verify.model_check" => "verify.model_check",
                "gpu.kernel" => "gpu.kernel",
                "gpu.device" => "gpu.device",
                "ffi.export" => "ffi.export",
                _ => "verify.opaque",
            }));
        }
    }
    if block_has_unsafe_or_raw_ptr(&f.body) {
        return Err(InoutRejectReason::UnsupportedExpr("unsafe/raw-ptr".into()));
    }
    Ok(())
}

/// Checks whether an expression is strictly pure and supported inside sequential single-`inout`
/// value positions (no side effects, no `return`, no `unsafe`, no `await`, no `?`, no closures,
/// no unexported/impure callees).
pub(super) fn validate_pure_value_expr(
    expr: &Expr,
    dctx: &CallDepCtx<'_>,
    locals: &BTreeSet<String>,
    fn_index: &BTreeMap<String, usize>,
    can_emit_def: &[bool],
    fn_key: &str,
    fn_raw_name: &str,
    used_pure_callees: &mut BTreeSet<String>,
) -> Result<(), InoutRejectReason> {
    struct PureValCheck(Option<InoutRejectReason>);
    impl<'ast> AstVisitor<'ast> for PureValCheck {
        fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
        fn visit_pattern(&mut self, _: &'ast Pattern) {}
        fn visit_stmt(&mut self, st: &'ast Stmt) {
            if self.0.is_some() {
                return;
            }
            match st {
                Stmt::Let {
                    is_mut: false,
                    value,
                    ..
                } => self.visit_expr(value),
                Stmt::Ghost { .. } | Stmt::Assert { .. } => {}
                other => {
                    self.0 = Some(InoutRejectReason::UnsupportedStmt(format!(
                        "{:?}",
                        std::mem::discriminant(other)
                    )));
                }
            }
        }
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if self.0.is_some() {
                return;
            }
            match &expr.kind {
                ExprKind::Unsafe(_) => {
                    self.0 = Some(InoutRejectReason::UnsupportedExpr("unsafe".into()));
                    return;
                }
                ExprKind::Await(_) => {
                    self.0 = Some(InoutRejectReason::UnsupportedExpr("await".into()));
                    return;
                }
                ExprKind::Try(_) => {
                    self.0 = Some(InoutRejectReason::UnsupportedExpr("try `?`".into()));
                    return;
                }
                ExprKind::Lambda { .. } => {
                    self.0 = Some(InoutRejectReason::UnsupportedExpr("lambda".into()));
                    return;
                }
                ExprKind::Comptime(_)
                | ExprKind::ComptimeIf { .. }
                | ExprKind::ComptimeFor { .. }
                | ExprKind::MacroCall { .. }
                | ExprKind::QuoteExpr(_)
                | ExprKind::QuoteItems(_)
                | ExprKind::QuoteMatchArms(_) => {
                    self.0 = Some(InoutRejectReason::UnsupportedExpr("comptime/macro".into()));
                    return;
                }
                ExprKind::If {
                    else_branch: None, ..
                } => {
                    self.0 = Some(InoutRejectReason::UnsupportedExpr("if without else".into()));
                    return;
                }
                ExprKind::Call { callee, .. } => {
                    if let ExprKind::Ident(cn) = &callee.kind
                        && (cn.starts_with("atomic_")
                            || cn.starts_with("mutex_")
                            || cn.starts_with("chan_")
                            || cn.starts_with("thread_")
                            || cn.starts_with("sys_")
                            || cn.starts_with("net_")
                            || cn.starts_with("raw_")
                            || cn.starts_with("ptr_")
                            || matches!(cn.as_str(), "print" | "println" | "eprintln" | "panic"))
                    {
                        self.0 = Some(InoutRejectReason::UnexportedOrImpureCallee(cn.clone()));
                        return;
                    }
                }
                _ => {}
            }
            walk_expr(self, expr);
        }
    }
    let mut chk = PureValCheck(None);
    chk.visit_expr(expr);
    if let Some(err) = chk.0 {
        return Err(err);
    }
    let mut deps = BTreeSet::new();
    if !collect_expr_call_deps(expr, dctx, locals, &mut deps) {
        return Err(InoutRejectReason::UnexportedOrImpureCallee(
            "unresolved or impure call".into(),
        ));
    }
    for dep in deps {
        if dep == fn_key || dep == fn_raw_name {
            return Err(InoutRejectReason::SelfRecursive);
        }
        let ok = fn_index
            .get(&dep)
            .is_some_and(|&di| can_emit_def.get(di).copied().unwrap_or(false));
        if !ok {
            return Err(InoutRejectReason::UnexportedOrImpureCallee(dep));
        }
        used_pure_callees.insert(dep);
    }
    Ok(())
}

pub(super) fn block_has_return(blk: &Block) -> bool {
    struct RF(bool);
    impl<'ast> AstVisitor<'ast> for RF {
        fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
        fn visit_pattern(&mut self, _: &'ast Pattern) {}
        fn visit_stmt(&mut self, st: &'ast Stmt) {
            if self.0 {
                return;
            }
            if matches!(st, Stmt::Return { .. }) {
                self.0 = true;
                return;
            }
            walk_stmt(self, st);
        }
        fn visit_expr(&mut self, e: &'ast Expr) {
            if self.0 || matches!(e.kind, ExprKind::Lambda { .. }) {
                return;
            }
            walk_expr(self, e);
        }
    }
    let mut f = RF(false);
    f.visit_block(blk);
    f.0
}

pub(super) fn expr_has_return(expr: &Expr) -> bool {
    struct RF(bool);
    impl<'ast> AstVisitor<'ast> for RF {
        fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
        fn visit_pattern(&mut self, _: &'ast Pattern) {}
        fn visit_stmt(&mut self, st: &'ast Stmt) {
            if self.0 {
                return;
            }
            if matches!(st, Stmt::Return { .. }) {
                self.0 = true;
                return;
            }
            walk_stmt(self, st);
        }
        fn visit_expr(&mut self, e: &'ast Expr) {
            if self.0 || matches!(e.kind, ExprKind::Lambda { .. }) {
                return;
            }
            walk_expr(self, e);
        }
    }
    let mut f = RF(false);
    f.visit_expr(expr);
    f.0
}

pub(super) fn block_always_returns(blk: &Block) -> bool {
    for st in &blk.stmts {
        match st {
            Stmt::Return { .. } => return true,
            Stmt::Expr { expr, .. } if expr_always_returns(expr) => return true,
            _ => {}
        }
    }
    blk.tail.as_deref().is_some_and(expr_always_returns)
}

pub(super) fn expr_always_returns(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Block(b) => block_always_returns(b),
        ExprKind::If {
            then_block,
            else_branch: Some(eb),
            ..
        } => block_always_returns(then_block) && expr_always_returns(eb),
        ExprKind::Match { arms, .. } => {
            !arms.is_empty() && arms.iter().all(|a| expr_always_returns(&a.body))
        }
        _ => false,
    }
}

pub(super) fn extract_inout_list_push<'a>(
    expr: &'a Expr,
    state_name: &str,
    state_kind: &InoutStateKind<'_>,
) -> Option<(Option<&'a str>, &'a Expr)> {
    let ExprKind::Call { callee, args } = &expr.kind else {
        return None;
    };
    if args.len() != 1 {
        return None;
    }
    let ExprKind::Field { target, field } = &callee.kind else {
        return None;
    };
    if field != "push" {
        return None;
    }
    match state_kind {
        InoutStateKind::List { .. } => {
            if matches!(&target.kind, ExprKind::Ident(s) if s == state_name) {
                Some((None, &args[0].value))
            } else {
                None
            }
        }
        InoutStateKind::Record { list_fields, .. } => {
            let ExprKind::Field {
                target: obj,
                field: list_fld,
            } = &target.kind
            else {
                return None;
            };
            if matches!(&obj.kind, ExprKind::Ident(s) if s == state_name)
                && list_fields.contains(list_fld)
            {
                Some((Some(list_fld.as_str()), &args[0].value))
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(super) fn pat_binds_name(pat: &Pattern, target: &str) -> bool {
    match pat {
        Pattern::Ident(s, _) => s == target,
        Pattern::Variant {
            binding: Some(b), ..
        } => b == target,
        Pattern::VariantMulti { patterns, .. } | Pattern::Tuple(patterns, _) => {
            patterns.iter().any(|p| pat_binds_name(p, target))
        }
        Pattern::Record { fields, .. } => fields.iter().any(|(_, p)| pat_binds_name(p, target)),
        Pattern::Bind { name, pat: inner, .. } => name == target || pat_binds_name(inner, target),
        _ => false,
    }
}

pub(super) fn collect_pat_idents(pat: &Pattern, out: &mut Vec<String>) {
    match pat {
        Pattern::Ident(s, _) if s != "_" => out.push(s.clone()),
        Pattern::Variant {
            binding: Some(b), ..
        } if b != "_" => out.push(b.clone()),
        Pattern::VariantMulti { patterns, .. } | Pattern::Tuple(patterns, _) => {
            for p in patterns {
                collect_pat_idents(p, out);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_pat_idents(p, out);
            }
        }
        Pattern::Bind { name, pat: inner, .. } => {
            if name != "_" {
                out.push(name.clone());
            }
            collect_pat_idents(inner, out);
        }
        _ => {}
    }
}
