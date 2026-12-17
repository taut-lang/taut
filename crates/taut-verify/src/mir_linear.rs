//! Linear-token consumption and Law-of-Exclusivity aliasing verification.

use crate::checker::Diagnostic;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use taut_syntax::*;

#[path = "mir_linear_exprs.rs"]
mod exprs;
use exprs::consume_linear_expr;

struct ActiveLinearCtx {
    records: Arc<BTreeMap<String, RecordDecl>>,
    var_full_types: BTreeMap<String, TypeExpr>,
    let_record_rhs_tys: std::collections::HashMap<NodeId, TypeExpr>,
    borrowed_vars: BTreeSet<String>,
    is_borrow_fn: bool,
}

thread_local! {
    static CURRENT_LINEAR_CTX: RefCell<Option<ActiveLinearCtx>> =
        const { RefCell::new(None) };
}

struct LinearCtxGuard(Option<ActiveLinearCtx>);

impl Drop for LinearCtxGuard {
    fn drop(&mut self) {
        CURRENT_LINEAR_CTX.with(|cell| {
            *cell.borrow_mut() = self.0.take();
        });
    }
}

fn lookup_active_record(rec_name: &str) -> Option<RecordDecl> {
    CURRENT_LINEAR_CTX.with(|cell| {
        let borrow = cell.borrow();
        let ctx = borrow.as_ref()?;
        ctx.records
            .get(rec_name)
            .or_else(|| {
                let short = rec_name.rsplit('.').next().unwrap_or(rec_name);
                ctx.records.get(short)
            })
            .cloned()
    })
}

fn lookup_let_record_rhs_ty(value: &Expr) -> Option<TypeExpr> {
    CURRENT_LINEAR_CTX.with(|cell| {
        let borrow = cell.borrow();
        let ctx = borrow.as_ref()?;
        if value.id.is_valid()
            && let Some(t) = ctx.let_record_rhs_tys.get(&value.id)
        {
            return Some(t.clone());
        }
        if let ExprKind::Ident(s) = &value.kind
            && let Some(t) = ctx.var_full_types.get(s)
        {
            return Some(t.clone());
        }
        None
    })
}

fn is_borrowed_linear_source(expr: &Expr) -> Option<String> {
    CURRENT_LINEAR_CTX.with(|cell| {
        let borrow = cell.borrow();
        let ctx = borrow.as_ref()?;
        let root = extract_access_path(expr)?.into_iter().next()?;
        if ctx.borrowed_vars.contains(&root) {
            return Some(root);
        }
        if ctx.is_borrow_fn && ctx.var_full_types.contains_key(&root) {
            return Some(root);
        }
        None
    })
}

fn is_projected_expr(expr: &Expr) -> bool {
    matches!(
        &expr.kind,
        ExprKind::Field { .. } | ExprKind::TupleIndex { .. } | ExprKind::Index { .. }
    )
}

/// Extracts a structural memory access path (`r.a.b` -> `["r", "a", "b"]`, `xs[i]` -> `["xs", "*"]`)
/// for Law-of-Exclusivity aliasing checks (`E0820`).
pub fn extract_access_path(expr: &Expr) -> Option<Vec<String>> {
    match &expr.kind {
        ExprKind::Ident(s) => Some(vec![s.clone()]),
        ExprKind::Field { target, field } => {
            let mut p = extract_access_path(target)?;
            p.push(field.clone());
            Some(p)
        }
        ExprKind::TupleIndex { target, index } => {
            let mut p = extract_access_path(target)?;
            p.push(index.to_string());
            Some(p)
        }
        ExprKind::Index { target, .. } => {
            let mut p = extract_access_path(target)?;
            p.push("*".into());
            Some(p)
        }
        _ => None,
    }
}

/// Returns `true` iff two memory access paths may alias (prefix overlap or wildcard index).
pub fn access_paths_overlap(a: &[String], b: &[String]) -> bool {
    if a.is_empty() || b.is_empty() || a[0] != b[0] {
        return false;
    }
    let min_len = a.len().min(b.len());
    for i in 0..min_len {
        if a[i] == "*" || b[i] == "*" {
            return true;
        }
        if a[i] != b[i] {
            return false;
        }
    }
    true
}

/// Splits a comma-separated generic argument list at top-level bracket depth 0.
fn split_top_level_commas(s: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth: usize = 0;
    let mut start = 0;
    for (i, ch) in s.char_indices() {
        match ch {
            '[' | '(' => depth += 1,
            ']' | ')' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                parts.push(s[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
    }
    if start <= s.len() {
        parts.push(s[start..].trim());
    }
    parts
}

/// Checks whether a linear type name represents a direct linear record/enum `T`
/// or a linear-carrying wrapper `Result[Ok,Err]` / `Option[T]` / `Tuple[T0,T1,...]`.
pub fn is_linear_ty_name(tname: &str, linear_records: &BTreeSet<String>) -> bool {
    if tname.is_empty() || tname == "_" {
        return false;
    }
    if linear_records.contains(tname) {
        return true;
    }
    if let Some(inner) = tname
        .strip_prefix("Result[")
        .and_then(|s| s.strip_suffix(']'))
    {
        return split_top_level_commas(inner)
            .into_iter()
            .any(|p| is_linear_ty_name(p, linear_records));
    }
    if let Some(inner) = tname
        .strip_prefix("Option[")
        .and_then(|s| s.strip_suffix(']'))
    {
        return is_linear_ty_name(inner, linear_records);
    }
    if let Some(inner) = tname
        .strip_prefix("Tuple[")
        .and_then(|s| s.strip_suffix(']'))
    {
        return split_top_level_commas(inner)
            .into_iter()
            .any(|p| is_linear_ty_name(p, linear_records));
    }
    if let Some(lb) = tname.find('[')
        && tname.ends_with(']')
    {
        let base = tname[..lb].trim();
        let inner = &tname[lb + 1..tname.len() - 1];
        if linear_records.contains(base) {
            return true;
        }
        return split_top_level_commas(inner)
            .into_iter()
            .any(|p| is_linear_ty_name(p.trim(), linear_records));
    }
    false
}

/// Extracts per-slot linear payload types for matching `variant_name` against `scrut_ty`.
fn unwrap_linear_slots_for_variant(
    scrut_ty: &str,
    variant_name: &str,
    linear_records: &BTreeSet<String>,
    linear_enum_payloads: &BTreeMap<(String, String), Vec<Option<String>>>,
) -> Vec<Option<String>> {
    let short = variant_name.rsplit('.').next().unwrap_or(variant_name);
    if let Some(inner) = scrut_ty
        .strip_prefix("Result[")
        .and_then(|s| s.strip_suffix(']'))
    {
        let parts = split_top_level_commas(inner);
        if short == "Ok" {
            if let Some(ok_t) = parts.first() {
                if is_linear_ty_name(ok_t, linear_records) {
                    return vec![Some((*ok_t).to_string())];
                }
            }
            return vec![None];
        }
        if short == "Err" {
            if let Some(err_t) = parts.get(1) {
                if is_linear_ty_name(err_t, linear_records) {
                    return vec![Some((*err_t).to_string())];
                }
            }
            return vec![None];
        }
    }
    if short == "Some" {
        if let Some(inner) = scrut_ty
            .strip_prefix("Option[")
            .and_then(|s| s.strip_suffix(']'))
        {
            if is_linear_ty_name(inner, linear_records) {
                return vec![Some(inner.to_string())];
            }
            return vec![None];
        }
    }
    let scrut_base = scrut_ty.split('[').next().unwrap_or(scrut_ty);
    if let Some(slots) = linear_enum_payloads
        .get(&(scrut_ty.to_string(), short.to_string()))
        .or_else(|| linear_enum_payloads.get(&(scrut_base.to_string(), short.to_string())))
    {
        return slots.clone();
    }
    if let Some((epfx, _)) = variant_name.rsplit_once('.') {
        if let Some(slots) = linear_enum_payloads.get(&(epfx.to_string(), short.to_string())) {
            return slots.clone();
        }
    }
    if let Some(slots) = linear_enum_payloads.get(&("*".to_string(), short.to_string())) {
        return slots.clone();
    }
    Vec::new()
}

/// Unwraps the `Ok` / `Some` linear payload type produced by postfix `?` (`ExprKind::Try`).
pub fn unwrap_try_linear_ty(tname: &str, linear_records: &BTreeSet<String>) -> Option<String> {
    if let Some(inner) = tname
        .strip_prefix("Result[")
        .and_then(|s| s.strip_suffix(']'))
    {
        let ok_t = split_top_level_commas(inner).first().copied()?;
        if is_linear_ty_name(ok_t, linear_records) {
            return Some(ok_t.to_string());
        }
        return None;
    }
    if let Some(inner) = tname
        .strip_prefix("Option[")
        .and_then(|s| s.strip_suffix(']'))
    {
        if is_linear_ty_name(inner, linear_records) {
            return Some(inner.to_string());
        }
    }
    None
}

struct LinearCtx<'a> {
    fn_name: &'a str,
    linear_records: &'a BTreeSet<String>,
    linear_enum_payloads: &'a BTreeMap<(String, String), Vec<Option<String>>>,
    all_variants_linear_enums: &'a BTreeSet<String>,
    /// Owned `@mem.consume` parameters and owning-method `self` are exempted from `E0821`
    /// drop/use diagnostics, but MUST stay in `live` so holding them across `await` emits `E0862`.
    e0821_exempt_params: &'a BTreeSet<String>,
    infer_ty_name: &'a dyn Fn(&Expr, &BTreeMap<String, String>) -> Option<String>,
    is_param_borrowing: &'a dyn Fn(&Expr, usize, &BTreeMap<String, String>) -> bool,
    lookup_callback_slot: &'a dyn Fn(&Expr, usize) -> Option<(bool, Vec<TypeExpr>, Vec<bool>)>,
}

/// Linear / Must-Use Typestate Verification (`linear record`, transitive linear enums/tuples/Result/Option):
/// every binding of a linear type (or wrapper carrying a linear payload such as `TxStep.Fail(FailedTx, DbErr)`)
/// must be consumed exactly once before scope exit, early `return`, `?` propagation, or loop `break`/`continue`.
/// Emits `E0821` on dropped unconsumed tokens or use-after-consume, and `E0862` on any live linear
/// resource held across `await`.
#[allow(clippy::too_many_arguments)]
pub fn verify_linear_tokens(
    f: &FnDecl,
    linear_records: &BTreeSet<String>,
    records: &Arc<BTreeMap<String, RecordDecl>>,
    fn_var_types: &BTreeMap<String, TypeExpr>,
    let_record_rhs_tys: &std::collections::HashMap<NodeId, TypeExpr>,
    linear_enum_payloads: &BTreeMap<(String, String), Vec<Option<String>>>,
    all_variants_linear_enums: &BTreeSet<String>,
    infer_ty_name: &dyn Fn(&Expr, &BTreeMap<String, String>) -> Option<String>,
    is_param_borrowing: &dyn Fn(&Expr, usize, &BTreeMap<String, String>) -> bool,
    lookup_callback_slot: &dyn Fn(&Expr, usize) -> Option<(bool, Vec<TypeExpr>, Vec<bool>)>,
) -> Vec<Diagnostic> {
    if linear_records.is_empty() {
        return Vec::new();
    }
    let is_consumer_fn = f.attrs.iter().any(|a| a.name == "mem.consume");
    let is_borrow_fn = f.attrs.iter().any(|a| a.name == "mem.borrow");
    let mut borrowed_vars = BTreeSet::new();
    for p in &f.params {
        if p.is_inout || is_borrow_fn {
            borrowed_vars.insert(p.name.clone());
        }
    }
    let _ctx_guard = CURRENT_LINEAR_CTX.with(|cell| {
        let prev = cell.borrow_mut().replace(ActiveLinearCtx {
            records: Arc::clone(records),
            var_full_types: fn_var_types.clone(),
            let_record_rhs_tys: let_record_rhs_tys.clone(),
            borrowed_vars,
            is_borrow_fn,
        });
        LinearCtxGuard(prev)
    });
    let mut diags = Vec::new();
    let mut live: BTreeMap<String, (String, Span)> = BTreeMap::new();
    let mut consumed: BTreeMap<String, (String, Span)> = BTreeMap::new();
    let mut var_ty_names: BTreeMap<String, String> = BTreeMap::new();
    let mut e0821_exempt_params: BTreeSet<String> = BTreeSet::new();
    for p in &f.params {
        let tn = type_expr_to_linear_name(&p.ty, linear_records).unwrap_or_default();
        if !tn.is_empty() {
            var_ty_names.insert(p.name.clone(), tn.clone());
        }
        let tn_base = tn.split('[').next().unwrap_or(&tn);
        let is_own_method = !tn_base.is_empty()
            && (f.name.starts_with(&format!("{}.", tn_base))
                || f.name.starts_with(&format!("{}::", tn_base)));
        if !p.is_inout && !is_borrow_fn && is_linear_ty_name(&tn, linear_records) {
            live.insert(p.name.clone(), (tn, p.span));
            if is_consumer_fn || is_own_method {
                e0821_exempt_params.insert(p.name.clone());
            }
        }
    }
    let ctx = LinearCtx {
        fn_name: &f.name,
        linear_records,
        linear_enum_payloads,
        all_variants_linear_enums,
        e0821_exempt_params: &e0821_exempt_params,
        infer_ty_name,
        is_param_borrowing,
        lookup_callback_slot,
    };
    let mut flow = LinearFlow::default();
    let mut returned = false;
    check_linear_block(
        &f.body,
        &ctx,
        &mut var_ty_names,
        &mut live,
        &mut consumed,
        &mut flow,
        &mut returned,
        0,
        &mut diags,
    );
    if !returned {
        for (v, (ty, sp)) in &live {
            if e0821_exempt_params.contains(v) {
                continue;
            }
            diags.push(Diagnostic {
                code: "E0821".into(),
                message: format!(
                    "linear resource `{}` of type `{}` in `{}` is dropped without being consumed",
                    v, ty, f.name
                ),
                span: *sp,
                notes: vec![format!(
                    "`{}` is a linear type: pass it to a consuming method/function or return it",
                    ty
                )],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }
    }
    diags
}

pub fn type_expr_to_linear_name(
    ty: &TypeExpr,
    linear_records: &BTreeSet<String>,
) -> Option<String> {
    match ty {
        TypeExpr::Named { name, args, .. } => {
            if linear_records.contains(name) {
                if args.is_empty() {
                    return Some(name.clone());
                }
                let formatted: Vec<String> = args
                    .iter()
                    .map(|a| {
                        type_expr_to_linear_name(a, linear_records)
                            .unwrap_or_else(|| a.display_name())
                    })
                    .collect();
                return Some(format!("{}[{}]", name, formatted.join(",")));
            }
            if name == "Result" && !args.is_empty() {
                let ok_lin = args
                    .first()
                    .and_then(|a| type_expr_to_linear_name(a, linear_records))
                    .filter(|s| is_linear_ty_name(s, linear_records));
                let err_lin = args
                    .get(1)
                    .and_then(|a| type_expr_to_linear_name(a, linear_records))
                    .filter(|s| is_linear_ty_name(s, linear_records));
                if ok_lin.is_some() || err_lin.is_some() {
                    let ok_s = ok_lin.unwrap_or_else(|| "_".into());
                    let err_s = err_lin.unwrap_or_else(|| "_".into());
                    return Some(format!("Result[{},{}]", ok_s, err_s));
                }
            }
            if name == "Option" && !args.is_empty() {
                if let Some(inner) = args
                    .first()
                    .and_then(|a| type_expr_to_linear_name(a, linear_records))
                    .filter(|s| is_linear_ty_name(s, linear_records))
                {
                    return Some(format!("Option[{}]", inner));
                }
            }
            if !args.is_empty() {
                let mut any_lin = false;
                let mut formatted = Vec::with_capacity(args.len());
                for a in args {
                    if let Some(s) = type_expr_to_linear_name(a, linear_records)
                        .filter(|s| is_linear_ty_name(s, linear_records))
                    {
                        any_lin = true;
                        formatted.push(s);
                    } else {
                        formatted.push(a.display_name());
                    }
                }
                if any_lin {
                    return Some(format!("{}[{}]", name, formatted.join(",")));
                }
            }
            Some(name.clone())
        }
        TypeExpr::Tuple(elems, _) => {
            let mut has_lin = false;
            let mut slots = Vec::with_capacity(elems.len());
            for e in elems {
                if let Some(s) = type_expr_to_linear_name(e, linear_records)
                    .filter(|s| is_linear_ty_name(s, linear_records))
                {
                    has_lin = true;
                    slots.push(s);
                } else {
                    slots.push("_".into());
                }
            }
            if has_lin {
                Some(format!("Tuple[{}]", slots.join(",")))
            } else {
                None
            }
        }
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn bind_linear_pattern(
    pat: &Pattern,
    expected_ty: &str,
    fn_name: &str,
    linear_records: &BTreeSet<String>,
    linear_enum_payloads: &BTreeMap<(String, String), Vec<Option<String>>>,
    all_variants_linear_enums: &BTreeSet<String>,
    arm_tys: &mut BTreeMap<String, String>,
    arm_live: &mut BTreeMap<String, (String, Span)>,
    arm_cons: &mut BTreeMap<String, (String, Span)>,
    arm_locals: &mut Vec<String>,
    diags: &mut Vec<Diagnostic>,
) {
    let expected_is_lin = is_linear_ty_name(expected_ty, linear_records);
    match pat {
        Pattern::Variant {
            name,
            binding,
            span,
        } => {
            let slots = unwrap_linear_slots_for_variant(
                expected_ty,
                name,
                linear_records,
                linear_enum_payloads,
            );
            if let Some(Some(inner_lin)) = slots.first() {
                match binding.as_deref() {
                    Some("_") | None => {
                        diags.push(Diagnostic {
                            code: "E0821".into(),
                            message: format!(
                                "cannot discard linear payload of `{}` in `match` inside `{}`",
                                inner_lin, fn_name
                            ),
                            span: *span,
                            notes: vec![
                                "bind and explicitly consume or return the linear payload".into(),
                            ],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                    Some(b) => {
                        arm_tys.insert(b.to_string(), inner_lin.clone());
                        arm_live.insert(b.to_string(), (inner_lin.clone(), *span));
                        arm_cons.remove(b);
                        arm_locals.push(b.to_string());
                    }
                }
            }
        }
        Pattern::VariantMulti {
            name,
            patterns,
            span,
        } => {
            let slots = unwrap_linear_slots_for_variant(
                expected_ty,
                name,
                linear_records,
                linear_enum_payloads,
            );
            for (idx, sub_pat) in patterns.iter().enumerate() {
                if let Some(Some(slot_ty)) = slots.get(idx) {
                    bind_linear_pattern(
                        sub_pat,
                        slot_ty,
                        fn_name,
                        linear_records,
                        linear_enum_payloads,
                        all_variants_linear_enums,
                        arm_tys,
                        arm_live,
                        arm_cons,
                        arm_locals,
                        diags,
                    );
                }
            }
            // If pattern omitted trailing slots that carry linear values:
            for slot_ty in slots.iter().skip(patterns.len()).flatten() {
                diags.push(Diagnostic {
                    code: "E0821".into(),
                    message: format!(
                        "cannot discard linear payload `{}` in variant `{}` inside `{}`",
                        slot_ty, name, fn_name
                    ),
                    span: *span,
                    notes: vec!["bind and explicitly consume every linear payload".into()],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
        }
        Pattern::Tuple(pats, _) => {
            if let Some(inner) = expected_ty
                .strip_prefix("Tuple[")
                .and_then(|s| s.strip_suffix(']'))
            {
                let slots = split_top_level_commas(inner);
                for (idx, sub_pat) in pats.iter().enumerate() {
                    if let Some(slot_ty) = slots.get(idx) {
                        if is_linear_ty_name(slot_ty, linear_records) {
                            bind_linear_pattern(
                                sub_pat,
                                slot_ty,
                                fn_name,
                                linear_records,
                                linear_enum_payloads,
                                all_variants_linear_enums,
                                arm_tys,
                                arm_live,
                                arm_cons,
                                arm_locals,
                                diags,
                            );
                        }
                    }
                }
            }
        }
        Pattern::Ident(b, span) if expected_is_lin => {
            if b == "_" {
                diags.push(Diagnostic {
                    code: "E0821".into(),
                    message: format!(
                        "cannot discard linear value of type `{}` with `_` in `match` inside `{}`",
                        expected_ty, fn_name
                    ),
                    span: *span,
                    notes: vec!["bind and explicitly consume or return the linear value".into()],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            } else {
                arm_tys.insert(b.clone(), expected_ty.to_string());
                arm_live.insert(b.clone(), (expected_ty.to_string(), *span));
                arm_cons.remove(b);
                arm_locals.push(b.clone());
            }
        }
        Pattern::Bind { name: b, span, .. } if expected_is_lin && b != "_" => {
            arm_tys.insert(b.clone(), expected_ty.to_string());
            arm_live.insert(b.clone(), (expected_ty.to_string(), *span));
            arm_cons.remove(b);
            arm_locals.push(b.clone());
        }
        Pattern::Wildcard(span) if expected_is_lin => {
            // Direct linear record, tuple carrying linear slot, or enum where EVERY variant is linear
            // cannot be safely wildcard-discarded without dropping a linear payload.
            let exp_base = expected_ty.split('[').next().unwrap_or(expected_ty);
            let is_always_linear = (linear_records.contains(exp_base)
                && (!linear_enum_payloads
                    .keys()
                    .any(|(en, _)| en == exp_base)
                    || all_variants_linear_enums.contains(exp_base)))
                || expected_ty.starts_with("Tuple[")
                || lookup_active_record(exp_base).is_some();
            if is_always_linear {
                diags.push(Diagnostic {
                    code: "E0821".into(),
                    message: format!(
                        "cannot discard linear value of type `{}` with `_` in `match` inside `{}`",
                        expected_ty, fn_name
                    ),
                    span: *span,
                    notes: vec!["bind and explicitly consume the linear value".into()],
                    counterexample: BTreeMap::new(), counterexample_kind: None,
                });
            }
        }
        _ => {}
    }
}

type LinearStateMap = BTreeMap<String, (String, Span)>;

#[derive(Default)]
struct LinearFlow<'a> {
    defers: Vec<(&'a Block, usize)>,
    /// Stack of active loops: each frame collects `(live, consumed)` snapshots at every `break`
    /// targeting that loop so post-loop state models `while true { ...; break }` and
    /// `while flag { ...; break }` accurately.
    loop_breaks: Vec<Vec<(LinearStateMap, LinearStateMap)>>,
    /// Active sibling linear temporaries evaluated earlier in an enclosing call, tuple, list,
    /// record literal, or record update (dropped on early-return `?` propagation).
    pending_temps: Vec<(String, Span)>,
}

fn subst_linear_type_expr(ty: &TypeExpr, subst: &BTreeMap<String, TypeExpr>) -> TypeExpr {
    match ty {
        TypeExpr::Named { name, args, version, span } => {
            if args.is_empty()
                && let Some(rep) = subst.get(name)
            {
                return rep.clone();
            }
            TypeExpr::Named {
                name: name.clone(),
                args: args.iter().map(|a| subst_linear_type_expr(a, subst)).collect(),
                version: version.clone(),
                span: *span,
            }
        }
        TypeExpr::Tuple(elems, sp) => TypeExpr::Tuple(
            elems.iter().map(|e| subst_linear_type_expr(e, subst)).collect(),
            *sp,
        ),
        TypeExpr::Array { elem, len, span } => TypeExpr::Array {
            elem: Box::new(subst_linear_type_expr(elem, subst)),
            len: *len,
            span: *span,
        },
        other => other.clone(),
    }
}

#[allow(clippy::too_many_arguments)]
fn run_deferred_blocks(
    defers: &[&Block],
    ctx: &LinearCtx<'_>,
    var_ty_names: &mut BTreeMap<String, String>,
    live: &mut LinearStateMap,
    consumed: &mut LinearStateMap,
    diags: &mut Vec<Diagnostic>,
) {
    for d_blk in defers.iter().rev() {
        let mut nested_flow = LinearFlow::default();
        let mut r_sub = false;
        check_linear_block(
            d_blk,
            ctx,
            var_ty_names,
            live,
            consumed,
            &mut nested_flow,
            &mut r_sub,
            0,
            diags,
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn check_linear_block<'a>(
    blk: &'a Block,
    ctx: &LinearCtx<'_>,
    var_ty_names: &mut BTreeMap<String, String>,
    live: &mut LinearStateMap,
    consumed: &mut LinearStateMap,
    active_defers: &mut LinearFlow<'a>,
    returned: &mut bool,
    loop_depth: usize,
    diags: &mut Vec<Diagnostic>,
) {
    let mut block_locals: Vec<String> = Vec::new();
    let defer_base = active_defers.defers.len();
    for s in &blk.stmts {
        match s {
            Stmt::Let { name, ty, value, span, .. } => {
                consume_linear_expr(
                    value,
                    ctx,
                    var_ty_names,
                    live,
                    consumed,
                    active_defers,
                    true,
                    loop_depth,
                    diags,
                );
                let tn = ty
                    .as_ref()
                    .and_then(|t| type_expr_to_linear_name(t, ctx.linear_records))
                    .or_else(|| (ctx.infer_ty_name)(value, var_ty_names))
                    .or_else(|| {
                        lookup_let_record_rhs_ty(value)
                            .and_then(|t| type_expr_to_linear_name(&t, ctx.linear_records))
                    });
                if let Some(tname) = tn {
                    var_ty_names.insert(name.clone(), tname.clone());
                    if is_linear_ty_name(&tname, ctx.linear_records) {
                        if name == "_" {
                            diags.push(Diagnostic {
                                code: "E0821".into(),
                                message: format!(
                                    "cannot discard linear value of type `{}` with `_` in `{}`",
                                    tname, ctx.fn_name
                                ),
                                span: *span,
                                notes: vec!["bind and explicitly consume or return the linear resource".into()],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        } else {
                            live.insert(name.clone(), (tname, *span));
                            consumed.remove(name);
                            block_locals.push(name.clone());
                        }
                    }
                }
            }
            Stmt::LetTuple { names, ty, value, span, .. } => {
                consume_linear_expr(
                    value,
                    ctx,
                    var_ty_names,
                    live,
                    consumed,
                    active_defers,
                    true,
                    loop_depth,
                    diags,
                );
                let tn = ty
                    .as_ref()
                    .and_then(|t| type_expr_to_linear_name(t, ctx.linear_records))
                    .or_else(|| (ctx.infer_ty_name)(value, var_ty_names));
                if let Some(tname) = tn {
                    if let Some(inner) = tname
                        .strip_prefix("Tuple[")
                        .and_then(|s| s.strip_suffix(']'))
                    {
                        let slots = split_top_level_commas(inner);
                        for (idx, nm) in names.iter().enumerate() {
                            if let Some(slot_ty) = slots.get(idx) {
                                if is_linear_ty_name(slot_ty, ctx.linear_records) {
                                    if nm == "_" {
                                        diags.push(Diagnostic {
                                            code: "E0821".into(),
                                            message: format!(
                                                "cannot discard linear tuple element `{}` with `_` in `{}`",
                                                slot_ty, ctx.fn_name
                                            ),
                                            span: *span,
                                            notes: vec!["bind and explicitly consume the linear resource".into()],
                                            counterexample: BTreeMap::new(), counterexample_kind: None,
                                        });
                                    } else {
                                        var_ty_names.insert(nm.clone(), (*slot_ty).to_string());
                                        live.insert(nm.clone(), ((*slot_ty).to_string(), *span));
                                        consumed.remove(nm);
                                        block_locals.push(nm.clone());
                                    }
                                }
                            }
                        }
                    }
                }
            }
            Stmt::LetRecord {
                ty,
                fields,
                value,
                span,
                ..
            } => {
                // Resolve record name AND concrete generic type arguments (falling back to the
                // checker-resolved RHS type when pattern omits `[T, ...]`, e.g. `let Box { value = _ } = b`).
                let rhs_resolved_ty = lookup_let_record_rhs_ty(value);
                let (rec_name_opt, rec_args): (Option<String>, Vec<TypeExpr>) = match (ty, &rhs_resolved_ty) {
                    (
                        TypeExpr::Named { name, args, .. },
                        Some(TypeExpr::Named { args: rhs_args, .. }),
                    ) if args.is_empty() && !rhs_args.is_empty() => {
                        (Some(name.clone()), rhs_args.clone())
                    }
                    (TypeExpr::Named { name, args, .. }, _) => (Some(name.clone()), args.clone()),
                    (_, Some(TypeExpr::Named { name, args, .. })) => {
                        (Some(name.clone()), args.clone())
                    }
                    _ => (None, Vec::new()),
                };
                let rec_opt = rec_name_opt.as_deref().and_then(lookup_active_record);
                let mut tp_subst: BTreeMap<String, TypeExpr> = BTreeMap::new();
                if let Some(ref rec) = rec_opt {
                    for (tp, arg) in rec.type_params.iter().zip(rec_args.iter()) {
                        tp_subst.insert(tp.clone(), arg.clone());
                    }
                }
                let rec_carries_linear = rec_opt.as_ref().is_some_and(|rec| {
                    rec.is_linear
                        || ctx.linear_records.contains(&rec.name)
                        || rec.fields.iter().any(|fdecl| {
                            let fty = if tp_subst.is_empty() {
                                fdecl.ty.clone()
                            } else {
                                subst_linear_type_expr(&fdecl.ty, &tp_subst)
                            };
                            type_expr_to_linear_name(&fty, ctx.linear_records)
                                .is_some_and(|s| is_linear_ty_name(&s, ctx.linear_records))
                        })
                }) || rhs_resolved_ty.as_ref().is_some_and(|rt| {
                    type_expr_to_linear_name(rt, ctx.linear_records)
                        .is_some_and(|s| is_linear_ty_name(&s, ctx.linear_records))
                });

                // Soundness guard #2: forbid destructuring a linear-bearing record out of a
                // projected field/tuple/index (`let Inner { token } = outer.inner`), which would
                // leave the enclosing container partially moved and allow double consumption!
                if rec_carries_linear && is_projected_expr(value) {
                    diags.push(Diagnostic {
                        code: "E0821".into(),
                        message: format!(
                            "cannot destructure linear record `{}` out of a projected field or index in `{}`",
                            rec_name_opt.as_deref().unwrap_or("<record>"),
                            ctx.fn_name
                        ),
                        span: *span,
                        notes: vec![
                            "moving linear fields out of a nested projection would leave the enclosing value partially moved; destructure the enclosing record first".into(),
                        ],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }

                // Soundness guard #3: forbid destructuring a linear-bearing record out of a
                // borrowed (`inout` or `@mem.borrow`) parameter — cannot move owned linear values
                // out of a borrow!
                if rec_carries_linear
                    && let Some(borrow_root) = is_borrowed_linear_source(value)
                {
                    diags.push(Diagnostic {
                        code: "E0821".into(),
                        message: format!(
                            "cannot destructure linear record `{}` from borrowed/`inout` binding `{}` in `{}`",
                            rec_name_opt.as_deref().unwrap_or("<record>"),
                            borrow_root,
                            ctx.fn_name
                        ),
                        span: *span,
                        notes: vec![
                            "moving owned linear fields out of an `inout` or `@mem.borrow` parameter would duplicate ownership with the caller".into(),
                        ],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }

                // Consume the outer `@linear` container (and flag use-after-consume / MaybeLive reuse).
                consume_linear_expr(
                    value,
                    ctx,
                    var_ty_names,
                    live,
                    consumed,
                    active_defers,
                    true,
                    loop_depth,
                    diags,
                );
                if let Some(rec) = rec_opt {
                    let mut bound_by_field: BTreeMap<&str, Vec<(&str, Span)>> = BTreeMap::new();
                    for (fname, bname, fspan) in fields {
                        bound_by_field
                            .entry(fname.as_str())
                            .or_default()
                            .push((bname.as_str(), *fspan));
                    }
                    for fdecl in &rec.fields {
                        let fty = if tp_subst.is_empty() {
                            fdecl.ty.clone()
                        } else {
                            subst_linear_type_expr(&fdecl.ty, &tp_subst)
                        };
                        let lin_fty = type_expr_to_linear_name(&fty, ctx.linear_records)
                            .filter(|s| is_linear_ty_name(s, ctx.linear_records));
                        let Some(lin_ty) = lin_fty else {
                            continue;
                        };
                        match bound_by_field.get(fdecl.name.as_str()) {
                            None => {
                                diags.push(Diagnostic {
                                    code: "E0821".into(),
                                    message: format!(
                                        "destructuring linear record `{}` omits linear field `{}` of type `{}` in `{}`",
                                        rec.name, fdecl.name, lin_ty, ctx.fn_name
                                    ),
                                    span: *span,
                                    notes: vec![
                                        "bind and explicitly consume every `@linear` field when destructuring a record".into(),
                                    ],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                });
                            }
                            Some(entries) => {
                                for (idx, (bname, fspan)) in entries.iter().enumerate() {
                                    if *bname == "_" {
                                        diags.push(Diagnostic {
                                            code: "E0821".into(),
                                            message: format!(
                                                "cannot discard linear field `{}` of type `{}` with `_` when destructuring `{}` in `{}`",
                                                fdecl.name, lin_ty, rec.name, ctx.fn_name
                                            ),
                                            span: *fspan,
                                            notes: vec![
                                                "bind and explicitly consume or return the linear field".into(),
                                            ],
                                            counterexample: BTreeMap::new(), counterexample_kind: None,
                                        });
                                    } else if idx > 0 {
                                        diags.push(Diagnostic {
                                            code: "E0821".into(),
                                            message: format!(
                                                "cannot bind linear field `{}` of `{}` more than once in `{}`",
                                                fdecl.name, rec.name, ctx.fn_name
                                            ),
                                            span: *fspan,
                                            notes: vec!["each linear field may be moved out at most once".into()],
                                            counterexample: BTreeMap::new(), counterexample_kind: None,
                                        });
                                    } else {
                                        var_ty_names.insert((*bname).to_string(), lin_ty.clone());
                                        live.insert((*bname).to_string(), (lin_ty.clone(), *fspan));
                                        consumed.remove(*bname);
                                        block_locals.push((*bname).to_string());
                                    }
                                }
                            }
                        }
                    }
                }
            }
            Stmt::Assign { target, value, .. } => {
                consume_linear_expr(
                    value,
                    ctx,
                    var_ty_names,
                    live,
                    consumed,
                    active_defers,
                    true,
                    loop_depth,
                    diags,
                );
                if let ExprKind::Ident(n) = &target.kind {
                    if let Some((ty, sp)) = live.get(n)
                        && !ctx.e0821_exempt_params.contains(n)
                    {
                        diags.push(Diagnostic {
                            code: "E0821".into(),
                            message: format!(
                                "cannot overwrite unconsumed linear resource `{}` of type `{}` in `{}`",
                                n, ty, ctx.fn_name
                            ),
                            span: *sp,
                            notes: vec!["consume the previous linear handle before reassigning".into()],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                } else {
                    // Mutating a field/index on an already-consumed linear handle (e.g. `b.seal(); b.count = 1`)
                    // is a use-after-consume (`E0821`), while mutating a field on a live linear handle keeps it live!
                    consume_linear_expr(
                        target,
                        ctx,
                        var_ty_names,
                        live,
                        consumed,
                        active_defers,
                        false,
                        loop_depth,
                        diags,
                    );
                }
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    consume_linear_expr(
                        v,
                        ctx,
                        var_ty_names,
                        live,
                        consumed,
                        active_defers,
                        true,
                        loop_depth,
                        diags,
                    );
                }
                // Run all active enclosing `defer` blocks in LIFO order before return leak check.
                let defers_to_run: Vec<&Block> =
                    active_defers.defers.iter().map(|(b, _)| *b).collect();
                run_deferred_blocks(&defers_to_run, ctx, var_ty_names, live, consumed, diags);
                for (v, (ty, sp)) in live.iter() {
                    if ctx.e0821_exempt_params.contains(v) {
                        continue;
                    }
                    diags.push(Diagnostic {
                        code: "E0821".into(),
                        message: format!(
                            "early return in `{}` drops unconsumed linear resource `{}` of type `{}`",
                            ctx.fn_name, v, ty
                        ),
                        span: *sp,
                        notes: vec!["consume or return all linear handles on every return path".into()],
                        counterexample: BTreeMap::new(), counterexample_kind: None,
                    });
                }
                live.clear();
                *returned = true;
                active_defers.defers.truncate(defer_base);
                return;
            }
            Stmt::Break { span, .. } | Stmt::Continue { span, .. } if loop_depth > 0 => {
                let is_break = matches!(s, Stmt::Break { .. });
                if let Stmt::Break { value: Some(v), .. } = s {
                    consume_linear_expr(
                        v,
                        ctx,
                        var_ty_names,
                        live,
                        consumed,
                        active_defers,
                        true,
                        loop_depth,
                        diags,
                    );
                }
                let loop_defers: Vec<&Block> = active_defers
                    .defers
                    .iter()
                    .filter(|(_, d)| *d == loop_depth)
                    .map(|(b, _)| *b)
                    .collect();
                run_deferred_blocks(&loop_defers, ctx, var_ty_names, live, consumed, diags);
                for local in &block_locals {
                    if let Some((ty, _)) = live.get(local) {
                        diags.push(Diagnostic {
                            code: "E0821".into(),
                            message: format!(
                                "loop jump (`break`/`continue`) in `{}` drops unconsumed linear resource `{}` of type `{}`",
                                ctx.fn_name, local, ty
                            ),
                            span: *span,
                            notes: vec!["consume the linear resource before `break` or `continue`".into()],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                }
                if is_break
                    && let Some(brk_exits) = active_defers.loop_breaks.last_mut()
                {
                    let mut brk_live = live.clone();
                    for local in &block_locals {
                        brk_live.remove(local);
                    }
                    brk_exits.push((brk_live, consumed.clone()));
                }
                *returned = true;
                active_defers.defers.truncate(defer_base);
                return;
            }
            Stmt::Expr { expr, is_discard, span } => {
                let expr_ret = consume_linear_expr(
                    expr,
                    ctx,
                    var_ty_names,
                    live,
                    consumed,
                    active_defers,
                    false,
                    loop_depth,
                    diags,
                );
                if expr_ret {
                    *returned = true;
                    active_defers.defers.truncate(defer_base);
                    return;
                }
                if let Some(tname) = (ctx.infer_ty_name)(expr, var_ty_names) {
                    if is_linear_ty_name(&tname, ctx.linear_records) {
                        let message = if *is_discard {
                            format!(
                                "cannot discard linear resource of type `{}` with `discard` in `{}`",
                                tname, ctx.fn_name
                            )
                        } else {
                            format!(
                                "unused linear resource value of type `{}` in `{}`",
                                tname, ctx.fn_name
                            )
                        };
                        diags.push(Diagnostic {
                            code: "E0821".into(),
                            message,
                            span: *span,
                            notes: vec!["bind and explicitly consume or return this linear resource".into()],
                            counterexample: BTreeMap::new(), counterexample_kind: None,
                        });
                    }
                }
            }
            Stmt::Assert { cond, proof, .. } => {
                if proof.is_none() {
                    consume_linear_expr(
                        cond,
                        ctx,
                        var_ty_names,
                        live,
                        consumed,
                        active_defers,
                        false,
                        loop_depth,
                        diags,
                    );
                }
            }
            Stmt::While { cond, body, .. } => {
                consume_linear_expr(
                    cond,
                    ctx,
                    var_ty_names,
                    live,
                    consumed,
                    active_defers,
                    false,
                    loop_depth,
                    diags,
                );
                let pre_loop_live_map = live.clone();
                let pre_loop_consumed = consumed.clone();
                let mut r_sub = false;
                active_defers.loop_breaks.push(Vec::new());
                check_linear_block(
                    body,
                    ctx,
                    var_ty_names,
                    live,
                    consumed,
                    active_defers,
                    &mut r_sub,
                    loop_depth + 1,
                    diags,
                );
                let break_exits = active_defers.loop_breaks.pop().unwrap_or_default();
                if !r_sub {
                    for (k, (ty, sp)) in &pre_loop_live_map {
                        if !live.contains_key(k) && !ctx.e0821_exempt_params.contains(k) {
                            diags.push(Diagnostic {
                                code: "E0821".into(),
                                message: format!(
                                    "linear resource `{}` of type `{}` cannot be consumed inside a `while` loop in `{}`",
                                    k, ty, ctx.fn_name
                                ),
                                span: *sp,
                                notes: vec![
                                    "loop bodies may execute 0 or multiple times; borrow via `inout self` inside the loop and consume after the loop".into(),
                                ],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                    }
                }
                // Post-loop paths:
                // - Zero-iteration / condition-false exit is reachable iff `cond` is NOT literal `true`.
                // - Every `break` inside the loop contributes its exact `(live, consumed)` snapshot.
                // Joining both `live` and `consumed` across exit paths preserves `MaybeLive`:
                //   * `while true { t.commit(); break }; await tick()` -> `live = {}`, `consumed = {t}` (no false E0862; double-consume caught!)
                //   * `while flag { t.commit(); break }; t.commit()` -> `live = {t}`, `consumed = {t}` (catches BOTH E0821 double-consume AND E0862!)
                let can_skip_loop = !matches!(cond.kind, ExprKind::Bool(true));
                let mut post_paths: Vec<(LinearStateMap, LinearStateMap)> = Vec::new();
                if can_skip_loop {
                    post_paths.push((pre_loop_live_map.clone(), pre_loop_consumed.clone()));
                    if !r_sub {
                        post_paths.push((live.clone(), consumed.clone()));
                    }
                }
                post_paths.extend(break_exits);
                if post_paths.is_empty() {
                    if r_sub {
                        *returned = true;
                        active_defers.defers.truncate(defer_base);
                        return;
                    }
                } else {
                    let mut next_live = LinearStateMap::new();
                    let mut next_cons = LinearStateMap::new();
                    for (pl, pc) in post_paths {
                        for (k, v) in pl {
                            next_live.entry(k).or_insert(v);
                        }
                        for (k, v) in pc {
                            next_cons.entry(k).or_insert(v);
                        }
                    }
                    *live = next_live;
                    *consumed = next_cons;
                }
            }
            Stmt::For { iter, body, .. } => {
                consume_linear_expr(
                    iter,
                    ctx,
                    var_ty_names,
                    live,
                    consumed,
                    active_defers,
                    false,
                    loop_depth,
                    diags,
                );
                let pre_loop_live_map = live.clone();
                let pre_loop_consumed = consumed.clone();
                let mut r_sub = false;
                active_defers.loop_breaks.push(Vec::new());
                check_linear_block(
                    body,
                    ctx,
                    var_ty_names,
                    live,
                    consumed,
                    active_defers,
                    &mut r_sub,
                    loop_depth + 1,
                    diags,
                );
                let break_exits = active_defers.loop_breaks.pop().unwrap_or_default();
                if !r_sub {
                    for (k, (ty, sp)) in &pre_loop_live_map {
                        if !live.contains_key(k) && !ctx.e0821_exempt_params.contains(k) {
                            diags.push(Diagnostic {
                                code: "E0821".into(),
                                message: format!(
                                    "linear resource `{}` of type `{}` cannot be consumed inside a `for` loop in `{}`",
                                    k, ty, ctx.fn_name
                                ),
                                span: *sp,
                                notes: vec![
                                    "loop bodies may execute 0 or multiple times; borrow via `inout self` inside the loop and consume after the loop".into(),
                                ],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                    }
                }
                // A `for` loop can execute 0 times (empty collection/range) or exit via `break`.
                let mut post_paths: Vec<(LinearStateMap, LinearStateMap)> =
                    vec![(pre_loop_live_map, pre_loop_consumed)];
                if !r_sub {
                    post_paths.push((live.clone(), consumed.clone()));
                }
                post_paths.extend(break_exits);
                let mut next_live = LinearStateMap::new();
                let mut next_cons = LinearStateMap::new();
                for (pl, pc) in post_paths {
                    for (k, v) in pl {
                        next_live.entry(k).or_insert(v);
                    }
                    for (k, v) in pc {
                        next_cons.entry(k).or_insert(v);
                    }
                }
                *live = next_live;
                *consumed = next_cons;
            }
            Stmt::Defer { body, .. } => {
                // Deferred cleanup executes at scope exit / early return, NOT at registration time:
                // keep all linear resources live across any subsequent `await` in this scope!
                active_defers.defers.push((body, loop_depth));
            }
            Stmt::Phase { body, .. } | Stmt::Ghost { body, .. } => {
                let mut r_sub = false;
                check_linear_block(
                    body,
                    ctx,
                    var_ty_names,
                    live,
                    consumed,
                    active_defers,
                    &mut r_sub,
                    loop_depth,
                    diags,
                );
                if r_sub {
                    *returned = true;
                    active_defers.defers.truncate(defer_base);
                    return;
                }
            }
            _ => {}
        }
    }
    if let Some(t) = &blk.tail {
        let tail_ret = consume_linear_expr(
            t,
            ctx,
            var_ty_names,
            live,
            consumed,
            active_defers,
            true,
            loop_depth,
            diags,
        );
        if tail_ret {
            *returned = true;
            active_defers.defers.truncate(defer_base);
            return;
        }
    }
    // Execute `defer` blocks registered in THIS block in LIFO order on normal scope exit.
    let scope_defers: Vec<&Block> = active_defers
        .defers
        .drain(defer_base..)
        .map(|(b, _)| b)
        .collect();
    run_deferred_blocks(&scope_defers, ctx, var_ty_names, live, consumed, diags);
    for local in block_locals {
        if let Some((ty, sp)) = live.remove(&local) {
            diags.push(Diagnostic {
                code: "E0821".into(),
                message: format!(
                    "linear resource `{}` of type `{}` in `{}` is dropped without being consumed",
                    local, ty, ctx.fn_name
                ),
                span: sp,
                notes: vec![format!(
                    "`{}` is a linear type: pass it to a consuming method/function or return it",
                    ty
                )],
                counterexample: BTreeMap::new(), counterexample_kind: None,
            });
        }
    }
}

