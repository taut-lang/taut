//! Linear-token consumption and Law-of-Exclusivity aliasing verification.

use crate::checker::Diagnostic;
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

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
    if let Some(inner) = tname
        .strip_prefix("List[")
        .and_then(|s| s.strip_suffix(']'))
    {
        return is_linear_ty_name(inner, linear_records);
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
    if let Some(slots) = linear_enum_payloads.get(&(scrut_ty.to_string(), short.to_string())) {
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
    linear_enum_payloads: &BTreeMap<(String, String), Vec<Option<String>>>,
    all_variants_linear_enums: &BTreeSet<String>,
    infer_ty_name: &dyn Fn(&Expr, &BTreeMap<String, String>) -> Option<String>,
    is_param_borrowing: &dyn Fn(&Expr, usize, &BTreeMap<String, String>) -> bool,
) -> Vec<Diagnostic> {
    if linear_records.is_empty() {
        return Vec::new();
    }
    let mut diags = Vec::new();
    let mut live: BTreeMap<String, (String, Span)> = BTreeMap::new();
    let mut consumed: BTreeMap<String, (String, Span)> = BTreeMap::new();
    let mut var_ty_names: BTreeMap<String, String> = BTreeMap::new();
    let mut e0821_exempt_params: BTreeSet<String> = BTreeSet::new();
    let is_consumer_fn = f.attrs.iter().any(|a| a.name == "mem.consume");
    let is_borrow_fn = f.attrs.iter().any(|a| a.name == "mem.borrow");
    for p in &f.params {
        let tn = type_expr_to_linear_name(&p.ty, linear_records).unwrap_or_default();
        if !tn.is_empty() {
            var_ty_names.insert(p.name.clone(), tn.clone());
        }
        let is_own_method = !tn.is_empty()
            && (f.name.starts_with(&format!("{}.", tn))
                || f.name.starts_with(&format!("{}::", tn)));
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
                counterexample: BTreeMap::new(),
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
                return Some(name.clone());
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
                            counterexample: BTreeMap::new(),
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
                    counterexample: BTreeMap::new(),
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
                    counterexample: BTreeMap::new(),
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
            let is_always_linear = (linear_records.contains(expected_ty)
                && (!linear_enum_payloads
                    .keys()
                    .any(|(en, _)| en == expected_ty)
                    || all_variants_linear_enums.contains(expected_ty)))
                || expected_ty.starts_with("Tuple[");
            if is_always_linear {
                diags.push(Diagnostic {
                    code: "E0821".into(),
                    message: format!(
                        "cannot discard linear value of type `{}` with `_` in `match` inside `{}`",
                        expected_ty, fn_name
                    ),
                    span: *span,
                    notes: vec!["bind and explicitly consume the linear value".into()],
                    counterexample: BTreeMap::new(),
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
                    .or_else(|| (ctx.infer_ty_name)(value, var_ty_names));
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
                                counterexample: BTreeMap::new(),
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
                                            counterexample: BTreeMap::new(),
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
                            counterexample: BTreeMap::new(),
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
                        counterexample: BTreeMap::new(),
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
                            counterexample: BTreeMap::new(),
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
                            counterexample: BTreeMap::new(),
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
                                counterexample: BTreeMap::new(),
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
                                counterexample: BTreeMap::new(),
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
                counterexample: BTreeMap::new(),
            });
        }
    }
}

fn expr_contains_await(expr: &Expr) -> Option<Span> {
    match &expr.kind {
        ExprKind::Await(_) => Some(expr.span),
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::ArrayRepeat { value: e, .. }
        | ExprKind::GenericInst { expr: e, .. } => expr_contains_await(e),
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index { target: left, index: right }
        | ExprKind::Range { start: left, end: right } => {
            expr_contains_await(left).or_else(|| expr_contains_await(right))
        }
        ExprKind::Call { callee, args } => expr_contains_await(callee)
            .or_else(|| args.iter().find_map(|a| expr_contains_await(&a.value))),
        ExprKind::RecordLit { fields, .. } => {
            fields.iter().find_map(|(_, v)| expr_contains_await(v))
        }
        ExprKind::RecordUpdate { base, fields, .. } => expr_contains_await(base)
            .or_else(|| fields.iter().find_map(|(_, v)| expr_contains_await(v))),
        ExprKind::List(es) | ExprKind::Tuple(es) => es.iter().find_map(expr_contains_await),
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => expr_contains_await(cond)
            .or_else(|| block_contains_await(then_block))
            .or_else(|| else_branch.as_deref().and_then(expr_contains_await)),
        ExprKind::Match { scrutinee, arms } => expr_contains_await(scrutinee).or_else(|| {
            arms.iter().find_map(|a| {
                a.guard
                    .as_ref()
                    .and_then(expr_contains_await)
                    .or_else(|| expr_contains_await(&a.body))
            })
        }),
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => block_contains_await(b),
        _ => None,
    }
}

fn block_contains_await(blk: &Block) -> Option<Span> {
    for s in &blk.stmts {
        let hit = match s {
            Stmt::Let { value, .. } | Stmt::LetTuple { value, .. } => expr_contains_await(value),
            Stmt::Assign { target, value, .. } => {
                expr_contains_await(target).or_else(|| expr_contains_await(value))
            }
            Stmt::Return { value: Some(e), .. }
            | Stmt::Expr { expr: e, .. }
            | Stmt::Assert { cond: e, proof: None, .. } => expr_contains_await(e),
            Stmt::While { cond, body, .. } => {
                expr_contains_await(cond).or_else(|| block_contains_await(body))
            }
            Stmt::For { iter, body, .. } => {
                expr_contains_await(iter).or_else(|| block_contains_await(body))
            }
            Stmt::Phase { body, .. } | Stmt::Defer { body, .. } => block_contains_await(body),
            _ => None,
        };
        if hit.is_some() {
            return hit;
        }
    }
    blk.tail.as_deref().and_then(expr_contains_await)
}

/// Records whether a sibling argument/receiver/field/element `sub` leaves a live linear
/// value pending in the call/literal frame while subsequent siblings are evaluated.
#[allow(clippy::too_many_arguments)]
fn record_pending_linear_temp(
    sub: &Expr,
    borrows: bool,
    live_before: &BTreeMap<String, (String, Span)>,
    live_after: &BTreeMap<String, (String, Span)>,
    var_ty_names: &BTreeMap<String, String>,
    ctx: &LinearCtx<'_>,
    pending_linear_temps: &mut Vec<(String, Span)>,
) {
    let sub_ty = (ctx.infer_ty_name)(sub, var_ty_names);
    if let Some(ref tn) = sub_ty {
        // If `sub` evaluated to a non-linear type (e.g. `consume(t) -> Int` in
        // `combine(consume(t), await tick())`), any consumed resource is already gone!
        if !is_linear_ty_name(tn, ctx.linear_records) {
            return;
        }
        // Even when the callee parameter/receiver *borrows*, a fresh linear temporary
        // (e.g. `mint()` in `borrow(mint(), await tick())` or `mint().peek(await tick())`)
        // has no named entry in `live_after` and remains live across sibling evaluation!
        if borrows {
            if let ExprKind::Ident(id) = &sub.kind
                && live_after.contains_key(id)
            {
                return;
            }
            pending_linear_temps.push((tn.clone(), sub.span));
            return;
        }
        let before_len = pending_linear_temps.len();
        for (k, (ty, sp)) in live_before {
            if !live_after.contains_key(k) {
                pending_linear_temps.push((format!("{} ({})", k, ty), *sp));
            }
        }
        if pending_linear_temps.len() == before_len {
            pending_linear_temps.push((tn.clone(), sub.span));
        }
        return;
    }
    if !borrows
        && matches!(
            &sub.kind,
            ExprKind::Ident(_)
                | ExprKind::Tuple(_)
                | ExprKind::RecordLit { .. }
                | ExprKind::List(_)
                | ExprKind::If { .. }
                | ExprKind::Match { .. }
                | ExprKind::Block(_)
        )
    {
        for (k, (ty, sp)) in live_before {
            if !live_after.contains_key(k) {
                pending_linear_temps.push((format!("{} ({})", k, ty), *sp));
            }
        }
    }
}

/// Returns `true` iff every control-flow path through `expr` definitely returns/exits.
#[allow(clippy::too_many_arguments)]
fn consume_linear_expr<'a>(
    expr: &'a Expr,
    ctx: &LinearCtx<'_>,
    var_ty_names: &mut BTreeMap<String, String>,
    live: &mut LinearStateMap,
    consumed: &mut LinearStateMap,
    active_defers: &mut LinearFlow<'a>,
    in_move_pos: bool,
    loop_depth: usize,
    diags: &mut Vec<Diagnostic>,
) -> bool {
    match &expr.kind {
        ExprKind::Ident(s) => {
            if let Some((ty, _)) = consumed.get(s) {
                if !ctx.e0821_exempt_params.contains(s) {
                    diags.push(Diagnostic {
                        code: "E0821".into(),
                        message: format!(
                            "use-after-consume of linear resource `{}` of type `{}` in `{}`",
                            s, ty, ctx.fn_name
                        ),
                        span: expr.span,
                        notes: vec!["a linear resource can be consumed at most once".into()],
                        counterexample: BTreeMap::new(),
                    });
                }
            } else if in_move_pos {
                if let Some((ty, sp)) = live.remove(s) {
                    consumed.insert(s.clone(), (ty, sp));
                }
            }
            false
        }
        ExprKind::Field { target, .. } | ExprKind::TupleIndex { target, .. } => {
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
            false
        }
        ExprKind::Call { callee, args } => {
            let temp_base = active_defers.pending_temps.len();
            if let ExprKind::Field { target, .. } = &callee.kind {
                let recv_borrows = (ctx.is_param_borrowing)(expr, 0, var_ty_names);
                let live_before = live.clone();
                consume_linear_expr(
                    target,
                    ctx,
                    var_ty_names,
                    live,
                    consumed,
                    active_defers,
                    !recv_borrows,
                    loop_depth,
                    diags,
                );
                record_pending_linear_temp(
                    target,
                    recv_borrows,
                    &live_before,
                    live,
                    var_ty_names,
                    ctx,
                    &mut active_defers.pending_temps,
                );
                for (i, a) in args.iter().enumerate() {
                    if active_defers.pending_temps.len() > temp_base
                        && let Some(aw_sp) = expr_contains_await(&a.value)
                    {
                        for (desc, _) in &active_defers.pending_temps[temp_base..] {
                            diags.push(Diagnostic {
                                code: "E0862".into(),
                                message: format!(
                                    "linear resource `{}` cannot be held live across `await` in `{}`",
                                    desc, ctx.fn_name
                                ),
                                span: aw_sp,
                                notes: vec![
                                    "suspending at `await` in a subsequent argument may cancel the coroutine frame and silently drop earlier evaluated `@linear` temporaries; evaluate `await` before creating or passing `@linear` resources".into(),
                                ],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                    let arg_borrows = (ctx.is_param_borrowing)(expr, i + 1, var_ty_names);
                    let live_before_a = live.clone();
                    consume_linear_expr(
                        &a.value,
                        ctx,
                        var_ty_names,
                        live,
                        consumed,
                        active_defers,
                        !arg_borrows,
                        loop_depth,
                        diags,
                    );
                    record_pending_linear_temp(
                        &a.value,
                        arg_borrows,
                        &live_before_a,
                        live,
                        var_ty_names,
                        ctx,
                        &mut active_defers.pending_temps,
                    );
                }
            } else {
                consume_linear_expr(
                    callee,
                    ctx,
                    var_ty_names,
                    live,
                    consumed,
                    active_defers,
                    false,
                    loop_depth,
                    diags,
                );
                for (i, a) in args.iter().enumerate() {
                    if active_defers.pending_temps.len() > temp_base
                        && let Some(aw_sp) = expr_contains_await(&a.value)
                    {
                        for (desc, _) in &active_defers.pending_temps[temp_base..] {
                            diags.push(Diagnostic {
                                code: "E0862".into(),
                                message: format!(
                                    "linear resource `{}` cannot be held live across `await` in `{}`",
                                    desc, ctx.fn_name
                                ),
                                span: aw_sp,
                                notes: vec![
                                    "suspending at `await` in a subsequent argument may cancel the coroutine frame and silently drop earlier evaluated `@linear` temporaries; evaluate `await` before creating or passing `@linear` resources".into(),
                                ],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                    let arg_borrows = (ctx.is_param_borrowing)(expr, i, var_ty_names);
                    let live_before_a = live.clone();
                    consume_linear_expr(
                        &a.value,
                        ctx,
                        var_ty_names,
                        live,
                        consumed,
                        active_defers,
                        !arg_borrows,
                        loop_depth,
                        diags,
                    );
                    record_pending_linear_temp(
                        &a.value,
                        arg_borrows,
                        &live_before_a,
                        live,
                        var_ty_names,
                        ctx,
                        &mut active_defers.pending_temps,
                    );
                }
            }
            active_defers.pending_temps.truncate(temp_base);
            false
        }
        ExprKind::RecordLit { fields, .. } => {
            let temp_base = active_defers.pending_temps.len();
            for (_, v) in fields {
                if active_defers.pending_temps.len() > temp_base
                    && let Some(aw_sp) = expr_contains_await(v)
                {
                    for (desc, _) in &active_defers.pending_temps[temp_base..] {
                        diags.push(Diagnostic {
                            code: "E0862".into(),
                            message: format!(
                                "linear resource `{}` cannot be held live across `await` in `{}`",
                                desc, ctx.fn_name
                            ),
                            span: aw_sp,
                            notes: vec![
                                "suspending at `await` inside a record literal would hold earlier `@linear` field values across a suspension point; evaluate `await` first".into(),
                            ],
                            counterexample: BTreeMap::new(),
                        });
                    }
                }
                let live_before = live.clone();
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
                record_pending_linear_temp(
                    v,
                    false,
                    &live_before,
                    live,
                    var_ty_names,
                    ctx,
                    &mut active_defers.pending_temps,
                );
            }
            active_defers.pending_temps.truncate(temp_base);
            false
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => {
            let temp_base = active_defers.pending_temps.len();
            for e in es {
                if active_defers.pending_temps.len() > temp_base
                    && let Some(aw_sp) = expr_contains_await(e)
                {
                    for (desc, _) in &active_defers.pending_temps[temp_base..] {
                        diags.push(Diagnostic {
                            code: "E0862".into(),
                            message: format!(
                                "linear resource `{}` cannot be held live across `await` in `{}`",
                                desc, ctx.fn_name
                            ),
                            span: aw_sp,
                            notes: vec![
                                "suspending at `await` inside a tuple/list literal would hold earlier `@linear` elements across a suspension point; evaluate `await` first".into(),
                            ],
                            counterexample: BTreeMap::new(),
                        });
                    }
                }
                let live_before = live.clone();
                consume_linear_expr(
                    e,
                    ctx,
                    var_ty_names,
                    live,
                    consumed,
                    active_defers,
                    true,
                    loop_depth,
                    diags,
                );
                record_pending_linear_temp(
                    e,
                    false,
                    &live_before,
                    live,
                    var_ty_names,
                    ctx,
                    &mut active_defers.pending_temps,
                );
            }
            active_defers.pending_temps.truncate(temp_base);
            false
        }
        ExprKind::Match { scrutinee, arms } => {
            let scrut_ty = (ctx.infer_ty_name)(scrutinee, var_ty_names);
            let scrut_is_linear = scrut_ty
                .as_deref()
                .is_some_and(|t| is_linear_ty_name(t, ctx.linear_records));
            let pre_scrut_live = live.clone();
            consume_linear_expr(
                scrutinee,
                ctx,
                var_ty_names,
                live,
                consumed,
                active_defers,
                scrut_is_linear,
                loop_depth,
                diags,
            );
            // Track the linear scrutinee while arm guards evaluate so non-binding/wildcard
            // guards like `_ if await ready()` still see the scrutinee as live across `await`.
            let mut moved_scrut_entries: Vec<(String, (String, Span))> = Vec::new();
            if scrut_is_linear {
                for (k, v) in &pre_scrut_live {
                    if !live.contains_key(k) {
                        moved_scrut_entries.push((k.clone(), v.clone()));
                    }
                }
                if moved_scrut_entries.is_empty()
                    && let Some(ref sty) = scrut_ty
                {
                    moved_scrut_entries.push((
                        "<match scrutinee>".to_string(),
                        (sty.clone(), scrutinee.span),
                    ));
                }
            }
            let pre_live = live.clone();
            let mut merged_live: BTreeMap<String, (String, Span)> = BTreeMap::new();
            let mut all_cons: Vec<BTreeMap<String, (String, Span)>> = Vec::new();
            let mut any_non_returning = false;
            for arm in arms {
                let mut arm_live = pre_live.clone();
                let mut arm_cons = consumed.clone();
                let mut arm_tys = var_ty_names.clone();
                let mut arm_locals: Vec<String> = Vec::new();
                if let Some(ref sty) = scrut_ty {
                    for pat in &arm.patterns {
                        bind_linear_pattern(
                            pat,
                            sty,
                            ctx.fn_name,
                            ctx.linear_records,
                            ctx.linear_enum_payloads,
                            ctx.all_variants_linear_enums,
                            &mut arm_tys,
                            &mut arm_live,
                            &mut arm_cons,
                            &mut arm_locals,
                            diags,
                        );
                    }
                }
                if let Some(guard) = &arm.guard {
                    let mut guard_live = arm_live.clone();
                    let mut guard_cons = arm_cons.clone();
                    if scrut_is_linear && arm_locals.is_empty() {
                        for (sk, sv) in &moved_scrut_entries {
                            guard_live.entry(sk.clone()).or_insert_with(|| sv.clone());
                        }
                    }
                    consume_linear_expr(
                        guard,
                        ctx,
                        &mut arm_tys,
                        &mut guard_live,
                        &mut guard_cons,
                        active_defers,
                        false,
                        loop_depth,
                        diags,
                    );
                    for (k, (ty, sp)) in arm_live.iter() {
                        if !guard_live.contains_key(k) && !ctx.e0821_exempt_params.contains(k) {
                            diags.push(Diagnostic {
                                code: "E0821".into(),
                                message: format!(
                                    "linear resource `{}` of type `{}` cannot be consumed inside a `match` guard in `{}`",
                                    k, ty, ctx.fn_name
                                ),
                                span: *sp,
                                notes: vec!["a failed match guard falls through to subsequent arms; consume linear resources inside arm bodies instead".into()],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                }
                let mut arm_ret = false;
                if let ExprKind::Block(ablk) = &arm.body.kind {
                    check_linear_block(
                        ablk,
                        ctx,
                        &mut arm_tys,
                        &mut arm_live,
                        &mut arm_cons,
                        active_defers,
                        &mut arm_ret,
                        loop_depth,
                        diags,
                    );
                } else {
                    arm_ret = consume_linear_expr(
                        &arm.body,
                        ctx,
                        &mut arm_tys,
                        &mut arm_live,
                        &mut arm_cons,
                        active_defers,
                        in_move_pos,
                        loop_depth,
                        diags,
                    );
                }
                if !arm_ret {
                    for local in arm_locals {
                        if let Some((ty, sp)) = arm_live.remove(&local) {
                            diags.push(Diagnostic {
                                code: "E0821".into(),
                                message: format!(
                                    "linear resource `{}` of type `{}` bound in `match` arm of `{}` is dropped without being consumed",
                                    local, ty, ctx.fn_name
                                ),
                                span: sp,
                                notes: vec![format!("consume or return `{}` inside the `match` arm", local)],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                    any_non_returning = true;
                    merged_live.extend(arm_live);
                    all_cons.push(arm_cons);
                }
            }
            if any_non_returning {
                for cmap in all_cons {
                    for (k, v) in cmap {
                        if !merged_live.contains_key(&k) {
                            consumed.insert(k, v);
                        }
                    }
                }
                *live = merged_live;
                false
            } else {
                !arms.is_empty()
            }
        }
        ExprKind::If { cond, then_block, else_branch } => {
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
            let mut live_t = live.clone();
            let mut cons_t = consumed.clone();
            let mut ret_t = false;
            check_linear_block(
                then_block,
                ctx,
                &mut var_ty_names.clone(),
                &mut live_t,
                &mut cons_t,
                active_defers,
                &mut ret_t,
                loop_depth,
                diags,
            );
            if let Some(eb) = else_branch {
                let mut live_e = live.clone();
                let mut cons_e = consumed.clone();
                let mut ret_e = false;
                if let ExprKind::Block(eblk) = &eb.kind {
                    check_linear_block(
                        eblk,
                        ctx,
                        &mut var_ty_names.clone(),
                        &mut live_e,
                        &mut cons_e,
                        active_defers,
                        &mut ret_e,
                        loop_depth,
                        diags,
                    );
                } else {
                    ret_e = consume_linear_expr(
                        eb,
                        ctx,
                        &mut var_ty_names.clone(),
                        &mut live_e,
                        &mut cons_e,
                        active_defers,
                        in_move_pos,
                        loop_depth,
                        diags,
                    );
                }
                if ret_t && ret_e {
                    live.clear();
                    return true;
                }
                let mut merged_live = BTreeMap::new();
                if !ret_t {
                    merged_live.extend(live_t);
                    for (k, v) in cons_t {
                        consumed.entry(k).or_insert(v);
                    }
                }
                if !ret_e {
                    merged_live.extend(live_e);
                    for (k, v) in cons_e {
                        consumed.entry(k).or_insert(v);
                    }
                }
                *live = merged_live;
                false
            } else {
                if !ret_t {
                    for (k, (ty, sp)) in live.iter() {
                        if !live_t.contains_key(k) && !ctx.e0821_exempt_params.contains(k) {
                            diags.push(Diagnostic {
                                code: "E0821".into(),
                                message: format!(
                                    "linear resource `{}` of type `{}` is consumed inside `if` branch without `else` in `{}`",
                                    k, ty, ctx.fn_name
                                ),
                                span: *sp,
                                notes: vec!["consume the resource on both `if` and `else` branches or return inside the `if` branch".into()],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                }
                false
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
            let mut r = false;
            check_linear_block(
                b,
                ctx,
                var_ty_names,
                live,
                consumed,
                active_defers,
                &mut r,
                loop_depth,
                diags,
            );
            r
        }
        ExprKind::Binary { op, left, right } => {
            consume_linear_expr(
                left,
                ctx,
                var_ty_names,
                live,
                consumed,
                active_defers,
                false,
                loop_depth,
                diags,
            );
            if matches!(op, BinOp::And | BinOp::Or | BinOp::Implies) {
                let mut live_r = live.clone();
                let mut cons_r = consumed.clone();
                consume_linear_expr(
                    right,
                    ctx,
                    var_ty_names,
                    &mut live_r,
                    &mut cons_r,
                    active_defers,
                    false,
                    loop_depth,
                    diags,
                );
                for (k, (ty, sp)) in live.iter() {
                    if !live_r.contains_key(k) && !ctx.e0821_exempt_params.contains(k) {
                        diags.push(Diagnostic {
                            code: "E0821".into(),
                            message: format!(
                                "linear resource `{}` of type `{}` is conditionally consumed in short-circuit right-hand side in `{}`",
                                k, ty, ctx.fn_name
                            ),
                            span: *sp,
                            notes: vec!["short-circuit `&&`/`||`/`=>` may skip the right-hand side; consume linear resources unconditionally or in both `if`/`else` branches".into()],
                            counterexample: BTreeMap::new(),
                        });
                    }
                }
            } else {
                consume_linear_expr(
                    right,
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
            false
        }
        ExprKind::Try(e) => {
            consume_linear_expr(
                e,
                ctx,
                var_ty_names,
                live,
                consumed,
                active_defers,
                in_move_pos,
                loop_depth,
                diags,
            );
            // Early-return propagation `?` runs enclosing `defer` blocks on the error path;
            // any linear resource still live after defers would be dropped!
            let mut try_live = live.clone();
            let mut try_cons = consumed.clone();
            let mut try_tys = var_ty_names.clone();
            let mut scratch_diags = Vec::new();
            let defers_to_run: Vec<&Block> =
                active_defers.defers.iter().map(|(b, _)| *b).collect();
            run_deferred_blocks(
                &defers_to_run,
                ctx,
                &mut try_tys,
                &mut try_live,
                &mut try_cons,
                &mut scratch_diags,
            );
            for (v, (ty, _)) in try_live.iter() {
                if ctx.e0821_exempt_params.contains(v) {
                    continue;
                }
                diags.push(Diagnostic {
                    code: "E0821".into(),
                    message: format!(
                        "`?` early return in `{}` would drop unconsumed linear resource `{}` of type `{}`",
                        ctx.fn_name, v, ty
                    ),
                    span: expr.span,
                    notes: vec!["handle the error explicitly (consuming/rolling back the linear resource) instead of using `?` while it is live".into()],
                    counterexample: BTreeMap::new(),
                });
            }
            for (desc, _) in &active_defers.pending_temps {
                diags.push(Diagnostic {
                    code: "E0821".into(),
                    message: format!(
                        "`?` early return in `{}` would drop unconsumed linear temporary `{}`",
                        ctx.fn_name, desc
                    ),
                    span: expr.span,
                    notes: vec!["evaluate `?` before constructing or passing `@linear` sibling arguments/fields".into()],
                    counterexample: BTreeMap::new(),
                });
            }
            false
        }
        ExprKind::Await(e) => {
            consume_linear_expr(
                e,
                ctx,
                var_ty_names,
                live,
                consumed,
                active_defers,
                false,
                loop_depth,
                diags,
            );
            // VF-08 / DEF-156 (`E0862`): Any `@linear` resource live across an `await`
            // suspension point (including owned `@mem.consume` params, owning-method `self`,
            // defer-scheduled locals, and match scrutinees during guards) risks silent drop/leak
            // if the stackless coroutine frame is cancelled.
            for (v, (ty, _)) in live.iter() {
                diags.push(Diagnostic {
                    code: "E0862".into(),
                    message: format!(
                        "linear resource `{}` of type `{}` cannot be held live across `await` in `{}`",
                        v, ty, ctx.fn_name
                    ),
                    span: expr.span,
                    notes: vec![
                        "suspending at `await` may cancel the coroutine frame and silently drop live `@linear` resources; consume, commit, or rollback the resource before `await`".into(),
                    ],
                    counterexample: BTreeMap::new(),
                });
            }
            false
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::ArrayRepeat { value: e, .. }
        | ExprKind::GenericInst { expr: e, .. } => {
            consume_linear_expr(
                e,
                ctx,
                var_ty_names,
                live,
                consumed,
                active_defers,
                in_move_pos,
                loop_depth,
                diags,
            )
        }
        ExprKind::Index { target: a, index: b } | ExprKind::Range { start: a, end: b } => {
            consume_linear_expr(
                a,
                ctx,
                var_ty_names,
                live,
                consumed,
                active_defers,
                false,
                loop_depth,
                diags,
            );
            consume_linear_expr(
                b,
                ctx,
                var_ty_names,
                live,
                consumed,
                active_defers,
                false,
                loop_depth,
                diags,
            );
            false
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            let temp_base = active_defers.pending_temps.len();
            let base_ty = (ctx.infer_ty_name)(base, var_ty_names);
            let base_is_lin = base_ty
                .as_deref()
                .is_some_and(|t| is_linear_ty_name(t, ctx.linear_records));
            let live_before_base = live.clone();
            consume_linear_expr(
                base,
                ctx,
                var_ty_names,
                live,
                consumed,
                active_defers,
                base_is_lin,
                loop_depth,
                diags,
            );
            record_pending_linear_temp(
                base,
                !base_is_lin,
                &live_before_base,
                live,
                var_ty_names,
                ctx,
                &mut active_defers.pending_temps,
            );
            for (_, v) in fields {
                if active_defers.pending_temps.len() > temp_base
                    && let Some(aw_sp) = expr_contains_await(v)
                {
                    for (desc, _) in &active_defers.pending_temps[temp_base..] {
                        diags.push(Diagnostic {
                            code: "E0862".into(),
                            message: format!(
                                "linear resource `{}` cannot be held live across `await` in `{}`",
                                desc, ctx.fn_name
                            ),
                            span: aw_sp,
                            notes: vec![
                                "suspending at `await` inside a record update would hold earlier `@linear` values across a suspension point; evaluate `await` first".into(),
                            ],
                            counterexample: BTreeMap::new(),
                        });
                    }
                }
                let live_before = live.clone();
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
                record_pending_linear_temp(
                    v,
                    false,
                    &live_before,
                    live,
                    var_ty_names,
                    ctx,
                    &mut active_defers.pending_temps,
                );
            }
            active_defers.pending_temps.truncate(temp_base);
            false
        }
        _ => false,
    }
}
