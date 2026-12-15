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

/// Linear / Must-Use Typestate Verification (`linear record`, transitive linear enums/tuples/Result/Option):
/// every binding of a linear type (or wrapper carrying a linear payload such as `TxStep.Fail(FailedTx, DbErr)`)
/// must be consumed exactly once before scope exit, early `return`, `?` propagation, or loop `break`/`continue`.
/// Emits `E0821` on dropped unconsumed tokens or use-after-consume.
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
        if !p.is_inout
            && !is_borrow_fn
            && is_linear_ty_name(&tn, linear_records)
            && !is_consumer_fn
            && !is_own_method
        {
            live.insert(p.name.clone(), (tn, p.span));
        }
    }
    let mut returned = false;
    check_linear_block(
        &f.body,
        &f.name,
        linear_records,
        linear_enum_payloads,
        all_variants_linear_enums,
        infer_ty_name,
        is_param_borrowing,
        &mut var_ty_names,
        &mut live,
        &mut consumed,
        &mut returned,
        false,
        &mut diags,
    );
    if !returned {
        for (v, (ty, sp)) in &live {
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

#[allow(clippy::too_many_arguments)]
fn check_linear_block(
    blk: &Block,
    fn_name: &str,
    linear_records: &BTreeSet<String>,
    linear_enum_payloads: &BTreeMap<(String, String), Vec<Option<String>>>,
    all_variants_linear_enums: &BTreeSet<String>,
    infer_ty_name: &dyn Fn(&Expr, &BTreeMap<String, String>) -> Option<String>,
    is_param_borrowing: &dyn Fn(&Expr, usize, &BTreeMap<String, String>) -> bool,
    var_ty_names: &mut BTreeMap<String, String>,
    live: &mut BTreeMap<String, (String, Span)>,
    consumed: &mut BTreeMap<String, (String, Span)>,
    returned: &mut bool,
    in_loop_body: bool,
    diags: &mut Vec<Diagnostic>,
) {
    let mut block_locals: Vec<String> = Vec::new();
    for s in &blk.stmts {
        match s {
            Stmt::Let { name, ty, value, span, .. } => {
                consume_linear_expr(
                    value,
                    fn_name,
                    linear_records,
                    linear_enum_payloads,
                    all_variants_linear_enums,
                    infer_ty_name,
                    is_param_borrowing,
                    var_ty_names,
                    live,
                    consumed,
                    true,
                    diags,
                );
                let tn = ty
                    .as_ref()
                    .and_then(|t| type_expr_to_linear_name(t, linear_records))
                    .or_else(|| infer_ty_name(value, var_ty_names));
                if let Some(tname) = tn {
                    var_ty_names.insert(name.clone(), tname.clone());
                    if is_linear_ty_name(&tname, linear_records) {
                        if name == "_" {
                            diags.push(Diagnostic {
                                code: "E0821".into(),
                                message: format!(
                                    "cannot discard linear value of type `{}` with `_` in `{}`",
                                    tname, fn_name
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
                    fn_name,
                    linear_records,
                    linear_enum_payloads,
                    all_variants_linear_enums,
                    infer_ty_name,
                    is_param_borrowing,
                    var_ty_names,
                    live,
                    consumed,
                    true,
                    diags,
                );
                let tn = ty
                    .as_ref()
                    .and_then(|t| type_expr_to_linear_name(t, linear_records))
                    .or_else(|| infer_ty_name(value, var_ty_names));
                if let Some(tname) = tn {
                    if let Some(inner) = tname
                        .strip_prefix("Tuple[")
                        .and_then(|s| s.strip_suffix(']'))
                    {
                        let slots = split_top_level_commas(inner);
                        for (idx, nm) in names.iter().enumerate() {
                            if let Some(slot_ty) = slots.get(idx) {
                                if is_linear_ty_name(slot_ty, linear_records) {
                                    if nm == "_" {
                                        diags.push(Diagnostic {
                                            code: "E0821".into(),
                                            message: format!(
                                                "cannot discard linear tuple element `{}` with `_` in `{}`",
                                                slot_ty, fn_name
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
                    fn_name,
                    linear_records,
                    linear_enum_payloads,
                    all_variants_linear_enums,
                    infer_ty_name,
                    is_param_borrowing,
                    var_ty_names,
                    live,
                    consumed,
                    true,
                    diags,
                );
                if let ExprKind::Ident(n) = &target.kind {
                    if let Some((ty, sp)) = live.get(n) {
                        diags.push(Diagnostic {
                            code: "E0821".into(),
                            message: format!(
                                "cannot overwrite unconsumed linear resource `{}` of type `{}` in `{}`",
                                n, ty, fn_name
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
                        fn_name,
                        linear_records,
                        linear_enum_payloads,
                        all_variants_linear_enums,
                        infer_ty_name,
                        is_param_borrowing,
                        var_ty_names,
                        live,
                        consumed,
                        false,
                        diags,
                    );
                }
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    consume_linear_expr(
                        v,
                        fn_name,
                        linear_records,
                        linear_enum_payloads,
                        all_variants_linear_enums,
                        infer_ty_name,
                        is_param_borrowing,
                        var_ty_names,
                        live,
                        consumed,
                        true,
                        diags,
                    );
                }
                for (v, (ty, sp)) in live.iter() {
                    diags.push(Diagnostic {
                        code: "E0821".into(),
                        message: format!(
                            "early return in `{}` drops unconsumed linear resource `{}` of type `{}`",
                            fn_name, v, ty
                        ),
                        span: *sp,
                        notes: vec!["consume or return all linear handles on every return path".into()],
                        counterexample: BTreeMap::new(),
                    });
                }
                live.clear();
                *returned = true;
                return;
            }
            Stmt::Break { span, .. } | Stmt::Continue { span, .. } if in_loop_body => {
                if let Stmt::Break { value: Some(v), .. } = s {
                    consume_linear_expr(
                        v,
                        fn_name,
                        linear_records,
                        linear_enum_payloads,
                        all_variants_linear_enums,
                        infer_ty_name,
                        is_param_borrowing,
                        var_ty_names,
                        live,
                        consumed,
                        true,
                        diags,
                    );
                }
                for local in &block_locals {
                    if let Some((ty, _)) = live.get(local) {
                        diags.push(Diagnostic {
                            code: "E0821".into(),
                            message: format!(
                                "loop jump (`break`/`continue`) in `{}` drops unconsumed linear resource `{}` of type `{}`",
                                fn_name, local, ty
                            ),
                            span: *span,
                            notes: vec!["consume the linear resource before `break` or `continue`".into()],
                            counterexample: BTreeMap::new(),
                        });
                    }
                }
                *returned = true;
                return;
            }
            Stmt::Expr { expr, is_discard, span } => {
                consume_linear_expr(
                    expr,
                    fn_name,
                    linear_records,
                    linear_enum_payloads,
                    all_variants_linear_enums,
                    infer_ty_name,
                    is_param_borrowing,
                    var_ty_names,
                    live,
                    consumed,
                    false,
                    diags,
                );
                if let Some(tname) = infer_ty_name(expr, var_ty_names) {
                    if is_linear_ty_name(&tname, linear_records) {
                        let message = if *is_discard {
                            format!(
                                "cannot discard linear resource of type `{}` with `discard` in `{}`",
                                tname, fn_name
                            )
                        } else {
                            format!(
                                "unused linear resource value of type `{}` in `{}`",
                                tname, fn_name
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
                        fn_name,
                        linear_records,
                        linear_enum_payloads,
                        all_variants_linear_enums,
                        infer_ty_name,
                        is_param_borrowing,
                        var_ty_names,
                        live,
                        consumed,
                        false,
                        diags,
                    );
                }
            }
            Stmt::While { cond, body, .. } => {
                consume_linear_expr(
                    cond,
                    fn_name,
                    linear_records,
                    linear_enum_payloads,
                    all_variants_linear_enums,
                    infer_ty_name,
                    is_param_borrowing,
                    var_ty_names,
                    live,
                    consumed,
                    false,
                    diags,
                );
                let pre_loop_live: Vec<(String, String, Span)> = live
                    .iter()
                    .map(|(k, (ty, sp))| (k.clone(), ty.clone(), *sp))
                    .collect();
                let mut r_sub = false;
                check_linear_block(
                    body,
                    fn_name,
                    linear_records,
                    linear_enum_payloads,
                    all_variants_linear_enums,
                    infer_ty_name,
                    is_param_borrowing,
                    var_ty_names,
                    live,
                    consumed,
                    &mut r_sub,
                    true,
                    diags,
                );
                if !r_sub {
                    for (k, ty, sp) in pre_loop_live {
                        if !live.contains_key(&k) {
                            diags.push(Diagnostic {
                                code: "E0821".into(),
                                message: format!(
                                    "linear resource `{}` of type `{}` cannot be consumed inside a `while` loop in `{}`",
                                    k, ty, fn_name
                                ),
                                span: sp,
                                notes: vec![
                                    "loop bodies may execute 0 or multiple times; borrow via `inout self` inside the loop and consume after the loop".into(),
                                ],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                }
            }
            Stmt::For { iter, body, .. } => {
                consume_linear_expr(
                    iter,
                    fn_name,
                    linear_records,
                    linear_enum_payloads,
                    all_variants_linear_enums,
                    infer_ty_name,
                    is_param_borrowing,
                    var_ty_names,
                    live,
                    consumed,
                    false,
                    diags,
                );
                let pre_loop_live: Vec<(String, String, Span)> = live
                    .iter()
                    .map(|(k, (ty, sp))| (k.clone(), ty.clone(), *sp))
                    .collect();
                let mut r_sub = false;
                check_linear_block(
                    body,
                    fn_name,
                    linear_records,
                    linear_enum_payloads,
                    all_variants_linear_enums,
                    infer_ty_name,
                    is_param_borrowing,
                    var_ty_names,
                    live,
                    consumed,
                    &mut r_sub,
                    true,
                    diags,
                );
                if !r_sub {
                    for (k, ty, sp) in pre_loop_live {
                        if !live.contains_key(&k) {
                            diags.push(Diagnostic {
                                code: "E0821".into(),
                                message: format!(
                                    "linear resource `{}` of type `{}` cannot be consumed inside a `for` loop in `{}`",
                                    k, ty, fn_name
                                ),
                                span: sp,
                                notes: vec![
                                    "loop bodies may execute 0 or multiple times; borrow via `inout self` inside the loop and consume after the loop".into(),
                                ],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                }
            }
            Stmt::Phase { body, .. }
            | Stmt::Defer { body, .. }
            | Stmt::Ghost { body, .. } => {
                let mut r_sub = false;
                check_linear_block(
                    body,
                    fn_name,
                    linear_records,
                    linear_enum_payloads,
                    all_variants_linear_enums,
                    infer_ty_name,
                    is_param_borrowing,
                    var_ty_names,
                    live,
                    consumed,
                    &mut r_sub,
                    in_loop_body,
                    diags,
                );
            }
            _ => {}
        }
    }
    if let Some(t) = &blk.tail {
        consume_linear_expr(
            t,
            fn_name,
            linear_records,
            linear_enum_payloads,
            all_variants_linear_enums,
            infer_ty_name,
            is_param_borrowing,
            var_ty_names,
            live,
            consumed,
            true,
            diags,
        );
    }
    for local in block_locals {
        if let Some((ty, sp)) = live.remove(&local) {
            diags.push(Diagnostic {
                code: "E0821".into(),
                message: format!(
                    "linear resource `{}` of type `{}` in `{}` is dropped without being consumed",
                    local, ty, fn_name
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

#[allow(clippy::too_many_arguments)]
fn consume_linear_expr(
    expr: &Expr,
    fn_name: &str,
    linear_records: &BTreeSet<String>,
    linear_enum_payloads: &BTreeMap<(String, String), Vec<Option<String>>>,
    all_variants_linear_enums: &BTreeSet<String>,
    infer_ty_name: &dyn Fn(&Expr, &BTreeMap<String, String>) -> Option<String>,
    is_param_borrowing: &dyn Fn(&Expr, usize, &BTreeMap<String, String>) -> bool,
    var_ty_names: &mut BTreeMap<String, String>,
    live: &mut BTreeMap<String, (String, Span)>,
    consumed: &mut BTreeMap<String, (String, Span)>,
    in_move_pos: bool,
    diags: &mut Vec<Diagnostic>,
) {
    match &expr.kind {
        ExprKind::Ident(s) => {
            if let Some((ty, _)) = consumed.get(s) {
                diags.push(Diagnostic {
                    code: "E0821".into(),
                    message: format!(
                        "use-after-consume of linear resource `{}` of type `{}` in `{}`",
                        s, ty, fn_name
                    ),
                    span: expr.span,
                    notes: vec!["a linear resource can be consumed at most once".into()],
                    counterexample: BTreeMap::new(),
                });
            } else if in_move_pos {
                if let Some((ty, sp)) = live.remove(s) {
                    consumed.insert(s.clone(), (ty, sp));
                }
            }
        }
        ExprKind::Field { target, .. } | ExprKind::TupleIndex { target, .. } => {
            consume_linear_expr(
                target,
                fn_name,
                linear_records,
                linear_enum_payloads,
                all_variants_linear_enums,
                infer_ty_name,
                is_param_borrowing,
                var_ty_names,
                live,
                consumed,
                false,
                diags,
            );
        }
        ExprKind::Call { callee, args } => {
            let mut pending_linear_temps: Vec<(String, Span)> = Vec::new();
            if let ExprKind::Field { target, .. } = &callee.kind {
                let recv_borrows = is_param_borrowing(expr, 0, var_ty_names);
                let live_before = live.clone();
                consume_linear_expr(
                    target,
                    fn_name,
                    linear_records,
                    linear_enum_payloads,
                    all_variants_linear_enums,
                    infer_ty_name,
                    is_param_borrowing,
                    var_ty_names,
                    live,
                    consumed,
                    !recv_borrows,
                    diags,
                );
                if !recv_borrows {
                    for (k, (ty, sp)) in &live_before {
                        if !live.contains_key(k) {
                            pending_linear_temps.push((format!("{} ({})", k, ty), *sp));
                        }
                    }
                    if pending_linear_temps.is_empty()
                        && let Some(tn) = infer_ty_name(target, var_ty_names)
                        && is_linear_ty_name(&tn, linear_records)
                    {
                        pending_linear_temps.push((tn, target.span));
                    }
                }
                for (i, a) in args.iter().enumerate() {
                    if !pending_linear_temps.is_empty()
                        && let Some(aw_sp) = expr_contains_await(&a.value)
                    {
                        for (desc, _) in &pending_linear_temps {
                            diags.push(Diagnostic {
                                code: "E0862".into(),
                                message: format!(
                                    "linear resource `{}` cannot be held live across `await` in `{}`",
                                    desc, fn_name
                                ),
                                span: aw_sp,
                                notes: vec![
                                    "suspending at `await` in a subsequent argument may cancel the coroutine frame and silently drop earlier evaluated `@linear` temporaries; evaluate `await` before creating or passing `@linear` resources".into(),
                                ],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                    let arg_borrows = is_param_borrowing(expr, i + 1, var_ty_names);
                    let live_before_a = live.clone();
                    consume_linear_expr(
                        &a.value,
                        fn_name,
                        linear_records,
                        linear_enum_payloads,
                        all_variants_linear_enums,
                        infer_ty_name,
                        is_param_borrowing,
                        var_ty_names,
                        live,
                        consumed,
                        !arg_borrows,
                        diags,
                    );
                    if !arg_borrows {
                        let before_len = pending_linear_temps.len();
                        for (k, (ty, sp)) in &live_before_a {
                            if !live.contains_key(k) {
                                pending_linear_temps.push((format!("{} ({})", k, ty), *sp));
                            }
                        }
                        if pending_linear_temps.len() == before_len
                            && let Some(tn) = infer_ty_name(&a.value, var_ty_names)
                            && is_linear_ty_name(&tn, linear_records)
                        {
                            pending_linear_temps.push((tn, a.value.span));
                        }
                    }
                }
            } else {
                consume_linear_expr(
                    callee,
                    fn_name,
                    linear_records,
                    linear_enum_payloads,
                    all_variants_linear_enums,
                    infer_ty_name,
                    is_param_borrowing,
                    var_ty_names,
                    live,
                    consumed,
                    false,
                    diags,
                );
                for (i, a) in args.iter().enumerate() {
                    if !pending_linear_temps.is_empty()
                        && let Some(aw_sp) = expr_contains_await(&a.value)
                    {
                        for (desc, _) in &pending_linear_temps {
                            diags.push(Diagnostic {
                                code: "E0862".into(),
                                message: format!(
                                    "linear resource `{}` cannot be held live across `await` in `{}`",
                                    desc, fn_name
                                ),
                                span: aw_sp,
                                notes: vec![
                                    "suspending at `await` in a subsequent argument may cancel the coroutine frame and silently drop earlier evaluated `@linear` temporaries; evaluate `await` before creating or passing `@linear` resources".into(),
                                ],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                    let arg_borrows = is_param_borrowing(expr, i, var_ty_names);
                    let live_before_a = live.clone();
                    consume_linear_expr(
                        &a.value,
                        fn_name,
                        linear_records,
                        linear_enum_payloads,
                        all_variants_linear_enums,
                        infer_ty_name,
                        is_param_borrowing,
                        var_ty_names,
                        live,
                        consumed,
                        !arg_borrows,
                        diags,
                    );
                    if !arg_borrows {
                        let before_len = pending_linear_temps.len();
                        for (k, (ty, sp)) in &live_before_a {
                            if !live.contains_key(k) {
                                pending_linear_temps.push((format!("{} ({})", k, ty), *sp));
                            }
                        }
                        if pending_linear_temps.len() == before_len
                            && let Some(tn) = infer_ty_name(&a.value, var_ty_names)
                            && is_linear_ty_name(&tn, linear_records)
                        {
                            pending_linear_temps.push((tn, a.value.span));
                        }
                    }
                }
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            let mut pending_linear_temps: Vec<(String, Span)> = Vec::new();
            for (_, v) in fields {
                if !pending_linear_temps.is_empty()
                    && let Some(aw_sp) = expr_contains_await(v)
                {
                    for (desc, _) in &pending_linear_temps {
                        diags.push(Diagnostic {
                            code: "E0862".into(),
                            message: format!(
                                "linear resource `{}` cannot be held live across `await` in `{}`",
                                desc, fn_name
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
                    fn_name,
                    linear_records,
                    linear_enum_payloads,
                    all_variants_linear_enums,
                    infer_ty_name,
                    is_param_borrowing,
                    var_ty_names,
                    live,
                    consumed,
                    true,
                    diags,
                );
                let before_len = pending_linear_temps.len();
                for (k, (ty, sp)) in &live_before {
                    if !live.contains_key(k) {
                        pending_linear_temps.push((format!("{} ({})", k, ty), *sp));
                    }
                }
                if pending_linear_temps.len() == before_len
                    && let Some(tn) = infer_ty_name(v, var_ty_names)
                    && is_linear_ty_name(&tn, linear_records)
                {
                    pending_linear_temps.push((tn, v.span));
                }
            }
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => {
            let mut pending_linear_temps: Vec<(String, Span)> = Vec::new();
            for e in es {
                if !pending_linear_temps.is_empty()
                    && let Some(aw_sp) = expr_contains_await(e)
                {
                    for (desc, _) in &pending_linear_temps {
                        diags.push(Diagnostic {
                            code: "E0862".into(),
                            message: format!(
                                "linear resource `{}` cannot be held live across `await` in `{}`",
                                desc, fn_name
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
                    fn_name,
                    linear_records,
                    linear_enum_payloads,
                    all_variants_linear_enums,
                    infer_ty_name,
                    is_param_borrowing,
                    var_ty_names,
                    live,
                    consumed,
                    true,
                    diags,
                );
                let before_len = pending_linear_temps.len();
                for (k, (ty, sp)) in &live_before {
                    if !live.contains_key(k) {
                        pending_linear_temps.push((format!("{} ({})", k, ty), *sp));
                    }
                }
                if pending_linear_temps.len() == before_len
                    && let Some(tn) = infer_ty_name(e, var_ty_names)
                    && is_linear_ty_name(&tn, linear_records)
                {
                    pending_linear_temps.push((tn, e.span));
                }
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            let scrut_ty = infer_ty_name(scrutinee, var_ty_names);
            let scrut_is_linear = scrut_ty
                .as_deref()
                .is_some_and(|t| is_linear_ty_name(t, linear_records));
            consume_linear_expr(
                scrutinee,
                fn_name,
                linear_records,
                linear_enum_payloads,
                all_variants_linear_enums,
                infer_ty_name,
                is_param_borrowing,
                var_ty_names,
                live,
                consumed,
                scrut_is_linear,
                diags,
            );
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
                            fn_name,
                            linear_records,
                            linear_enum_payloads,
                            all_variants_linear_enums,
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
                    consume_linear_expr(
                        guard,
                        fn_name,
                        linear_records,
                        linear_enum_payloads,
                        all_variants_linear_enums,
                        infer_ty_name,
                        is_param_borrowing,
                        &mut arm_tys,
                        &mut guard_live,
                        &mut guard_cons,
                        false,
                        diags,
                    );
                    for (k, (ty, sp)) in arm_live.iter() {
                        if !guard_live.contains_key(k) {
                            diags.push(Diagnostic {
                                code: "E0821".into(),
                                message: format!(
                                    "linear resource `{}` of type `{}` cannot be consumed inside a `match` guard in `{}`",
                                    k, ty, fn_name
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
                        fn_name,
                        linear_records,
                        linear_enum_payloads,
                        all_variants_linear_enums,
                        infer_ty_name,
                        is_param_borrowing,
                        &mut arm_tys,
                        &mut arm_live,
                        &mut arm_cons,
                        &mut arm_ret,
                        false,
                        diags,
                    );
                } else {
                    consume_linear_expr(
                        &arm.body,
                        fn_name,
                        linear_records,
                        linear_enum_payloads,
                        all_variants_linear_enums,
                        infer_ty_name,
                        is_param_borrowing,
                        &mut arm_tys,
                        &mut arm_live,
                        &mut arm_cons,
                        in_move_pos,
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
                                    local, ty, fn_name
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
            }
        }
        ExprKind::If { cond, then_block, else_branch } => {
            consume_linear_expr(
                cond,
                fn_name,
                linear_records,
                linear_enum_payloads,
                all_variants_linear_enums,
                infer_ty_name,
                is_param_borrowing,
                var_ty_names,
                live,
                consumed,
                false,
                diags,
            );
            let mut live_t = live.clone();
            let mut cons_t = consumed.clone();
            let mut ret_t = false;
            check_linear_block(
                then_block,
                fn_name,
                linear_records,
                linear_enum_payloads,
                all_variants_linear_enums,
                infer_ty_name,
                is_param_borrowing,
                &mut var_ty_names.clone(),
                &mut live_t,
                &mut cons_t,
                &mut ret_t,
                false,
                diags,
            );
            if let Some(eb) = else_branch {
                let mut live_e = live.clone();
                let mut cons_e = consumed.clone();
                let mut ret_e = false;
                if let ExprKind::Block(eblk) = &eb.kind {
                    check_linear_block(
                        eblk,
                        fn_name,
                        linear_records,
                        linear_enum_payloads,
                        all_variants_linear_enums,
                        infer_ty_name,
                        is_param_borrowing,
                        &mut var_ty_names.clone(),
                        &mut live_e,
                        &mut cons_e,
                        &mut ret_e,
                        false,
                        diags,
                    );
                } else {
                    consume_linear_expr(
                        eb,
                        fn_name,
                        linear_records,
                        linear_enum_payloads,
                        all_variants_linear_enums,
                        infer_ty_name,
                        is_param_borrowing,
                        &mut var_ty_names.clone(),
                        &mut live_e,
                        &mut cons_e,
                        in_move_pos,
                        diags,
                    );
                }
                let mut merged_live = BTreeMap::new();
                if !ret_t {
                    merged_live.extend(live_t);
                }
                if !ret_e {
                    merged_live.extend(live_e);
                }
                for (k, v) in cons_t {
                    if !merged_live.contains_key(&k) {
                        consumed.insert(k, v);
                    }
                }
                for (k, v) in cons_e {
                    if !merged_live.contains_key(&k) {
                        consumed.insert(k, v);
                    }
                }
                *live = merged_live;
            } else if !ret_t {
                for (k, (ty, sp)) in live.iter() {
                    if !live_t.contains_key(k) {
                        diags.push(Diagnostic {
                            code: "E0821".into(),
                            message: format!(
                                "linear resource `{}` of type `{}` is consumed inside `if` branch without `else` in `{}`",
                                k, ty, fn_name
                            ),
                            span: *sp,
                            notes: vec!["consume the resource on both `if` and `else` branches or return inside the `if` branch".into()],
                            counterexample: BTreeMap::new(),
                        });
                    }
                }
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
            let mut r = false;
            check_linear_block(
                b,
                fn_name,
                linear_records,
                linear_enum_payloads,
                all_variants_linear_enums,
                infer_ty_name,
                is_param_borrowing,
                var_ty_names,
                live,
                consumed,
                &mut r,
                false,
                diags,
            );
        }
        ExprKind::Binary { op, left, right } => {
            consume_linear_expr(
                left,
                fn_name,
                linear_records,
                linear_enum_payloads,
                all_variants_linear_enums,
                infer_ty_name,
                is_param_borrowing,
                var_ty_names,
                live,
                consumed,
                false,
                diags,
            );
            if matches!(op, BinOp::And | BinOp::Or | BinOp::Implies) {
                let mut live_r = live.clone();
                let mut cons_r = consumed.clone();
                consume_linear_expr(
                    right,
                    fn_name,
                    linear_records,
                    linear_enum_payloads,
                    all_variants_linear_enums,
                    infer_ty_name,
                    is_param_borrowing,
                    var_ty_names,
                    &mut live_r,
                    &mut cons_r,
                    false,
                    diags,
                );
                for (k, (ty, sp)) in live.iter() {
                    if !live_r.contains_key(k) {
                        diags.push(Diagnostic {
                            code: "E0821".into(),
                            message: format!(
                                "linear resource `{}` of type `{}` is conditionally consumed in short-circuit right-hand side in `{}`",
                                k, ty, fn_name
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
                    fn_name,
                    linear_records,
                    linear_enum_payloads,
                    all_variants_linear_enums,
                    infer_ty_name,
                    is_param_borrowing,
                    var_ty_names,
                    live,
                    consumed,
                    false,
                    diags,
                );
            }
        }
        ExprKind::Try(e) => {
            consume_linear_expr(
                e,
                fn_name,
                linear_records,
                linear_enum_payloads,
                all_variants_linear_enums,
                infer_ty_name,
                is_param_borrowing,
                var_ty_names,
                live,
                consumed,
                in_move_pos,
                diags,
            );
            // Early-return propagation `?` while holding an ALREADY-live linear resource would drop it on the Err path!
            for (v, (ty, _)) in live.iter() {
                diags.push(Diagnostic {
                    code: "E0821".into(),
                    message: format!(
                        "`?` early return in `{}` would drop unconsumed linear resource `{}` of type `{}`",
                        fn_name, v, ty
                    ),
                    span: expr.span,
                    notes: vec!["handle the error explicitly (consuming/rolling back the linear resource) instead of using `?` while it is live".into()],
                    counterexample: BTreeMap::new(),
                });
            }
        }
        ExprKind::Await(e) => {
            consume_linear_expr(
                e,
                fn_name,
                linear_records,
                linear_enum_payloads,
                all_variants_linear_enums,
                infer_ty_name,
                is_param_borrowing,
                var_ty_names,
                live,
                consumed,
                false,
                diags,
            );
            // VF-08 / DEF-156 (`E0862`): Any `@linear` resource live across an `await`
            // suspension point risks silent drop/leak if the stackless coroutine frame is cancelled.
            for (v, (ty, _)) in live.iter() {
                diags.push(Diagnostic {
                    code: "E0862".into(),
                    message: format!(
                        "linear resource `{}` of type `{}` cannot be held live across `await` in `{}`",
                        v, ty, fn_name
                    ),
                    span: expr.span,
                    notes: vec![
                        "suspending at `await` may cancel the coroutine frame and silently drop live `@linear` resources; consume, commit, or rollback the resource before `await`".into(),
                    ],
                    counterexample: BTreeMap::new(),
                });
            }
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::ArrayRepeat { value: e, .. }
        | ExprKind::GenericInst { expr: e, .. } => {
            consume_linear_expr(
                e,
                fn_name,
                linear_records,
                linear_enum_payloads,
                all_variants_linear_enums,
                infer_ty_name,
                is_param_borrowing,
                var_ty_names,
                live,
                consumed,
                in_move_pos,
                diags,
            );
        }
        ExprKind::Index { target: a, index: b } | ExprKind::Range { start: a, end: b } => {
            consume_linear_expr(
                a,
                fn_name,
                linear_records,
                linear_enum_payloads,
                all_variants_linear_enums,
                infer_ty_name,
                is_param_borrowing,
                var_ty_names,
                live,
                consumed,
                false,
                diags,
            );
            consume_linear_expr(
                b,
                fn_name,
                linear_records,
                linear_enum_payloads,
                all_variants_linear_enums,
                infer_ty_name,
                is_param_borrowing,
                var_ty_names,
                live,
                consumed,
                false,
                diags,
            );
        }
        _ => {}
    }
}
