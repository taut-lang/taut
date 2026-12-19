//! SMT-LIB2 algebraic encoders for `List[Record]` SoA field projections (`arr[i].field`)
//! and stdlib `Map[K, V]` operations (`contains_key`, `has`, `get`, `get_or`, `__smt_const_set`,
//! `__smt_set_store`, `__smt_set_contains`, `__smt_map_get`, `__smt_map_get_or`).

use super::*;

#[allow(clippy::too_many_arguments)]
pub(in crate::smt) fn try_encode_soa_index_field(
    target: &Expr,
    field: &str,
    subst: &BTreeMap<String, String>,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
    fn_param_sorts: &BTreeMap<String, Vec<SmtSort>>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
) -> Option<Result<String, String>> {
    let ExprKind::Index { target: arr_t, index } = &target.kind else {
        return None;
    };
    if let Some(flat) = flatten_smt_field_path(arr_t, subst) {
        let ak = format!("__arr__{}__f_{}", flat, field);
        let lk = format!("__len__{}", flat);
        let raw_arr = subst.get(&ak).map(String::as_str).unwrap_or(ak.as_str());
        let Some(elem_sort) =
            active_array_elem_sort(raw_arr).or_else(|| active_array_elem_sort(&ak))
        else {
            return Some(Err(format!(
                "undeclared SoA field array `{}` in SMT (Fail-Closed)",
                ak
            )));
        };
        if elem_sort == SmtArrayElemSort::Unsupported {
            return Some(Err(format!(
                "unsupported SoA field array sort for `{}` in SMT (Fail-Closed)",
                ak
            )));
        }
        let arr_s = smt_ident(raw_arr);
        let len_s = subst
            .get(&lk)
            .map(|r| smt_ident(r))
            .unwrap_or_else(|| smt_ident(&lk));
        let idx_s = match encode_expr_with_float_env_and_aliases(
            index, subst, float_vars, float_fns, fn_param_sorts, type_aliases, None,
        ) {
            Ok(s) => s,
            Err(e) => return Some(Err(e)),
        };
        return Some(encode_list_get_guarded_with_sort(
            &arr_s,
            &len_s,
            &idx_s,
            Some(&elem_sort),
        ));
    }
    if let ExprKind::Old(inner_arr) = &arr_t.kind
        && let Some(flat) = flatten_smt_field_path(inner_arr, subst)
    {
        let ak = format!("__arr__old__{}__f_{}", flat, field);
        let lk = format!("__len__old__{}", flat);
        let Some(elem_sort) = active_array_elem_sort(&ak) else {
            return Some(Err(format!(
                "undeclared old SoA field array `{}` in SMT (Fail-Closed)",
                ak
            )));
        };
        if elem_sort == SmtArrayElemSort::Unsupported {
            return Some(Err(format!(
                "unsupported old SoA field array sort for `{}` in SMT (Fail-Closed)",
                ak
            )));
        }
        let idx_s = match encode_expr_with_float_env_and_aliases(
            index, subst, float_vars, float_fns, fn_param_sorts, type_aliases, None,
        ) {
            Ok(s) => s,
            Err(e) => return Some(Err(e)),
        };
        return Some(encode_list_get_guarded_with_sort(
            &smt_ident(&ak),
            &smt_ident(&lk),
            &idx_s,
            Some(&elem_sort),
        ));
    }
    None
}

#[allow(clippy::too_many_arguments)]
pub(in crate::smt) fn try_encode_map_builtin_call(
    fname: &str,
    args: &[CallArg],
    subst: &BTreeMap<String, String>,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
    fn_param_sorts: &BTreeMap<String, Vec<SmtSort>>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
) -> Option<Result<String, String>> {
    let enc = |e: &Expr| {
        encode_expr_with_float_env_and_aliases(
            e, subst, float_vars, float_fns, fn_param_sorts, type_aliases, None,
        )
    };
    match (fname, args.len()) {
        ("__smt_const_set", 1) => Some(enc(&args[0].value).map(|b_s| {
            format!("((as const (Array Int Bool)) {})", b_s)
        })),
        ("__smt_set_store", 3) => Some((|| {
            let set_s = enc(&args[0].value)?;
            let k_s = enc(&args[1].value)?;
            let b_s = enc(&args[2].value)?;
            Ok(format!("(store {} {} {})", set_s, k_s, b_s))
        })()),
        ("__smt_set_contains", 2) => Some((|| {
            let set_s = enc(&args[0].value)?;
            let k_s = enc(&args[1].value)?;
            Ok(format!("(select {} {})", set_s, k_s))
        })()),
        ("__smt_map_get", 3) => Some((|| {
            let set_s = enc(&args[0].value)?;
            let arr_s = enc(&args[1].value)?;
            let k_s = enc(&args[2].value)?;
            Ok(format!(
                "(let ((__tn_mk {})) (ite (select {} __tn_mk) (TN_Some (select {} __tn_mk)) TN_None))",
                k_s, set_s, arr_s
            ))
        })()),
        ("__smt_map_get_or", 4) => Some((|| {
            let set_s = enc(&args[0].value)?;
            let arr_s = enc(&args[1].value)?;
            let k_s = enc(&args[2].value)?;
            let def_s = enc(&args[3].value)?;
            Ok(format!(
                "(let ((__tn_mk {})) (ite (select {} __tn_mk) (select {} __tn_mk) {}))",
                k_s, set_s, arr_s, def_s
            ))
        })()),
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
pub(in crate::smt) fn try_encode_map_method_call(
    target: &Expr,
    field: &str,
    args: &[CallArg],
    subst: &BTreeMap<String, String>,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
    fn_param_sorts: &BTreeMap<String, Vec<SmtSort>>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
) -> Option<Result<String, String>> {
    let flat = flatten_smt_field_path(target, subst)?;
    if !is_active_map_var(&flat) {
        return None;
    }
    let sk = format!("__set__{}", flat);
    let ak = format!("__arr__map__{}", flat);
    let set_s = subst
        .get(&sk)
        .map(|r| smt_ident(r))
        .unwrap_or_else(|| smt_ident(&sk));
    let arr_s = subst
        .get(&ak)
        .map(|r| smt_ident(r))
        .unwrap_or_else(|| smt_ident(&ak));
    let enc = |e: &Expr| {
        encode_expr_with_float_env_and_aliases(
            e, subst, float_vars, float_fns, fn_param_sorts, type_aliases, None,
        )
    };
    match (field, args.len()) {
        ("contains_key" | "has", 1) => Some(enc(&args[0].value).map(|k_s| {
            format!("(select {} {})", set_s, k_s)
        })),
        ("get", 1) => Some(enc(&args[0].value).map(|k_s| {
            format!(
                "(let ((__tn_mk {})) (ite (select {} __tn_mk) (TN_Some (select {} __tn_mk)) TN_None))",
                k_s, set_s, arr_s
            )
        })),
        ("get_or", 2) => Some((|| {
            let k_s = enc(&args[0].value)?;
            let def_s = enc(&args[1].value)?;
            Ok(format!(
                "(let ((__tn_mk {})) (ite (select {} __tn_mk) (select {} __tn_mk) {}))",
                k_s, set_s, arr_s, def_s
            ))
        })()),
        _ => None,
    }
}

pub(in crate::smt) fn is_array_ident_sort_supported(
    array_elem_sorts: &BTreeMap<String, SmtArrayElemSort>,
    arr_sym: &str,
    subst: &BTreeMap<String, String>,
) -> bool {
    match lookup_array_elem_sort_in_map(array_elem_sorts, arr_sym, subst) {
        Some(SmtArrayElemSort::Unsupported) => false,
        Some(_) => true,
        None => !is_soa_field_array_sym(arr_sym),
    }
}

pub(in crate::smt) fn is_soa_field_sort_supported(
    array_elem_sorts: &BTreeMap<String, SmtArrayElemSort>,
    arr_t: &Expr,
    field: &str,
    subst: &BTreeMap<String, String>,
) -> bool {
    let ak = if let Some(flat) = flatten_smt_field_path(arr_t, subst) {
        Some(format!("__arr__{}__f_{}", flat, field))
    } else if let ExprKind::Old(inner) = &arr_t.kind {
        flatten_smt_field_path(inner, subst)
            .map(|flat| format!("__arr__old__{}__f_{}", flat, field))
    } else {
        None
    };
    ak.is_some_and(|ak| {
        matches!(
            lookup_array_elem_sort_in_map(array_elem_sorts, &ak, subst),
            Some(SmtArrayElemSort::Int | SmtArrayElemSort::Bool | SmtArrayElemSort::Adt(_))
        )
    })
}

pub(in crate::smt) fn is_index_target_sort_supported(
    array_elem_sorts: &BTreeMap<String, SmtArrayElemSort>,
    target: &Expr,
    subst: &BTreeMap<String, String>,
) -> bool {
    match &target.kind {
        ExprKind::Ident(v) => {
            let ak = if v.starts_with("__arr__") {
                v.clone()
            } else {
                let v_res = subst.get(v).map(String::as_str).unwrap_or(v.as_str());
                format!("__arr__{}", v_res.replace('.', "__"))
            };
            is_array_ident_sort_supported(array_elem_sorts, &ak, subst)
        }
        ExprKind::Field { .. } => flatten_smt_field_path(target, subst)
            .is_some_and(|flat| is_array_ident_sort_supported(array_elem_sorts, &format!("__arr__{}", flat), subst)),
        ExprKind::Old(inner_t) => flatten_smt_field_path(inner_t, subst)
            .is_some_and(|flat| is_array_ident_sort_supported(array_elem_sorts, &format!("__arr__old__{}", flat), subst)),
        _ => false,
    }
}

pub(in crate::smt) fn collect_adt_array_needed_enums(
    array_elem_sorts: &BTreeMap<String, SmtArrayElemSort>,
    adt_registry: &SmtAdtRegistry,
    used_tokens: &BTreeSet<String>,
    needed_adts: &mut BTreeSet<String>,
) {
    for (name, esort) in array_elem_sorts {
        if let SmtArrayElemSort::Adt(ename) = esort
            && used_tokens.contains(&smt_ident(name))
        {
            needed_adts.insert(ename.clone());
        }
    }
    for (ename, decl) in &adt_registry.enums {
        let oob_sym = format!("__tn_oob_{}", decl.sort_sym);
        if used_tokens.contains(&oob_sym) {
            needed_adts.insert(ename.clone());
        }
    }
}

pub(in crate::smt) fn emit_typed_array_and_oob_decls(
    array_elem_sorts: &BTreeMap<String, SmtArrayElemSort>,
    adt_registry: &SmtAdtRegistry,
    used_tokens: &BTreeSet<String>,
    emitted_consts: &mut BTreeSet<String>,
    body: &mut String,
) -> Result<(), String> {
    for decl in adt_registry.enums.values() {
        let oob_sym = format!("__tn_oob_{}", decl.sort_sym);
        if used_tokens.contains(&oob_sym) && emitted_consts.insert(oob_sym.clone()) {
            body.push_str(&format!("(declare-const {} {})\n", oob_sym, decl.sort_sym));
        }
    }
    for (name, esort) in array_elem_sorts {
        let sym = smt_ident(name);
        if !used_tokens.contains(&sym) {
            continue;
        }
        match esort {
            SmtArrayElemSort::Int => {
                if emitted_consts.insert(sym.clone()) {
                    body.push_str(&format!("(declare-const {} (Array Int Int))\n", sym));
                }
            }
            SmtArrayElemSort::Bool => {
                if emitted_consts.insert(sym.clone()) {
                    body.push_str(&format!("(declare-const {} (Array Int Bool))\n", sym));
                }
            }
            SmtArrayElemSort::Adt(ename) => {
                let decl = adt_registry.enums.get(ename).ok_or_else(|| {
                    format!(
                        "SMT ADT array `{}` references unregistered enum `{}`",
                        name, ename
                    )
                })?;
                if emitted_consts.insert(sym.clone()) {
                    body.push_str(&format!(
                        "(declare-const {} (Array Int {}))\n",
                        sym, decl.sort_sym
                    ));
                }
            }
            SmtArrayElemSort::Unsupported => {
                return Err(format!(
                    "SMT array `{}` has unsupported non-SMT element sort",
                    name
                ));
            }
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
pub(in crate::smt) fn try_encode_array_builtin_call(
    fname: &str,
    args: &[CallArg],
    subst: &BTreeMap<String, String>,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
    fn_param_sorts: &BTreeMap<String, Vec<SmtSort>>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
) -> Option<Result<String, String>> {
    if args.len() != 3 || !matches!(fname, "__smt_store" | "__smt_list_get") {
        return None;
    }
    let enc = |e: &Expr| {
        encode_expr_with_float_env_and_aliases(
            e, subst, float_vars, float_fns, fn_param_sorts, type_aliases, None,
        )
    };
    let arr_esort = if let ExprKind::Ident(arr_ident) = &args[0].value.kind {
        let raw_arr = subst
            .get(arr_ident)
            .map(String::as_str)
            .unwrap_or(arr_ident.as_str());
        let es = active_array_elem_sort(raw_arr).or_else(|| active_array_elem_sort(arr_ident));
        if matches!(es, Some(SmtArrayElemSort::Unsupported))
            || (es.is_none() && is_soa_field_array_sym(raw_arr))
        {
            return Some(Err(format!(
                "unsupported or undeclared array `{}` in `{}` (Fail-Closed)",
                raw_arr, fname
            )));
        }
        es
    } else {
        None
    };
    if fname == "__smt_store" {
        return Some((|| {
            let a_s = enc(&args[0].value)?;
            let i_s = enc(&args[1].value)?;
            let v_raw = enc(&args[2].value)?;
            let v_s = match arr_esort {
                Some(SmtArrayElemSort::Bool) => {
                    coerce_smt_term_to_bool_with_subst(&args[2].value, v_raw, subst)
                }
                Some(SmtArrayElemSort::Int) | None
                    if expr_encodes_as_bool_term_with_subst(&args[2].value, subst) =>
                {
                    format!("(ite {} 1 0)", v_raw)
                }
                _ => v_raw,
            };
            Ok(format!("(store {} {} {})", a_s, i_s, v_s))
        })());
    }
    Some((|| {
        let a_s = enc(&args[0].value)?;
        let l_s = enc(&args[1].value)?;
        let i_s = enc(&args[2].value)?;
        encode_list_get_guarded_with_sort(&a_s, &l_s, &i_s, arr_esort.as_ref())
    })())
}

/// Returns `true` when `callee(args...)` invokes the mathematical `list_view` projection
/// (`list_view(xs)`, `proof.list_view(xs)`, `std.proof.list_view(xs)`, or generic instantiation).
pub(in crate::smt) fn is_list_view_call(callee: &Expr, argc: usize) -> bool {
    if argc != 1 {
        return false;
    }
    let head = match &callee.kind {
        ExprKind::GenericInst { expr, .. } => expr.as_ref(),
        _ => callee,
    };
    match &head.kind {
        ExprKind::Ident(n) => n == "list_view",
        ExprKind::Field { field, .. } => field == "list_view",
        _ => false,
    }
}

/// Encodes `old(xs)[idx]` in SMT without demanding a bare scalar `old__xs` declaration:
/// wraps `old(xs[0])` through `rewrite_old_inner_expr` so `validate_rewritten_old_snapshots`
/// validates `__arr__old__<flat>` and `__len__old__<flat>` cleanly.
pub(in crate::smt) fn encode_old_index_target(
    inner_target: &Expr,
    idx_s: &str,
    span: Span,
    id: NodeId,
    subst: &BTreeMap<String, String>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
) -> Result<String, String> {
    let wrapped = Expr {
        kind: ExprKind::Index {
            target: Box::new(inner_target.clone()),
            index: Box::new(Expr {
                kind: ExprKind::Int(0),
                span,
                id: Default::default(),
            }),
        },
        span,
        id,
    };
    let rew = rewrite_old_inner_expr(&wrapped, subst, type_aliases)?;
    let ExprKind::Index {
        target: rew_target, ..
    } = &rew.kind
    else {
        return Err("complex old(...) array target in SMT".into());
    };
    let Some(flat) = flatten_smt_field_path(rew_target, subst) else {
        return Err("complex old(...) array target in SMT".into());
    };
    let ak = format!("__arr__{}", flat);
    let lk = format!("__len__{}", flat);
    let raw_arr = subst.get(&ak).map(String::as_str).unwrap_or(ak.as_str());
    let esort = active_array_elem_sort(raw_arr).or_else(|| active_array_elem_sort(&ak));
    let arr_s = smt_ident(raw_arr);
    let len_s = subst
        .get(&lk)
        .map(|r| smt_ident(r))
        .unwrap_or_else(|| smt_ident(&lk));
    encode_list_get_guarded_with_sort(&arr_s, &len_s, idx_s, esort.as_ref())
}

#[allow(clippy::too_many_arguments)]
pub(in crate::smt) fn try_encode_list_view_call(
    callee: &Expr,
    args: &[CallArg],
    subst: &BTreeMap<String, String>,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
    fn_param_sorts: &BTreeMap<String, Vec<SmtSort>>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
) -> Option<Result<String, String>> {
    if !is_list_view_call(callee, args.len()) {
        return None;
    }
    let arg = &args[0].value;
    if let ExprKind::Old(inner) = &arg.kind {
        let wrapped = Expr {
            kind: ExprKind::Call {
                callee: Box::new(callee.clone()),
                args: vec![CallArg {
                    name: None,
                    value: (**inner).clone(),
                }],
            },
            span: arg.span,
            id: arg.id,
        };
        return Some((|| {
            let rew = rewrite_old_inner_expr(&wrapped, subst, type_aliases)?;
            let ExprKind::Call { args: rargs, .. } = &rew.kind else {
                return Err("complex old(...) list_view target in SMT".into());
            };
            let flat = flatten_smt_field_path(&rargs[0].value, subst)
                .ok_or_else(|| "complex old(...) list_view target in SMT".to_string())?;
            let vk = format!("__view__{}", flat);
            let raw = subst.get(&vk).map(String::as_str).unwrap_or(vk.as_str());
            Ok(smt_ident(raw))
        })());
    }
    if let ExprKind::List(elems) = &arg.kind {
        return Some((|| {
            if elems.is_empty() {
                return Ok("(as seq.empty (Seq Int))".to_string());
            }
            let mut acc = "(as seq.empty (Seq Int))".to_string();
            for e in elems {
                let es = encode_expr_with_float_env_and_aliases(
                    e,
                    subst,
                    float_vars,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                    None,
                )?;
                acc = format!("(seq.++ {} (seq.unit {}))", acc, es);
            }
            Ok(acc)
        })());
    }
    if let Some(flat) = flatten_smt_field_path(arg, subst) {
        let vk = format!("__view__{}", flat);
        let raw = subst.get(&vk).map(String::as_str).unwrap_or(vk.as_str());
        return Some(Ok(smt_ident(raw)));
    }
    Some(Err("unsupported list_view(...) argument in SMT".into()))
}

pub(in crate::smt) fn is_list_view_arg_declared(
    arg: &Expr,
    vars: &BTreeMap<String, SmtSort>,
    subst: &BTreeMap<String, String>,
) -> bool {
    let check_vk = |vk: &str| {
        let raw = subst.get(vk).map(String::as_str).unwrap_or(vk);
        vars.contains_key(raw) || vars.contains_key(&smt_ident(raw)) || subst.contains_key(vk)
    };
    if let ExprKind::Old(inner) = &arg.kind {
        return flatten_smt_field_path(inner, subst)
            .is_some_and(|flat| check_vk(&format!("__view__old__{}", flat)));
    }
    if let ExprKind::List(_) = &arg.kind {
        return true;
    }
    flatten_smt_field_path(arg, subst).is_some_and(|flat| check_vk(&format!("__view__{}", flat)))
}
