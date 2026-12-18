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
        let arr_s = subst
            .get(&ak)
            .map(|r| smt_ident(r))
            .unwrap_or_else(|| smt_ident(&ak));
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
        return Some(Ok(encode_list_get_guarded(&arr_s, &len_s, &idx_s)));
    }
    if let ExprKind::Old(inner_arr) = &arr_t.kind
        && let Some(flat) = flatten_smt_field_path(inner_arr, subst)
    {
        let ak = format!("__arr__old__{}__f_{}", flat, field);
        let lk = format!("__len__old__{}", flat);
        let idx_s = match encode_expr_with_float_env_and_aliases(
            index, subst, float_vars, float_fns, fn_param_sorts, type_aliases, None,
        ) {
            Ok(s) => s,
            Err(e) => return Some(Err(e)),
        };
        return Some(Ok(encode_list_get_guarded(
            &smt_ident(&ak),
            &smt_ident(&lk),
            &idx_s,
        )));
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
