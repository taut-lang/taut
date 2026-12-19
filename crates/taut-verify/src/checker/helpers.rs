use super::*;

pub(super) fn paths_overlap(a: &str, b: &str) -> bool {
    crate::l0::key_matches_var(a, b) || crate::l0::key_matches_var(b, a)
}

pub(crate) fn rename_ident_in_premises(
    premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
    old_name: &str,
    new_name: &str,
) {
    premises.retain_mut(|(p, subst)| {
        let mut subst_has_key = false;
        for (k, v) in subst.iter_mut() {
            if k == old_name {
                subst_has_key = true;
            }
            if v == old_name {
                *v = new_name.to_string();
            } else if let Some(nv) = crate::l0::rename_key_var(v, old_name, new_name) {
                *v = nv;
            }
        }
        let ok = if subst_has_key {
            true
        } else {
            rename_ident_in_expr_checked(p, old_name, new_name)
        };
        if !ok {
            return false;
        }
        // Fail-Closed: if the premise still references `old_name` after rewriting, drop it!
        !premise_mentions_target(p, subst, old_name)
    });
}

pub(super) fn rename_ident_in_expr(expr: &mut Expr, old_name: &str, new_name: &str) {
    let _ = rename_ident_in_expr_checked(expr, old_name, new_name);
}

pub(super) fn rename_ident_in_block_checked(blk: &mut Block, old_name: &str, new_name: &str) -> bool {
    let mut shadowed = false;
    for stmt in &mut blk.stmts {
        match stmt {
            Stmt::Let { name, value, .. } => {
                if !shadowed && !rename_ident_in_expr_checked(value, old_name, new_name) {
                    return false;
                }
                if name == new_name {
                    return false;
                }
                if crate::l0::key_matches_var(old_name, name) {
                    shadowed = true;
                }
            }
            Stmt::LetTuple { names, value, .. } => {
                if !shadowed && !rename_ident_in_expr_checked(value, old_name, new_name) {
                    return false;
                }
                if names.iter().any(|n| n == new_name) {
                    return false;
                }
                if names
                    .iter()
                    .any(|n| crate::l0::key_matches_var(old_name, n))
                {
                    shadowed = true;
                }
            }
            Stmt::LetRecord { fields, value, .. } => {
                if !shadowed && !rename_ident_in_expr_checked(value, old_name, new_name) {
                    return false;
                }
                if fields.iter().any(|(_, b, _)| b == new_name) {
                    return false;
                }
                if fields
                    .iter()
                    .any(|(_, b, _)| crate::l0::key_matches_var(old_name, b))
                {
                    shadowed = true;
                }
            }
            Stmt::Expr { expr: e, .. }
            | Stmt::Return { value: Some(e), .. }
            | Stmt::Assert { cond: e, .. } => {
                if !shadowed && !rename_ident_in_expr_checked(e, old_name, new_name) {
                    return false;
                }
            }
            Stmt::Return { value: None, .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. } => {}
            Stmt::Assign { .. }
           
            | Stmt::Phase { .. }
            | Stmt::While { .. }
            | Stmt::For { .. }
            | Stmt::Defer { .. }
            | Stmt::Ghost { .. } => return false,
        }
    }
    if let Some(tail) = &mut blk.tail {
        if !shadowed && !rename_ident_in_expr_checked(tail, old_name, new_name) {
            return false;
        }
    }
    true
}

pub(super) fn rename_ident_in_expr_checked(expr: &mut Expr, old_name: &str, new_name: &str) -> bool {
    if matches!(&expr.kind, ExprKind::Field { .. })
        && expr_simple_path(expr).as_deref() == Some(old_name)
    {
        expr.kind = ExprKind::Ident(new_name.to_string());
        return true;
    }
    if let ExprKind::Field { target, field } = &mut expr.kind
        && let ExprKind::Index { target: arr_t, index } = &mut target.kind
        && let Some(lpath) = expr_simple_path(arr_t)
    {
        let flat = lpath.replace('.', "__");
        let fak = format!("__arr__{}__f_{}", flat, field);
        let lk = format!("__len__{}", flat);
        if fak == old_name || lk == old_name {
            if !rename_ident_in_expr_checked(index, old_name, new_name) {
                return false;
            }
            let idx_val = (**index).clone();
            let sp = expr.span;
            let arr_sym = if fak == old_name { new_name.to_string() } else { fak };
            let len_sym = if lk == old_name { new_name.to_string() } else { lk };
            expr.kind = ExprKind::Call {
                callee: Box::new(Expr {
                    kind: ExprKind::Ident("__smt_list_get".into()),
                    span: sp,
                    id: Default::default(),
                }),
                args: vec![
                    CallArg { name: None, value: Expr { kind: ExprKind::Ident(arr_sym), span: sp, id: Default::default() } },
                    CallArg { name: None, value: Expr { kind: ExprKind::Ident(len_sym), span: sp, id: Default::default() } },
                    CallArg { name: None, value: idx_val },
                ],
            };
            return true;
        }
    }
    match &mut expr.kind {
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::CStr(_)
        | ExprKind::ByteStr(_)
        | ExprKind::UnitValue { .. } => true,
        ExprKind::Ident(s) => {
            if s == old_name {
                *s = new_name.to_string();
            } else if !old_name.contains('.')
                && !old_name.starts_with("__len__")
                && !old_name.starts_with("__arr__")
                && !old_name.starts_with("__set__")
            {
                if let Some(nv) = crate::l0::rename_key_var(s, old_name, new_name) {
                    *s = nv;
                }
            }
            true
        }
        ExprKind::Field { target, .. } => {
            rename_ident_in_expr_checked(target, old_name, new_name)
        }
        ExprKind::Binary { left, right, .. }
        | ExprKind::Range {
            start: left,
            end: right,
        } => {
            rename_ident_in_expr_checked(left, old_name, new_name)
                && rename_ident_in_expr_checked(right, old_name, new_name)
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::MatchPred { scrutinee: inner, .. }
        | ExprKind::Try(inner)
        | ExprKind::Await(inner)
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::ArrayRepeat { value: inner, .. }
        | ExprKind::GenericInst { expr: inner, .. } => {
            rename_ident_in_expr_checked(inner, old_name, new_name)
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => es
            .iter_mut()
            .all(|e| rename_ident_in_expr_checked(e, old_name, new_name)),
        ExprKind::RecordLit { fields, .. } => fields
            .iter_mut()
            .all(|(_, e)| rename_ident_in_expr_checked(e, old_name, new_name)),
        ExprKind::RecordUpdate { base, fields, .. } => {
            rename_ident_in_expr_checked(base, old_name, new_name)
                && fields
                    .iter_mut()
                    .all(|(_, e)| rename_ident_in_expr_checked(e, old_name, new_name))
        }
        // Do NOT rename inside `old(...)` — `old(x)` stays pinned to `old__x`!
        ExprKind::Old(_) => true,
        ExprKind::Call { callee, args } => {
            if is_list_view_call_expr(callee, args.len())
                && let Some(lpath) = expr_simple_path(&args[0].value)
                && format!("__view__{}", lpath.replace('.', "__")) == old_name
            {
                expr.kind = ExprKind::Ident(new_name.to_string());
                return true;
            }
            if let ExprKind::Ident(fname) = &callee.kind {
                if fname == "len" && args.len() == 1 {
                    if let Some(lpath) = expr_simple_path(&args[0].value) {
                        if format!("__len__{}", lpath.replace('.', "__")) == old_name {
                            expr.kind = ExprKind::Ident(new_name.to_string());
                            return true;
                        }
                    }
                } else if fname == "bytes_get" && args.len() == 2
                    && let Some(lpath) = expr_simple_path(&args[0].value)
                {
                    let flat = lpath.replace('.', "__");
                    let ak = format!("__arr__{}", flat);
                    let lk = format!("__len__{}", flat);
                    if ak == old_name || lk == old_name {
                        if !rename_ident_in_expr_checked(&mut args[1].value, old_name, new_name) {
                            return false;
                        }
                        let idx_val = args[1].value.clone();
                        let sp = expr.span;
                        let arr_sym = if ak == old_name { new_name.to_string() } else { ak };
                        let len_sym = if lk == old_name { new_name.to_string() } else { lk };
                        expr.kind = ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("__smt_list_get".into()),
                                span: sp,
                                id: Default::default(),
                            }),
                            args: vec![
                                CallArg { name: None, value: Expr { kind: ExprKind::Ident(arr_sym), span: sp, id: Default::default() } },
                                CallArg { name: None, value: Expr { kind: ExprKind::Ident(len_sym), span: sp, id: Default::default() } },
                                CallArg { name: None, value: idx_val },
                            ],
                        };
                        return true;
                    }
                }
            } else if let ExprKind::Field { target, field } = &callee.kind {
                if matches!(field.as_str(), "len" | "byte_len") && args.is_empty() {
                    if let Some(lpath) = expr_simple_path(target) {
                        if format!("__len__{}", lpath.replace('.', "__")) == old_name {
                            expr.kind = ExprKind::Ident(new_name.to_string());
                            return true;
                        }
                    }
                } else if matches!(field.as_str(), "contains_key" | "has")
                    && args.len() == 1
                    && let Some(lpath) = expr_simple_path(target)
                {
                    let sk = format!("__set__{}", lpath.replace('.', "__"));
                    if sk == old_name {
                        if !rename_ident_in_expr_checked(&mut args[0].value, old_name, new_name) {
                            return false;
                        }
                        let k_val = args[0].value.clone();
                        let sp = expr.span;
                        expr.kind = ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("__smt_set_contains".into()),
                                span: sp,
                                id: Default::default(),
                            }),
                            args: vec![
                                CallArg { name: None, value: Expr { kind: ExprKind::Ident(new_name.to_string()), span: sp, id: Default::default() } },
                                CallArg { name: None, value: k_val },
                            ],
                        };
                        return true;
                    }
                } else if field == "get"
                    && args.len() == 1
                    && let Some(lpath) = expr_simple_path(target)
                    && (format!("__set__{}", lpath.replace('.', "__")) == old_name
                        || format!("__arr__map__{}", lpath.replace('.', "__")) == old_name)
                {
                    let flat = lpath.replace('.', "__");
                    let sk = format!("__set__{}", flat);
                    let ak = format!("__arr__map__{}", flat);
                    if !rename_ident_in_expr_checked(&mut args[0].value, old_name, new_name) {
                        return false;
                    }
                    let k_val = args[0].value.clone();
                    let sp = expr.span;
                    let set_sym = if sk == old_name { new_name.to_string() } else { sk };
                    let arr_sym = if ak == old_name { new_name.to_string() } else { ak };
                    expr.kind = ExprKind::Call {
                        callee: Box::new(Expr {
                            kind: ExprKind::Ident("__smt_map_get".into()),
                            span: sp,
                            id: Default::default(),
                        }),
                        args: vec![
                            CallArg { name: None, value: Expr { kind: ExprKind::Ident(set_sym), span: sp, id: Default::default() } },
                            CallArg { name: None, value: Expr { kind: ExprKind::Ident(arr_sym), span: sp, id: Default::default() } },
                            CallArg { name: None, value: k_val },
                        ],
                    };
                    return true;
                } else if field == "get_or"
                    && args.len() == 2
                    && let Some(lpath) = expr_simple_path(target)
                {
                    let flat = lpath.replace('.', "__");
                    let sk = format!("__set__{}", flat);
                    let ak = format!("__arr__map__{}", flat);
                    if sk == old_name || ak == old_name {
                        if !rename_ident_in_expr_checked(&mut args[0].value, old_name, new_name)
                            || !rename_ident_in_expr_checked(&mut args[1].value, old_name, new_name)
                        {
                            return false;
                        }
                        let k_val = args[0].value.clone();
                        let def_val = args[1].value.clone();
                        let sp = expr.span;
                        let set_sym = if sk == old_name { new_name.to_string() } else { sk };
                        let arr_sym = if ak == old_name { new_name.to_string() } else { ak };
                        expr.kind = ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("__smt_map_get_or".into()),
                                span: sp,
                                id: Default::default(),
                            }),
                            args: vec![
                                CallArg { name: None, value: Expr { kind: ExprKind::Ident(set_sym), span: sp, id: Default::default() } },
                                CallArg { name: None, value: Expr { kind: ExprKind::Ident(arr_sym), span: sp, id: Default::default() } },
                                CallArg { name: None, value: k_val },
                                CallArg { name: None, value: def_val },
                            ],
                        };
                        return true;
                    }
                } else if let Some(helper) = match field.as_str() {
                    "get" => Some("__smt_list_get"),
                    "read_u16_le" => Some("__smt_bytes_read_u16_le"),
                    "read_u16_be" => Some("__smt_bytes_read_u16_be"),
                    "read_u32_le" => Some("__smt_bytes_read_u32_le"),
                    "read_u32_be" => Some("__smt_bytes_read_u32_be"),
                    "read_u64_le" => Some("__smt_bytes_read_u64_le"),
                    "read_u64_be" => Some("__smt_bytes_read_u64_be"),
                    _ => None,
                } && args.len() == 1
                    && let Some(lpath) = expr_simple_path(target)
                {
                    let flat = lpath.replace('.', "__");
                    let ak = format!("__arr__{}", flat);
                    let lk = format!("__len__{}", flat);
                    if ak == old_name || lk == old_name {
                        if !rename_ident_in_expr_checked(&mut args[0].value, old_name, new_name) {
                            return false;
                        }
                        let off_val = args[0].value.clone();
                        let sp = expr.span;
                        let arr_sym = if ak == old_name { new_name.to_string() } else { ak };
                        let len_sym = if lk == old_name { new_name.to_string() } else { lk };
                        expr.kind = ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident(helper.into()),
                                span: sp,
                                id: Default::default(),
                            }),
                            args: vec![
                                CallArg { name: None, value: Expr { kind: ExprKind::Ident(arr_sym), span: sp, id: Default::default() } },
                                CallArg { name: None, value: Expr { kind: ExprKind::Ident(len_sym), span: sp, id: Default::default() } },
                                CallArg { name: None, value: off_val },
                            ],
                        };
                        return true;
                    }
                }
                if !rename_ident_in_expr_checked(callee, old_name, new_name) {
                    return false;
                }
            } else if !rename_ident_in_expr_checked(callee, old_name, new_name) {
                return false;
            }
            args.iter_mut()
                .all(|a| rename_ident_in_expr_checked(&mut a.value, old_name, new_name))
        }
        ExprKind::Index { target, index } => {
            if !rename_ident_in_expr_checked(index, old_name, new_name) {
                return false;
            }
            if let Some(lpath) = expr_simple_path(target) {
                let ak = if lpath.starts_with("__arr__") {
                    lpath.clone()
                } else {
                    format!("__arr__{}", lpath.replace('.', "__"))
                };
                if ak == old_name {
                    if lpath.starts_with("__arr__") {
                        target.kind = ExprKind::Ident(new_name.to_string());
                    } else {
                        // Preserve runtime OOB bounds check (`0 <= idx < __len__<lpath>`) explicitly
                        // via `__smt_list_get(prev_arr, __len__<lpath>, idx)` across array SSA steps!
                        let lk = format!("__len__{}", lpath.replace('.', "__"));
                        let idx_val = (**index).clone();
                        let sp = expr.span;
                        expr.kind = ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("__smt_list_get".into()),
                                span: sp,
                             id: Default::default() }),
                            args: vec![
                                CallArg {
                                    name: None,
                                    value: Expr {
                                        kind: ExprKind::Ident(new_name.to_string()),
                                        span: sp,
                                     id: Default::default() },
                                },
                                CallArg {
                                    name: None,
                                    value: Expr {
                                        kind: ExprKind::Ident(lk),
                                        span: sp,
                                     id: Default::default() },
                                },
                                CallArg {
                                    name: None,
                                    value: idx_val,
                                },
                            ],
                        };
                    }
                    return true;
                }
            }
            rename_ident_in_expr_checked(target, old_name, new_name)
        }
        ExprKind::Quantifier {
            var,
            lo,
            hi,
            body,
            ..
        } => {
            if !rename_ident_in_expr_checked(lo, old_name, new_name)
                || !rename_ident_in_expr_checked(hi, old_name, new_name)
            {
                return false;
            }
            if var == new_name {
                return false;
            }
            if !crate::l0::key_matches_var(old_name, var) {
                rename_ident_in_expr_checked(body, old_name, new_name)
            } else {
                true
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            if !rename_ident_in_expr_checked(cond, old_name, new_name) {
                return false;
            }
            if !rename_ident_in_block_checked(then_block, old_name, new_name) {
                return false;
            }
            if let Some(eb) = else_branch {
                if !rename_ident_in_expr_checked(eb, old_name, new_name) {
                    return false;
                }
            }
            true
        }
        ExprKind::Block(blk) | ExprKind::Wrapping(blk) => rename_ident_in_block_checked(blk, old_name, new_name),
        ExprKind::Match { scrutinee, arms } => {
            if !rename_ident_in_expr_checked(scrutinee, old_name, new_name) {
                return false;
            }
            for arm in arms {
                let mut bound = BTreeSet::new();
                for p in &arm.patterns {
                    collect_pattern_bindings(p, &mut bound);
                }
                if bound.contains(new_name) {
                    return false;
                }
                if !bound
                    .iter()
                    .any(|b| crate::l0::key_matches_var(old_name, b))
                {
                    if let Some(g) = &mut arm.guard {
                        if !rename_ident_in_expr_checked(g, old_name, new_name) {
                            return false;
                        }
                    }
                    if !rename_ident_in_expr_checked(&mut arm.body, old_name, new_name) {
                        return false;
                    }
                }
            }
            true
        }
        ExprKind::Lambda { .. }
        | ExprKind::Unsafe(_)
        | ExprKind::Comptime(_)
        | ExprKind::ComptimeIf { .. }
        | ExprKind::ComptimeFor { .. }
        | ExprKind::MacroCall { .. }
        | ExprKind::QuoteExpr(_)
        | ExprKind::QuoteItems(_)
        | ExprKind::QuoteMatchArms(_) => false,
    }
}

fn rewrite_old_inner_to_prev(
    expr: &Expr,
    old_map: &BTreeMap<String, String>,
    mutated_roots: &BTreeSet<String>,
) -> Option<Expr> {
    let sp = expr.span;
    let id = expr.id;
    let mk = |kind: ExprKind| Expr { kind, span: sp, id };
    match &expr.kind {
        ExprKind::Int(_)
        | ExprKind::UnitValue { .. }
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_) => Some(expr.clone()),
        ExprKind::Old(nested) => rewrite_old_inner_to_prev(nested, old_map, mutated_roots),
        ExprKind::Ident(s) => {
            if let Some(prev) = old_map.get(s) {
                Some(mk(ExprKind::Ident(prev.clone())))
            } else if mutated_roots.contains(s) {
                None
            } else {
                Some(expr.clone())
            }
        }
        ExprKind::Field { target, field } => {
            if let ExprKind::Index { target: arr_t, index } = &target.kind {
                let new_idx = rewrite_old_inner_to_prev(index, old_map, mutated_roots)?;
                if let Some(p) = expr_simple_path(arr_t) {
                    let flat = p.replace('.', "__");
                    let fak = format!("__arr__{}__f_{}", flat, field);
                    let lk = format!("__len__{}", flat);
                    if let (Some(prev_fak), Some(prev_lk)) = (old_map.get(&fak), old_map.get(&lk)) {
                        return Some(mk(ExprKind::Call {
                            callee: Box::new(mk(ExprKind::Ident("__smt_list_get".into()))),
                            args: vec![
                                CallArg { name: None, value: mk(ExprKind::Ident(prev_fak.clone())) },
                                CallArg { name: None, value: mk(ExprKind::Ident(prev_lk.clone())) },
                                CallArg { name: None, value: new_idx },
                            ],
                        }));
                    }
                    let root = p.split('.').next().unwrap_or(p.as_str());
                    if mutated_roots.contains(root) {
                        return None;
                    }
                    return Some(mk(ExprKind::Field {
                        target: Box::new(mk(ExprKind::Index {
                            target: arr_t.clone(),
                            index: Box::new(new_idx),
                        })),
                        field: field.clone(),
                    }));
                }
                return None;
            }
            if let Some(p) = expr_simple_path(expr) {
                if let Some(prev) = old_map.get(&p) {
                    return Some(mk(ExprKind::Ident(prev.clone())));
                }
                let root = p.split('.').next().unwrap_or(p.as_str());
                if mutated_roots.contains(root) {
                    return None;
                }
                return Some(expr.clone());
            }
            None
        }
        ExprKind::TupleIndex { .. } => {
            if let Some(p) = expr_simple_path(expr) {
                if let Some(prev) = old_map.get(&p) {
                    return Some(mk(ExprKind::Ident(prev.clone())));
                }
                let root = p.split('.').next().unwrap_or(p.as_str());
                if mutated_roots.contains(root) {
                    return None;
                }
                return Some(expr.clone());
            }
            None
        }
        ExprKind::Index { target, index } => {
            let new_idx = rewrite_old_inner_to_prev(index, old_map, mutated_roots)?;
            if let Some(p) = expr_simple_path(target) {
                let flat = p.replace('.', "__");
                let ak = format!("__arr__{}", flat);
                let lk = format!("__len__{}", flat);
                if let (Some(prev_ak), Some(prev_lk)) = (old_map.get(&ak), old_map.get(&lk)) {
                    return Some(mk(ExprKind::Call {
                        callee: Box::new(mk(ExprKind::Ident("__smt_list_get".into()))),
                        args: vec![
                            CallArg {
                                name: None,
                                value: mk(ExprKind::Ident(prev_ak.clone())),
                            },
                            CallArg {
                                name: None,
                                value: mk(ExprKind::Ident(prev_lk.clone())),
                            },
                            CallArg {
                                name: None,
                                value: new_idx,
                            },
                        ],
                    }));
                }
                let root = p.split('.').next().unwrap_or(p.as_str());
                if mutated_roots.contains(root) {
                    return None;
                }
                return Some(mk(ExprKind::Index {
                    target: target.clone(),
                    index: Box::new(new_idx),
                }));
            }
            None
        }
        ExprKind::Unary { op, expr: inner } => Some(mk(ExprKind::Unary {
            op: *op,
            expr: Box::new(rewrite_old_inner_to_prev(inner, old_map, mutated_roots)?),
        })),
        ExprKind::Binary { op, left, right } => Some(mk(ExprKind::Binary {
            op: *op,
            left: Box::new(rewrite_old_inner_to_prev(left, old_map, mutated_roots)?),
            right: Box::new(rewrite_old_inner_to_prev(right, old_map, mutated_roots)?),
        })),
        ExprKind::Cast { expr: inner, ty, mode } => Some(mk(ExprKind::Cast {
            expr: Box::new(rewrite_old_inner_to_prev(inner, old_map, mutated_roots)?),
            ty: ty.clone(),
            mode: *mode,
        })),
        ExprKind::Call { callee, args } => {
            if is_list_view_call_expr(callee, args.len())
                && let Some(p) = expr_simple_path(&args[0].value)
            {
                let vk = format!("__view__{}", p.replace('.', "__"));
                if let Some(prev_vk) = old_map.get(&vk) {
                    return Some(mk(ExprKind::Ident(prev_vk.clone())));
                }
                let root = p.split('.').next().unwrap_or(p.as_str());
                if mutated_roots.contains(root) {
                    return None;
                }
                return Some(expr.clone());
            }
            if let ExprKind::Ident(fname) = &callee.kind
                && (fname == "len" || fname == "bytes_len")
                && args.len() == 1
                && let Some(p) = expr_simple_path(&args[0].value)
            {
                let lk = format!("__len__{}", p.replace('.', "__"));
                if let Some(prev_lk) = old_map.get(&lk) {
                    return Some(mk(ExprKind::Ident(prev_lk.clone())));
                }
                let root = p.split('.').next().unwrap_or(p.as_str());
                if mutated_roots.contains(root) {
                    return None;
                }
                return Some(expr.clone());
            }
            if let ExprKind::Field { target, field } = &callee.kind {
                if matches!(field.as_str(), "len" | "byte_len")
                    && args.is_empty()
                    && let Some(p) = expr_simple_path(target)
                {
                    let lk = format!("__len__{}", p.replace('.', "__"));
                    if let Some(prev_lk) = old_map.get(&lk) {
                        return Some(mk(ExprKind::Ident(prev_lk.clone())));
                    }
                    let root = p.split('.').next().unwrap_or(p.as_str());
                    if mutated_roots.contains(root) {
                        return None;
                    }
                    return Some(expr.clone());
                }
                if field == "is_empty"
                    && args.is_empty()
                    && let Some(p) = expr_simple_path(target)
                {
                    let lk = format!("__len__{}", p.replace('.', "__"));
                    if let Some(prev_lk) = old_map.get(&lk) {
                        return Some(mk(ExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(mk(ExprKind::Ident(prev_lk.clone()))),
                            right: Box::new(mk(ExprKind::Int(0))),
                        }));
                    }
                    let root = p.split('.').next().unwrap_or(p.as_str());
                    if mutated_roots.contains(root) {
                        return None;
                    }
                    return Some(expr.clone());
                }
                if (field == "raw" || field == "tag") && args.is_empty() {
                    let nt = rewrite_old_inner_to_prev(target, old_map, mutated_roots)?;
                    return Some(mk(ExprKind::Call {
                        callee: Box::new(Expr {
                            kind: ExprKind::Field {
                                target: Box::new(nt),
                                field: field.clone(),
                            },
                            span: callee.span,
                            id: callee.id,
                        }),
                        args: Vec::new(),
                    }));
                }
            }
            if matches!(&callee.kind, ExprKind::Ident(_)) {
                let mut nargs = Vec::with_capacity(args.len());
                for a in args {
                    nargs.push(CallArg {
                        name: a.name.clone(),
                        value: rewrite_old_inner_to_prev(&a.value, old_map, mutated_roots)?,
                    });
                }
                return Some(mk(ExprKind::Call {
                    callee: callee.clone(),
                    args: nargs,
                }));
            }
            None
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch: Some(eb),
        } if then_block.stmts.is_empty() && then_block.tail.is_some() => {
            let nc = rewrite_old_inner_to_prev(cond, old_map, mutated_roots)?;
            let nt = rewrite_old_inner_to_prev(then_block.tail.as_deref()?, old_map, mutated_roots)?;
            let ne = rewrite_old_inner_to_prev(eb, old_map, mutated_roots)?;
            Some(mk(ExprKind::If {
                cond: Box::new(nc),
                then_block: Block {
                    stmts: Vec::new(),
                    tail: Some(Box::new(nt)),
                    span: then_block.span,
                },
                else_branch: Some(Box::new(ne)),
            }))
        }
        _ => None,
    }
}

pub(super) fn rewrite_old_to_prev_in_expr(expr: &mut Expr, old_map: &BTreeMap<String, String>) {
    let mut mutated_roots = BTreeSet::new();
    for k in old_map.keys() {
        if let Some(rest) = k
            .strip_prefix("__len__")
            .or_else(|| k.strip_prefix("__arr__"))
            .or_else(|| k.strip_prefix("__view__"))
        {
            if let Some((root, _)) = rest.split_once("__") {
                if !root.is_empty() {
                    mutated_roots.insert(root.to_string());
                }
            } else if !rest.is_empty() {
                mutated_roots.insert(rest.to_string());
            }
        } else if let Some((root, _)) = k.split_once('.') {
            mutated_roots.insert(root.to_string());
        } else {
            mutated_roots.insert(k.clone());
        }
    }
    struct OldToPrevRewriter<'a> {
        old_map: &'a BTreeMap<String, String>,
        mutated_roots: &'a BTreeSet<String>,
    }
    impl AstMutVisitor for OldToPrevRewriter<'_> {
        fn visit_type_expr_mut(&mut self, _: &mut TypeExpr) {}
        fn visit_stmt_mut(&mut self, stmt: &mut Stmt) {
            match stmt {
                Stmt::Let { value, .. }
                | Stmt::LetTuple { value, .. }
                | Stmt::LetRecord { value, .. }
                | Stmt::Return { value: Some(value), .. }
                | Stmt::Assert { cond: value, .. }
                | Stmt::Expr { expr: value, .. } => self.visit_expr_mut(value),
                Stmt::Assign { target, value, .. } => {
                    self.visit_expr_mut(target);
                    self.visit_expr_mut(value);
                }
                _ => {}
            }
        }
        fn visit_expr_mut(&mut self, expr: &mut Expr) {
            if let ExprKind::Field { target, field } = &mut expr.kind
                && let ExprKind::Index { target: arr_t, index } = &mut target.kind
                && let ExprKind::Old(inner_arr) = &arr_t.kind
                && let Some(p) = expr_simple_path(inner_arr)
            {
                self.visit_expr_mut(index);
                let flat = p.replace('.', "__");
                let fak = format!("__arr__{}__f_{}", flat, field);
                let lk = format!("__len__{}", flat);
                if let (Some(prev_fak), Some(prev_lk)) =
                    (self.old_map.get(&fak), self.old_map.get(&lk))
                {
                    let sp = expr.span;
                    let id = expr.id;
                    let idx_val = (**index).clone();
                    *expr = Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr { kind: ExprKind::Ident("__smt_list_get".into()), span: sp, id }),
                            args: vec![
                                CallArg { name: None, value: Expr { kind: ExprKind::Ident(prev_fak.clone()), span: sp, id } },
                                CallArg { name: None, value: Expr { kind: ExprKind::Ident(prev_lk.clone()), span: sp, id } },
                                CallArg { name: None, value: idx_val },
                            ],
                        },
                        span: sp,
                        id,
                    };
                    return;
                }
            }
            if let ExprKind::Index { target, index } = &mut expr.kind
                && let ExprKind::Old(inner_arr) = &target.kind
                && let Some(p) = expr_simple_path(inner_arr)
            {
                self.visit_expr_mut(index);
                let flat = p.replace('.', "__");
                let ak = format!("__arr__{}", flat);
                let lk = format!("__len__{}", flat);
                if let (Some(prev_ak), Some(prev_lk)) =
                    (self.old_map.get(&ak), self.old_map.get(&lk))
                {
                    let sp = expr.span;
                    let id = expr.id;
                    let idx_val = (**index).clone();
                    *expr = Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr { kind: ExprKind::Ident("__smt_list_get".into()), span: sp, id }),
                            args: vec![
                                CallArg { name: None, value: Expr { kind: ExprKind::Ident(prev_ak.clone()), span: sp, id } },
                                CallArg { name: None, value: Expr { kind: ExprKind::Ident(prev_lk.clone()), span: sp, id } },
                                CallArg { name: None, value: idx_val },
                            ],
                        },
                        span: sp,
                        id,
                    };
                    return;
                }
            }
            if let ExprKind::Call { callee, args } = &expr.kind {
                if is_list_view_call_expr(callee, args.len())
                    && let ExprKind::Old(inner_arr) = &args[0].value.kind
                    && let Some(p) = expr_simple_path(inner_arr)
                {
                    let vk = format!("__view__{}", p.replace('.', "__"));
                    if let Some(prev_vk) = self.old_map.get(&vk) {
                        *expr = Expr {
                            kind: ExprKind::Ident(prev_vk.clone()),
                            span: expr.span,
                            id: expr.id,
                        };
                        return;
                    }
                }
                if let ExprKind::Ident(fname) = &callee.kind
                    && (fname == "len" || fname == "bytes_len")
                    && args.len() == 1
                    && let ExprKind::Old(inner_arr) = &args[0].value.kind
                    && let Some(p) = expr_simple_path(inner_arr)
                {
                    let lk = format!("__len__{}", p.replace('.', "__"));
                    if let Some(prev_lk) = self.old_map.get(&lk) {
                        *expr = Expr {
                            kind: ExprKind::Ident(prev_lk.clone()),
                            span: expr.span,
                            id: expr.id,
                        };
                        return;
                    }
                }
                if let ExprKind::Field { target, field } = &callee.kind
                    && matches!(field.as_str(), "len" | "byte_len" | "is_empty")
                    && args.is_empty()
                    && let ExprKind::Old(inner_arr) = &target.kind
                    && let Some(p) = expr_simple_path(inner_arr)
                {
                    let lk = format!("__len__{}", p.replace('.', "__"));
                    if let Some(prev_lk) = self.old_map.get(&lk) {
                        let sp = expr.span;
                        let id = expr.id;
                        *expr = if field == "is_empty" {
                            Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Eq,
                                    left: Box::new(Expr { kind: ExprKind::Ident(prev_lk.clone()), span: sp, id }),
                                    right: Box::new(Expr { kind: ExprKind::Int(0), span: sp, id }),
                                },
                                span: sp,
                                id,
                            }
                        } else {
                            Expr { kind: ExprKind::Ident(prev_lk.clone()), span: sp, id }
                        };
                        return;
                    }
                }
            }
            if let ExprKind::Old(inner) = &expr.kind {
                if let Some(rewritten) =
                    rewrite_old_inner_to_prev(inner, self.old_map, self.mutated_roots)
                {
                    *expr = rewritten;
                }
                return;
            }
            if matches!(
                expr.kind,
                ExprKind::Lambda { .. }
                    | ExprKind::QuoteExpr(_)
                    | ExprKind::QuoteItems(_)
                    | ExprKind::QuoteMatchArms(_)
            ) {
                return;
            }
            walk_expr_mut(self, expr);
        }
    }
    OldToPrevRewriter {
        old_map,
        mutated_roots: &mutated_roots,
    }
    .visit_expr_mut(expr);
}

pub(super) fn expr_contains_old(expr: &Expr) -> bool {
    struct OldFinder(bool);
    impl<'ast> AstVisitor<'ast> for OldFinder {
        fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
        fn visit_stmt(&mut self, stmt: &'ast Stmt) {
            if self.0 {
                return;
            }
            match stmt {
                Stmt::Assert { cond, .. } => self.visit_expr(cond),
                Stmt::While { cond, body, .. } => {
                    self.visit_expr(cond);
                    self.visit_block(body);
                }
                Stmt::For { iter, body, .. } => {
                    self.visit_expr(iter);
                    self.visit_block(body);
                }
                Stmt::Break { .. } | Stmt::Continue { .. } => {}
                _ => walk_stmt(self, stmt),
            }
        }
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if self.0 {
                return;
            }
            match &expr.kind {
                ExprKind::Old(_) => self.0 = true,
                ExprKind::QuoteExpr(_) | ExprKind::QuoteItems(_) | ExprKind::QuoteMatchArms(_) => {}
                _ => walk_expr(self, expr),
            }
        }
    }
    let mut f = OldFinder(false);
    f.visit_expr(expr);
    f.0
}

/// Maps a verifier obligation diagnostic code and predicate AST to its structured
/// 5-class `ObligationKind` and `ObligationCategory` (zero string-substring heuristics).
pub(super) fn obligation_kind_from_diag_code(
    code: &str,
    pred: &Expr,
) -> (ObligationKind, ObligationCategory) {
    let has_old = expr_contains_old(pred);
    match code {
        "E0440" | "E0441" | "E0401" | "E0504" | "E0752" => {
            if has_old {
                (ObligationKind::StateTransition, ObligationCategory::StateTransition)
            } else {
                (ObligationKind::FunctionalContract, ObligationCategory::Precondition)
            }
        }
        "E0431" | "E0432" | "E0433" | "E0421" | "E0420" | "E0501" | "E0502" => {
            if has_old {
                (ObligationKind::StateTransition, ObligationCategory::StateTransition)
            } else {
                (ObligationKind::FunctionalContract, ObligationCategory::Invariant)
            }
        }
        "E0434" | "E0402" => (ObligationKind::Safety, ObligationCategory::Assert),
        "E0410" | "E0411" => (ObligationKind::Safety, ObligationCategory::Bounds),
        "E0412" | "E0415" => (ObligationKind::Safety, ObligationCategory::Overflow),
        _ => {
            if has_old {
                (ObligationKind::StateTransition, ObligationCategory::StateTransition)
            } else {
                (ObligationKind::FunctionalContract, ObligationCategory::Precondition)
            }
        }
    }
}

pub(super) fn block_contains_break(blk: &Block) -> bool {
    struct BreakFinder(bool);
    impl<'ast> AstVisitor<'ast> for BreakFinder {
        fn visit_stmt(&mut self, stmt: &'ast Stmt) {
            if !self.0 {
                match stmt {
                    Stmt::Break { .. } => self.0 = true,
                    Stmt::Expr { expr, .. } => self.visit_expr(expr),
                    _ => {}
                }
            }
        }
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if self.0 {
                return;
            }
            match &expr.kind {
                ExprKind::If { then_block, else_branch, .. } => {
                    self.visit_block(then_block);
                    if let Some(eb) = else_branch {
                        self.visit_expr(eb);
                    }
                }
                ExprKind::Match { arms, .. } => arms.iter().for_each(|a| self.visit_expr(&a.body)),
                ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => self.visit_block(b),
                _ => {}
            }
        }
    }
    let mut f = BreakFinder(false);
    f.visit_block(blk);
    f.0
}

pub(super) fn assign_op_to_binop(op: AssignOp) -> Option<BinOp> {
    match op {
        AssignOp::Set => None,
        AssignOp::AddSet => Some(BinOp::Add),
        AssignOp::SubSet => Some(BinOp::Sub),
        AssignOp::MulSet => Some(BinOp::Mul),
        AssignOp::DivSet => Some(BinOp::Div),
        AssignOp::BitAndSet => Some(BinOp::BitAnd),
        AssignOp::BitOrSet => Some(BinOp::BitOr),
        AssignOp::BitXorSet => Some(BinOp::BitXor),
        AssignOp::ShlSet => Some(BinOp::Shl),
        AssignOp::ShrSet => Some(BinOp::Shr),
    }
}

pub(super) fn pattern_is_irrefutable(pat: &Pattern) -> bool {
    match pat {
        Pattern::Wildcard(_) | Pattern::Ident(_, _) => true,
        Pattern::Tuple(pats, _) => pats.iter().all(pattern_is_irrefutable),
        Pattern::Record { fields, .. } => fields.iter().all(|(_, p)| pattern_is_irrefutable(p)),
        Pattern::Bind { pat, .. } => pattern_is_irrefutable(pat),
        _ => false,
    }
}

pub(super) fn collect_pattern_bindings(pat: &Pattern, out: &mut BTreeSet<String>) {
    crate::l0::collect_pattern_bindings(pat, out);
}

pub(crate) fn block_always_diverges(blk: &Block) -> bool {
    if blk.stmts.iter().any(|s| match s {
        Stmt::Return { .. } | Stmt::Break { .. } | Stmt::Continue { .. } => true,
        Stmt::Expr { expr, .. } => expr_always_diverges(expr),
        _ => false,
    }) {
        return true;
    }
    if let Some(tail) = &blk.tail {
        return expr_always_diverges(tail);
    }
    false
}

pub(crate) fn expr_always_diverges(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Block(b) => block_always_diverges(b),
        ExprKind::Call { callee, .. } => {
            matches!(&callee.kind, ExprKind::Ident(name) if name == "panic" || name == "unreachable")
        }
        ExprKind::If {
            then_block,
            else_branch: Some(eb),
            ..
        } => block_always_diverges(then_block) && expr_always_diverges(eb),
        ExprKind::Match { arms, .. } => {
            !arms.is_empty() && arms.iter().all(|a| expr_always_diverges(&a.body))
        }
        _ => false,
    }
}

/// Conservative `must_return` predicate (`DEF-230`): returns `true` ONLY when EVERY
/// control-flow path through `stmts` unconditionally exits the enclosing function via
/// `Stmt::Return` (or `panic`/`unreachable`). NEVER returns `true` for one-armed `if`,
/// `while`/`for` loops, or `break`/`continue`.
pub(crate) fn stmts_always_return(stmts: &[Stmt]) -> bool {
    stmts.iter().any(stmt_always_returns)
}

pub(crate) fn stmt_always_returns(stmt: &Stmt) -> bool {
    match stmt {
        Stmt::Return { .. } => true,
        Stmt::Expr { expr, .. } => expr_always_returns(expr),
        _ => false,
    }
}

pub(crate) fn block_always_returns(blk: &Block) -> bool {
    stmts_always_return(&blk.stmts)
        || blk.tail.as_deref().is_some_and(expr_always_returns)
}

pub(crate) fn expr_always_returns(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
            block_always_returns(b)
        }
        ExprKind::Call { callee, .. } => {
            matches!(&callee.kind, ExprKind::Ident(name) if name == "panic" || name == "unreachable")
        }
        ExprKind::If {
            then_block,
            else_branch: Some(eb),
            ..
        } => block_always_returns(then_block) && expr_always_returns(eb),
        ExprKind::Match { arms, .. } => {
            !arms.is_empty()
                && arms.iter().any(|a| a.guard.is_none())
                && arms.iter().all(|a| expr_always_returns(&a.body))
        }
        _ => false,
    }
}

pub(super) fn expr_mentions_ident(expr: &Expr, ident: &str) -> bool {
    struct IdentFinder<'a> {
        ident: &'a str,
        prefix: String,
        found: bool,
    }
    impl<'ast> AstVisitor<'ast> for IdentFinder<'_> {
        fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
        fn visit_block(&mut self, block: &'ast Block) {
            if !self.found
                && let Some(t) = &block.tail
            {
                self.visit_expr(t);
            }
        }
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if self.found {
                return;
            }
            match &expr.kind {
                ExprKind::Ident(s) => {
                    if s == self.ident || s.starts_with(&self.prefix) {
                        self.found = true;
                    }
                }
                ExprKind::Index { target, index } => {
                    if matches!(&target.kind, ExprKind::Ident(s) if format!("__arr__{}", s) == self.ident || s == self.ident)
                    {
                        self.found = true;
                        return;
                    }
                    self.visit_expr(target);
                    self.visit_expr(index);
                }
                ExprKind::Quantifier { var, lo, hi, body, .. } => {
                    self.visit_expr(lo);
                    self.visit_expr(hi);
                    if var != self.ident {
                        self.visit_expr(body);
                    }
                }
                ExprKind::Old(_)
                | ExprKind::Lambda { .. }
                | ExprKind::QuoteExpr(_)
                | ExprKind::QuoteItems(_)
                | ExprKind::QuoteMatchArms(_) => {}
                _ => walk_expr(self, expr),
            }
        }
    }
    let mut f = IdentFinder { ident, prefix: format!("{}.", ident), found: false };
    f.visit_expr(expr);
    f.found
}

pub(super) fn expr_mentions_call_ret_sym(expr: &Expr) -> bool {
    struct CallRetFinder(bool);
    impl<'ast> AstVisitor<'ast> for CallRetFinder {
        fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
        fn visit_block(&mut self, block: &'ast Block) {
            if !self.0
                && let Some(t) = &block.tail
            {
                self.visit_expr(t);
            }
        }
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if self.0 {
                return;
            }
            match &expr.kind {
                ExprKind::Ident(s) if s.starts_with("__call_ret_") => self.0 = true,
                ExprKind::Lambda { .. }
                | ExprKind::QuoteExpr(_)
                | ExprKind::QuoteItems(_)
                | ExprKind::QuoteMatchArms(_) => {}
                _ => walk_expr(self, expr),
            }
        }
    }
    let mut f = CallRetFinder(false);
    f.visit_expr(expr);
    f.0
}

pub(super) use super::helpers_idents::{
    expr_is_definitely_non_callable_in_scope, non_callable_idents_from_fn_decl,
    non_callable_idents_from_params, non_callable_idents_from_type_map,
    substitute_expr_idents_with_non_callable, substitute_expr_idents_with_non_callable_env,
    type_expr_is_definitely_non_callable,
};

pub(super) fn substitute_field_idents(expr: &Expr, fields: &[FieldDecl], prefix: &str) -> Expr {
    struct FieldSubst<'a> {
        fields: BTreeSet<&'a str>,
        prefix: &'a str,
    }
    impl AstMutVisitor for FieldSubst<'_> {
        fn visit_type_expr_mut(&mut self, _: &mut TypeExpr) {}
        fn visit_block_mut(&mut self, block: &mut Block) {
            if let Some(t) = &mut block.tail {
                self.visit_expr_mut(t);
            }
        }
        fn visit_expr_mut(&mut self, expr: &mut Expr) {
            expr.id = Default::default();
            match &mut expr.kind {
                ExprKind::Ident(s) if self.fields.contains(s.as_str()) => {
                    let field = s.clone();
                    expr.kind = ExprKind::Field {
                        target: Box::new(Expr {
                            kind: ExprKind::Ident(self.prefix.to_string()),
                            span: expr.span,
                            id: Default::default(),
                        }),
                        field,
                    };
                }
                ExprKind::Field { target, .. } => {
                    if matches!(&target.kind, ExprKind::Ident(b) if b == "self") {
                        target.kind = ExprKind::Ident(self.prefix.to_string());
                        target.id = Default::default();
                    } else {
                        self.visit_expr_mut(target);
                    }
                }
                ExprKind::Quantifier { var, triggers, lo, hi, body, .. } => {
                    self.visit_expr_mut(lo);
                    self.visit_expr_mut(hi);
                    let removed = self.fields.take(var.as_str());
                    triggers.iter_mut().for_each(|t| self.visit_expr_mut(t));
                    self.visit_expr_mut(body);
                    if let Some(k) = removed {
                        self.fields.insert(k);
                    }
                }
                ExprKind::Call { callee, args } => {
                    // DEF-94: Rewrite record field receivers in method calls (`block_id.raw()`,
                    // `self.block_id.raw()`, `xs.len()`), preserving direct free-function `Ident` callees.
                    if !matches!(callee.kind, ExprKind::Ident(_)) {
                        self.visit_expr_mut(callee);
                    }
                    args.iter_mut().for_each(|a| self.visit_expr_mut(&mut a.value));
                }
                ExprKind::Match { .. }
                | ExprKind::Lambda { .. }
                | ExprKind::QuoteExpr(_)
                | ExprKind::QuoteItems(_)
                | ExprKind::QuoteMatchArms(_) => {}
                _ => walk_expr_mut(self, expr),
            }
        }
    }
    let mut out = expr.clone();
    FieldSubst { fields: fields.iter().map(|f| f.name.as_str()).collect(), prefix }
        .visit_expr_mut(&mut out);
    out
}

pub(super) fn substitute_self_fields(expr: &Expr) -> Expr {
    struct SelfFieldSubst;
    impl AstMutVisitor for SelfFieldSubst {
        fn visit_type_expr_mut(&mut self, _: &mut TypeExpr) {}
        fn visit_block_mut(&mut self, block: &mut Block) {
            if let Some(t) = &mut block.tail {
                self.visit_expr_mut(t);
            }
        }
        fn visit_expr_mut(&mut self, expr: &mut Expr) {
            expr.id = Default::default();
            match &mut expr.kind {
                ExprKind::Field { target, field } => {
                    if matches!(&target.kind, ExprKind::Ident(s) if s == "self") {
                        expr.kind = ExprKind::Ident(field.clone());
                    } else {
                        self.visit_expr_mut(target);
                    }
                }
                ExprKind::Call { callee, args } => {
                    if !matches!(callee.kind, ExprKind::Ident(_)) {
                        self.visit_expr_mut(callee);
                    }
                    args.iter_mut().for_each(|a| self.visit_expr_mut(&mut a.value));
                }
                ExprKind::Match { .. }
                | ExprKind::Lambda { .. }
                | ExprKind::QuoteExpr(_)
                | ExprKind::QuoteItems(_)
                | ExprKind::QuoteMatchArms(_) => {}
                _ => walk_expr_mut(self, expr),
            }
        }
    }
    let mut out = expr.clone();
    SelfFieldSubst.visit_expr_mut(&mut out);
    out
}

pub(super) fn collect_expr_float_refs(expr: &Expr, out: &mut BTreeSet<String>) {
    struct FloatRefCollector<'a>(&'a mut BTreeSet<String>);
    impl<'ast> AstVisitor<'ast> for FloatRefCollector<'_> {
        fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
        fn visit_block(&mut self, block: &'ast Block) {
            if let Some(t) = &block.tail {
                self.visit_expr(t);
            }
        }
        fn visit_expr(&mut self, expr: &'ast Expr) {
            match &expr.kind {
                ExprKind::Ident(s) => {
                    self.0.insert(s.clone());
                }
                ExprKind::Field { target, field } => {
                    if let ExprKind::Ident(base) = &target.kind {
                        self.0.insert(format!("{}.{}", base, field));
                    }
                }
                ExprKind::Call { args, .. } => {
                    args.iter().for_each(|a| self.visit_expr(&a.value));
                }
                ExprKind::Lambda { .. }
                | ExprKind::Match { .. }
                | ExprKind::QuoteExpr(_)
                | ExprKind::QuoteItems(_)
                | ExprKind::QuoteMatchArms(_) => {}
                _ => walk_expr(self, expr),
            }
        }
    }
    FloatRefCollector(out).visit_expr(expr);
}

pub(super) fn expr_contains_quantifier(expr: &Expr) -> bool {
    struct QuantifierFinder(bool);
    impl<'ast> AstVisitor<'ast> for QuantifierFinder {
        fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
        fn visit_stmt(&mut self, stmt: &'ast Stmt) {
            if !self.0
                && let Stmt::Let { value, .. }
                | Stmt::Return { value: Some(value), .. }
                | Stmt::Expr { expr: value, .. } = stmt
            {
                self.visit_expr(value);
            }
        }
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if self.0 {
                return;
            }
            match &expr.kind {
                ExprKind::Quantifier { .. } => self.0 = true,
                ExprKind::Lambda { .. }
                | ExprKind::QuoteExpr(_)
                | ExprKind::QuoteItems(_)
                | ExprKind::QuoteMatchArms(_) => {}
                _ => walk_expr(self, expr),
            }
        }
    }
    let mut f = QuantifierFinder(false);
    f.visit_expr(expr);
    f.0
}

pub(super) fn apply_mutate_block_symbolic(
    var: &str,
    blk: &Block,
    sym_fields: &mut BTreeMap<String, String>,
    real_vars: &BTreeSet<String>,
    mutated_any: &mut bool,
) {
    for stmt in &blk.stmts {
        match stmt {
            Stmt::Assign {
                target, op, value, ..
            } => {
                if let ExprKind::Field { target: obj, field } = &target.kind {
                    if matches!(&obj.kind, ExprKind::Ident(s) if s == var) {
                        let mut subst = BTreeMap::new();
                        for (k, v) in sym_fields.iter() {
                            subst.insert(format!("{}.{}", var, k), v.clone());
                            subst.insert(k.clone(), v.clone());
                        }
                        if let Ok(rhs) = crate::smt::encode_expr_with_reals(value, &subst, real_vars) {
                            let cur = sym_fields
                                .get(field)
                                .cloned()
                                .unwrap_or_else(|| crate::smt::smt_ident(&format!("{}.{}", var, field)));
                            let is_real_field = real_vars.contains(&format!("{}.{}", var, field))
                                || real_vars.contains(&crate::smt::smt_ident(&format!("{}.{}", var, field)));
                            let updated = match op {
                                AssignOp::Set => rhs,
                                AssignOp::AddSet => format!("(+ {} {})", cur, rhs),
                                AssignOp::SubSet => format!("(- {} {})", cur, rhs),
                                AssignOp::MulSet => format!("(* {} {})", cur, rhs),
                                AssignOp::DivSet => {
                                    if is_real_field {
                                        format!("(/ {} {})", cur, rhs)
                                    } else {
                                        crate::smt::encode_smt_tdiv(&cur, &rhs)
                                    }
                                }
                                AssignOp::BitAndSet
                                | AssignOp::BitOrSet
                                | AssignOp::BitXorSet
                                | AssignOp::ShlSet
                                | AssignOp::ShrSet => cur,
                            };
                            sym_fields.insert(field.clone(), updated);
                            *mutated_any = true;
                        }
                    }
                }
            }
            Stmt::Expr { expr, .. } => {
                apply_mutate_expr_symbolic(var, expr, sym_fields, real_vars, mutated_any);
            }
            _ => {}
        }
    }
    if let Some(tail) = &blk.tail {
        apply_mutate_expr_symbolic(var, tail, sym_fields, real_vars, mutated_any);
    }
}

pub(super) fn apply_mutate_expr_symbolic(
    var: &str,
    expr: &Expr,
    sym_fields: &mut BTreeMap<String, String>,
    real_vars: &BTreeSet<String>,
    mutated_any: &mut bool,
) {
    match &expr.kind {
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            let mut subst = BTreeMap::new();
            for (k, v) in sym_fields.iter() {
                subst.insert(format!("{}.{}", var, k), v.clone());
                subst.insert(k.clone(), v.clone());
            }
            let Ok(cond_smt) = crate::smt::encode_expr_with_reals(cond, &subst, real_vars) else {
                return;
            };
            let mut then_fields = sym_fields.clone();
            let mut else_fields = sym_fields.clone();
            let mut m1 = false;
            let mut m2 = false;
            apply_mutate_block_symbolic(var, then_block, &mut then_fields, real_vars, &mut m1);
            if let Some(eb) = else_branch {
                apply_mutate_expr_symbolic(var, eb, &mut else_fields, real_vars, &mut m2);
            }
            if m1 || m2 {
                *mutated_any = true;
                let keys: Vec<String> = sym_fields.keys().cloned().collect();
                for k in keys {
                    let t = &then_fields[&k];
                    let e = &else_fields[&k];
                    if t != e {
                        sym_fields.insert(k, format!("(ite {} {} {})", cond_smt, t, e));
                    }
                }
            }
        }
        ExprKind::Block(b) => {
            apply_mutate_block_symbolic(var, b, sym_fields, real_vars, mutated_any)
        }
        _ => {}
    }
}

fn const_expr_scalar_kind(
    expr: &Expr,
    consts: &BTreeMap<String, (ConstDecl, Option<i64>, Option<f64>)>,
    layout: &LayoutEngine,
) -> Option<ScalarKind> {
    match &expr.kind {
        ExprKind::Int(_) => Some(ScalarKind::I64),
        ExprKind::Ident(s) => {
            let (cdecl, _, _) = consts.get(s)?;
            let pw = if layout.pointer_width == 32 { 32 } else { 64 };
            if let TypeExpr::Named { name, .. } = layout.resolve_alias(&cdecl.ty) {
                ScalarKind::from_name_for_ptr_width(&name, pw).filter(|sk| sk.is_int())
            } else {
                None
            }
        }
        ExprKind::Cast { ty, .. } => {
            let pw = if layout.pointer_width == 32 { 32 } else { 64 };
            if let TypeExpr::Named { name, .. } = layout.resolve_alias(ty) {
                ScalarKind::from_name_for_ptr_width(&name, pw).filter(|sk| sk.is_int())
            } else {
                None
            }
        }
        ExprKind::Unary {
            op: UnOp::Neg | UnOp::BitNot,
            expr: inner,
        } => const_expr_scalar_kind(inner, consts, layout),
        ExprKind::Binary { op, left, right } => match op {
            BinOp::Shl | BinOp::Shr => const_expr_scalar_kind(left, consts, layout),
            BinOp::Add
            | BinOp::Sub
            | BinOp::Mul
            | BinOp::Div
            | BinOp::Mod
            | BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::BitXor => {
                let lk = const_expr_scalar_kind(left, consts, layout);
                let rk = const_expr_scalar_kind(right, consts, layout);
                match (lk, rk) {
                    (Some(a), Some(b)) if a == b => Some(a),
                    (Some(a), Some(ScalarKind::I64)) if matches!(right.kind, ExprKind::Int(_)) => {
                        Some(a)
                    }
                    (Some(ScalarKind::I64), Some(b)) if matches!(left.kind, ExprKind::Int(_)) => {
                        Some(b)
                    }
                    _ => None,
                }
            }
            _ => None,
        },
        _ => None,
    }
}

fn truncate_const_i64(v: i64, sk: ScalarKind) -> Option<i64> {
    match sk {
        ScalarKind::I8 => Some((v as i8) as i64),
        ScalarKind::I16 => Some((v as i16) as i64),
        ScalarKind::I32 => Some((v as i32) as i64),
        ScalarKind::I64 => Some(v),
        ScalarKind::U8 => Some((v as u8) as i64),
        ScalarKind::U16 => Some((v as u16) as i64),
        ScalarKind::U32 => Some((v as u32) as i64),
        // `Option<i64>` cannot represent `UInt64` values `> i64::MAX` without sign corruption.
        ScalarKind::U64 => {
            if v >= 0 {
                Some(v)
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(super) fn eval_const_int(
    expr: &Expr,
    consts: &BTreeMap<String, (ConstDecl, Option<i64>, Option<f64>)>,
    layout: &LayoutEngine,
) -> Option<i64> {
    if let Some(v) = super::comptime_type::eval_const_comptime_type_int(expr, layout) {
        return Some(v);
    }
    match &expr.kind {
        ExprKind::Int(n) => Some(*n),
        ExprKind::Ident(s) => consts.get(s).and_then(|(_, iv, _)| *iv),
        ExprKind::Block(blk) if blk.stmts.is_empty() => blk
            .tail
            .as_deref()
            .and_then(|t| eval_const_int(t, consts, layout)),
        ExprKind::Wrapping(blk) if blk.stmts.is_empty() => {
            let tail = blk.tail.as_deref()?;
            // DEF-180: Support `wrapping { (0xFFF8000000000000u64).as(Int) }` bit-reinterpretation
            // where the inner `u64` literal exceeds `i64::MAX`.
            let pw = if layout.pointer_width == 32 { 32 } else { 64 };
            if let ExprKind::Cast { expr: inner, ty, .. } = &tail.kind
                && let TypeExpr::Named { name, .. } = layout.resolve_alias(ty)
                && let Some(dst_sk) = ScalarKind::from_name_for_ptr_width(&name, pw)
                && dst_sk.is_int()
                && let ExprKind::Cast {
                    expr: lit,
                    ty: src_ty,
                    ..
                } = &inner.kind
                && let ExprKind::Int(raw_bits) = lit.kind
                && let TypeExpr::Named { name: src_name, .. } = layout.resolve_alias(src_ty)
                && matches!(
                    ScalarKind::from_name_for_ptr_width(&src_name, pw),
                    Some(ScalarKind::U64)
                )
            {
                return truncate_const_i64(raw_bits, dst_sk);
            }
            eval_const_int(tail, consts, layout)
        }
        ExprKind::Cast { expr: inner, ty, mode } => {
            let pw = if layout.pointer_width == 32 { 32 } else { 64 };
            // DEF-180 + D-76: Support `(0xFFF8000000000000u64).wrapping_as(Int)` bit-reinterpretation.
            if *mode == taut_syntax::CastMode::Wrapping
                && let TypeExpr::Named { name, .. } = layout.resolve_alias(ty)
                && let Some(dst_sk) = ScalarKind::from_name_for_ptr_width(&name, pw)
                && dst_sk.is_int()
                && let ExprKind::Cast {
                    expr: lit,
                    ty: src_ty,
                    ..
                } = &inner.kind
                && let ExprKind::Int(raw_bits) = lit.kind
                && let TypeExpr::Named { name: src_name, .. } = layout.resolve_alias(src_ty)
                && matches!(
                    ScalarKind::from_name_for_ptr_width(&src_name, pw),
                    Some(ScalarKind::U64)
                )
            {
                return truncate_const_i64(raw_bits, dst_sk);
            }
            let v = eval_const_int(inner, consts, layout)?;
            if let TypeExpr::Named { name, .. } = layout.resolve_alias(ty) {
                if let Some(sk) = ScalarKind::from_name_for_ptr_width(&name, pw)
                    && sk.is_int()
                {
                    return truncate_const_i64(v, sk);
                }
            }
            Some(v)
        }
        ExprKind::Unary { op, expr: inner } => {
            let v = eval_const_int(inner, consts, layout)?;
            match op {
                UnOp::Neg => Some(v.wrapping_neg()),
                UnOp::BitNot => {
                    let sk = const_expr_scalar_kind(inner, consts, layout)?;
                    match sk {
                        ScalarKind::U8 => Some(((!v) as u8) as i64),
                        ScalarKind::U16 => Some(((!v) as u16) as i64),
                        ScalarKind::U32 => Some(((!v) as u32) as i64),
                        ScalarKind::U64 => i64::try_from(!(v as u64)).ok(),
                        ScalarKind::I8 => Some(((!v) as i8) as i64),
                        ScalarKind::I16 => Some(((!v) as i16) as i64),
                        ScalarKind::I32 => Some(((!v) as i32) as i64),
                        ScalarKind::I64 => Some(!v),
                        _ => None,
                    }
                }
                UnOp::Not => None,
            }
        }
        ExprKind::Binary { op, left, right } => {
            let l = eval_const_int(left, consts, layout)?;
            let r = eval_const_int(right, consts, layout)?;
            match op {
                BinOp::Add => Some(l.wrapping_add(r)),
                BinOp::Sub => Some(l.wrapping_sub(r)),
                BinOp::Mul => Some(l.wrapping_mul(r)),
                BinOp::Div if r != 0 => Some(l.wrapping_div(r)),
                BinOp::Mod if r != 0 => Some(l.wrapping_rem(r)),
                BinOp::BitAnd => Some(l & r),
                BinOp::BitOr => Some(l | r),
                BinOp::BitXor => Some(l ^ r),
                BinOp::Shl => {
                    let sk = const_expr_scalar_kind(left, consts, layout)?;
                    let bits = (sk.byte_size() * 8) as i64;
                    if !(0..bits).contains(&r) {
                        return None;
                    }
                    truncate_const_i64(l.wrapping_shl(r as u32), sk)
                }
                BinOp::Shr => {
                    let sk = const_expr_scalar_kind(left, consts, layout)?;
                    let bits = (sk.byte_size() * 8) as i64;
                    if !(0..bits).contains(&r) {
                        return None;
                    }
                    if sk.is_unsigned() {
                        let mask = if bits == 64 {
                            u64::MAX
                        } else {
                            (1u64 << (bits as u32)) - 1
                        };
                        let res = ((l as u64) & mask).wrapping_shr(r as u32);
                        i64::try_from(res).ok()
                    } else {
                        truncate_const_i64(truncate_const_i64(l, sk)?.wrapping_shr(r as u32), sk)
                    }
                }
                _ => None,
            }
        }
        ExprKind::Call { callee, args } => match &callee.kind {
            ExprKind::GenericInst { expr: inner, type_args } => {
                if let ExprKind::Ident(fn_name) = &inner.kind {
                    if args.is_empty() {
                        if let Some(ta) = type_args.first() {
                            if fn_name == "size_of" {
                                return Some(layout.size_and_align(ta).0 as i64);
                            }
                            if fn_name == "align_of" {
                                return Some(layout.size_and_align(ta).1 as i64);
                            }
                            if fn_name == "offset_of" && type_args.len() == 2 {
                                let tname = ta.display_name();
                                let fname = type_args[1].display_name();
                                return layout.offset_of(&tname, &fname).map(|o| o as i64);
                            }
                        }
                    } else if fn_name == "offset_of" && type_args.len() == 1 && args.len() == 1 {
                        if let ExprKind::Str(fname) = &args[0].value.kind {
                            let tname = type_args[0].display_name();
                            return layout.offset_of(&tname, fname).map(|o| o as i64);
                        }
                    }
                }
                None
            }
            ExprKind::Ident(fn_name) if fn_name == "offset_of" && args.len() == 2 => {
                if let (ExprKind::Ident(tname), ExprKind::Str(fname)) =
                    (&args[0].value.kind, &args[1].value.kind)
                {
                    return layout.offset_of(tname, fname).map(|o| o as i64);
                }
                None
            }
            ExprKind::Field { target, field }
                if (field == "from" || field == "new") && args.len() == 1 =>
            {
                let _ = target;
                eval_const_int(&args[0].value, consts, layout)
            }
            ExprKind::Field { target, field } if field == "raw" && args.is_empty() => {
                eval_const_int(target, consts, layout)
            }
            ExprKind::Field { target, field } if field == "offset_of" && args.len() == 1 => {
                if let ExprKind::Field { target: operand, field: tf } = &target.kind
                    && tf == "type"
                    && let Some(ty) = taut_syntax::comptime::expr_as_type_expr(operand)
                    && let ExprKind::Ident(fname) | ExprKind::Str(fname) = &args[0].value.kind
                {
                    return layout.offset_of(&ty.display_name(), fname).map(|o| o as i64);
                }
                None
            }
            _ => None,
        },
        ExprKind::Field { target, field }
            if matches!(field.as_str(), "size" | "size_bytes" | "align" | "align_bytes") =>
        {
            if let ExprKind::Field { target: operand, field: tf } = &target.kind
                && tf == "type"
                && let Some(ty) = taut_syntax::comptime::expr_as_type_expr(operand)
            {
                let (sz, al) = layout.size_and_align(&ty);
                return Some(if field.starts_with("size") { sz as i64 } else { al as i64 });
            }
            None
        }
        _ => None,
    }
}

pub(super) fn eval_const_float(
    expr: &Expr,
    consts: &BTreeMap<String, (ConstDecl, Option<i64>, Option<f64>)>,
) -> Option<f64> {
    let no_shadow = BTreeSet::new();
    eval_const_float_for_scalar(expr, consts, &no_shadow, Some(ScalarKind::F64))
}

pub(super) fn eval_const_float_for_scalar(
    expr: &Expr,
    consts: &BTreeMap<String, (ConstDecl, Option<i64>, Option<f64>)>,
    shadowed_consts: &BTreeSet<String>,
    scalar: Option<ScalarKind>,
) -> Option<f64> {
    match scalar {
        Some(ScalarKind::F64) | None => match &expr.kind {
            ExprKind::Float(f) => Some(*f),
            ExprKind::Ident(s) => {
                if shadowed_consts.contains(s) {
                    None
                } else {
                    consts.get(s).and_then(|(_, _, fv)| *fv)
                }
            }
            ExprKind::Unary { op: UnOp::Neg, expr: inner } => {
                eval_const_float_for_scalar(inner, consts, shadowed_consts, Some(ScalarKind::F64))
                    .map(|v| -v)
            }
            ExprKind::Binary { op, left, right } => {
                let l = eval_const_float_for_scalar(
                    left,
                    consts,
                    shadowed_consts,
                    Some(ScalarKind::F64),
                )?;
                let r = eval_const_float_for_scalar(
                    right,
                    consts,
                    shadowed_consts,
                    Some(ScalarKind::F64),
                )?;
                match op {
                    BinOp::Add => Some(l + r),
                    BinOp::Sub => Some(l - r),
                    BinOp::Mul => Some(l * r),
                    BinOp::Div => Some(l / r),
                    _ => None,
                }
            }
            _ => None,
        },
        Some(ScalarKind::F32) => match &expr.kind {
            ExprKind::Float(f) => Some((*f as f32) as f64),
            ExprKind::Ident(s) => {
                if shadowed_consts.contains(s) {
                    None
                } else {
                    consts
                        .get(s)
                        .and_then(|(_, _, fv)| fv.map(|v| (v as f32) as f64))
                }
            }
            ExprKind::Unary { op: UnOp::Neg, expr: inner } => {
                eval_const_float_for_scalar(inner, consts, shadowed_consts, Some(ScalarKind::F32))
                    .map(|v| (-(v as f32)) as f64)
            }
            ExprKind::Binary { op, left, right } => {
                let l = eval_const_float_for_scalar(
                    left,
                    consts,
                    shadowed_consts,
                    Some(ScalarKind::F32),
                )? as f32;
                let r = eval_const_float_for_scalar(
                    right,
                    consts,
                    shadowed_consts,
                    Some(ScalarKind::F32),
                )? as f32;
                let res = match op {
                    BinOp::Add => l + r,
                    BinOp::Sub => l - r,
                    BinOp::Mul => l * r,
                    BinOp::Div => l / r,
                    _ => return None,
                };
                Some(res as f64)
            }
            _ => None,
        },
        // `Float16` / `BFloat16`: never fabricate an `f64` constant result!
        _ => None,
    }
}

pub(super) fn eval_float_term(expr: &Expr, self_val: f64) -> Option<f64> {
    match &expr.kind {
        ExprKind::Float(f) => Some(*f),
        ExprKind::Int(n) => Some(*n as f64),
        ExprKind::Ident(s) if s == "self" => Some(self_val),
        ExprKind::Unary { op: UnOp::Neg, expr: inner } => eval_float_term(inner, self_val).map(|v| -v),
        ExprKind::Binary { op, left, right } => {
            let l = eval_float_term(left, self_val)?;
            let r = eval_float_term(right, self_val)?;
            match op {
                BinOp::Add => Some(l + r),
                BinOp::Sub => Some(l - r),
                BinOp::Mul => Some(l * r),
                BinOp::Div => Some(l / r),
                _ => None,
            }
        }
        _ => None,
    }
}

pub(super) fn check_float_refinement_l0(pred: &Expr, self_val: f64) -> Option<bool> {
    match &pred.kind {
        ExprKind::Binary { op, left, right } => match op {
            BinOp::And => Some(
                check_float_refinement_l0(left, self_val)?
                    && check_float_refinement_l0(right, self_val)?,
            ),
            BinOp::Or => Some(
                check_float_refinement_l0(left, self_val)?
                    || check_float_refinement_l0(right, self_val)?,
            ),
            BinOp::Lt => Some(eval_float_term(left, self_val)? < eval_float_term(right, self_val)?),
            BinOp::Le => Some(eval_float_term(left, self_val)? <= eval_float_term(right, self_val)?),
            BinOp::Gt => Some(eval_float_term(left, self_val)? > eval_float_term(right, self_val)?),
            BinOp::Ge => Some(eval_float_term(left, self_val)? >= eval_float_term(right, self_val)?),
            BinOp::Eq => Some(eval_float_term(left, self_val)? == eval_float_term(right, self_val)?),
            BinOp::Ne => Some(eval_float_term(left, self_val)? != eval_float_term(right, self_val)?),
            _ => None,
        },
        ExprKind::Unary { op: UnOp::Not, expr: inner } => {
            check_float_refinement_l0(inner, self_val).map(|b| !b)
        }
        ExprKind::Call { callee, args }
            if matches!(&callee.kind, ExprKind::Ident(f) if f == "is_finite") && args.len() == 1 =>
        {
            Some(eval_float_term(&args[0].value, self_val)?.is_finite())
        }
        ExprKind::Call { callee, args }
            if matches!(&callee.kind, ExprKind::Ident(f) if f == "float_is_nan" || f == "is_nan")
                && args.len() == 1 =>
        {
            Some(eval_float_term(&args[0].value, self_val)?.is_nan())
        }
        ExprKind::Call { callee, args } if args.is_empty() => {
            if let ExprKind::Field { target, field } = &callee.kind {
                let v = eval_float_term(target, self_val)?;
                match field.as_str() {
                    "is_finite" => Some(v.is_finite()),
                    "is_nan" => Some(v.is_nan()),
                    "is_infinite" => Some(v.is_infinite()),
                    _ => None,
                }
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Strictly sound float interval predicate check for `self in [lo, hi]` (with finite `lo <= hi`).
/// Unlike naive endpoint evaluation (which is unsound for non-convex predicates like `self != 0.0`
/// on `[-1.0, 1.0]`), this only returns `Some(true)` when EVERY `x in [lo, hi]` satisfies `pred`.
pub(super) fn check_float_interval_l0(pred: &Expr, lo: f64, hi: f64) -> Option<bool> {
    if !lo.is_finite() || !hi.is_finite() || lo > hi {
        return None;
    }
    fn const_float(e: &Expr) -> Option<f64> {
        match &e.kind {
            ExprKind::Float(x) if x.is_finite() => Some(*x),
            ExprKind::Int(n) => Some(*n as f64),
            ExprKind::Unary { op: UnOp::Neg, expr } => const_float(expr).map(|v| -v),
            _ => None,
        }
    }
    let is_self = |e: &Expr| matches!(&e.kind, ExprKind::Ident(s) if s == "self");
    match &pred.kind {
        ExprKind::Binary { op: BinOp::And, left, right } => Some(
            check_float_interval_l0(left, lo, hi)? && check_float_interval_l0(right, lo, hi)?,
        ),
        ExprKind::Binary { op: BinOp::Or, left, right } => {
            if check_float_interval_l0(left, lo, hi) == Some(true)
                || check_float_interval_l0(right, lo, hi) == Some(true)
            {
                Some(true)
            } else {
                None
            }
        }
        ExprKind::Binary { op, left, right } => {
            let (norm_op, c) = if is_self(left) {
                (*op, const_float(right)?)
            } else if is_self(right) {
                let flipped = match op {
                    BinOp::Lt => BinOp::Gt,
                    BinOp::Le => BinOp::Ge,
                    BinOp::Gt => BinOp::Lt,
                    BinOp::Ge => BinOp::Le,
                    BinOp::Eq => BinOp::Eq,
                    BinOp::Ne => BinOp::Ne,
                    _ => return None,
                };
                (flipped, const_float(left)?)
            } else {
                return None;
            };
            match norm_op {
                BinOp::Ge => Some(lo >= c),
                BinOp::Gt => Some(lo > c),
                BinOp::Le => Some(hi <= c),
                BinOp::Lt => Some(hi < c),
                BinOp::Eq => Some(lo == c && hi == c),
                BinOp::Ne => Some(hi < c || lo > c),
                _ => None,
            }
        }
        ExprKind::Call { callee, args }
            if matches!(&callee.kind, ExprKind::Ident(f) if f == "is_finite")
                && args.len() == 1
                && is_self(&args[0].value) =>
        {
            Some(true)
        }
        _ => None,
    }
}

/// Seeds static L0 & SMT length facts for `let name = b"..."` (`D-55` zero-alloc `Span[UInt8]`).
pub(super) fn bind_bytestr_let_facts(
    name: &str,
    value: &Expr,
    env: &mut L0Env,
    smt_int_vars: &mut BTreeSet<String>,
    smt_premises: &mut Vec<(Expr, BTreeMap<String, String>)>,
) {
    let ExprKind::ByteStr(bytes) = &value.kind else {
        return;
    };
    let blen = bytes.len() as i64;
    let (bmin, bmax) = if bytes.is_empty() {
        (0i128, 255i128)
    } else {
        let lo = bytes.iter().copied().min().unwrap_or(0) as i128;
        let hi = bytes.iter().copied().max().unwrap_or(255) as i128;
        (lo, hi)
    };
    env.elem_ints.insert(
        name.to_string(),
        AbsInt::top().refine_interval(Interval {
            min: bmin,
            max: bmax,
        }),
    );
    if bytes.len() <= 64 {
        env.bytestr_lits.insert(name.to_string(), bytes.clone());
    }
    for key in [format!("{}.len", name), format!("__len__{}", name)] {
        env.set_int(key.clone(), AbsInt::exact(blen as i128));
        smt_int_vars.insert(key.clone());
        smt_premises.push((
            Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Eq,
                    left: Box::new(Expr {
                        kind: ExprKind::Ident(key),
                        span: value.span,
                        id: Default::default(),
                    }),
                    right: Box::new(Expr {
                        kind: ExprKind::Int(blen),
                        span: value.span,
                        id: Default::default(),
                    }),
                },
                span: value.span,
                id: Default::default(),
            },
            BTreeMap::new(),
        ));
    }
}

