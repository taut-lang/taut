use super::*;

pub(super) fn paths_overlap(a: &str, b: &str) -> bool {
    crate::l0::key_matches_var(a, b) || crate::l0::key_matches_var(b, a)
}

pub(super) fn rename_ident_in_premises(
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
        ExprKind::Field { target, field } => {
            if let ExprKind::Ident(base) = &target.kind {
                if format!("{}.{}", base, field) == old_name {
                    expr.kind = ExprKind::Ident(new_name.to_string());
                    return true;
                }
            }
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
            if let ExprKind::Ident(fname) = &callee.kind {
                if fname == "len" && args.len() == 1 {
                    if let Some(lpath) = expr_simple_path(&args[0].value) {
                        if format!("__len__{}", lpath.replace('.', "__")) == old_name {
                            expr.kind = ExprKind::Ident(new_name.to_string());
                            return true;
                        }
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
                } else if let Some(helper) = match field.as_str() {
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
                } else if !rename_ident_in_expr_checked(callee, old_name, new_name) {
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

pub(super) fn rewrite_old_to_prev_in_block(blk: &mut Block, old_map: &BTreeMap<String, String>) {
    for stmt in &mut blk.stmts {
        match stmt {
            Stmt::Let { value, .. } | Stmt::LetTuple { value, .. } => {
                rewrite_old_to_prev_in_expr(value, old_map);
            }
            Stmt::Assign { target, value, .. } => {
                rewrite_old_to_prev_in_expr(target, old_map);
                rewrite_old_to_prev_in_expr(value, old_map);
            }
            Stmt::Return { value: Some(e), .. }
            | Stmt::Assert { cond: e, .. }
            | Stmt::Expr { expr: e, .. } => rewrite_old_to_prev_in_expr(e, old_map),
            _ => {}
        }
    }
    if let Some(t) = &mut blk.tail {
        rewrite_old_to_prev_in_expr(t, old_map);
    }
}

pub(super) fn rewrite_old_to_prev_in_expr(expr: &mut Expr, old_map: &BTreeMap<String, String>) {
    match &mut expr.kind {
        ExprKind::Old(inner) => {
            if let Some(p) = expr_simple_path(inner) {
                if let Some(prev) = old_map.get(&p) {
                    expr.kind = ExprKind::Ident(prev.clone());
                }
            }
        }
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index {
            target: left,
            index: right,
        }
        | ExprKind::Range {
            start: left,
            end: right,
        } => {
            rewrite_old_to_prev_in_expr(left, old_map);
            rewrite_old_to_prev_in_expr(right, old_map);
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::Try(inner)
        | ExprKind::Await(inner)
        | ExprKind::Field { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::ArrayRepeat { value: inner, .. }
        | ExprKind::GenericInst { expr: inner, .. } => {
            rewrite_old_to_prev_in_expr(inner, old_map);
        }
        ExprKind::Call { callee, args } => {
            rewrite_old_to_prev_in_expr(callee, old_map);
            for a in args {
                rewrite_old_to_prev_in_expr(&mut a.value, old_map);
            }
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => {
            for e in es {
                rewrite_old_to_prev_in_expr(e, old_map);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, e) in fields {
                rewrite_old_to_prev_in_expr(e, old_map);
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            rewrite_old_to_prev_in_expr(cond, old_map);
            rewrite_old_to_prev_in_block(then_block, old_map);
            if let Some(eb) = else_branch {
                rewrite_old_to_prev_in_expr(eb, old_map);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            rewrite_old_to_prev_in_expr(scrutinee, old_map);
            for a in arms {
                if let Some(g) = &mut a.guard {
                    rewrite_old_to_prev_in_expr(g, old_map);
                }
                rewrite_old_to_prev_in_expr(&mut a.body, old_map);
            }
        }
        ExprKind::Block(b) => rewrite_old_to_prev_in_block(b, old_map),
        ExprKind::Quantifier { lo, hi, body, .. } => {
            rewrite_old_to_prev_in_expr(lo, old_map);
            rewrite_old_to_prev_in_expr(hi, old_map);
            rewrite_old_to_prev_in_expr(body, old_map);
        }
        _ => {}
    }
}

pub(super) fn block_contains_old(blk: &Block) -> bool {
    blk.stmts.iter().any(|s| match s {
        Stmt::Let { value, .. } | Stmt::LetTuple { value, .. } => expr_contains_old(value),
        Stmt::Assign { target, value, .. } => {
            expr_contains_old(target) || expr_contains_old(value)
        }
        Stmt::Return { value: Some(e), .. }
        | Stmt::Assert { cond: e, .. }
        | Stmt::Expr { expr: e, .. } => expr_contains_old(e),
        Stmt::While { cond, body, .. } => expr_contains_old(cond) || block_contains_old(body),
        Stmt::For { iter, body, .. } => expr_contains_old(iter) || block_contains_old(body),
        Stmt::Phase { body, .. }
        | Stmt::Defer { body, .. }
        | Stmt::Ghost { body, .. } => {
            block_contains_old(body)
        }
        _ => false,
    }) || blk.tail.as_deref().is_some_and(expr_contains_old)
}

pub(super) fn expr_contains_old(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Old(_) => true,
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index {
            target: left,
            index: right,
        }
        | ExprKind::Range {
            start: left,
            end: right,
        } => expr_contains_old(left) || expr_contains_old(right),
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::Try(inner)
        | ExprKind::Await(inner)
        | ExprKind::Field { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::ArrayRepeat { value: inner, .. }
        | ExprKind::GenericInst { expr: inner, .. } => expr_contains_old(inner),
        ExprKind::Call { callee, args } => {
            expr_contains_old(callee) || args.iter().any(|a| expr_contains_old(&a.value))
        }
        ExprKind::Tuple(es) | ExprKind::List(es) | ExprKind::MacroCall { args: es, .. } => {
            es.iter().any(expr_contains_old)
        }
        ExprKind::RecordLit { fields, .. } => fields.iter().any(|(_, e)| expr_contains_old(e)),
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
            expr_contains_old(cond)
                || block_contains_old(then_block)
                || else_branch.as_deref().is_some_and(expr_contains_old)
        }
        ExprKind::Match { scrutinee, arms } => {
            expr_contains_old(scrutinee)
                || arms.iter().any(|a| {
                    a.guard.as_ref().is_some_and(expr_contains_old)
                        || expr_contains_old(&a.body)
                })
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => block_contains_old(b),
        ExprKind::ComptimeFor { iter, body, .. } => {
            expr_contains_old(iter) || block_contains_old(body)
        }
        ExprKind::Quantifier { lo, hi, body, .. } => {
            expr_contains_old(lo) || expr_contains_old(hi) || expr_contains_old(body)
        }
        ExprKind::Lambda { body, .. } => expr_contains_old(body),
        _ => false,
    }
}

pub(super) fn block_contains_break(blk: &Block) -> bool {
    for s in &blk.stmts {
        match s {
            Stmt::Break { .. } => return true,
            Stmt::Expr { expr, .. } => {
                if expr_contains_break(expr) {
                    return true;
                }
            }
            _ => {}
        }
    }
    blk.tail.as_deref().is_some_and(expr_contains_break)
}

pub(super) fn expr_contains_break(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::If { then_block, else_branch, .. } => {
            block_contains_break(then_block)
                || else_branch.as_deref().is_some_and(expr_contains_break)
        }
        ExprKind::Match { arms, .. } => arms.iter().any(|a| expr_contains_break(&a.body)),
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => block_contains_break(b),
        _ => false,
    }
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

pub(super) fn block_always_diverges(blk: &Block) -> bool {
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

pub(super) fn expr_always_diverges(expr: &Expr) -> bool {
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
        _ => false,
    }
}

pub(super) fn expr_mentions_ident(expr: &Expr, ident: &str) -> bool {
    let prefix = format!("{}.", ident);
    match &expr.kind {
        ExprKind::Ident(s) => s == ident || s.starts_with(&prefix),
        ExprKind::Field { target, .. } => expr_mentions_ident(target, ident),
        ExprKind::Index { target, index } => {
            let arr_match = matches!(&target.kind, ExprKind::Ident(s) if format!("__arr__{}", s) == ident || s == ident);
            arr_match || expr_mentions_ident(target, ident) || expr_mentions_ident(index, ident)
        }
        ExprKind::Quantifier { var, lo, hi, body, .. } => {
            expr_mentions_ident(lo, ident)
                || expr_mentions_ident(hi, ident)
                || (var != ident && expr_mentions_ident(body, ident))
        }
        ExprKind::Binary { left, right, .. } => {
            expr_mentions_ident(left, ident) || expr_mentions_ident(right, ident)
        }
        ExprKind::Unary { expr: inner, .. } | ExprKind::Cast { expr: inner, .. } => {
            expr_mentions_ident(inner, ident)
        }
        ExprKind::TupleIndex { target, .. } => expr_mentions_ident(target, ident),
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            expr_mentions_ident(cond, ident)
                || then_block
                    .tail
                    .as_deref()
                    .is_some_and(|t| expr_mentions_ident(t, ident))
                || else_branch
                    .as_deref()
                    .is_some_and(|e| expr_mentions_ident(e, ident))
        }
        ExprKind::Block(b) => b
            .tail
            .as_deref()
            .is_some_and(|t| expr_mentions_ident(t, ident)),
        ExprKind::Call { callee, args } => {
            expr_mentions_ident(callee, ident)
                || args.iter().any(|a| expr_mentions_ident(&a.value, ident))
        }
        _ => false,
    }
}

pub(super) fn expr_mentions_call_ret_sym(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Ident(s) => s.starts_with("__call_ret_"),
        ExprKind::Field { target, .. } | ExprKind::TupleIndex { target, .. } => {
            expr_mentions_call_ret_sym(target)
        }
        ExprKind::Index { target, index } => {
            expr_mentions_call_ret_sym(target) || expr_mentions_call_ret_sym(index)
        }
        ExprKind::Binary { left, right, .. } => {
            expr_mentions_call_ret_sym(left) || expr_mentions_call_ret_sym(right)
        }
        ExprKind::Unary { expr: inner, .. } | ExprKind::Cast { expr: inner, .. } => {
            expr_mentions_call_ret_sym(inner)
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            expr_mentions_call_ret_sym(cond)
                || then_block
                    .tail
                    .as_deref()
                    .is_some_and(expr_mentions_call_ret_sym)
                || else_branch
                    .as_deref()
                    .is_some_and(expr_mentions_call_ret_sym)
        }
        ExprKind::Block(b) => b.tail.as_deref().is_some_and(expr_mentions_call_ret_sym),
        ExprKind::Call { callee, args } => {
            expr_mentions_call_ret_sym(callee)
                || args.iter().any(|a| expr_mentions_call_ret_sym(&a.value))
        }
        ExprKind::Quantifier { lo, hi, body, .. } => {
            expr_mentions_call_ret_sym(lo)
                || expr_mentions_call_ret_sym(hi)
                || expr_mentions_call_ret_sym(body)
        }
        _ => false,
    }
}

fn collect_idents_in_expr(e: &Expr, out: &mut BTreeSet<String>) {
    match &e.kind {
        ExprKind::Ident(s) => {
            out.insert(s.clone());
        }
        ExprKind::Field { target, .. }
        | ExprKind::TupleIndex { target, .. }
        | ExprKind::Unary { expr: target, .. }
        | ExprKind::Old(target)
        | ExprKind::Cast { expr: target, .. }
        | ExprKind::TryCast { expr: target, .. }
        | ExprKind::Try(target)
        | ExprKind::Await(target) => collect_idents_in_expr(target, out),
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index {
            target: left,
            index: right,
        }
        | ExprKind::Range {
            start: left,
            end: right,
        } => {
            collect_idents_in_expr(left, out);
            collect_idents_in_expr(right, out);
        }
        ExprKind::Call { callee, args } => {
            collect_idents_in_expr(callee, out);
            for a in args {
                collect_idents_in_expr(&a.value, out);
            }
        }
        ExprKind::GenericInst { expr: inner, .. } => collect_idents_in_expr(inner, out),
        ExprKind::Quantifier {
            var: qv,
            triggers: trs,
            lo: qlo,
            hi: qhi,
            body: qb,
            ..
        } => {
            out.insert(qv.clone());
            collect_idents_in_expr(qlo, out);
            collect_idents_in_expr(qhi, out);
            for t in trs {
                collect_idents_in_expr(t, out);
            }
            collect_idents_in_expr(qb, out);
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            collect_idents_in_expr(cond, out);
            collect_idents_in_block(then_block, out);
            if let Some(eb) = else_branch {
                collect_idents_in_expr(eb, out);
            }
        }
        ExprKind::Block(b) | ExprKind::Wrapping(b) | ExprKind::Unsafe(b) => {
            collect_idents_in_block(b, out);
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => {
            for item in es {
                collect_idents_in_expr(item, out);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, fv) in fields {
                collect_idents_in_expr(fv, out);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            collect_idents_in_expr(base, out);
            for (_, fv) in fields {
                collect_idents_in_expr(fv, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_idents_in_expr(scrutinee, out);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    collect_idents_in_expr(g, out);
                }
                collect_idents_in_expr(&arm.body, out);
            }
        }
        ExprKind::Lambda { params, body, .. } => {
            for p in params {
                out.insert(p.name.clone());
            }
            collect_idents_in_expr(body, out);
        }
        _ => {}
    }
}

fn collect_idents_in_stmt(st: &Stmt, out: &mut BTreeSet<String>) {
    match st {
        Stmt::Let { name, value, .. } => {
            out.insert(name.clone());
            collect_idents_in_expr(value, out);
        }
        Stmt::LetTuple { names, value, .. } => {
            for n in names {
                out.insert(n.clone());
            }
            collect_idents_in_expr(value, out);
        }
        Stmt::Assign { target, value, .. } => {
            collect_idents_in_expr(target, out);
            collect_idents_in_expr(value, out);
        }
        Stmt::Expr { expr, .. } => collect_idents_in_expr(expr, out),
        Stmt::Assert { cond, proof, .. } => {
            collect_idents_in_expr(cond, out);
            if let Some(p) = proof {
                collect_idents_in_block(p, out);
            }
        }
        Stmt::Return { value: Some(e), .. } => collect_idents_in_expr(e, out),
        Stmt::Break { value: Some(e), .. } => collect_idents_in_expr(e, out),
        Stmt::Phase { body, .. } | Stmt::Defer { body, .. } | Stmt::Ghost { body, .. } => {
            collect_idents_in_block(body, out);
        }
        Stmt::While {
            cond,
            invariants,
            decreases,
            body,
            ..
        } => {
            collect_idents_in_expr(cond, out);
            for inv in invariants {
                collect_idents_in_expr(inv, out);
            }
            if let Some(d) = decreases {
                collect_idents_in_expr(d, out);
            }
            collect_idents_in_block(body, out);
        }
        Stmt::For {
            binding,
            iter,
            step,
            invariants,
            decreases,
            body,
            ..
        } => {
            match binding {
                ForBinding::Ident(v) => {
                    out.insert(v.clone());
                }
                ForBinding::Tuple(vs) => {
                    for v in vs {
                        out.insert(v.clone());
                    }
                }
            }
            collect_idents_in_expr(iter, out);
            if let Some(s) = step {
                collect_idents_in_expr(s, out);
            }
            for inv in invariants {
                collect_idents_in_expr(inv, out);
            }
            if let Some(d) = decreases {
                collect_idents_in_expr(d, out);
            }
            collect_idents_in_block(body, out);
        }
        Stmt::Return { value: None, .. }
        | Stmt::Break { value: None, .. }
        | Stmt::Continue { .. } => {}
    }
}

fn collect_idents_in_block(b: &Block, out: &mut BTreeSet<String>) {
    for st in &b.stmts {
        collect_idents_in_stmt(st, out);
    }
    if let Some(t) = &b.tail {
        collect_idents_in_expr(t, out);
    }
}

fn fresh_alpha_binder(
    var: &str,
    rest_stmts: &[Stmt],
    rest_tail: Option<&Expr>,
    cur_map: &BTreeMap<String, Expr>,
) -> String {
    let mut avoid = BTreeSet::new();
    avoid.insert(var.to_string());
    for val in cur_map.values() {
        collect_idents_in_expr(val, &mut avoid);
    }
    for st in rest_stmts {
        collect_idents_in_stmt(st, &mut avoid);
    }
    if let Some(t) = rest_tail {
        collect_idents_in_expr(t, &mut avoid);
    }
    let mut k = 0usize;
    loop {
        let cand = format!("__alpha_{}_{}", var, k);
        if !avoid.contains(&cand) {
            return cand;
        }
        k += 1;
    }
}

fn bind_capture_avoiding(
    name: &str,
    span: Span,
    rest_stmts: &[Stmt],
    rest_tail: Option<&Expr>,
    cur_map: &mut BTreeMap<String, Expr>,
) -> String {
    cur_map.remove(name);
    if name == "_" {
        return name.to_string();
    }
    let mut repl_idents = BTreeSet::new();
    for val in cur_map.values() {
        collect_idents_in_expr(val, &mut repl_idents);
    }
    if repl_idents.contains(name) {
        let fresh = fresh_alpha_binder(name, rest_stmts, rest_tail, cur_map);
        cur_map.insert(
            name.to_string(),
            Expr {
                kind: ExprKind::Ident(fresh.clone()),
                span,
                id: Default::default(),
            },
        );
        fresh
    } else {
        name.to_string()
    }
}

fn substitute_block_idents(blk: &Block, map: &BTreeMap<String, Expr>) -> Block {
    let mut cur_map = map.clone();
    let mut out_stmts = Vec::with_capacity(blk.stmts.len());
    for (idx, st) in blk.stmts.iter().enumerate() {
        let rest_stmts = &blk.stmts[idx + 1..];
        let rest_tail = blk.tail.as_deref();
        let new_st = match st {
            Stmt::Let {
                name,
                ty,
                value,
                is_mut,
                span,
            } => {
                let new_val = substitute_expr_idents(value, &cur_map);
                let new_name =
                    bind_capture_avoiding(name, *span, rest_stmts, rest_tail, &mut cur_map);
                Stmt::Let {
                    name: new_name,
                    ty: ty.clone(),
                    value: new_val,
                    is_mut: *is_mut,
                    span: *span,
                }
            }
            Stmt::LetTuple {
                names,
                ty,
                value,
                is_mut,
                span,
            } => {
                let new_val = substitute_expr_idents(value, &cur_map);
                let new_names = names
                    .iter()
                    .map(|n| bind_capture_avoiding(n, *span, rest_stmts, rest_tail, &mut cur_map))
                    .collect();
                Stmt::LetTuple {
                    names: new_names,
                    ty: ty.clone(),
                    value: new_val,
                    is_mut: *is_mut,
                    span: *span,
                }
            }
            Stmt::Assign {
                id,
                target,
                op,
                value,
                span,
            } => Stmt::Assign {
                id: *id,
                target: substitute_expr_idents(target, &cur_map),
                op: *op,
                value: substitute_expr_idents(value, &cur_map),
                span: *span,
            },
            Stmt::Return { value, span } => Stmt::Return {
                value: value.as_ref().map(|e| substitute_expr_idents(e, &cur_map)),
                span: *span,
            },
            Stmt::Assert { cond, proof, span } => Stmt::Assert {
                cond: substitute_expr_idents(cond, &cur_map),
                proof: proof.as_ref().map(|p| substitute_block_idents(p, &cur_map)),
                span: *span,
            },
            Stmt::Phase { target, body, span } => Stmt::Phase {
                target: target.clone(),
                body: substitute_block_idents(body, &cur_map),
                span: *span,
            },
            Stmt::While {
                label,
                cond,
                invariants,
                decreases,
                body,
                span,
            } => Stmt::While {
                label: label.clone(),
                cond: substitute_expr_idents(cond, &cur_map),
                invariants: invariants
                    .iter()
                    .map(|inv| substitute_expr_idents(inv, &cur_map))
                    .collect(),
                decreases: decreases
                    .as_deref()
                    .map(|d| Box::new(substitute_expr_idents(d, &cur_map))),
                body: substitute_block_idents(body, &cur_map),
                span: *span,
            },
            Stmt::For {
                label,
                binding,
                iter,
                step,
                invariants,
                decreases,
                body,
                span,
            } => {
                let new_iter = substitute_expr_idents(iter, &cur_map);
                let new_step = step
                    .as_deref()
                    .map(|s| Box::new(substitute_expr_idents(s, &cur_map)));
                let mut loop_map = cur_map.clone();
                let new_binding = match binding {
                    ForBinding::Ident(v) => ForBinding::Ident(bind_capture_avoiding(
                        v,
                        *span,
                        &body.stmts,
                        body.tail.as_deref(),
                        &mut loop_map,
                    )),
                    ForBinding::Tuple(vs) => ForBinding::Tuple(
                        vs.iter()
                            .map(|v| {
                                bind_capture_avoiding(
                                    v,
                                    *span,
                                    &body.stmts,
                                    body.tail.as_deref(),
                                    &mut loop_map,
                                )
                            })
                            .collect(),
                    ),
                };
                Stmt::For {
                    label: label.clone(),
                    binding: new_binding,
                    iter: new_iter,
                    step: new_step,
                    invariants: invariants
                        .iter()
                        .map(|inv| substitute_expr_idents(inv, &loop_map))
                        .collect(),
                    decreases: decreases
                        .as_deref()
                        .map(|d| Box::new(substitute_expr_idents(d, &loop_map))),
                    body: substitute_block_idents(body, &loop_map),
                    span: *span,
                }
            }
            Stmt::Break { label, value, span } => Stmt::Break {
                label: label.clone(),
                value: value
                    .as_deref()
                    .map(|e| Box::new(substitute_expr_idents(e, &cur_map))),
                span: *span,
            },
            Stmt::Continue { label, span } => Stmt::Continue {
                label: label.clone(),
                span: *span,
            },
            Stmt::Defer { body, span } => Stmt::Defer {
                body: substitute_block_idents(body, &cur_map),
                span: *span,
            },
            Stmt::Ghost {
                body,
                proof_steps,
                span,
            } => Stmt::Ghost {
                body: substitute_block_idents(body, &cur_map),
                proof_steps: proof_steps.clone(),
                span: *span,
            },
            Stmt::Expr {
                expr,
                is_discard,
                span,
            } => Stmt::Expr {
                expr: substitute_expr_idents(expr, &cur_map),
                is_discard: *is_discard,
                span: *span,
            },
        };
        out_stmts.push(new_st);
    }
    Block {
        stmts: out_stmts,
        tail: blk
            .tail
            .as_ref()
            .map(|t| Box::new(substitute_expr_idents(t, &cur_map))),
        span: blk.span,
    }
}

pub(super) fn substitute_expr_idents(expr: &Expr, map: &BTreeMap<String, Expr>) -> Expr {
    let kind = match &expr.kind {
        ExprKind::Ident(s) => {
            if let Some(repl) = map.get(s) {
                return repl.clone();
            }
            expr.kind.clone()
        }
        ExprKind::Field { target, field } => ExprKind::Field {
            target: Box::new(substitute_expr_idents(target, map)),
            field: field.clone(),
        },
        ExprKind::Binary { op, left, right } => ExprKind::Binary {
            op: *op,
            left: Box::new(substitute_expr_idents(left, map)),
            right: Box::new(substitute_expr_idents(right, map)),
        },
        ExprKind::Unary { op, expr: inner } => ExprKind::Unary {
            op: *op,
            expr: Box::new(substitute_expr_idents(inner, map)),
        },
        ExprKind::Old(inner) => ExprKind::Old(Box::new(substitute_expr_idents(inner, map))),
        ExprKind::Cast { expr: inner, ty } => ExprKind::Cast {
            expr: Box::new(substitute_expr_idents(inner, map)),
            ty: ty.clone(),
        },
        ExprKind::Index { target, index } => ExprKind::Index {
            target: Box::new(substitute_expr_idents(target, map)),
            index: Box::new(substitute_expr_idents(index, map)),
        },
        ExprKind::Quantifier {
            is_forall,
            var,
            var_ty,
            triggers,
            lo,
            hi,
            body,
        } => {
            let mut inner_map = map.clone();
            inner_map.remove(var);
            // Capture-avoiding substitution: if `var` occurs in any replacement expression in
            // `inner_map`, alpha-rename `var` to a fresh binder disjoint from every identifier in
            // `body`, `triggers`, and `inner_map` values so free caller arguments are never captured!
            let mut repl_idents = BTreeSet::new();
            for val in inner_map.values() {
                collect_idents_in_expr(val, &mut repl_idents);
            }
            let new_var = if repl_idents.contains(var) {
                let mut avoid = repl_idents;
                avoid.insert(var.clone());
                collect_idents_in_expr(body, &mut avoid);
                for t in triggers {
                    collect_idents_in_expr(t, &mut avoid);
                }
                let mut k = 0usize;
                let fresh = loop {
                    let cand = format!("__alpha_{}_{}", var, k);
                    if !avoid.contains(&cand) {
                        break cand;
                    }
                    k += 1;
                };
                inner_map.insert(
                    var.clone(),
                    Expr {
                        kind: ExprKind::Ident(fresh.clone()),
                        span: expr.span,
                        id: Default::default(),
                    },
                );
                fresh
            } else {
                var.clone()
            };
            ExprKind::Quantifier {
                is_forall: *is_forall,
                var: new_var,
                var_ty: var_ty.clone(),
                triggers: triggers
                    .iter()
                    .map(|t| substitute_expr_idents(t, &inner_map))
                    .collect(),
                lo: Box::new(substitute_expr_idents(lo, map)),
                hi: Box::new(substitute_expr_idents(hi, map)),
                body: Box::new(substitute_expr_idents(body, &inner_map)),
            }
        }
        ExprKind::Call { callee, args } => {
            // DEF-87: Substitute receivers inside method-call callees (e.g. `self.raw()`,
            // `bb.raw()`, `xs.len()`), while keeping direct free-function `Ident` callees intact.
            let new_callee = match &callee.kind {
                ExprKind::Ident(_) => callee.clone(),
                ExprKind::GenericInst { expr: inner, type_args } => match &inner.kind {
                    ExprKind::Ident(_) => callee.clone(),
                    _ => Box::new(Expr {
                        kind: ExprKind::GenericInst {
                            expr: Box::new(substitute_expr_idents(inner, map)),
                            type_args: type_args.clone(),
                        },
                        span: callee.span,
                        id: Default::default(),
                    }),
                },
                _ => Box::new(substitute_expr_idents(callee, map)),
            };
            ExprKind::Call {
                callee: new_callee,
                args: args
                    .iter()
                    .map(|a| CallArg {
                        name: a.name.clone(),
                        value: substitute_expr_idents(&a.value, map),
                    })
                    .collect(),
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => ExprKind::If {
            cond: Box::new(substitute_expr_idents(cond, map)),
            then_block: substitute_block_idents(then_block, map),
            else_branch: else_branch
                .as_ref()
                .map(|eb| Box::new(substitute_expr_idents(eb, map))),
        },
        ExprKind::Match { scrutinee, arms } => {
            fn remove_pat_shadowed(pat: &Pattern, m: &mut BTreeMap<String, Expr>) {
                match pat {
                    Pattern::Ident(v, _) => {
                        m.remove(v);
                    }
                    Pattern::Variant { binding: Some(b), .. } => {
                        m.remove(b);
                    }
                    Pattern::VariantMulti { patterns, .. } => {
                        for p in patterns {
                            remove_pat_shadowed(p, m);
                        }
                    }
                    Pattern::Bind { name, pat, .. } => {
                        m.remove(name);
                        remove_pat_shadowed(pat, m);
                    }
                    Pattern::Tuple(ps, _) => {
                        for p in ps {
                            remove_pat_shadowed(p, m);
                        }
                    }
                    Pattern::Record { fields, .. } => {
                        for (_, p) in fields {
                            remove_pat_shadowed(p, m);
                        }
                    }
                    _ => {}
                }
            }
            ExprKind::Match {
                scrutinee: Box::new(substitute_expr_idents(scrutinee, map)),
                arms: arms
                    .iter()
                    .map(|arm| {
                        let mut arm_map = map.clone();
                        for p in &arm.patterns {
                            remove_pat_shadowed(p, &mut arm_map);
                        }
                        MatchArm {
                            patterns: arm.patterns.clone(),
                            guard: arm
                                .guard
                                .as_ref()
                                .map(|g| substitute_expr_idents(g, &arm_map)),
                            body: substitute_expr_idents(&arm.body, &arm_map),
                            span: arm.span,
                        }
                    })
                    .collect(),
            }
        }
        ExprKind::Block(blk) => ExprKind::Block(substitute_block_idents(blk, map)),
        ExprKind::Wrapping(blk) => ExprKind::Wrapping(substitute_block_idents(blk, map)),
        ExprKind::Unsafe(blk) => ExprKind::Unsafe(substitute_block_idents(blk, map)),
        ExprKind::TupleIndex { target, index } => ExprKind::TupleIndex {
            target: Box::new(substitute_expr_idents(target, map)),
            index: *index,
        },
        ExprKind::Range { start, end } => ExprKind::Range {
            start: Box::new(substitute_expr_idents(start, map)),
            end: Box::new(substitute_expr_idents(end, map)),
        },
        ExprKind::TryCast { expr: inner, ty } => ExprKind::TryCast {
            expr: Box::new(substitute_expr_idents(inner, map)),
            ty: ty.clone(),
        },
        ExprKind::Try(inner) => ExprKind::Try(Box::new(substitute_expr_idents(inner, map))),
        ExprKind::Await(inner) => ExprKind::Await(Box::new(substitute_expr_idents(inner, map))),
        ExprKind::RecordLit { name, fields, version } => ExprKind::RecordLit {
            name: name.clone(),
            version: version.clone(),
            fields: fields.iter().map(|(k, v)| (k.clone(), substitute_expr_idents(v, map))).collect(),
        },
        ExprKind::RecordUpdate { name, base, fields, version } => ExprKind::RecordUpdate {
            name: name.clone(),
            version: version.clone(),
            base: Box::new(substitute_expr_idents(base, map)),
            fields: fields.iter().map(|(k, v)| (k.clone(), substitute_expr_idents(v, map))).collect(),
        },
        ExprKind::List(es) => ExprKind::List(
            es.iter()
                .map(|e| substitute_expr_idents(e, map))
                .collect(),
        ),
        ExprKind::Tuple(es) => ExprKind::Tuple(
            es.iter()
                .map(|e| substitute_expr_idents(e, map))
                .collect(),
        ),
        other => other.clone(),
    };
    Expr {
        kind,
        span: expr.span,
     id: Default::default() }
}

pub(super) fn substitute_field_idents(expr: &Expr, fields: &[FieldDecl], prefix: &str) -> Expr {
    let field_set: BTreeSet<&str> = fields.iter().map(|f| f.name.as_str()).collect();
    fn rewrite(e: &Expr, fields: &BTreeSet<&str>, prefix: &str) -> Expr {
        let kind = match &e.kind {
            ExprKind::Ident(s) if fields.contains(s.as_str()) => ExprKind::Field {
                target: Box::new(Expr {
                    kind: ExprKind::Ident(prefix.to_string()),
                    span: e.span,
                 id: Default::default() }),
                field: s.clone(),
            },
            ExprKind::Field { target, field } => {
                if matches!(&target.kind, ExprKind::Ident(b) if b == "self") {
                    ExprKind::Field {
                        target: Box::new(Expr {
                            kind: ExprKind::Ident(prefix.to_string()),
                            span: target.span,
                         id: Default::default() }),
                        field: field.clone(),
                    }
                } else {
                    ExprKind::Field {
                        target: Box::new(rewrite(target, fields, prefix)),
                        field: field.clone(),
                    }
                }
            }
            ExprKind::Binary { op, left, right } => ExprKind::Binary {
                op: *op,
                left: Box::new(rewrite(left, fields, prefix)),
                right: Box::new(rewrite(right, fields, prefix)),
            },
            ExprKind::Unary { op, expr } => ExprKind::Unary {
                op: *op,
                expr: Box::new(rewrite(expr, fields, prefix)),
            },
            ExprKind::Index { target, index } => ExprKind::Index {
                target: Box::new(rewrite(target, fields, prefix)),
                index: Box::new(rewrite(index, fields, prefix)),
            },
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => ExprKind::If {
                cond: Box::new(rewrite(cond, fields, prefix)),
                then_block: Block {
                    stmts: then_block.stmts.clone(),
                    tail: then_block
                        .tail
                        .as_ref()
                        .map(|t| Box::new(rewrite(t, fields, prefix))),
                    span: then_block.span,
                },
                else_branch: else_branch
                    .as_ref()
                    .map(|eb| Box::new(rewrite(eb, fields, prefix))),
            },
            ExprKind::Quantifier {
                is_forall,
                var,
                var_ty,
                triggers,
                lo,
                hi,
                body,
            } => {
                let mut inner_fields = fields.clone();
                inner_fields.remove(var.as_str());
                ExprKind::Quantifier {
                    is_forall: *is_forall,
                    var: var.clone(),
                    var_ty: var_ty.clone(),
                    triggers: triggers
                        .iter()
                        .map(|t| rewrite(t, &inner_fields, prefix))
                        .collect(),
                    lo: Box::new(rewrite(lo, fields, prefix)),
                    hi: Box::new(rewrite(hi, fields, prefix)),
                    body: Box::new(rewrite(body, &inner_fields, prefix)),
                }
            }
            ExprKind::Call { callee, args } => {
                // DEF-94: Rewrite record field receivers in method calls (`block_id.raw()`,
                // `self.block_id.raw()`, `xs.len()`), preserving direct free-function `Ident` callees.
                let new_callee = match &callee.kind {
                    ExprKind::Ident(_) => callee.clone(),
                    _ => Box::new(rewrite(callee, fields, prefix)),
                };
                ExprKind::Call {
                    callee: new_callee,
                    args: args
                        .iter()
                        .map(|a| CallArg {
                            name: a.name.clone(),
                            value: rewrite(&a.value, fields, prefix),
                        })
                        .collect(),
                }
            }
            other => other.clone(),
        };
        Expr { kind, span: e.span , id: Default::default() }
    }
    rewrite(expr, &field_set, prefix)
}

pub(super) fn substitute_self_fields(expr: &Expr) -> Expr {
    let kind = match &expr.kind {
        ExprKind::Field { target, field } => {
            if let ExprKind::Ident(s) = &target.kind {
                if s == "self" {
                    return Expr {
                        kind: ExprKind::Ident(field.clone()),
                        span: expr.span,
                        id: Default::default(),
                    };
                }
            }
            ExprKind::Field {
                target: Box::new(substitute_self_fields(target)),
                field: field.clone(),
            }
        }
        ExprKind::Binary { op, left, right } => ExprKind::Binary {
            op: *op,
            left: Box::new(substitute_self_fields(left)),
            right: Box::new(substitute_self_fields(right)),
        },
        ExprKind::Unary { op, expr: inner } => ExprKind::Unary {
            op: *op,
            expr: Box::new(substitute_self_fields(inner)),
        },
        ExprKind::Cast { expr: inner, ty } => ExprKind::Cast {
            expr: Box::new(substitute_self_fields(inner)),
            ty: ty.clone(),
        },
        ExprKind::Index { target, index } => ExprKind::Index {
            target: Box::new(substitute_self_fields(target)),
            index: Box::new(substitute_self_fields(index)),
        },
        ExprKind::Call { callee, args } => {
            let new_callee = match &callee.kind {
                ExprKind::Ident(_) => callee.clone(),
                _ => Box::new(substitute_self_fields(callee)),
            };
            ExprKind::Call {
                callee: new_callee,
                args: args
                    .iter()
                    .map(|a| CallArg {
                        name: a.name.clone(),
                        value: substitute_self_fields(&a.value),
                    })
                    .collect(),
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => ExprKind::If {
            cond: Box::new(substitute_self_fields(cond)),
            then_block: Block {
                stmts: then_block.stmts.clone(),
                tail: then_block
                    .tail
                    .as_ref()
                    .map(|t| Box::new(substitute_self_fields(t))),
                span: then_block.span,
            },
            else_branch: else_branch
                .as_ref()
                .map(|eb| Box::new(substitute_self_fields(eb))),
        },
        other => other.clone(),
    };
    Expr {
        kind,
        span: expr.span,
        id: Default::default(),
    }
}

pub(super) fn collect_expr_float_refs(expr: &Expr, out: &mut BTreeSet<String>) {
    match &expr.kind {
        ExprKind::Ident(s) => {
            out.insert(s.clone());
        }
        ExprKind::Field { target, field } => {
            if let ExprKind::Ident(base) = &target.kind {
                out.insert(format!("{}.{}", base, field));
            }
        }
        ExprKind::Old(inner) => collect_expr_float_refs(inner, out),
        ExprKind::Unary { expr: inner, .. } | ExprKind::Cast { expr: inner, .. } => {
            collect_expr_float_refs(inner, out);
        }
        ExprKind::Binary { left, right, .. } => {
            collect_expr_float_refs(left, out);
            collect_expr_float_refs(right, out);
        }
        ExprKind::Call { args, .. } => {
            for a in args {
                collect_expr_float_refs(&a.value, out);
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            collect_expr_float_refs(cond, out);
            if let Some(t) = &then_block.tail {
                collect_expr_float_refs(t, out);
            }
            if let Some(e) = else_branch {
                collect_expr_float_refs(e, out);
            }
        }
        ExprKind::Block(b) => {
            if let Some(t) = &b.tail {
                collect_expr_float_refs(t, out);
            }
        }
        _ => {}
    }
}

pub(super) fn expr_contains_quantifier(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Quantifier { .. } => true,
        ExprKind::Binary { left, right, .. } => {
            expr_contains_quantifier(left) || expr_contains_quantifier(right)
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::Old(inner) => expr_contains_quantifier(inner),
        ExprKind::Field { target, .. } => expr_contains_quantifier(target),
        ExprKind::Index { target, index } => {
            expr_contains_quantifier(target) || expr_contains_quantifier(index)
        }
        ExprKind::Call { callee, args } => {
            expr_contains_quantifier(callee)
                || args.iter().any(|a| expr_contains_quantifier(&a.value))
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            expr_contains_quantifier(cond)
                || block_contains_quantifier(then_block)
                || else_branch
                    .as_deref()
                    .is_some_and(expr_contains_quantifier)
        }
        ExprKind::Match { scrutinee, arms } => {
            expr_contains_quantifier(scrutinee)
                || arms.iter().any(|a| {
                    a.guard.as_ref().is_some_and(expr_contains_quantifier)
                        || expr_contains_quantifier(&a.body)
                })
        }
        ExprKind::Block(b) => block_contains_quantifier(b),
        _ => false,
    }
}

pub(super) fn block_contains_quantifier(blk: &Block) -> bool {
    blk.stmts.iter().any(|s| match s {
        Stmt::Let { value, .. } => expr_contains_quantifier(value),
        Stmt::Return { value: Some(e), .. } | Stmt::Expr { expr: e, .. } => {
            expr_contains_quantifier(e)
        }
        _ => false,
    }) || blk.tail.as_deref().is_some_and(expr_contains_quantifier)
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
            if let TypeExpr::Named { name, .. } = layout.resolve_alias(&cdecl.ty) {
                ScalarKind::from_name(&name).filter(|sk| sk.is_int())
            } else {
                None
            }
        }
        ExprKind::Cast { ty, .. } => {
            if let TypeExpr::Named { name, .. } = layout.resolve_alias(ty) {
                ScalarKind::from_name(&name).filter(|sk| sk.is_int())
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
    match &expr.kind {
        ExprKind::Int(n) => Some(*n),
        ExprKind::Ident(s) => consts.get(s).and_then(|(_, iv, _)| *iv),
        ExprKind::Cast { expr: inner, ty } => {
            let v = eval_const_int(inner, consts, layout)?;
            if let TypeExpr::Named { name, .. } = layout.resolve_alias(ty) {
                if let Some(sk) = ScalarKind::from_name(&name)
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
            _ => None,
        },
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

