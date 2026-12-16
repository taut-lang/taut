use super::*;

// =========================================================================
// Substitution & Type-Param Helpers
// =========================================================================

pub(super) fn type_mentions_type_params(ty: &TypeExpr, tps: &BTreeSet<String>) -> bool {
    if tps.is_empty() {
        return false;
    }
    match ty {
        TypeExpr::Named { name, args, .. } => {
            tps.contains(name) || args.iter().any(|a| type_mentions_type_params(a, tps))
        }
        TypeExpr::Dyn { args, .. } => args.iter().any(|a| type_mentions_type_params(a, tps)),
        TypeExpr::Tuple(es, _) => es.iter().any(|a| type_mentions_type_params(a, tps)),
        TypeExpr::Fn { params, ret, .. } => {
            params.iter().any(|a| type_mentions_type_params(a, tps))
                || ret
                    .as_ref()
                    .is_some_and(|r| type_mentions_type_params(r, tps))
        }
        TypeExpr::Array { elem, .. } => type_mentions_type_params(elem, tps),
    }
}

pub(super) fn block_mentions_type_params(blk: &Block, tps: &BTreeSet<String>) -> bool {
    if tps.is_empty() {
        return false;
    }
    blk.stmts.iter().any(|s| match s {
        Stmt::Let { ty, value, .. } | Stmt::LetTuple { ty, value, .. } => {
            ty.as_ref().is_some_and(|t| type_mentions_type_params(t, tps))
                || expr_mentions_type_params(value, tps)
        }
        Stmt::LetRecord { ty, value, .. } => {
            type_mentions_type_params(ty, tps) || expr_mentions_type_params(value, tps)
        }
        Stmt::Assign { target, value, .. } => {
            expr_mentions_type_params(target, tps) || expr_mentions_type_params(value, tps)
        }
        Stmt::Return { value: Some(e), .. }
        | Stmt::Assert { cond: e, .. }
        | Stmt::Expr { expr: e, .. } => expr_mentions_type_params(e, tps),
        Stmt::While { cond, body, .. } => {
            expr_mentions_type_params(cond, tps) || block_mentions_type_params(body, tps)
        }
        Stmt::For { iter, step, body, .. } => {
            expr_mentions_type_params(iter, tps)
                || step.as_deref().is_some_and(|e| expr_mentions_type_params(e, tps))
                || block_mentions_type_params(body, tps)
        }
        Stmt::Phase { body, .. }
        | Stmt::Defer { body, .. }
        | Stmt::Ghost { body, .. } => {
            block_mentions_type_params(body, tps)
        }
        _ => false,
    }) || blk
        .tail
        .as_ref()
        .is_some_and(|t| expr_mentions_type_params(t, tps))
}

pub(super) fn program_has_const_range(program: &Program) -> bool {
    fn pat_has(p: &Pattern) -> bool {
        match p {
            Pattern::ConstRange { .. } => true,
            Pattern::Tuple(ps, _) | Pattern::VariantMulti { patterns: ps, .. } => {
                ps.iter().any(pat_has)
            }
            Pattern::Record { fields, .. } => fields.iter().any(|(_, p)| pat_has(p)),
            Pattern::Bind { pat, .. } => pat_has(pat),
            _ => false,
        }
    }
    fn expr_has(e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Match { scrutinee, arms } => {
                expr_has(scrutinee)
                    || arms.iter().any(|a| {
                        a.patterns.iter().any(pat_has)
                            || a.guard.as_ref().is_some_and(expr_has)
                            || expr_has(&a.body)
                    })
            }
            ExprKind::MatchPred { scrutinee, patterns } => {
                expr_has(scrutinee) || patterns.iter().any(pat_has)
            }
            ExprKind::Binary { left, right, .. }
            | ExprKind::Range { start: left, end: right }
            | ExprKind::Index { target: left, index: right } => expr_has(left) || expr_has(right),
            ExprKind::Unary { expr: inner, .. }
            | ExprKind::Cast { expr: inner, .. }
            | ExprKind::TryCast { expr: inner, .. }
            | ExprKind::Await(inner)
            | ExprKind::Old(inner)
            | ExprKind::Try(inner)
            | ExprKind::Field { target: inner, .. }
            | ExprKind::TupleIndex { target: inner, .. }
            | ExprKind::ArrayRepeat { value: inner, .. } => expr_has(inner),
            ExprKind::Call { callee, args } => {
                expr_has(callee) || args.iter().any(|a| expr_has(&a.value))
            }
            ExprKind::Tuple(es) | ExprKind::List(es) => es.iter().any(expr_has),
            ExprKind::RecordLit { fields, .. } => fields.iter().any(|(_, v)| expr_has(v)),
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => block_has(b),
            ExprKind::If { cond, then_block, else_branch } => {
                expr_has(cond)
                    || block_has(then_block)
                    || else_branch.as_deref().is_some_and(expr_has)
            }
            ExprKind::Lambda { body, .. } => expr_has(body),
            _ => false,
        }
    }
    fn block_has(b: &Block) -> bool {
        b.stmts.iter().any(|s| match s {
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::LetRecord { value, .. }
            | Stmt::Assign { value, .. }
            | Stmt::Expr { expr: value, .. } => expr_has(value),
            Stmt::Return { value, .. } => value.as_ref().is_some_and(expr_has),
            Stmt::Break { value, .. } => value.as_deref().is_some_and(expr_has),
            Stmt::While { cond, body, .. } => expr_has(cond) || block_has(body),
            Stmt::For { iter, body, .. } => expr_has(iter) || block_has(body),
            Stmt::Defer { body, .. } => block_has(body),
            _ => false,
        }) || b.tail.as_deref().is_some_and(expr_has)
    }
    program.items.iter().any(|it| match it {
        Item::Fn(f) => {
            f.requires.iter().any(expr_has)
                || f.ensures.iter().any(expr_has)
                || block_has(&f.body)
        }
        Item::Impl(imp) => imp.methods.iter().any(|m| {
            m.requires.iter().any(expr_has)
                || m.ensures.iter().any(expr_has)
                || block_has(&m.body)
        }),
        _ => false,
    })
}

pub(super) fn expr_mentions_type_params_with_vars(
    expr: &Expr,
    tps: &BTreeSet<String>,
    var_types: &BTreeMap<String, TypeExpr>,
) -> bool {
    if tps.is_empty() {
        return false;
    }
    if expr_mentions_type_params(expr, tps) {
        return true;
    }
    match &expr.kind {
        ExprKind::Ident(s) => var_types
            .get(s)
            .is_some_and(|ty| type_mentions_type_params(ty, tps)),
        ExprKind::Field { target, .. }
        | ExprKind::TupleIndex { target, .. }
        | ExprKind::Unary { expr: target, .. }
        | ExprKind::Await(target)
        | ExprKind::Try(target)
        | ExprKind::Old(target)
        | ExprKind::Cast { expr: target, .. }
        | ExprKind::TryCast { expr: target, .. }
        | ExprKind::GenericInst { expr: target, .. }
        | ExprKind::ArrayRepeat { value: target, .. }
        | ExprKind::MatchPred { scrutinee: target, .. } => {
            expr_mentions_type_params_with_vars(target, tps, var_types)
        }
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index { target: left, index: right }
        | ExprKind::Range { start: left, end: right } => {
            expr_mentions_type_params_with_vars(left, tps, var_types)
                || expr_mentions_type_params_with_vars(right, tps, var_types)
        }
        ExprKind::Call { callee, args } => {
            expr_mentions_type_params_with_vars(callee, tps, var_types)
                || args
                    .iter()
                    .any(|a| expr_mentions_type_params_with_vars(&a.value, tps, var_types))
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
            block_mentions_type_params_with_vars(b, tps, var_types)
        }
        ExprKind::If { cond, then_block, else_branch }
        | ExprKind::ComptimeIf { cond, then_block, else_branch } => {
            expr_mentions_type_params_with_vars(cond, tps, var_types)
                || block_mentions_type_params_with_vars(then_block, tps, var_types)
                || else_branch
                    .as_deref()
                    .is_some_and(|e| expr_mentions_type_params_with_vars(e, tps, var_types))
        }
        _ => false,
    }
}

pub(super) fn block_mentions_type_params_with_vars(
    blk: &Block,
    tps: &BTreeSet<String>,
    var_types: &BTreeMap<String, TypeExpr>,
) -> bool {
    if tps.is_empty() {
        return false;
    }
    if block_mentions_type_params(blk, tps) {
        return true;
    }
    blk.stmts.iter().any(|s| match s {
        Stmt::Let { value, .. }
        | Stmt::LetTuple { value, .. }
        | Stmt::LetRecord { value, .. }
        | Stmt::Expr { expr: value, .. } => {
            expr_mentions_type_params_with_vars(value, tps, var_types)
        }
        Stmt::Assign { target, value, .. } => {
            expr_mentions_type_params_with_vars(target, tps, var_types)
                || expr_mentions_type_params_with_vars(value, tps, var_types)
        }
        Stmt::Return { value: Some(v), .. } => {
            expr_mentions_type_params_with_vars(v, tps, var_types)
        }
        Stmt::Break { value: Some(v), .. } => {
            expr_mentions_type_params_with_vars(v.as_ref(), tps, var_types)
        }
        Stmt::While { cond, body, .. } => {
            expr_mentions_type_params_with_vars(cond, tps, var_types)
                || block_mentions_type_params_with_vars(body, tps, var_types)
        }
        Stmt::For { iter, body, .. } => {
            expr_mentions_type_params_with_vars(iter, tps, var_types)
                || block_mentions_type_params_with_vars(body, tps, var_types)
        }
        _ => false,
    }) || blk
        .tail
        .as_deref()
        .is_some_and(|t| expr_mentions_type_params_with_vars(t, tps, var_types))
}

pub(super) fn expr_mentions_type_params(expr: &Expr, tps: &BTreeSet<String>) -> bool {
    if tps.is_empty() {
        return false;
    }
    match &expr.kind {
        ExprKind::Ident(s) => tps.contains(s),
        ExprKind::GenericInst { expr: inner, type_args } => {
            if matches!(
                &inner.kind,
                ExprKind::Ident(n) if n == "offset_of" || n == "offset_of_c"
            ) && type_args.len() == 2
            {
                return type_mentions_type_params(&type_args[0], tps);
            }
            expr_mentions_type_params(inner, tps)
                || type_args.iter().any(|t| type_mentions_type_params(t, tps))
        }
        ExprKind::Call { callee, args } => {
            expr_mentions_type_params(callee, tps)
                || args.iter().any(|a| expr_mentions_type_params(&a.value, tps))
        }
        ExprKind::MacroCall { args, .. } => args.iter().any(|a| expr_mentions_type_params(a, tps)),
        ExprKind::Binary { left, right, .. } => {
            expr_mentions_type_params(left, tps) || expr_mentions_type_params(right, tps)
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Field { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::Await(inner)
        | ExprKind::Try(inner)
        | ExprKind::Old(inner) => expr_mentions_type_params(inner, tps),
        ExprKind::Cast { expr: inner, ty, .. } | ExprKind::TryCast { expr: inner, ty, .. } => {
            expr_mentions_type_params(inner, tps) || type_mentions_type_params(ty, tps)
        }
        ExprKind::MatchPred { scrutinee, .. } => expr_mentions_type_params(scrutinee, tps),
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
            block_mentions_type_params(b, tps)
        }
        ExprKind::If { cond, then_block, else_branch }
        | ExprKind::ComptimeIf { cond, then_block, else_branch } => {
            expr_mentions_type_params(cond, tps)
                || block_mentions_type_params(then_block, tps)
                || else_branch
                    .as_ref()
                    .is_some_and(|e| expr_mentions_type_params(e, tps))
        }
        ExprKind::ComptimeFor { iter, body, .. } => {
            expr_mentions_type_params(iter, tps) || block_mentions_type_params(body, tps)
        }
        _ => false,
    }
}

pub(super) fn hygienize_pattern(
    pat: &mut Pattern,
    param_set: &BTreeSet<String>,
    renames: &mut BTreeMap<String, String>,
    hyg_id: usize,
) {
    match pat {
        Pattern::Ident(name, _) => {
            if name != "_" && !param_set.contains(name) {
                let fresh = format!("__hyg_{}_{}", hyg_id, name);
                renames.insert(name.clone(), fresh.clone());
                *name = fresh;
            }
        }
        Pattern::Variant {
            binding: Some(bn), ..
        } => {
            if bn != "_" && !param_set.contains(bn) {
                let fresh = format!("__hyg_{}_{}", hyg_id, bn);
                renames.insert(bn.clone(), fresh.clone());
                *bn = fresh;
            }
        }
        Pattern::VariantMulti { patterns, .. } | Pattern::Tuple(patterns, _) => {
            for p in patterns {
                hygienize_pattern(p, param_set, renames, hyg_id);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                hygienize_pattern(p, param_set, renames, hyg_id);
            }
        }
        Pattern::Bind { name, pat, .. } => {
            if name != "_" && !param_set.contains(name) {
                let fresh = format!("__hyg_{}_{}", hyg_id, name);
                renames.insert(name.clone(), fresh.clone());
                *name = fresh;
            }
            hygienize_pattern(pat, param_set, renames, hyg_id);
        }
        Pattern::Range { .. } => {}
        _ => {}
    }
}

pub(super) fn hygienize_block(
    blk: &mut Block,
    param_set: &BTreeSet<String>,
    renames: &mut BTreeMap<String, String>,
    hyg_id: usize,
) {
    let saved = renames.clone();
    for s in &mut blk.stmts {
        match s {
            Stmt::Let { name, value, .. } => {
                hygienize_expr(value, param_set, renames, hyg_id);
                if name != "_" && !param_set.contains(name) {
                    let fresh = format!("__hyg_{}_{}", hyg_id, name);
                    renames.insert(name.clone(), fresh.clone());
                    *name = fresh;
                }
            }
            Stmt::LetTuple { names, value, .. } => {
                hygienize_expr(value, param_set, renames, hyg_id);
                for nm in names {
                    if nm != "_" && !param_set.contains(nm) {
                        let fresh = format!("__hyg_{}_{}", hyg_id, nm);
                        renames.insert(nm.clone(), fresh.clone());
                        *nm = fresh;
                    }
                }
            }
            Stmt::LetRecord { fields, value, .. } => {
                hygienize_expr(value, param_set, renames, hyg_id);
                for (_, nm, _) in fields {
                    if nm != "_" && !param_set.contains(nm) {
                        let fresh = format!("__hyg_{}_{}", hyg_id, nm);
                        renames.insert(nm.clone(), fresh.clone());
                        *nm = fresh;
                    }
                }
            }
            Stmt::Assign { target, value, .. } => {
                hygienize_expr(target, param_set, renames, hyg_id);
                hygienize_expr(value, param_set, renames, hyg_id);
            }
            Stmt::Return { value: Some(e), .. }
            | Stmt::Assert { cond: e, .. }
            | Stmt::Expr { expr: e, .. } => hygienize_expr(e, param_set, renames, hyg_id),
            Stmt::While { cond, body, .. } => {
                hygienize_expr(cond, param_set, renames, hyg_id);
                hygienize_block(body, param_set, renames, hyg_id);
            }
            Stmt::For {
                binding,
                iter,
                step,
                body,
                ..
            } => {
                hygienize_expr(iter, param_set, renames, hyg_id);
                if let Some(se) = step {
                    hygienize_expr(se, param_set, renames, hyg_id);
                }
                let mut inner_renames = renames.clone();
                match binding {
                    ForBinding::Ident(nm) => {
                        if nm != "_" && !param_set.contains(nm) {
                            let fresh = format!("__hyg_{}_{}", hyg_id, nm);
                            inner_renames.insert(nm.clone(), fresh.clone());
                            *nm = fresh;
                        }
                    }
                    ForBinding::Tuple(nms) => {
                        for nm in nms {
                            if nm != "_" && !param_set.contains(nm) {
                                let fresh = format!("__hyg_{}_{}", hyg_id, nm);
                                inner_renames.insert(nm.clone(), fresh.clone());
                                *nm = fresh;
                            }
                        }
                    }
                }
                hygienize_block(body, param_set, &mut inner_renames, hyg_id);
            }
            Stmt::Phase { target, body, .. } => {
                if let Some(fresh) = renames.get(target) {
                    *target = fresh.clone();
                }
                hygienize_block(body, param_set, renames, hyg_id);
            }
            Stmt::Defer { body, .. } | Stmt::Ghost { body, .. } => {
                hygienize_block(body, param_set, renames, hyg_id);
            }
            _ => {}
        }
    }
    if let Some(t) = &mut blk.tail {
        hygienize_expr(t, param_set, renames, hyg_id);
    }
    *renames = saved;
}

pub(super) fn hygienize_expr(
    expr: &mut Expr,
    param_set: &BTreeSet<String>,
    renames: &mut BTreeMap<String, String>,
    hyg_id: usize,
) {
    // Never hygienize inside `unquote(...)` — its operand refers to a macro parameter / spliced AST.
    if let ExprKind::Call { callee, .. } = &expr.kind {
        if matches!(&callee.kind, ExprKind::Ident(s) if s == "unquote") {
            return;
        }
    }
    match &mut expr.kind {
        ExprKind::Ident(s) => {
            if let Some(fresh) = renames.get(s) {
                *s = fresh.clone();
            }
        }
        ExprKind::Binary { left, right, .. } => {
            hygienize_expr(left, param_set, renames, hyg_id);
            hygienize_expr(right, param_set, renames, hyg_id);
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Await(inner)
        | ExprKind::Old(inner)
        | ExprKind::Try(inner)
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::ArrayRepeat { value: inner, .. }
        | ExprKind::Field { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::GenericInst { expr: inner, .. } => {
            hygienize_expr(inner, param_set, renames, hyg_id);
        }
        ExprKind::Call { callee, args } => {
            hygienize_expr(callee, param_set, renames, hyg_id);
            for a in args {
                hygienize_expr(&mut a.value, param_set, renames, hyg_id);
            }
        }
        ExprKind::MacroCall { args, .. } => {
            for a in args {
                hygienize_expr(a, param_set, renames, hyg_id);
            }
        }
        ExprKind::Range { start, end } => {
            hygienize_expr(start, param_set, renames, hyg_id);
            hygienize_expr(end, param_set, renames, hyg_id);
        }
        ExprKind::Index { target, index } => {
            hygienize_expr(target, param_set, renames, hyg_id);
            hygienize_expr(index, param_set, renames, hyg_id);
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => {
            for e in es {
                hygienize_expr(e, param_set, renames, hyg_id);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                hygienize_expr(v, param_set, renames, hyg_id);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            hygienize_expr(base, param_set, renames, hyg_id);
            for (_, v) in fields {
                hygienize_expr(v, param_set, renames, hyg_id);
            }
        }
        ExprKind::Lambda { params, body, .. } => {
            let mut inner = renames.clone();
            for p in params {
                if p.name != "_" && !param_set.contains(&p.name) {
                    let fresh = format!("__hyg_{}_{}", hyg_id, p.name);
                    inner.insert(p.name.clone(), fresh.clone());
                    p.name = fresh;
                }
            }
            hygienize_expr(body, param_set, &mut inner, hyg_id);
        }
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
            hygienize_expr(cond, param_set, renames, hyg_id);
            hygienize_block(then_block, param_set, renames, hyg_id);
            if let Some(eb) = else_branch {
                hygienize_expr(eb, param_set, renames, hyg_id);
            }
        }
        ExprKind::ComptimeFor {
            binding,
            iter,
            body,
        } => {
            hygienize_expr(iter, param_set, renames, hyg_id);
            let mut inner = renames.clone();
            if binding != "_" && !param_set.contains(binding) {
                let fresh = format!("__hyg_{}_{}", hyg_id, binding);
                inner.insert(binding.clone(), fresh.clone());
                *binding = fresh;
            }
            hygienize_block(body, param_set, &mut inner, hyg_id);
        }
        ExprKind::Match { scrutinee, arms } => {
            hygienize_expr(scrutinee, param_set, renames, hyg_id);
            for a in arms {
                let mut inner = renames.clone();
                for p in &mut a.patterns {
                    hygienize_pattern(p, param_set, &mut inner, hyg_id);
                }
                if let Some(g) = &mut a.guard {
                    hygienize_expr(g, param_set, &mut inner, hyg_id);
                }
                hygienize_expr(&mut a.body, param_set, &mut inner, hyg_id);
            }
        }
        ExprKind::Block(b)
        | ExprKind::Unsafe(b)
        | ExprKind::Wrapping(b)
        | ExprKind::Comptime(b)
        | ExprKind::QuoteExpr(b) => {
            hygienize_block(b, param_set, renames, hyg_id);
        }
        _ => {}
    }
}

pub(super) fn subst_expr_params(expr: &mut Expr, subst: &BTreeMap<String, Expr>) {
    // Splice `unquote(param)` directly to the caller's AST fragment (preserving caller bindings!).
    if let ExprKind::Call { callee, args } = &expr.kind {
        if matches!(&callee.kind, ExprKind::Ident(s) if s == "unquote") && args.len() == 1 {
            let mut spliced = args[0].value.clone();
            subst_expr_params(&mut spliced, subst);
            *expr = spliced;
            return;
        }
    }
    if let ExprKind::Ident(s) = &expr.kind {
        if let Some(rep) = subst.get(s) {
            *expr = rep.clone();
            return;
        }
    }
    match &mut expr.kind {
        ExprKind::Binary { left, right, .. } => {
            subst_expr_params(left, subst);
            subst_expr_params(right, subst);
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Await(inner)
        | ExprKind::Old(inner)
        | ExprKind::Try(inner)
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::ArrayRepeat { value: inner, .. }
        | ExprKind::Field { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::GenericInst { expr: inner, .. } => subst_expr_params(inner, subst),
        ExprKind::Call { callee, args } => {
            subst_expr_params(callee, subst);
            for a in args {
                subst_expr_params(&mut a.value, subst);
            }
        }
        ExprKind::MacroCall { args, .. } => {
            for a in args {
                subst_expr_params(a, subst);
            }
        }
        ExprKind::Range { start, end } => {
            subst_expr_params(start, subst);
            subst_expr_params(end, subst);
        }
        ExprKind::Index { target, index } => {
            subst_expr_params(target, subst);
            subst_expr_params(index, subst);
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => {
            for e in es {
                subst_expr_params(e, subst);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                subst_expr_params(v, subst);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            subst_expr_params(base, subst);
            for (_, v) in fields {
                subst_expr_params(v, subst);
            }
        }
        ExprKind::Lambda { body, .. } => subst_expr_params(body, subst),
        ExprKind::If { cond, then_block, else_branch }
        | ExprKind::ComptimeIf { cond, then_block, else_branch } => {
            subst_expr_params(cond, subst);
            subst_block_params(then_block, subst);
            if let Some(eb) = else_branch {
                subst_expr_params(eb, subst);
            }
        }
        ExprKind::ComptimeFor { iter, body, .. } => {
            subst_expr_params(iter, subst);
            subst_block_params(body, subst);
        }
        ExprKind::Match { scrutinee, arms } => {
            subst_expr_params(scrutinee, subst);
            for a in arms {
                if let Some(g) = &mut a.guard {
                    subst_expr_params(g, subst);
                }
                subst_expr_params(&mut a.body, subst);
            }
        }
        ExprKind::Block(b)
        | ExprKind::Unsafe(b)
        | ExprKind::Wrapping(b)
        | ExprKind::Comptime(b)
        | ExprKind::QuoteExpr(b) => {
            subst_block_params(b, subst);
        }
        _ => {}
    }
}

pub(super) fn subst_block_params(blk: &mut Block, subst: &BTreeMap<String, Expr>) {
    for s in &mut blk.stmts {
        match s {
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::LetRecord { value, .. } => subst_expr_params(value, subst),
            Stmt::Assign { target, value, .. } => {
                subst_expr_params(target, subst);
                subst_expr_params(value, subst);
            }
            Stmt::Return { value: Some(e), .. }
            | Stmt::Assert { cond: e, .. }
            | Stmt::Expr { expr: e, .. } => subst_expr_params(e, subst),
            Stmt::While { cond, body, .. } => {
                subst_expr_params(cond, subst);
                subst_block_params(body, subst);
            }
            Stmt::For { iter, step, body, .. } => {
                subst_expr_params(iter, subst);
                if let Some(se) = step {
                    subst_expr_params(se, subst);
                }
                subst_block_params(body, subst);
            }
            Stmt::Phase { body, .. }
            | Stmt::Defer { body, .. }
            | Stmt::Ghost { body, .. } => {
                subst_block_params(body, subst)
            }
            _ => {}
        }
    }
    if let Some(t) = &mut blk.tail {
        subst_expr_params(t, subst);
    }
}

pub(super) fn subst_ctval_in_block(blk: &mut Block, binding: &str, val: &CtVal) {
    for s in &mut blk.stmts {
        match s {
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::LetRecord { value, .. } => {
                subst_ctval_in_expr(value, binding, val)
            }
            Stmt::Assign { target, value, .. } => {
                subst_ctval_in_expr(target, binding, val);
                subst_ctval_in_expr(value, binding, val);
            }
            Stmt::Return { value: Some(e), .. }
            | Stmt::Assert { cond: e, .. }
            | Stmt::Expr { expr: e, .. } => subst_ctval_in_expr(e, binding, val),
            Stmt::While { cond, body, .. } => {
                subst_ctval_in_expr(cond, binding, val);
                subst_ctval_in_block(body, binding, val);
            }
            Stmt::For { iter, step, body, .. } => {
                subst_ctval_in_expr(iter, binding, val);
                if let Some(se) = step {
                    subst_ctval_in_expr(se, binding, val);
                }
                subst_ctval_in_block(body, binding, val);
            }
            Stmt::Phase { body, .. }
            | Stmt::Defer { body, .. }
            | Stmt::Ghost { body, .. } => {
                subst_ctval_in_block(body, binding, val)
            }
            _ => {}
        }
    }
    if let Some(t) = &mut blk.tail {
        subst_ctval_in_expr(t, binding, val);
    }
}

fn resolve_ctval_field_chain<'a>(
    expr: &Expr,
    binding: &str,
    val: &'a CtVal,
) -> Option<&'a CtVal> {
    match &expr.kind {
        ExprKind::Ident(b) if b == binding => Some(val),
        ExprKind::Field { target, field } => {
            let parent = resolve_ctval_field_chain(target, binding, val)?;
            match parent {
                CtVal::Record { fields, .. } => fields.get(field),
                _ => None,
            }
        }
        _ => None,
    }
}

pub(super) fn subst_ctval_in_expr(expr: &mut Expr, binding: &str, val: &CtVal) {
    // Support `get_field(obj, f)` -> `obj.<f.name>` inside `comptime for f in fields_of[T]()`!
    if let ExprKind::Call { callee, args } = &expr.kind {
        if let ExprKind::Ident(fname) = &callee.kind {
            if fname == "get_field" && args.len() == 2 {
                if let ExprKind::Ident(b) = &args[1].value.kind {
                    if b == binding {
                        if let CtVal::Record { fields, .. } = val {
                            if let Some(CtVal::Text(field_name)) = fields.get("name") {
                                let mut obj = args[0].value.clone();
                                subst_ctval_in_expr(&mut obj, binding, val);
                                expr.kind = ExprKind::Field {
                                    target: Box::new(obj),
                                    field: field_name.clone(),
                                };
                                return;
                            }
                        }
                    }
                }
            }
        }
    }
    // Support arbitrary nested field access `row.field` / `row.sub.field` -> direct constant literal!
    if matches!(&expr.kind, ExprKind::Field { .. }) {
        if let Some(fv) = resolve_ctval_field_chain(expr, binding, val) {
            if let Ok(lit) = ctval_to_ast_expr(fv, expr.span) {
                *expr = lit;
                return;
            }
        }
    }
    if let ExprKind::Ident(b) = &expr.kind {
        if b == binding {
            if let Ok(lit) = ctval_to_ast_expr(val, expr.span) {
                *expr = lit;
                return;
            }
        }
    }
    match &mut expr.kind {
        ExprKind::Binary { left, right, .. } => {
            subst_ctval_in_expr(left, binding, val);
            subst_ctval_in_expr(right, binding, val);
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Await(inner)
        | ExprKind::Old(inner)
        | ExprKind::Try(inner)
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::ArrayRepeat { value: inner, .. }
        | ExprKind::Field { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::GenericInst { expr: inner, .. } => subst_ctval_in_expr(inner, binding, val),
        ExprKind::Call { callee, args } => {
            subst_ctval_in_expr(callee, binding, val);
            for a in args {
                subst_ctval_in_expr(&mut a.value, binding, val);
            }
        }
        ExprKind::MacroCall { args, .. } => {
            for a in args {
                subst_ctval_in_expr(a, binding, val);
            }
        }
        ExprKind::Index { target, index } => {
            subst_ctval_in_expr(target, binding, val);
            subst_ctval_in_expr(index, binding, val);
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => {
            for e in es {
                subst_ctval_in_expr(e, binding, val);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                subst_ctval_in_expr(v, binding, val);
            }
        }
        ExprKind::If { cond, then_block, else_branch }
        | ExprKind::ComptimeIf { cond, then_block, else_branch } => {
            subst_ctval_in_expr(cond, binding, val);
            subst_ctval_in_block(then_block, binding, val);
            if let Some(eb) = else_branch {
                subst_ctval_in_expr(eb, binding, val);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
            subst_ctval_in_block(b, binding, val)
        }
        ExprKind::Match { scrutinee, arms } => {
            subst_ctval_in_expr(scrutinee, binding, val);
            for a in arms {
                if let Some(g) = &mut a.guard {
                    subst_ctval_in_expr(g, binding, val);
                }
                subst_ctval_in_expr(&mut a.body, binding, val);
            }
        }
        _ => {}
    }
}

pub(super) fn quick_infer_expr_ty(
    ctx: &ComptimeContext,
    expr: &Expr,
    var_types: &BTreeMap<String, TypeExpr>,
) -> TypeExpr {
    let mk = |n: &str| TypeExpr::Named {
        name: n.into(),
        version: None,
        args: Vec::new(),
        span: expr.span,
    };
    match &expr.kind {
        ExprKind::Int(_) => mk("Int"),
        ExprKind::Float(_) => mk("Float"),
        ExprKind::Bool(_) => mk("Bool"),
        ExprKind::Str(_) => mk("Text"),
        ExprKind::Ident(s) => {
            if let Some(t) = var_types.get(s) {
                return t.clone();
            }
            if ctx.records.contains_key(s)
                || ctx.enums.contains_key(s)
                || ctx.aliases.contains_key(s)
            {
                return mk(s);
            }
            mk("Int")
        }
        ExprKind::RecordLit { name, .. } => mk(name),
        ExprKind::Cast { ty, .. } => ty.clone(),
        ExprKind::TryCast { ty, .. } => TypeExpr::Named {
            name: "Option".into(),
            version: None,
            args: vec![ty.clone()],
            span: expr.span,
        },
        ExprKind::MatchPred { .. } => mk("Bool"),
        ExprKind::List(es) => {
            let et = es
                .first()
                .map(|e| quick_infer_expr_ty(ctx, e, var_types))
                .unwrap_or_else(|| mk("Any"));
            TypeExpr::Named {
                name: "List".into(),
                version: None,
                args: vec![et],
                span: expr.span,
            }
        }
        ExprKind::Tuple(es) => TypeExpr::Tuple(
            es.iter()
                .map(|e| quick_infer_expr_ty(ctx, e, var_types))
                .collect(),
            expr.span,
        ),
        ExprKind::Call { callee, .. } => {
            if let ExprKind::Ident(fname) = &callee.kind {
                if let Some(f) = ctx.fns.get(fname) {
                    if let Some(rt) = &f.ret_ty {
                        return rt.clone();
                    }
                }
            }
            mk("Any")
        }
        _ => mk("Any"),
    }
}

pub(super) fn extract_simple_int_bounds(pred: &Expr) -> Option<(i128, i128)> {
    let mut lo = i128::MIN / 2;
    let mut hi = i128::MAX / 2;
    pub(super) fn visit(e: &Expr, lo: &mut i128, hi: &mut i128) -> bool {
        match &e.kind {
            ExprKind::Binary { op: BinOp::And, left, right } => {
                visit(left, lo, hi) && visit(right, lo, hi)
            }
            ExprKind::Binary { op, left, right } => {
                let const_val = |x: &Expr| -> Option<i128> {
                    match &x.kind {
                        ExprKind::Int(n) => Some(*n as i128),
                        ExprKind::Unary { op: UnOp::Neg, expr } => match &expr.kind {
                            ExprKind::Int(n) => Some(-(*n as i128)),
                            _ => None,
                        },
                        _ => None,
                    }
                };
                let is_self = |x: &Expr| matches!(&x.kind, ExprKind::Ident(s) if s == "self");
                if is_self(left) {
                    if let Some(c) = const_val(right) {
                        match op {
                            BinOp::Ge => *lo = (*lo).max(c),
                            BinOp::Gt => *lo = (*lo).max(c + 1),
                            BinOp::Le => *hi = (*hi).min(c),
                            BinOp::Lt => *hi = (*hi).min(c - 1),
                            BinOp::Eq => {
                                *lo = (*lo).max(c);
                                *hi = (*hi).min(c);
                            }
                            _ => return false,
                        }
                        return true;
                    }
                } else if is_self(right) {
                    if let Some(c) = const_val(left) {
                        match op {
                            BinOp::Le => *lo = (*lo).max(c),
                            BinOp::Lt => *lo = (*lo).max(c + 1),
                            BinOp::Ge => *hi = (*hi).min(c),
                            BinOp::Gt => *hi = (*hi).min(c - 1),
                            BinOp::Eq => {
                                *lo = (*lo).max(c);
                                *hi = (*hi).min(c);
                            }
                            _ => return false,
                        }
                        return true;
                    }
                }
                false
            }
            _ => false,
        }
    }
    if visit(pred, &mut lo, &mut hi) && lo <= hi {
        Some((lo, hi))
    } else {
        None
    }
}

pub(crate) fn format_expr_src(expr: &Expr) -> String {
    match &expr.kind {
        ExprKind::Int(n) => n.to_string(),
        ExprKind::UnitValue { value, unit } => format!("{} {}", value, unit),
        ExprKind::Float(x) => {
            let s = format!("{}", x);
            if s.contains('.') { s } else { format!("{}.0", s) }
        }
        ExprKind::Bool(b) => if *b { "true".into() } else { "false".into() },
        ExprKind::Str(s) => format!("{:?}", s),
        ExprKind::Ident(s) => s.clone(),
        ExprKind::Field { target, field } => format!("{}.{}", format_expr_src(target), field),
        ExprKind::TupleIndex { target, index } => format!("{}.{}", format_expr_src(target), index),
        ExprKind::Index { target, index } => {
            format!("{}[{}]", format_expr_src(target), format_expr_src(index))
        }
        ExprKind::Unary { op, expr: inner } => {
            let sym = match op {
                UnOp::Neg => "-",
                UnOp::Not => "!",
                UnOp::BitNot => "~",
            };
            format!("({}{})", sym, format_expr_src(inner))
        }
        ExprKind::Binary { op, left, right } => {
            format!(
                "({} {} {})",
                format_expr_src(left),
                op.symbol(),
                format_expr_src(right)
            )
        }
        ExprKind::Call { callee, args } => {
            let a: Vec<String> = args
                .iter()
                .map(|ca| match &ca.name {
                    Some(k) => format!("{} = {}", k, format_expr_src(&ca.value)),
                    None => format_expr_src(&ca.value),
                })
                .collect();
            format!("{}({})", format_expr_src(callee), a.join(", "))
        }
        ExprKind::List(es) => {
            let parts: Vec<String> = es.iter().map(format_expr_src).collect();
            format!("[{}]", parts.join(", "))
        }
        ExprKind::Tuple(es) => {
            let parts: Vec<String> = es.iter().map(format_expr_src).collect();
            format!("({})", parts.join(", "))
        }
        ExprKind::Cast { expr: inner, ty, mode } => match mode {
            CastMode::Proved => format!("{}.as({})", format_expr_src(inner), ty.display_name()),
            CastMode::CheckedTrap => format!("{}.as!({})", format_expr_src(inner), ty.display_name()),
            CastMode::Wrapping => format!("{}.wrapping_as({})", format_expr_src(inner), ty.display_name()),
        },
        ExprKind::TryCast { expr: inner, ty } => {
            format!("{}.as?({})", format_expr_src(inner), ty.display_name())
        }
        ExprKind::RecordLit { name, fields, .. } => {
            let fs: Vec<String> = fields
                .iter()
                .map(|(k, v)| format!("{} = {}", k, format_expr_src(v)))
                .collect();
            format!("{} {{ {} }}", name, fs.join(", "))
        }
        _ => "0".into(),
    }
}

pub(super) fn flatten_attr_id_expr(expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::Ident(s) => Some(s.clone()),
        ExprKind::Field { target, field } => {
            let mut base = flatten_attr_id_expr(target)?;
            base.push('.');
            base.push_str(field);
            Some(base)
        }
        _ => None,
    }
}

pub(super) fn ctval_to_span(val: &CtVal) -> Span {
    if let CtVal::Record { fields, .. } = val {
        let get_u = |k: &str| -> usize {
            match fields.get(k) {
                Some(CtVal::Int(n)) if *n >= 0 => *n as usize,
                _ => 0,
            }
        };
        return Span {
            start: get_u("start"),
            end: get_u("end"),
            line: get_u("line").max(1),
            col: get_u("col").max(1),
            file_id: get_u("file_id") as u32,
        };
    }
    Span::default()
}

pub(super) fn json_escape_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

pub(super) fn merge_comptime_artifact(map: &mut BTreeMap<String, String>, key: String, payload: String) {
    if let Some(existing) = map.get(&key) {
        let et = existing.trim();
        let pt = payload.trim();
        if et.starts_with('[') && et.ends_with(']') && pt.starts_with('[') && pt.ends_with(']') {
            let ei = et[1..et.len() - 1].trim();
            let pi = pt[1..pt.len() - 1].trim();
            let merged = match (ei.is_empty(), pi.is_empty()) {
                (true, _) => pt.to_string(),
                (_, true) => et.to_string(),
                (false, false) => format!("[{},{}]", ei, pi),
            };
            map.insert(key, merged);
            return;
        }
    }
    map.insert(key, payload);
}

pub(super) fn collect_direct_callees(blk: &Block) -> Vec<String> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    collect_callees_block(blk, &mut out, &mut seen);
    out
}

pub(super) fn push_callee(name: String, out: &mut Vec<String>, seen: &mut BTreeSet<String>) {
    if !name.is_empty() && seen.insert(name.clone()) {
        out.push(name);
    }
}

pub(super) fn collect_callees_block(blk: &Block, out: &mut Vec<String>, seen: &mut BTreeSet<String>) {
    for stmt in &blk.stmts {
        match stmt {
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::LetRecord { value, .. }
            | Stmt::Assert { cond: value, .. }
            | Stmt::Expr { expr: value, .. } => collect_callees_expr(value, out, seen),
            Stmt::Assign { target, value, .. } => {
                collect_callees_expr(target, out, seen);
                collect_callees_expr(value, out, seen);
            }
            Stmt::Return { value: Some(v), .. } => collect_callees_expr(v, out, seen),
            Stmt::While { cond, body, .. } => {
                collect_callees_expr(cond, out, seen);
                collect_callees_block(body, out, seen);
            }
            Stmt::For { iter, step, body, .. } => {
                collect_callees_expr(iter, out, seen);
                if let Some(se) = step {
                    collect_callees_expr(se, out, seen);
                }
                collect_callees_block(body, out, seen);
            }
            Stmt::Phase { body, .. }
            | Stmt::Defer { body, .. }
            | Stmt::Ghost { body, .. } => collect_callees_block(body, out, seen),
            _ => {}
        }
    }
    if let Some(tail) = &blk.tail {
        collect_callees_expr(tail, out, seen);
    }
}

pub(super) fn collect_callees_expr(expr: &Expr, out: &mut Vec<String>, seen: &mut BTreeSet<String>) {
    match &expr.kind {
        ExprKind::Call { callee, args } => {
            if let Some(name) = flatten_attr_id_expr(callee) {
                push_callee(name.clone(), out, seen);
                if let Some((_, tail)) = name.rsplit_once('.') {
                    push_callee(tail.to_string(), out, seen);
                }
            } else {
                if let ExprKind::Field { target, field } = &callee.kind {
                    collect_callees_expr(target, out, seen);
                    push_callee(field.clone(), out, seen);
                } else {
                    collect_callees_expr(callee, out, seen);
                }
            }
            for a in args {
                collect_callees_expr(&a.value, out, seen);
            }
        }
        ExprKind::Binary { left, right, .. } => {
            collect_callees_expr(left, out, seen);
            collect_callees_expr(right, out, seen);
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Await(inner)
        | ExprKind::Try(inner)
        | ExprKind::Old(inner)
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::Field { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::GenericInst { expr: inner, .. } => collect_callees_expr(inner, out, seen),
        ExprKind::Index { target, index } => {
            collect_callees_expr(target, out, seen);
            collect_callees_expr(index, out, seen);
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => {
            for e in es {
                collect_callees_expr(e, out, seen);
            }
        }
        ExprKind::ArrayRepeat { value, .. } => collect_callees_expr(value, out, seen),
        ExprKind::Range { start, end } => {
            collect_callees_expr(start, out, seen);
            collect_callees_expr(end, out, seen);
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                collect_callees_expr(v, out, seen);
            }
        }
        ExprKind::If { cond, then_block, else_branch } => {
            collect_callees_expr(cond, out, seen);
            collect_callees_block(then_block, out, seen);
            if let Some(eb) = else_branch {
                collect_callees_expr(eb, out, seen);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_callees_expr(scrutinee, out, seen);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    collect_callees_expr(g, out, seen);
                }
                collect_callees_expr(&arm.body, out, seen);
            }
        }
        ExprKind::Block(blk) | ExprKind::Unsafe(blk) | ExprKind::Wrapping(blk) | ExprKind::Comptime(blk) => {
            collect_callees_block(blk, out, seen);
        }
        ExprKind::Lambda { body, .. } => collect_callees_expr(body, out, seen),
        _ => {}
    }
}

/// Returns `true` if `attrs` carries `@allow(legacy_type_info)` (or `W0455`/`all`/`warnings`).
pub fn has_allow_legacy_type_info(attrs: &[Attr]) -> bool {
    attrs.iter().any(|a| {
        a.name == "allow"
            && a.args.iter().any(|arg| {
                let name = match &arg.value.kind {
                    ExprKind::Ident(s) | ExprKind::Str(s) => Some(s.as_str()),
                    _ => None,
                };
                matches!(
                    name,
                    Some("legacy_type_info" | "W0455" | "w0455" | "all" | "warnings")
                )
            })
    })
}

/// Builds a canonical `W0455` deprecation warning message for procedural layout/type-name calls.
pub fn legacy_type_info_warning_msg(fname: &str) -> Option<(&'static str, &'static str)> {
    match fname {
        "size_of" | "size_of_c" => Some((
            "procedural `size_of[T]()` is deprecated; prefer `T.type.size`",
            "migrate to `T.type.size` (D-76) or suppress with `@allow(legacy_type_info)`",
        )),
        "align_of" | "align_of_c" => Some((
            "procedural `align_of[T]()` is deprecated; prefer `T.type.align`",
            "migrate to `T.type.align` (D-76) or suppress with `@allow(legacy_type_info)`",
        )),
        "offset_of" | "offset_of_c" => Some((
            "procedural `offset_of` is deprecated; prefer `T.type.offset_of(field)`",
            "migrate to `T.type.offset_of(field)` (D-76) or suppress with `@allow(legacy_type_info)`",
        )),
        "type_name" => Some((
            "procedural `type_name[T]()` is deprecated; prefer `T.type.name`",
            "migrate to `T.type.name` (D-76) or suppress with `@allow(legacy_type_info)`",
        )),
        _ => None,
    }
}

/// Scans `program` before comptime folding and records non-fatal `W0455` warnings for deprecated
/// procedural `size_of`, `align_of`, `offset_of`, and `type_name` calls unless suppressed via
/// `@allow(legacy_type_info)` on the enclosing declaration.
pub(super) fn collect_legacy_type_info_warnings(program: &mut Program) {
    let mut user_fns: BTreeSet<String> = BTreeSet::new();
    for item in &program.items {
        if let Item::Fn(f) = item {
            user_fns.insert(f.name.clone());
        }
    }
    let mut seen: BTreeSet<(u32, usize, usize)> = program
        .comptime_diagnostics
        .iter()
        .filter(|d| d.code == "W0455")
        .map(|d| (d.span.file_id, d.span.start, d.span.end))
        .collect();
    let mut out: Vec<ComptimeDiagnostic> = Vec::new();
    for item in &program.items {
        match item {
            Item::Fn(f) => {
                if !has_allow_legacy_type_info(&f.attrs) {
                    for r in &f.requires {
                        scan_legacy_type_info_expr(r, &user_fns, &mut seen, &mut out);
                    }
                    for e in &f.ensures {
                        scan_legacy_type_info_expr(e, &user_fns, &mut seen, &mut out);
                    }
                    scan_legacy_type_info_block(&f.body, &user_fns, &mut seen, &mut out);
                }
            }
            Item::Const(c) => {
                if !has_allow_legacy_type_info(&c.attrs) {
                    scan_legacy_type_info_expr(&c.value, &user_fns, &mut seen, &mut out);
                }
            }
            Item::Impl(imp) => {
                let imp_allow = has_allow_legacy_type_info(&imp.attrs);
                if !imp_allow {
                    for m in &imp.methods {
                        if !has_allow_legacy_type_info(&m.attrs) {
                            for r in &m.requires {
                                scan_legacy_type_info_expr(r, &user_fns, &mut seen, &mut out);
                            }
                            for e in &m.ensures {
                                scan_legacy_type_info_expr(e, &user_fns, &mut seen, &mut out);
                            }
                            scan_legacy_type_info_block(&m.body, &user_fns, &mut seen, &mut out);
                        }
                    }
                }
            }
            Item::ComptimeBlock(blk) => {
                scan_legacy_type_info_block(blk, &user_fns, &mut seen, &mut out);
            }
            Item::Record(r) => {
                if !has_allow_legacy_type_info(&r.attrs) {
                    for p in &r.where_clauses {
                        scan_legacy_type_info_expr(p, &user_fns, &mut seen, &mut out);
                    }
                    for f in &r.fields {
                        if let Some(d) = &f.default {
                            scan_legacy_type_info_expr(d, &user_fns, &mut seen, &mut out);
                        }
                    }
                }
            }
            Item::TypeAlias(ta) => {
                if !has_allow_legacy_type_info(&ta.attrs)
                    && let Some(p) = &ta.predicate
                {
                    scan_legacy_type_info_expr(p, &user_fns, &mut seen, &mut out);
                }
            }
            _ => {}
        }
    }
    program.comptime_diagnostics.extend(out);
}

fn scan_legacy_type_info_block(
    blk: &Block,
    user_fns: &BTreeSet<String>,
    seen: &mut BTreeSet<(u32, usize, usize)>,
    out: &mut Vec<ComptimeDiagnostic>,
) {
    for st in &blk.stmts {
        match st {
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::LetRecord { value, .. } => {
                scan_legacy_type_info_expr(value, user_fns, seen, out);
            }
            Stmt::Assign { target, value, .. } => {
                scan_legacy_type_info_expr(target, user_fns, seen, out);
                scan_legacy_type_info_expr(value, user_fns, seen, out);
            }
            Stmt::Return { value: Some(v), .. } => {
                scan_legacy_type_info_expr(v, user_fns, seen, out);
            }
            Stmt::Assert { cond, proof, .. } => {
                scan_legacy_type_info_expr(cond, user_fns, seen, out);
                if let Some(bb) = proof {
                    scan_legacy_type_info_block(bb, user_fns, seen, out);
                }
            }
            Stmt::While { cond, invariants, decreases, body, .. } => {
                scan_legacy_type_info_expr(cond, user_fns, seen, out);
                for inv in invariants {
                    scan_legacy_type_info_expr(inv, user_fns, seen, out);
                }
                if let Some(dec) = decreases {
                    scan_legacy_type_info_expr(dec, user_fns, seen, out);
                }
                scan_legacy_type_info_block(body, user_fns, seen, out);
            }
            Stmt::For { iter, step, invariants, decreases, body, .. } => {
                scan_legacy_type_info_expr(iter, user_fns, seen, out);
                if let Some(s) = step {
                    scan_legacy_type_info_expr(s, user_fns, seen, out);
                }
                for inv in invariants {
                    scan_legacy_type_info_expr(inv, user_fns, seen, out);
                }
                if let Some(dec) = decreases {
                    scan_legacy_type_info_expr(dec, user_fns, seen, out);
                }
                scan_legacy_type_info_block(body, user_fns, seen, out);
            }
            Stmt::Expr { expr, .. } => {
                scan_legacy_type_info_expr(expr, user_fns, seen, out);
            }
            Stmt::Defer { body, .. }
            | Stmt::Ghost { body, .. }
            | Stmt::Phase { body, .. } => {
                scan_legacy_type_info_block(body, user_fns, seen, out);
            }
            Stmt::Break { value: Some(v), .. } => {
                scan_legacy_type_info_expr(v, user_fns, seen, out);
            }
            Stmt::Return { value: None, .. }
            | Stmt::Break { value: None, .. }
            | Stmt::Continue { .. } => {}
        }
    }
    if let Some(tail) = &blk.tail {
        scan_legacy_type_info_expr(tail, user_fns, seen, out);
    }
}

fn scan_legacy_type_info_expr(
    expr: &Expr,
    user_fns: &BTreeSet<String>,
    seen: &mut BTreeSet<(u32, usize, usize)>,
    out: &mut Vec<ComptimeDiagnostic>,
) {
    match &expr.kind {
        ExprKind::Call { callee, args } => {
            let called_name = match &callee.kind {
                ExprKind::GenericInst { expr: inner, .. } => match &inner.kind {
                    ExprKind::Ident(n) => Some(n.as_str()),
                    _ => None,
                },
                ExprKind::Ident(n) => Some(n.as_str()),
                _ => None,
            };
            if let Some(fname) = called_name
                && !user_fns.contains(fname)
                && let Some((msg, note)) = legacy_type_info_warning_msg(fname)
            {
                let key = (expr.span.file_id, expr.span.start, expr.span.end);
                if seen.insert(key) {
                    out.push(ComptimeDiagnostic {
                        code: "W0455".into(),
                        message: msg.into(),
                        span: expr.span,
                        notes: vec![note.into()],
                        is_warning: true,
                    });
                }
            }
            scan_legacy_type_info_expr(callee, user_fns, seen, out);
            for a in args {
                scan_legacy_type_info_expr(&a.value, user_fns, seen, out);
            }
        }
        ExprKind::Binary { left, right, .. } | ExprKind::Range { start: left, end: right } => {
            scan_legacy_type_info_expr(left, user_fns, seen, out);
            scan_legacy_type_info_expr(right, user_fns, seen, out);
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Try(inner)
        | ExprKind::Await(inner)
        | ExprKind::Old(inner)
        | ExprKind::Field { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::TryCast { expr: inner, .. }
        | ExprKind::GenericInst { expr: inner, .. }
        | ExprKind::ArrayRepeat { value: inner, .. }
        | ExprKind::MatchPred { scrutinee: inner, .. } => {
            scan_legacy_type_info_expr(inner, user_fns, seen, out);
        }
        ExprKind::Index { target, index } => {
            scan_legacy_type_info_expr(target, user_fns, seen, out);
            scan_legacy_type_info_expr(index, user_fns, seen, out);
        }
        ExprKind::If { cond, then_block, else_branch }
        | ExprKind::ComptimeIf { cond, then_block, else_branch } => {
            scan_legacy_type_info_expr(cond, user_fns, seen, out);
            scan_legacy_type_info_block(then_block, user_fns, seen, out);
            if let Some(eb) = else_branch {
                scan_legacy_type_info_expr(eb, user_fns, seen, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            scan_legacy_type_info_expr(scrutinee, user_fns, seen, out);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    scan_legacy_type_info_expr(g, user_fns, seen, out);
                }
                scan_legacy_type_info_expr(&arm.body, user_fns, seen, out);
            }
        }
        ExprKind::Block(b)
        | ExprKind::Unsafe(b)
        | ExprKind::Wrapping(b)
        | ExprKind::Comptime(b)
        | ExprKind::QuoteExpr(b) => {
            scan_legacy_type_info_block(b, user_fns, seen, out);
        }
        ExprKind::ComptimeFor { iter, body, .. } => {
            scan_legacy_type_info_expr(iter, user_fns, seen, out);
            scan_legacy_type_info_block(body, user_fns, seen, out);
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => {
            for e in es {
                scan_legacy_type_info_expr(e, user_fns, seen, out);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                scan_legacy_type_info_expr(v, user_fns, seen, out);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            scan_legacy_type_info_expr(base, user_fns, seen, out);
            for (_, v) in fields {
                scan_legacy_type_info_expr(v, user_fns, seen, out);
            }
        }
        ExprKind::Lambda { body, .. } => {
            scan_legacy_type_info_expr(body, user_fns, seen, out);
        }
        ExprKind::MacroCall { args, .. } => {
            for a in args {
                scan_legacy_type_info_expr(a, user_fns, seen, out);
            }
        }
        _ => {}
    }
}
