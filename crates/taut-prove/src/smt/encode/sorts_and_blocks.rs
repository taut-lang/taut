use super::*;

pub(in crate::smt) fn smt_text_mentions_ident(s: &str, ident: &str) -> bool {
    s.split(|c: char| c == '(' || c == ')' || c.is_whitespace())
        .any(|tok| tok == ident)
}

pub(in crate::smt) fn collect_smt_tokens(s: &str, out: &mut BTreeSet<String>) {
    for tok in s.split(|c: char| c == '(' || c == ')' || c.is_whitespace()) {
        if !tok.is_empty() {
            out.insert(tok.to_string());
        }
    }
}

fn push_smt_ident(s: &str, out: &mut BTreeSet<String>) {
    if s != "_" {
        out.insert(s.to_string());
        out.insert(smt_ident(s));
    }
}

struct SmtIdentsCollector<'a>(&'a mut BTreeSet<String>);

impl<'ast> AstVisitor<'ast> for SmtIdentsCollector<'_> {
    fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
    fn visit_pattern(&mut self, pat: &'ast Pattern) {
        collect_smt_idents_pat(pat, self.0);
    }
    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        match stmt {
            Stmt::Let { name, .. } => push_smt_ident(name, self.0),
            Stmt::LetTuple { names, .. } => names.iter().for_each(|n| push_smt_ident(n, self.0)),
            Stmt::LetRecord { fields, .. } => {
                fields.iter().for_each(|(_, b, _)| push_smt_ident(b, self.0));
            }
            Stmt::Phase { target, .. } => push_smt_ident(target, self.0),
            _ => {}
        }
        walk_stmt(self, stmt);
    }
    fn visit_expr(&mut self, expr: &'ast Expr) {
        match &expr.kind {
            ExprKind::Ident(s) => push_smt_ident(s, self.0),
            ExprKind::Quantifier { var, .. } => push_smt_ident(var, self.0),
            _ => {}
        }
        walk_expr(self, expr);
    }
}

pub(in crate::smt) fn collect_smt_idents_pat(pat: &Pattern, out: &mut BTreeSet<String>) {
    let mut vars = Vec::new();
    taut_syntax::collect_pattern_bound_vars(pat, &mut vars);
    for v in vars {
        push_smt_ident(&v, out);
    }
}

pub(in crate::smt) fn collect_smt_idents_stmts(
    stmts: &[Stmt],
    tail: Option<&Expr>,
    out: &mut BTreeSet<String>,
) {
    let mut v = SmtIdentsCollector(out);
    for s in stmts {
        v.visit_stmt(s);
    }
    if let Some(t) = tail {
        v.visit_expr(t);
    }
}

pub(in crate::smt) fn collect_smt_idents_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    SmtIdentsCollector(out).visit_expr(expr);
}

pub(in crate::smt) fn fresh_smt_binder(prefix: &str, used: &BTreeSet<String>) -> String {
    let mut i = 0usize;
    loop {
        let cand = format!("{}_{}", prefix, i);
        if !used.contains(&cand) {
            return cand;
        }
        i += 1;
    }
}

fn desugar_pure_assign_rhs(
    target_name: &str,
    op: AssignOp,
    value: &Expr,
    span: Span,
) -> Result<Expr, String> {
    let bin = match op {
        AssignOp::Set => return Ok(value.clone()),
        AssignOp::AddSet => BinOp::Add,
        AssignOp::SubSet => BinOp::Sub,
        AssignOp::MulSet => BinOp::Mul,
        _ => return Err("unsupported compound assignment operator in pure SMT function".into()),
    };
    Ok(Expr {
        kind: ExprKind::Binary {
            op: bin,
            left: Box::new(Expr {
                kind: ExprKind::Ident(target_name.to_string()),
                span,
                id: Default::default(),
            }),
            right: Box::new(value.clone()),
        },
        span,
        id: Default::default(),
    })
}

fn stmt_list_always_returns_for_smt(stmts: &[Stmt], tail: Option<&Expr>) -> bool {
    for s in stmts {
        match s {
            Stmt::Return { .. } => return true,
            Stmt::Expr { expr, .. } if expr_always_returns_for_smt(expr) => return true,
            _ => {}
        }
    }
    tail.is_some_and(expr_always_returns_for_smt)
}

fn expr_always_returns_for_smt(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Block(b) => stmt_list_always_returns_for_smt(&b.stmts, b.tail.as_deref()),
        ExprKind::If {
            then_block,
            else_branch: Some(eb),
            ..
        } => {
            stmt_list_always_returns_for_smt(&then_block.stmts, then_block.tail.as_deref())
                && expr_always_returns_for_smt(eb)
        }
        _ => false,
    }
}

fn collect_pure_branch_assigned_outer_stmts(
    stmts: &[Stmt],
    tail: Option<&Expr>,
    shadowed: &mut BTreeSet<String>,
    out: &mut BTreeSet<String>,
    depth: usize,
) -> Result<(), String> {
    if depth > 8 {
        return Err("nested mutating branch depth exceeded in pure SMT function".into());
    }
    for s in stmts {
        match s {
            Stmt::Let { name, .. } => {
                if name != "_" {
                    shadowed.insert(name.clone());
                }
            }
            Stmt::LetRecord { fields, .. } => {
                for (_, b, _) in fields {
                    if b != "_" {
                        shadowed.insert(b.clone());
                    }
                }
            }
            Stmt::Assign { target, op, .. } => {
                let ExprKind::Ident(v) = &target.kind else {
                    return Err("non-ident assignment target in pure SMT branch".into());
                };
                if !matches!(
                    op,
                    AssignOp::Set | AssignOp::AddSet | AssignOp::SubSet | AssignOp::MulSet
                ) {
                    return Err("unsupported compound assign in pure SMT branch".into());
                }
                if !shadowed.contains(v) {
                    out.insert(v.clone());
                }
            }
            Stmt::Expr { expr, .. } => {
                collect_pure_branch_assigned_outer_expr(expr, shadowed, out, depth + 1)?;
            }
            _ => return Err("unsupported statement in pure SMT mutating branch".into()),
        }
    }
    if let Some(t) = tail {
        collect_pure_branch_assigned_outer_expr(t, shadowed, out, depth + 1)?;
    }
    Ok(())
}

fn collect_pure_branch_assigned_outer_expr(
    expr: &Expr,
    shadowed: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
    depth: usize,
) -> Result<(), String> {
    if depth > 8 {
        return Err("nested mutating branch depth exceeded in pure SMT function".into());
    }
    match &expr.kind {
        ExprKind::Block(b) => {
            let mut inner = shadowed.clone();
            collect_pure_branch_assigned_outer_stmts(
                &b.stmts,
                b.tail.as_deref(),
                &mut inner,
                out,
                depth + 1,
            )
        }
        ExprKind::If {
            then_block,
            else_branch,
            ..
        } => {
            let mut then_sh = shadowed.clone();
            collect_pure_branch_assigned_outer_stmts(
                &then_block.stmts,
                then_block.tail.as_deref(),
                &mut then_sh,
                out,
                depth + 1,
            )?;
            if let Some(eb) = else_branch {
                collect_pure_branch_assigned_outer_expr(eb, shadowed, out, depth + 1)?;
            }
            Ok(())
        }
        ExprKind::Try(_) | ExprKind::Unsafe(_) | ExprKind::Wrapping(_) => {
            Err("effectful/wrapping expr in pure SMT mutating branch".into())
        }
        _ => Ok(()),
    }
}

/// Evaluates a pure, loop-free, return-free statement sequence inside a branch and returns, for each
/// `v` in `tracked_outer`, a self-contained SMT term representing `v`'s post-branch value.
/// Strictly respects lexical shadowing (`DEF-231` write-then-shadow safety).
#[allow(clippy::too_many_arguments)]
fn encode_pure_branch_outer_updates(
    stmts: &[Stmt],
    tail: Option<&Expr>,
    tracked_outer: &[String],
    subst: &BTreeMap<String, String>,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
    fn_param_sorts: &BTreeMap<String, Vec<SmtSort>>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
    default_fp: Option<SmtSort>,
    depth: usize,
) -> Result<BTreeMap<String, String>, String> {
    if depth > 8 {
        return Err("pure SMT branch update depth exceeded".into());
    }
    let mut local_subst = subst.clone();
    let mut local_floats = float_vars.clone();
    let mut shadowed: BTreeSet<String> = BTreeSet::new();
    let mut lets: Vec<(String, String)> = Vec::new();
    let mut used: BTreeSet<String> = BTreeSet::new();
    collect_smt_idents_stmts(stmts, tail, &mut used);
    for (k, v) in subst {
        used.insert(k.clone());
        used.insert(smt_ident(k));
        collect_smt_tokens(&subst_val_to_smt(v), &mut used);
    }
    let mut outer_vals: BTreeMap<String, String> = BTreeMap::new();
    for v in tracked_outer {
        let cur = local_subst
            .get(v)
            .map(|s| subst_val_to_smt(s))
            .unwrap_or_else(|| smt_ident(v));
        outer_vals.insert(v.clone(), cur);
    }

    let apply_stmt_expr = |expr: &Expr,
                           local_subst: &mut BTreeMap<String, String>,
                           local_floats: &mut BTreeMap<String, SmtSort>,
                           shadowed: &BTreeSet<String>,
                           lets: &mut Vec<(String, String)>,
                           used: &mut BTreeSet<String>,
                           outer_vals: &mut BTreeMap<String, String>|
     -> Result<(), String> {
        match &expr.kind {
            ExprKind::Block(b) => {
                let mut inner_tracked: Vec<String> = Vec::new();
                for v in tracked_outer {
                    if !shadowed.contains(v) {
                        inner_tracked.push(v.clone());
                    }
                }
                let sub = encode_pure_branch_outer_updates(
                    &b.stmts,
                    b.tail.as_deref(),
                    &inner_tracked,
                    local_subst,
                    local_floats,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                    default_fp,
                    depth + 1,
                )?;
                for v in inner_tracked {
                    if let Some(val_smt) = sub.get(&v) {
                        let fresh = fresh_smt_binder("__tn_bu", used);
                        used.insert(fresh.clone());
                        lets.push((fresh.clone(), val_smt.clone()));
                        local_subst.insert(v.clone(), fresh.clone());
                        outer_vals.insert(v, fresh);
                    }
                }
                Ok(())
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                let c_raw = encode_expr_with_mode(
                    cond,
                    local_subst,
                    local_floats,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                    default_fp,
                    BlockMode::ValueExpr,
                )?;
                let c_smt = coerce_smt_term_to_bool(cond, c_raw);
                let c_bind = fresh_smt_binder("__tn_bc", used);
                used.insert(c_bind.clone());
                lets.push((c_bind.clone(), c_smt));

                let mut inner_tracked: Vec<String> = Vec::new();
                for v in tracked_outer {
                    if !shadowed.contains(v) {
                        inner_tracked.push(v.clone());
                    }
                }
                let then_sub = encode_pure_branch_outer_updates(
                    &then_block.stmts,
                    then_block.tail.as_deref(),
                    &inner_tracked,
                    local_subst,
                    local_floats,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                    default_fp,
                    depth + 1,
                )?;
                let else_sub = if let Some(eb) = else_branch {
                    encode_pure_branch_outer_updates(
                        &[],
                        Some(eb.as_ref()),
                        &inner_tracked,
                        local_subst,
                        local_floats,
                        float_fns,
                        fn_param_sorts,
                        type_aliases,
                        default_fp,
                        depth + 1,
                    )?
                } else {
                    let mut unchanged = BTreeMap::new();
                    for v in &inner_tracked {
                        let cur = local_subst
                            .get(v)
                            .map(|s| subst_val_to_smt(s))
                            .unwrap_or_else(|| smt_ident(v));
                        unchanged.insert(v.clone(), cur);
                    }
                    unchanged
                };
                for v in inner_tracked {
                    let t_s = then_sub
                        .get(&v)
                        .cloned()
                        .unwrap_or_else(|| smt_ident(&v));
                    let e_s = else_sub
                        .get(&v)
                        .cloned()
                        .unwrap_or_else(|| smt_ident(&v));
                    let fresh = fresh_smt_binder("__tn_bphi", used);
                    used.insert(fresh.clone());
                    lets.push((fresh.clone(), format!("(ite {} {} {})", c_bind, t_s, e_s)));
                    local_subst.insert(v.clone(), fresh.clone());
                    outer_vals.insert(v, fresh);
                }
                Ok(())
            }
            _ => {
                // Pure value expression in statement/tail position without mutations: verify encodable.
                let _ = encode_expr_with_mode(
                    expr,
                    local_subst,
                    local_floats,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                    default_fp,
                    BlockMode::ValueExpr,
                )?;
                Ok(())
            }
        }
    };

    for s in stmts {
        match s {
            Stmt::Let { name, value, .. } => {
                let v_smt = encode_expr_with_mode(
                    value,
                    &local_subst,
                    &local_floats,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                    default_fp,
                    BlockMode::ValueExpr,
                )?;
                if name != "_" {
                    let fresh = fresh_smt_binder("__tn_bl", &used);
                    used.insert(fresh.clone());
                    lets.push((fresh.clone(), v_smt));
                    shadowed.insert(name.clone());
                    local_subst.insert(name.clone(), fresh.clone());
                    local_floats.retain(|k, _| !smt_key_matches_var(k, &fresh));
                    if let Some(fs) = expr_float_sort_with_aliases(
                        value,
                        &local_subst,
                        &local_floats,
                        float_fns,
                        type_aliases,
                        default_fp,
                    ) {
                        local_floats.insert(fresh, fs);
                    }
                }
            }
            Stmt::Assign {
                target,
                op,
                value,
                span,
                ..
            } => {
                let ExprKind::Ident(name) = &target.kind else {
                    return Err("non-ident assign target in pure SMT branch".into());
                };
                let rhs = desugar_pure_assign_rhs(name, *op, value, *span)?;
                let v_smt = encode_expr_with_mode(
                    &rhs,
                    &local_subst,
                    &local_floats,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                    default_fp,
                    BlockMode::ValueExpr,
                )?;
                let fresh = fresh_smt_binder("__tn_ba", &used);
                used.insert(fresh.clone());
                lets.push((fresh.clone(), v_smt));
                local_subst.insert(name.clone(), fresh.clone());
                if !shadowed.contains(name) && outer_vals.contains_key(name) {
                    outer_vals.insert(name.clone(), fresh.clone());
                }
            }
            Stmt::Expr { expr, .. } => {
                apply_stmt_expr(
                    expr,
                    &mut local_subst,
                    &mut local_floats,
                    &shadowed,
                    &mut lets,
                    &mut used,
                    &mut outer_vals,
                )?;
            }
            _ => return Err("unsupported statement in pure SMT branch".into()),
        }
    }
    if let Some(t) = tail {
        apply_stmt_expr(
            t,
            &mut local_subst,
            &mut local_floats,
            &shadowed,
            &mut lets,
            &mut used,
            &mut outer_vals,
        )?;
    }

    let mut result = BTreeMap::new();
    for v in tracked_outer {
        let mut term = outer_vals
            .get(v)
            .cloned()
            .unwrap_or_else(|| smt_ident(v));
        for (bname, bval) in lets.iter().rev() {
            term = format!("(let (({} {})) {})", bname, bval, term);
        }
        result.insert(v.clone(), term);
    }
    Ok(result)
}

#[allow(clippy::too_many_arguments)]
pub(in crate::smt) fn encode_stmts(
    stmts: &[Stmt],
    tail: Option<&Expr>,
    subst: &BTreeMap<String, String>,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
    fn_param_sorts: &BTreeMap<String, Vec<SmtSort>>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
    default_fp: Option<SmtSort>,
    mode: BlockMode,
) -> Result<String, String> {
    let Some((first, rest)) = stmts.split_first() else {
        return match tail {
            Some(e) => encode_expr_with_mode(
                e,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                default_fp,
                mode,
            ),
            None => Err("empty block in pure SMT function".into()),
        };
    };
    match first {
        Stmt::Let {
            name, ty, value, ..
        } => {
            let let_int_sk = ty
                .as_ref()
                .and_then(|t| resolve_smt_scalar_kind(t, type_aliases))
                .filter(|sk| sk.is_int())
                .or_else(|| infer_smt_int_scalar_kind(value, subst, type_aliases));
            let let_elem_sk = ty
                .as_ref()
                .and_then(|t| resolve_smt_elem_scalar_kind(t, type_aliases))
                .or_else(|| infer_smt_container_elem_kind(value, subst));
            let v = encode_expr_with_mode(
                value,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                default_fp,
                BlockMode::ValueExpr,
            )?;
            if name == "_" {
                return encode_stmts(
                    rest,
                    tail,
                    subst,
                    float_vars,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                    default_fp,
                    mode,
                );
            }
            let mut next_subst = subst.clone();
            next_subst.retain(|k, _| !smt_key_matches_var(k, name));
            let name_smt = smt_ident(name);
            let captures_subst = next_subst
                .values()
                .any(|val| smt_text_mentions_ident(&subst_val_to_smt(val), &name_smt));
            let binder = if captures_subst {
                let mut used = BTreeSet::new();
                collect_smt_idents_stmts(rest, tail, &mut used);
                for (k, val) in &next_subst {
                    used.insert(k.clone());
                    used.insert(smt_ident(k));
                    collect_smt_tokens(&subst_val_to_smt(val), &mut used);
                }
                let fresh = fresh_smt_binder("__tn_let", &used);
                next_subst.insert(name.clone(), fresh.clone());
                fresh
            } else {
                name_smt
            };
            let mut next_floats = float_vars.clone();
            if captures_subst {
                next_floats.retain(|k, _| !smt_key_matches_var(k, &binder));
            } else {
                next_floats.retain(|k, _| !smt_key_matches_var_or_ident(k, name, &binder));
            }
            if let Some(fs) = expr_float_sort_with_aliases(
                value,
                subst,
                float_vars,
                float_fns,
                type_aliases,
                default_fp,
            ) {
                if !captures_subst {
                    next_floats.insert(name.clone(), fs);
                }
                next_floats.insert(binder.clone(), fs);
            }
            let mut next_int_kinds = clone_active_int_var_kinds();
            if captures_subst {
                next_int_kinds.retain(|k, _| !smt_key_matches_var(k, &binder));
                if let Some(sk) = let_int_sk {
                    next_int_kinds.insert(binder.clone(), sk);
                }
            } else {
                next_int_kinds.retain(|k, _| !smt_key_matches_var_or_ident(k, name, &binder));
                if let Some(sk) = let_int_sk {
                    next_int_kinds.insert(name.clone(), sk);
                    next_int_kinds.insert(binder.clone(), sk);
                }
            }
            let mut next_elem_kinds = clone_active_elem_int_kinds();
            if captures_subst {
                next_elem_kinds.retain(|k, _| !smt_key_matches_var(k, &binder));
                if let Some(esk) = let_elem_sk {
                    next_elem_kinds.insert(binder.clone(), esk);
                }
            } else {
                next_elem_kinds.retain(|k, _| !smt_key_matches_var_or_ident(k, name, &binder));
                if let Some(esk) = let_elem_sk {
                    next_elem_kinds.insert(name.clone(), esk);
                    next_elem_kinds.insert(binder.clone(), esk);
                }
            }
            let let_binders = [name.clone(), binder.clone()];
            let body = with_active_local_binders(&let_binders, || {
                with_active_int_var_kinds(&next_int_kinds, || {
                    with_active_elem_int_kinds(&next_elem_kinds, || {
                        encode_stmts(
                            rest,
                            tail,
                            &next_subst,
                            &next_floats,
                            float_fns,
                            fn_param_sorts,
                            type_aliases,
                            default_fp,
                            mode,
                        )
                    })
                })
            })?;
            Ok(format!("(let (({} {})) {})", binder, v, body))
        }
        Stmt::LetRecord {
            fields,
            value,
            span,
            ..
        } => {
            // Desugar `let Rec { f1 = b1, ... } = val; rest` inline into sequential SMT `let` bindings.
            let mut desugared: Vec<Stmt> = Vec::with_capacity(fields.len() + 1 + rest.len());
            let mut used = BTreeSet::new();
            collect_smt_idents_stmts(rest, tail, &mut used);
            let tmp = fresh_smt_binder("__tn_rec", &used);
            desugared.push(Stmt::Let {
                name: tmp.clone(),
                ty: None,
                value: value.clone(),
                is_mut: false,
                span: *span,
            });
            for (fname, bname, fsp) in fields {
                if bname == "_" {
                    continue;
                }
                desugared.push(Stmt::Let {
                    name: bname.clone(),
                    ty: None,
                    value: Expr {
                        kind: ExprKind::Field {
                            target: Box::new(Expr {
                                kind: ExprKind::Ident(tmp.clone()),
                                span: *fsp,
                                id: Default::default(),
                            }),
                            field: fname.clone(),
                        },
                        span: *fsp,
                        id: Default::default(),
                    },
                    is_mut: false,
                    span: *fsp,
                });
            }
            desugared.extend_from_slice(rest);
            encode_stmts(
                &desugared,
                tail,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                default_fp,
                mode,
            )
        }
        Stmt::Assign {
            target,
            op,
            value,
            span,
            ..
        } => {
            let ExprKind::Ident(name) = &target.kind else {
                return Err("non-ident assignment target in pure SMT function".into());
            };
            let rhs = desugar_pure_assign_rhs(name, *op, value, *span)?;
            let mut desugared = Vec::with_capacity(1 + rest.len());
            desugared.push(Stmt::Let {
                name: name.clone(),
                ty: None,
                value: rhs,
                is_mut: false,
                span: *span,
            });
            desugared.extend_from_slice(rest);
            encode_stmts(
                &desugared,
                tail,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                default_fp,
                mode,
            )
        }
        Stmt::Return { value: Some(e), .. } => {
            if mode == BlockMode::ValueExpr {
                return Err("early return inside value-position expression in SMT".into());
            }
            encode_expr_with_mode(
                e,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                default_fp,
                BlockMode::ValueExpr,
            )
        }
        Stmt::Expr {
            expr:
                Expr {
                    kind: ExprKind::Block(blk),
                    ..
                },
            ..
        } => {
            if mode != BlockMode::ValueExpr
                && stmt_list_always_returns_for_smt(&blk.stmts, blk.tail.as_deref())
            {
                return encode_stmts(
                    &blk.stmts,
                    blk.tail.as_deref(),
                    subst,
                    float_vars,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                    default_fp,
                    BlockMode::MustReturn,
                );
            }
            let mut assigned = BTreeSet::new();
            let mut sh = BTreeSet::new();
            collect_pure_branch_assigned_outer_stmts(
                &blk.stmts,
                blk.tail.as_deref(),
                &mut sh,
                &mut assigned,
                0,
            )?;
            if assigned.len() > 6 {
                return Err("too many assigned variables in pure SMT block".into());
            }
            let tracked: Vec<String> = assigned.into_iter().collect();
            let updates = encode_pure_branch_outer_updates(
                &blk.stmts,
                blk.tail.as_deref(),
                &tracked,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                default_fp,
                0,
            )?;
            let mut used = BTreeSet::new();
            collect_smt_idents_stmts(rest, tail, &mut used);
            for (k, val) in subst {
                used.insert(k.clone());
                used.insert(smt_ident(k));
                collect_smt_tokens(&subst_val_to_smt(val), &mut used);
            }
            let mut next_subst = subst.clone();
            let mut next_floats = float_vars.clone();
            let mut next_int_kinds = clone_active_int_var_kinds();
            let mut bindings: Vec<(String, String)> = Vec::new();
            let mut local_binders: Vec<String> = Vec::new();
            for v in &tracked {
                let fresh = fresh_smt_binder("__tn_blk", &used);
                used.insert(fresh.clone());
                let val_s = updates
                    .get(v)
                    .cloned()
                    .unwrap_or_else(|| smt_ident(v));
                bindings.push((fresh.clone(), val_s));
                local_binders.push(fresh.clone());
                if let Some(&fs) = float_vars.get(v).or_else(|| {
                    subst.get(v).and_then(|sv| float_vars.get(sv))
                }) {
                    next_floats.insert(fresh.clone(), fs);
                }
                if let Some(&sk) = next_int_kinds.get(v).or_else(|| {
                    subst.get(v).and_then(|sv| next_int_kinds.get(sv))
                }) {
                    next_int_kinds.insert(fresh.clone(), sk);
                }
                next_subst.insert(v.clone(), fresh);
            }
            let body = with_active_local_binders(&local_binders, || {
                with_active_int_var_kinds(&next_int_kinds, || {
                    encode_stmts(
                        rest,
                        tail,
                        &next_subst,
                        &next_floats,
                        float_fns,
                        fn_param_sorts,
                        type_aliases,
                        default_fp,
                        mode,
                    )
                })
            })?;
            if bindings.is_empty() {
                Ok(body)
            } else {
                let binds_s = bindings
                    .into_iter()
                    .map(|(k, v)| format!("({} {})", k, v))
                    .collect::<Vec<_>>()
                    .join(" ");
                Ok(format!("(let ({}) {})", binds_s, body))
            }
        }
        Stmt::Expr {
            expr:
                Expr {
                    kind:
                        ExprKind::If {
                            cond,
                            then_block,
                            else_branch,
                        },
                    ..
                },
            ..
        } => {
            if mode == BlockMode::ValueExpr {
                return Err("statement-position if inside value-position block in SMT".into());
            }
            let c = coerce_smt_term_to_bool(
                cond,
                encode_expr_with_mode(
                    cond,
                    subst,
                    float_vars,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                    default_fp,
                    BlockMode::ValueExpr,
                )?,
            );
            let then_always_ret =
                stmt_list_always_returns_for_smt(&then_block.stmts, then_block.tail.as_deref());
            let else_always_ret = else_branch
                .as_deref()
                .is_some_and(expr_always_returns_for_smt);
            if then_always_ret && (else_branch.is_none() || else_always_ret) {
                // Early-return guard or full-returning if/else: both branches return directly.
                let t = encode_stmts(
                    &then_block.stmts,
                    then_block.tail.as_deref(),
                    subst,
                    float_vars,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                    default_fp,
                    BlockMode::MustReturn,
                )?;
                let e = match else_branch {
                    None => encode_stmts(
                        rest,
                        tail,
                        subst,
                        float_vars,
                        float_fns,
                        fn_param_sorts,
                        type_aliases,
                        default_fp,
                        mode,
                    )?,
                    Some(eb) => encode_expr_with_mode(
                        eb,
                        subst,
                        float_vars,
                        float_fns,
                        fn_param_sorts,
                        type_aliases,
                        default_fp,
                        BlockMode::MustReturn,
                    )?,
                };
                return Ok(format!("(ite {} {} {})", c, t, e));
            }
            // Non-returning pure local-variable-mutating `if`: lower via parallel SSA phi bindings!
            let mut assigned = BTreeSet::new();
            let mut then_sh = BTreeSet::new();
            collect_pure_branch_assigned_outer_stmts(
                &then_block.stmts,
                then_block.tail.as_deref(),
                &mut then_sh,
                &mut assigned,
                0,
            )?;
            if let Some(eb) = else_branch {
                let else_sh = BTreeSet::new();
                collect_pure_branch_assigned_outer_expr(eb, &else_sh, &mut assigned, 0)?;
            }
            if assigned.len() > 6 {
                return Err("too many assigned variables in pure SMT if-statement".into());
            }
            let tracked: Vec<String> = assigned.into_iter().collect();
            let then_sub = encode_pure_branch_outer_updates(
                &then_block.stmts,
                then_block.tail.as_deref(),
                &tracked,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                default_fp,
                0,
            )?;
            let else_sub = if let Some(eb) = else_branch {
                encode_pure_branch_outer_updates(
                    &[],
                    Some(eb.as_ref()),
                    &tracked,
                    subst,
                    float_vars,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                    default_fp,
                    0,
                )?
            } else {
                let mut unchanged = BTreeMap::new();
                for v in &tracked {
                    let cur = subst
                        .get(v)
                        .map(|s| subst_val_to_smt(s))
                        .unwrap_or_else(|| smt_ident(v));
                    unchanged.insert(v.clone(), cur);
                }
                unchanged
            };
            let mut used = BTreeSet::new();
            collect_smt_idents_stmts(rest, tail, &mut used);
            for (k, val) in subst {
                used.insert(k.clone());
                used.insert(smt_ident(k));
                collect_smt_tokens(&subst_val_to_smt(val), &mut used);
            }
            let c_bind = fresh_smt_binder("__tn_ifc", &used);
            used.insert(c_bind.clone());
            let mut next_subst = subst.clone();
            let mut next_floats = float_vars.clone();
            let mut next_int_kinds = clone_active_int_var_kinds();
            let mut phi_binds: Vec<(String, String)> = Vec::new();
            let mut local_binders: Vec<String> = vec![c_bind.clone()];
            for v in &tracked {
                let fresh = fresh_smt_binder("__tn_phi", &used);
                used.insert(fresh.clone());
                let t_s = then_sub
                    .get(v)
                    .cloned()
                    .unwrap_or_else(|| smt_ident(v));
                let e_s = else_sub
                    .get(v)
                    .cloned()
                    .unwrap_or_else(|| smt_ident(v));
                phi_binds.push((fresh.clone(), format!("(ite {} {} {})", c_bind, t_s, e_s)));
                local_binders.push(fresh.clone());
                if let Some(&fs) = float_vars.get(v).or_else(|| {
                    subst.get(v).and_then(|sv| float_vars.get(sv))
                }) {
                    next_floats.insert(fresh.clone(), fs);
                }
                if let Some(&sk) = next_int_kinds.get(v).or_else(|| {
                    subst.get(v).and_then(|sv| next_int_kinds.get(sv))
                }) {
                    next_int_kinds.insert(fresh.clone(), sk);
                }
                next_subst.insert(v.clone(), fresh);
            }
            let body = with_active_local_binders(&local_binders, || {
                with_active_int_var_kinds(&next_int_kinds, || {
                    encode_stmts(
                        rest,
                        tail,
                        &next_subst,
                        &next_floats,
                        float_fns,
                        fn_param_sorts,
                        type_aliases,
                        default_fp,
                        mode,
                    )
                })
            })?;
            if phi_binds.is_empty() {
                Ok(body)
            } else {
                let binds_s = phi_binds
                    .into_iter()
                    .map(|(k, v)| format!("({} {})", k, v))
                    .collect::<Vec<_>>()
                    .join(" ");
                Ok(format!("(let (({} {})) (let ({}) {}))", c_bind, c, binds_s, body))
            }
        }
        _ => Err("unsupported statement in pure SMT function".into()),
    }
}

/// Computes the exact decimal representation of `mant * 2^shift` (zero precision loss, zero scientific notation).
pub(in crate::smt) fn big_mul_pow2_dec(mant: u64, shift: u32) -> String {
    const BASE: u64 = 1_000_000_000;
    let mut limbs: Vec<u32> = Vec::new();
    let mut v = mant;
    if v == 0 {
        return "0".into();
    }
    while v > 0 {
        limbs.push((v % BASE) as u32);
        v /= BASE;
    }
    let mut rem = shift;
    while rem > 0 {
        let step = rem.min(28);
        let mult = 1u64 << step;
        let mut carry: u64 = 0;
        for d in &mut limbs {
            let cur = (*d as u64) * mult + carry;
            *d = (cur % BASE) as u32;
            carry = cur / BASE;
        }
        while carry > 0 {
            limbs.push((carry % BASE) as u32);
            carry /= BASE;
        }
        rem -= step;
    }
    let mut s = limbs.pop().unwrap().to_string();
    for d in limbs.into_iter().rev() {
        s.push_str(&format!("{:09}", d));
    }
    s
}

/// Exact SMT-LIB2 `Real` representation of any finite IEEE-754 `f64` (exact dyadic rational,
/// ZERO decimal truncation or scientific notation).
pub(in crate::smt) fn format_smt_real(x: f64) -> Result<String, String> {
    if !x.is_finite() {
        return Err("non-finite float in SMT Real".into());
    }
    if x == 0.0 {
        return Ok("0.0".into());
    }
    let neg = x.is_sign_negative();
    let abs = x.abs();
    let mag = if abs.fract() == 0.0 && abs < 9_007_199_254_740_992.0 {
        format!("{:.1}", abs)
    } else {
        let bits = abs.to_bits();
        let raw_exp = ((bits >> 52) & 0x7ff) as i32;
        let frac = bits & ((1u64 << 52) - 1);
        let (mut mant, mut exp2) = if raw_exp == 0 {
            (frac, 1 - 1023 - 52)
        } else {
            ((1u64 << 52) | frac, raw_exp - 1023 - 52)
        };
        let tz = mant.trailing_zeros() as i32;
        mant >>= tz;
        exp2 += tz;
        if exp2 >= 0 {
            format!("{}.0", big_mul_pow2_dec(mant, exp2 as u32))
        } else {
            format!("(/ {}.0 {}.0)", mant, big_mul_pow2_dec(1, (-exp2) as u32))
        }
    };
    if neg {
        Ok(format!("(- {})", mag))
    } else {
        Ok(mag)
    }
}

/// Bit-exact IEEE-754 SMT-LIB2 literal encoder: encodes `Float64` / `Float32` directly from
/// their exact IEEE-754 bit patterns `(fp #bS #bE #bM)` so tiny literals like `1e-13` are NEVER rounded!
pub(in crate::smt) fn format_fp_literal(x: f64, sort: SmtSort) -> Result<String, String> {
    match sort {
        SmtSort::Float64 => {
            let bits = x.to_bits();
            let sign = (bits >> 63) & 1;
            let exp = (bits >> 52) & 0x7ff;
            let sig = bits & 0x000f_ffff_ffff_ffff;
            Ok(format!("(fp #b{} #b{:011b} #b{:052b})", sign, exp, sig))
        }
        SmtSort::Float32 => {
            let bits = (x as f32).to_bits();
            let sign = (bits >> 31) & 1;
            let exp = (bits >> 23) & 0xff;
            let sig = bits & 0x007f_ffff;
            Ok(format!("(fp #b{} #b{:08b} #b{:023b})", sign, exp, sig))
        }
        _ => format_smt_real(x),
    }
}

pub(in crate::smt) fn coerce_to_float_sort(encoded: String, from: Option<SmtSort>, target: SmtSort) -> String {
    if from == Some(target) {
        return encoded;
    }
    match target {
        SmtSort::Real => match from {
            Some(SmtSort::Float64 | SmtSort::Float32) => format!("(fp.to_real {})", encoded),
            _ => format!("(to_real {})", encoded),
        },
        SmtSort::Float64 => match from {
            Some(SmtSort::Float32 | SmtSort::Real) => format!("((_ to_fp 11 53) RNE {})", encoded),
            _ => format!("((_ to_fp 11 53) RNE (to_real {}))", encoded),
        },
        SmtSort::Float32 => match from {
            Some(SmtSort::Float64 | SmtSort::Real) => format!("((_ to_fp 8 24) RNE {})", encoded),
            _ => format!("((_ to_fp 8 24) RNE (to_real {}))", encoded),
        },
        _ => encoded,
    }
}

pub(in crate::smt) fn split_smt_sexpr_args(sexpr: &str) -> Vec<&str> {
    let trimmed = sexpr.trim();
    let Some(inner) = trimmed.strip_prefix('(').and_then(|s| s.strip_suffix(')')) else {
        return Vec::new();
    };
    let bytes = inner.as_bytes();
    let mut parts = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= bytes.len() {
            break;
        }
        let start = i;
        if bytes[i] == b'(' {
            let mut depth = 0usize;
            while i < bytes.len() {
                if bytes[i] == b'(' {
                    depth += 1;
                } else if bytes[i] == b')' {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        i += 1;
                        break;
                    }
                }
                i += 1;
            }
        } else {
            while i < bytes.len() && !bytes[i].is_ascii_whitespace() && bytes[i] != b'(' && bytes[i] != b')' {
                i += 1;
            }
        }
        if i > start {
            parts.push(&inner[start..i]);
        }
    }
    parts
}

pub(in crate::smt) fn smt_term_float_sort(
    term: &str,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
) -> Option<SmtSort> {
    let t = term.trim();
    if t.is_empty() {
        return None;
    }
    if let Some(&s) = float_vars.get(t).or_else(|| float_vars.get(&smt_ident(t))) {
        if s.is_float_like() {
            return Some(s);
        }
        return None;
    }
    if t.contains('.') && t.parse::<f64>().is_ok() {
        return Some(SmtSort::Real);
    }
    if t.starts_with('(') {
        let parts = split_smt_sexpr_args(t);
        let &head = parts.first()?;
        if let Some(&fs) = float_fns.get(head) {
            return Some(fs);
        }
        if head == "fp" && parts.len() == 4 {
            if parts[2].len() == 13 {
                return Some(SmtSort::Float64);
            }
            if parts[2].len() == 10 {
                return Some(SmtSort::Float32);
            }
        }
        if head == "(_ to_fp 11 53)" {
            return Some(SmtSort::Float64);
        }
        if head == "(_ to_fp 8 24)" {
            return Some(SmtSort::Float32);
        }
        return match head {
            "to_real" | "fp.to_real" => Some(SmtSort::Real),
            "fp.add" | "fp.sub" | "fp.mul" | "fp.div" if parts.len() >= 4 => {
                smt_term_float_sort(parts[2], float_vars, float_fns)
                    .or_else(|| smt_term_float_sort(parts[3], float_vars, float_fns))
            }
            "fp.neg" if parts.len() == 2 => smt_term_float_sort(parts[1], float_vars, float_fns),
            "+" | "-" | "*" | "/" => parts[1..]
                .iter()
                .find_map(|arg| smt_term_float_sort(arg, float_vars, float_fns)),
            "ite" if parts.len() == 4 => smt_term_float_sort(parts[2], float_vars, float_fns)
                .or_else(|| smt_term_float_sort(parts[3], float_vars, float_fns)),
            "let" if parts.len() == 3 => smt_term_float_sort(parts[2], float_vars, float_fns),
            _ => None,
        };
    }
    None
}

pub(in crate::smt) fn block_float_sort(
    blk: &Block,
    subst: &BTreeMap<String, String>,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
    ieee_fp_mode: bool,
    literal_fp: Option<SmtSort>,
) -> Option<SmtSort> {
    let mut cur_subst = subst.clone();
    let mut cur_floats = float_vars.clone();
    for stmt in &blk.stmts {
        match stmt {
            Stmt::Let { name, value, .. } => {
                let fs = expr_float_sort_core(
                    value,
                    &cur_subst,
                    &cur_floats,
                    float_fns,
                    type_aliases,
                    ieee_fp_mode,
                    literal_fp,
                );
                let binder = smt_ident(name);
                cur_subst.retain(|k, _| !smt_key_matches_var_or_ident(k, name, &binder));
                cur_floats.retain(|k, _| !smt_key_matches_var_or_ident(k, name, &binder));
                if let Some(s) = fs {
                    cur_floats.insert(name.clone(), s);
                }
            }
            Stmt::Return { value: Some(e), .. } => {
                return expr_float_sort_core(
                    e,
                    &cur_subst,
                    &cur_floats,
                    float_fns,
                    type_aliases,
                    ieee_fp_mode,
                    literal_fp,
                );
            }
            _ => {}
        }
    }
    blk.tail.as_deref().and_then(|e| {
        expr_float_sort_core(
            e,
            &cur_subst,
            &cur_floats,
            float_fns,
            type_aliases,
            ieee_fp_mode,
            literal_fp,
        )
    })
}

pub fn expr_float_sort(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
    default_fp: Option<SmtSort>,
) -> Option<SmtSort> {
    expr_float_sort_with_aliases(
        expr,
        subst,
        float_vars,
        float_fns,
        &BTreeMap::new(),
        default_fp,
    )
}

pub fn expr_float_sort_with_aliases(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
    default_fp: Option<SmtSort>,
) -> Option<SmtSort> {
    expr_float_sort_core(
        expr,
        subst,
        float_vars,
        float_fns,
        type_aliases,
        default_fp.is_some_and(|s| s.is_fp()),
        default_fp,
    )
}

#[allow(clippy::too_many_arguments)]
pub(in crate::smt) fn expr_float_sort_core(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
    ieee_fp_mode: bool,
    literal_fp: Option<SmtSort>,
) -> Option<SmtSort> {
    match &expr.kind {
        ExprKind::Float(_) => Some(literal_fp.unwrap_or(SmtSort::Real)),
        ExprKind::Ident(s) => {
            if let Some(rep) = subst.get(s) {
                smt_term_float_sort(rep, float_vars, float_fns)
            } else {
                float_vars
                    .get(s)
                    .or_else(|| float_vars.get(&smt_ident(s)))
                    .copied()
                    .filter(|sr| sr.is_float_like())
            }
        }
        ExprKind::Field { target, field } => {
            if let ExprKind::Ident(base) = &target.kind {
                let full = format!("{}.{}", base, field);
                if let Some(rep) = subst.get(&full) {
                    return smt_term_float_sort(rep, float_vars, float_fns);
                }
                if base == "self" {
                    if let Some(prefix) = subst.get("self") {
                        let resolved = format!("{}.{}", prefix, field);
                        return float_vars
                            .get(&resolved)
                            .or_else(|| float_vars.get(&smt_ident(&resolved)))
                            .copied()
                            .filter(|sr| sr.is_float_like());
                    }
                    return float_vars
                        .get(field)
                        .or_else(|| float_vars.get(&smt_ident(field)))
                        .copied()
                        .filter(|sr| sr.is_float_like());
                }
                if let Some(prefix) = subst.get(base) {
                    if !prefix.starts_with('(') {
                        let resolved = format!("{}.{}", prefix, field);
                        return float_vars
                            .get(&resolved)
                            .or_else(|| float_vars.get(&smt_ident(&resolved)))
                            .copied()
                            .filter(|sr| sr.is_float_like());
                    }
                }
                return float_vars
                    .get(&full)
                    .or_else(|| float_vars.get(&smt_ident(&full)))
                    .copied()
                    .filter(|sr| sr.is_float_like());
            }
            if let Some((full, is_raw)) = resolve_smt_field_path(
                &Expr {
                    kind: ExprKind::Field {
                        target: target.clone(),
                        field: field.clone(),
                    },
                    span: expr.span,
                 id: Default::default() },
                subst,
            ) {
                if is_raw {
                    return smt_term_float_sort(&full, float_vars, float_fns);
                }
                return float_vars
                    .get(&full)
                    .or_else(|| float_vars.get(&smt_ident(&full)))
                    .copied()
                    .filter(|sr| sr.is_float_like());
            }
            None
        }
        ExprKind::TupleIndex { .. } => {
            if let Some((full, is_raw)) = resolve_smt_field_path(expr, subst) {
                if is_raw {
                    return smt_term_float_sort(&full, float_vars, float_fns);
                }
                return float_vars
                    .get(&full)
                    .or_else(|| float_vars.get(&smt_ident(&full)))
                    .copied()
                    .filter(|sr| sr.is_float_like());
            }
            None
        }
        ExprKind::Old(inner) => {
            if let Ok(rewritten) = rewrite_old_inner_expr(inner, subst, type_aliases) {
                if let Some(sr) = expr_float_sort_core(
                    &rewritten,
                    subst,
                    float_vars,
                    float_fns,
                    type_aliases,
                    ieee_fp_mode,
                    literal_fp,
                ) {
                    return Some(sr);
                }
            }
            expr_float_sort_core(
                inner,
                subst,
                float_vars,
                float_fns,
                type_aliases,
                ieee_fp_mode,
                literal_fp,
            )
        }
        ExprKind::Unary {
            op: UnOp::Neg,
            expr: inner,
        } => expr_float_sort_core(
            inner,
            subst,
            float_vars,
            float_fns,
            type_aliases,
            ieee_fp_mode,
            literal_fp,
        ),
        ExprKind::Unary { .. } => None,
        ExprKind::Binary { op, left, right } => match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div => {
                let ls = expr_float_sort_core(
                    left,
                    subst,
                    float_vars,
                    float_fns,
                    type_aliases,
                    ieee_fp_mode,
                    None,
                );
                let rs = expr_float_sort_core(
                    right,
                    subst,
                    float_vars,
                    float_fns,
                    type_aliases,
                    ieee_fp_mode,
                    None,
                );
                combine_float_sorts(ls, rs, literal_fp)
            }
            _ => None,
        },
        ExprKind::If {
            then_block,
            else_branch,
            ..
        } => block_float_sort(
            then_block,
            subst,
            float_vars,
            float_fns,
            type_aliases,
            ieee_fp_mode,
            literal_fp,
        )
        .or_else(|| {
            else_branch.as_deref().and_then(|e| {
                expr_float_sort_core(
                    e,
                    subst,
                    float_vars,
                    float_fns,
                    type_aliases,
                    ieee_fp_mode,
                    literal_fp,
                )
            })
        }),
        ExprKind::Block(blk) | ExprKind::Wrapping(blk) => block_float_sort(
            blk,
            subst,
            float_vars,
            float_fns,
            type_aliases,
            ieee_fp_mode,
            literal_fp,
        ),
        ExprKind::Call { callee, .. } => {
            if let ExprKind::Ident(fname) = &callee.kind {
                float_fns
                    .get(fname)
                    .or_else(|| float_fns.get(&smt_ident(fname)))
                    .copied()
            } else {
                None
            }
        }
        ExprKind::Cast { ty, .. } => match resolve_alias_base_name(ty, type_aliases).as_deref() {
            Some("Float32") => Some(if ieee_fp_mode {
                SmtSort::Float32
            } else {
                SmtSort::Real
            }),
            Some("Float" | "Float64") => Some(if ieee_fp_mode {
                SmtSort::Float64
            } else {
                SmtSort::Real
            }),
            _ => None,
        },
        _ => None,
    }
}

pub(in crate::smt) fn combine_float_sorts(
    ls: Option<SmtSort>,
    rs: Option<SmtSort>,
    default_fp: Option<SmtSort>,
) -> Option<SmtSort> {
    match (ls, rs) {
        (Some(SmtSort::Float32), Some(SmtSort::Float32)) => Some(SmtSort::Float32),
        (Some(SmtSort::Float32), Some(SmtSort::Real))
        | (Some(SmtSort::Real), Some(SmtSort::Float32))
        | (Some(SmtSort::Float32), None)
        | (None, Some(SmtSort::Float32)) => Some(SmtSort::Float32),
        (Some(SmtSort::Float64), _) | (_, Some(SmtSort::Float64)) => Some(SmtSort::Float64),
        (Some(SmtSort::Real), _) | (_, Some(SmtSort::Real)) => {
            Some(default_fp.unwrap_or(SmtSort::Real))
        }
        (None, None) => None,
        _ => None,
    }
}

pub fn expr_is_real_in(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
    real_vars: &BTreeSet<String>,
    real_fns: &BTreeSet<String>,
) -> bool {
    let fvars: BTreeMap<String, SmtSort> = real_vars
        .iter()
        .map(|v| (v.clone(), SmtSort::Real))
        .collect();
    let ffns: BTreeMap<String, SmtSort> = real_fns
        .iter()
        .map(|v| (v.clone(), SmtSort::Real))
        .collect();
    expr_float_sort(expr, subst, &fvars, &ffns, None).is_some()
}

std::thread_local! {
    static ACTIVE_SMT_BOOL_VARS: std::cell::RefCell<Option<*const BTreeSet<String>>> =
        const { std::cell::RefCell::new(None) };
    static ACTIVE_SMT_MAP_VARS: std::cell::RefCell<Option<*const BTreeSet<String>>> =
        const { std::cell::RefCell::new(None) };
    static ACTIVE_SMT_NON_REFLEXIVE_EQ_VARS: std::cell::RefCell<Option<*const BTreeSet<String>>> =
        const { std::cell::RefCell::new(None) };
    static ACTIVE_SMT_PTR_WIDTH_BITS: std::cell::Cell<u8> =
        const { std::cell::Cell::new(crate::IntRangeDomain::VALUE_PTR_WIDTH_BITS) };
    static ACTIVE_SMT_ARRAY_ELEM_SORTS: std::cell::RefCell<
        Option<*const BTreeMap<String, SmtArrayElemSort>>,
    > = const { std::cell::RefCell::new(None) };
    static ACTIVE_SMT_VAR_TYPE_NAMES: std::cell::RefCell<
        Option<*const BTreeMap<String, String>>,
    > = const { std::cell::RefCell::new(None) };
}

/// Runs `f` with `var_type_names` installed as the active map from variable/field paths to
/// their Taut nominal type names (used to distinguish `Bytes`/`BytesSlice` `.get(i)` from
/// non-`Bytes` `.get(...)` methods such as `List[UInt8].get`, `BitVec.get`, `Map.get`).
pub(in crate::smt) fn with_active_var_type_names<R>(
    var_type_names: &BTreeMap<String, String>,
    f: impl FnOnce() -> R,
) -> R {
    let ptr: *const BTreeMap<String, String> = var_type_names;
    ACTIVE_SMT_VAR_TYPE_NAMES.with(|cell| {
        let prev = cell.replace(Some(ptr));
        struct Reset<'a>(
            &'a std::cell::RefCell<Option<*const BTreeMap<String, String>>>,
            Option<*const BTreeMap<String, String>>,
        );
        impl Drop for Reset<'_> {
            fn drop(&mut self) {
                self.0.replace(self.1);
            }
        }
        let _guard = Reset(cell, prev);
        f()
    })
}

pub(in crate::smt) fn is_bytes_type_name<'a>(
    mut name: &'a str,
    type_aliases: &'a BTreeMap<String, TypeAliasDecl>,
) -> bool {
    for _ in 0..8 {
        if matches!(name, "Bytes" | "BytesSlice") {
            return true;
        }
        if let Some(ta) = type_aliases.get(name)
            && let TypeExpr::Named { name: base, args, .. } = &ta.base
            && args.is_empty()
        {
            name = base.as_str();
            continue;
        }
        break;
    }
    false
}

pub(in crate::smt) fn is_active_bytes_var(
    target: &Expr,
    subst: &BTreeMap<String, String>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
) -> bool {
    let path = match &target.kind {
        ExprKind::Ident(v) => Some(subst.get(v).cloned().unwrap_or_else(|| v.clone())),
        ExprKind::Field { .. } | ExprKind::TupleIndex { .. } => {
            resolve_smt_field_path(target, subst).map(|(p, _)| p)
        }
        ExprKind::Old(inner) => match &inner.kind {
            ExprKind::Ident(v) => {
                let res = subst.get(v).map(String::as_str).unwrap_or(v.as_str());
                Some(if res.starts_with("old__") {
                    res.to_string()
                } else {
                    format!("old__{}", res)
                })
            }
            ExprKind::Field { .. } | ExprKind::TupleIndex { .. } => {
                resolve_smt_field_path(inner, subst).map(|(p, _)| {
                    if p.starts_with("old__") {
                        p
                    } else {
                        format!("old__{}", p.replace('.', "__"))
                    }
                })
            }
            _ => None,
        },
        _ => None,
    };
    let Some(path) = path else {
        return false;
    };
    let flat = path.replace('.', "__");
    ACTIVE_SMT_VAR_TYPE_NAMES.with(|cell| {
        cell.borrow().is_some_and(|ptr| {
            // SAFETY: `with_active_var_type_names` restores the previous pointer via RAII guard before returning.
            let map = unsafe { &*ptr };
            let tname = map
                .get(&path)
                .or_else(|| map.get(&flat))
                .or_else(|| path.strip_prefix("old__").and_then(|r| map.get(r)));
            tname.is_some_and(|tn| is_bytes_type_name(tn, type_aliases))
        })
    })
}

/// Runs `f` with `sorts` installed as the active exact element sort map for tracked array
/// symbols (`__arr__*`), including `List[Record]` SoA field arrays (`__arr__<flat>__f_<field>`).
pub(in crate::smt) fn with_active_array_elem_sorts<R>(
    sorts: &BTreeMap<String, SmtArrayElemSort>,
    f: impl FnOnce() -> R,
) -> R {
    let ptr: *const BTreeMap<String, SmtArrayElemSort> = sorts;
    ACTIVE_SMT_ARRAY_ELEM_SORTS.with(|cell| {
        let prev = cell.replace(Some(ptr));
        struct Reset<'a>(
            &'a std::cell::RefCell<Option<*const BTreeMap<String, SmtArrayElemSort>>>,
            Option<*const BTreeMap<String, SmtArrayElemSort>>,
        );
        impl Drop for Reset<'_> {
            fn drop(&mut self) {
                self.0.replace(self.1);
            }
        }
        let _guard = Reset(cell, prev);
        f()
    })
}

pub(in crate::smt) fn active_array_elem_sort(name: &str) -> Option<SmtArrayElemSort> {
    ACTIVE_SMT_ARRAY_ELEM_SORTS.with(|cell| {
        cell.borrow().and_then(|ptr| {
            // SAFETY: `with_active_array_elem_sorts` restores the previous pointer via RAII guard before returning.
            let map = unsafe { &*ptr };
            map.get(name)
                .or_else(|| map.get(&smt_ident(name)))
                .cloned()
        })
    })
}

pub(in crate::smt) fn is_soa_field_array_sym(name: &str) -> bool {
    name.starts_with("__arr__") && name.contains("__f_")
}

pub(in crate::smt) fn lookup_array_elem_sort_in_map(
    map: &BTreeMap<String, SmtArrayElemSort>,
    arr_sym: &str,
    subst: &BTreeMap<String, String>,
) -> Option<SmtArrayElemSort> {
    let resolved = subst.get(arr_sym).map(String::as_str).unwrap_or(arr_sym);
    map.get(resolved)
        .or_else(|| map.get(&smt_ident(resolved)))
        .or_else(|| map.get(arr_sym))
        .or_else(|| map.get(&smt_ident(arr_sym)))
        .cloned()
}

pub(in crate::smt) fn resolve_active_expr_array_elem_sort(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
) -> Option<SmtArrayElemSort> {
    match &expr.kind {
        ExprKind::Field { target, field } => {
            let ExprKind::Index { target: arr_t, .. } = &target.kind else {
                return None;
            };
            let ak = if let Some(flat) = flatten_smt_field_path(arr_t, subst) {
                format!("__arr__{}__f_{}", flat, field)
            } else if let ExprKind::Old(inner_arr) = &arr_t.kind {
                let flat = flatten_smt_field_path(inner_arr, subst)?;
                format!("__arr__old__{}__f_{}", flat, field)
            } else {
                return None;
            };
            let resolved = subst.get(&ak).map(String::as_str).unwrap_or(ak.as_str());
            active_array_elem_sort(resolved).or_else(|| active_array_elem_sort(&ak))
        }
        ExprKind::Index { target, .. } => {
            let ak = match &target.kind {
                ExprKind::Ident(v) if v.starts_with("__arr__") => v.clone(),
                ExprKind::Ident(v) => {
                    let v_res = subst.get(v).map(String::as_str).unwrap_or(v.as_str());
                    format!("__arr__{}", v_res.replace('.', "__"))
                }
                ExprKind::Field { .. } => {
                    let flat = flatten_smt_field_path(target, subst)?;
                    format!("__arr__{}", flat)
                }
                ExprKind::Old(inner_t) => {
                    let flat = flatten_smt_field_path(inner_t, subst)?;
                    format!("__arr__old__{}", flat)
                }
                _ => return None,
            };
            let resolved = subst.get(&ak).map(String::as_str).unwrap_or(ak.as_str());
            active_array_elem_sort(resolved).or_else(|| active_array_elem_sort(&ak))
        }
        ExprKind::Call { callee, args }
            if matches!(&callee.kind, ExprKind::Ident(f) if f == "__smt_list_get")
                && args.len() == 3 =>
        {
            if let ExprKind::Ident(arr_ident) = &args[0].value.kind {
                let resolved = subst
                    .get(arr_ident)
                    .map(String::as_str)
                    .unwrap_or(arr_ident.as_str());
                active_array_elem_sort(resolved).or_else(|| active_array_elem_sort(arr_ident))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Runs `f` with `map_vars` installed as the active set of flattened stdlib `Map[Int-repr, Int-repr]`
/// variable/field paths so `.contains_key`, `.has`, `.get`, and `.get_or` encode via
/// `__set__<flat>` (`(Array Int Bool)`) and `__arr__map__<flat>` (`(Array Int Int)`).
pub(in crate::smt) fn with_active_map_vars<R>(
    map_vars: &BTreeSet<String>,
    f: impl FnOnce() -> R,
) -> R {
    let ptr: *const BTreeSet<String> = map_vars;
    ACTIVE_SMT_MAP_VARS.with(|cell| {
        let prev = cell.replace(Some(ptr));
        struct Reset<'a>(
            &'a std::cell::RefCell<Option<*const BTreeSet<String>>>,
            Option<*const BTreeSet<String>>,
        );
        impl Drop for Reset<'_> {
            fn drop(&mut self) {
                self.0.replace(self.1);
            }
        }
        let _guard = Reset(cell, prev);
        f()
    })
}

pub(super) fn is_active_map_var(flat: &str) -> bool {
    ACTIVE_SMT_MAP_VARS.with(|cell| {
        cell.borrow().is_some_and(|ptr| {
            // SAFETY: `with_active_map_vars` restores the previous pointer via RAII guard before returning.
            let set = unsafe { &*ptr };
            set.contains(flat)
        })
    })
}

/// Runs `f` with `non_refl_vars` installed as the active set of generic `PartialEq`-only
/// variables (without `Eq`), so `==`/`!=` on them encode via symmetric non-reflexive
/// `__taut_partial_eq` (`D-80`).
pub(in crate::smt) fn with_active_non_reflexive_eq_vars<R>(
    non_refl_vars: &BTreeSet<String>,
    f: impl FnOnce() -> R,
) -> R {
    let ptr: *const BTreeSet<String> = non_refl_vars;
    ACTIVE_SMT_NON_REFLEXIVE_EQ_VARS.with(|cell| {
        let prev = cell.replace(Some(ptr));
        struct Reset<'a>(
            &'a std::cell::RefCell<Option<*const BTreeSet<String>>>,
            Option<*const BTreeSet<String>>,
        );
        impl Drop for Reset<'_> {
            fn drop(&mut self) {
                self.0.replace(self.1);
            }
        }
        let _guard = Reset(cell, prev);
        f()
    })
}

pub(super) fn is_active_non_reflexive_eq_var(name: &str) -> bool {
    ACTIVE_SMT_NON_REFLEXIVE_EQ_VARS.with(|cell| {
        cell.borrow().is_some_and(|ptr| {
            // SAFETY: `with_active_non_reflexive_eq_vars` restores the previous pointer via RAII guard before returning.
            let set = unsafe { &*ptr };
            set.contains(name)
        })
    })
}

pub(in crate::smt) fn with_active_ptr_width_bits<R>(ptr_width_bits: u8, f: impl FnOnce() -> R) -> R {
    let eff = if ptr_width_bits == 32 { 32 } else { 64 };
    ACTIVE_SMT_PTR_WIDTH_BITS.with(|cell| {
        let prev = cell.replace(eff);
        struct Reset<'a>(&'a std::cell::Cell<u8>, u8);
        impl Drop for Reset<'_> {
            fn drop(&mut self) {
                self.0.set(self.1);
            }
        }
        let _guard = Reset(cell, prev);
        f()
    })
}

pub(in crate::smt) fn active_smt_ptr_width_bits() -> u8 {
    ACTIVE_SMT_PTR_WIDTH_BITS.with(|cell| cell.get())
}

/// Runs `f` with `bool_vars` installed as the active set of SMT `Bool`-sorted variables,
/// allowing sort alignment when legacy untyped `List[Bool]` indexing (`flags[i]`, encoded as SMT
/// `Int`) is compared against or merged with a `Bool` variable.
pub(in crate::smt) fn with_active_bool_vars<R>(
    bool_vars: &BTreeSet<String>,
    f: impl FnOnce() -> R,
) -> R {
    let ptr: *const BTreeSet<String> = bool_vars;
    ACTIVE_SMT_BOOL_VARS.with(|cell| {
        let prev = cell.replace(Some(ptr));
        struct Reset<'a>(
            &'a std::cell::RefCell<Option<*const BTreeSet<String>>>,
            Option<*const BTreeSet<String>>,
        );
        impl Drop for Reset<'_> {
            fn drop(&mut self) {
                self.0.replace(self.1);
            }
        }
        let _guard = Reset(cell, prev);
        f()
    })
}

pub(super) fn is_active_bool_var(name: &str) -> bool {
    ACTIVE_SMT_BOOL_VARS.with(|cell| {
        cell.borrow().is_some_and(|ptr| {
            // SAFETY: `with_active_bool_vars` restores the previous pointer via RAII guard before returning.
            let set = unsafe { &*ptr };
            set.contains(name)
        })
    })
}

/// Returns `true` when `expr` encodes to an SMT `Int` term even when Taut types it as `Bool`
/// (e.g. untyped `List[Bool]` indexing `flags[i]` in standalone `taut-prove` queries without
/// `array_elem_sorts`, which lowers via `(Array Int Int)` with `0`/`1`).
/// Typed `SmtArrayElemSort::Bool` and `SmtArrayElemSort::Adt(_)` arrays already produce native
/// SMT `Bool` / `TautAdt_*` terms and MUST NOT be coerced with `(not (= ... 0))`.
pub(in crate::smt) fn expr_encodes_as_int_in_bool_ctx_with_subst(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
) -> bool {
    match &expr.kind {
        ExprKind::Index { .. } => !matches!(
            resolve_active_expr_array_elem_sort(expr, subst),
            Some(SmtArrayElemSort::Bool | SmtArrayElemSort::Adt(_))
        ),
        ExprKind::Call { callee, .. }
            if matches!(&callee.kind, ExprKind::Ident(f) if f == "__smt_list_get") =>
        {
            !matches!(
                resolve_active_expr_array_elem_sort(expr, subst),
                Some(SmtArrayElemSort::Bool | SmtArrayElemSort::Adt(_))
            )
        }
        ExprKind::Block(b) => b
            .tail
            .as_deref()
            .is_some_and(|t| expr_encodes_as_int_in_bool_ctx_with_subst(t, subst)),
        ExprKind::If {
            then_block,
            else_branch,
            ..
        } => {
            let t_int = then_block
                .tail
                .as_deref()
                .is_some_and(|t| expr_encodes_as_int_in_bool_ctx_with_subst(t, subst));
            let e_int = else_branch
                .as_deref()
                .is_some_and(|e| expr_encodes_as_int_in_bool_ctx_with_subst(e, subst));
            t_int && e_int
        }
        _ => false,
    }
}

pub(super) fn expr_encodes_as_bool_term_with_subst(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
) -> bool {
    match &expr.kind {
        ExprKind::Ident(v) => {
            if let Some(rep) = subst.get(v) {
                return rep == "true"
                    || rep == "false"
                    || is_active_bool_var(rep)
                    || is_active_bool_var(&smt_ident(rep));
            }
            is_active_bool_var(v) || is_active_bool_var(&smt_ident(v))
        }
        ExprKind::Field { target, .. } => {
            if matches!(&target.kind, ExprKind::Index { .. }) {
                return matches!(
                    resolve_active_expr_array_elem_sort(expr, subst),
                    Some(SmtArrayElemSort::Bool)
                );
            }
            if let Some((full, is_raw)) = resolve_smt_field_path(expr, subst) {
                if is_raw {
                    return full == "true"
                        || full == "false"
                        || is_active_bool_var(&full)
                        || is_active_bool_var(&smt_ident(&full));
                }
                return is_active_bool_var(&full) || is_active_bool_var(&smt_ident(&full));
            }
            false
        }
        ExprKind::TupleIndex { .. } => {
            if let Some((full, is_raw)) = resolve_smt_field_path(expr, subst) {
                if is_raw {
                    return full == "true"
                        || full == "false"
                        || is_active_bool_var(&full)
                        || is_active_bool_var(&smt_ident(&full));
                }
                return is_active_bool_var(&full) || is_active_bool_var(&smt_ident(&full));
            }
            false
        }
        ExprKind::Index { .. } => matches!(
            resolve_active_expr_array_elem_sort(expr, subst),
            Some(SmtArrayElemSort::Bool)
        ),
        ExprKind::Call { callee, .. }
            if matches!(&callee.kind, ExprKind::Ident(f) if f == "__smt_list_get") =>
        {
            matches!(
                resolve_active_expr_array_elem_sort(expr, subst),
                Some(SmtArrayElemSort::Bool)
            )
        }
        ExprKind::Block(b) | ExprKind::Wrapping(b) => b
            .tail
            .as_deref()
            .is_some_and(|t| expr_encodes_as_bool_term_with_subst(t, subst)),
        ExprKind::If {
            then_block,
            else_branch,
            ..
        } => {
            then_block
                .tail
                .as_deref()
                .is_some_and(|t| expr_encodes_as_bool_term_with_subst(t, subst))
                || else_branch
                    .as_deref()
                    .is_some_and(|e| expr_encodes_as_bool_term_with_subst(e, subst))
        }
        _ => expr_encodes_as_bool_term(expr),
    }
}

pub(super) fn expr_encodes_as_bool_term(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Bool(_) => true,
        ExprKind::Ident(v) => is_active_bool_var(v) || is_active_bool_var(&smt_ident(v)),
        ExprKind::Field { target, .. } => {
            if matches!(&target.kind, ExprKind::Index { .. }) {
                return matches!(
                    resolve_active_expr_array_elem_sort(expr, &BTreeMap::new()),
                    Some(SmtArrayElemSort::Bool)
                );
            }
            if let Some((full, _)) = resolve_smt_field_path(expr, &BTreeMap::new()) {
                return is_active_bool_var(&full) || is_active_bool_var(&smt_ident(&full));
            }
            false
        }
        ExprKind::Index { .. } => matches!(
            resolve_active_expr_array_elem_sort(expr, &BTreeMap::new()),
            Some(SmtArrayElemSort::Bool)
        ),
        ExprKind::Unary { op: UnOp::Not, .. } => true,
        ExprKind::Binary { op, .. } => matches!(
            op,
            BinOp::And
                | BinOp::Or
                | BinOp::Implies
                | BinOp::Eq
                | BinOp::Ne
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
        ),
        ExprKind::Block(b) | ExprKind::Wrapping(b) => b
            .tail
            .as_deref()
            .is_some_and(expr_encodes_as_bool_term),
        ExprKind::If {
            then_block,
            else_branch,
            ..
        } => {
            then_block
                .tail
                .as_deref()
                .is_some_and(expr_encodes_as_bool_term)
                || else_branch
                    .as_deref()
                    .is_some_and(expr_encodes_as_bool_term)
        }
        ExprKind::Call { callee, args } => match &callee.kind {
            ExprKind::Ident(f) => {
                (f == "__smt_list_get"
                    && matches!(
                        resolve_active_expr_array_elem_sort(expr, &BTreeMap::new()),
                        Some(SmtArrayElemSort::Bool)
                    ))
                    || (matches!(
                        f.as_str(),
                        "__smt_set_contains" | "set_contains" | "map_contains"
                    ) && args.len() == 2)
                    || f.starts_with("__taut_tmb__")
                    || (f == "bytes_eq_range" && args.len() == 5)
            }
            ExprKind::Field { field, .. } => {
                matches!(field.as_str(), "contains_key" | "has") && args.len() == 1
            }
            _ => false,
        },
        _ => false,
    }
}

/// Coerces an SMT term produced for `expr` to SMT sort `Bool` when `expr` encodes as `Int`
/// (e.g. untyped `List[Bool]` indexing `flags[i]` -> `(not (= <term> 0))`).
pub(in crate::smt) fn coerce_smt_term_to_bool_with_subst(
    expr: &Expr,
    term: String,
    subst: &BTreeMap<String, String>,
) -> String {
    if expr_encodes_as_int_in_bool_ctx_with_subst(expr, subst) {
        format!("(not (= {} 0))", term)
    } else {
        term
    }
}

pub(in crate::smt) fn coerce_smt_term_to_bool(expr: &Expr, term: String) -> String {
    coerce_smt_term_to_bool_with_subst(expr, term, &BTreeMap::new())
}

pub(super) fn align_bool_int_pair_with_subst(
    le: &Expr,
    l: String,
    re: &Expr,
    r: String,
    subst: &BTreeMap<String, String>,
) -> (String, String) {
    if expr_encodes_as_bool_term_with_subst(le, subst)
        && expr_encodes_as_int_in_bool_ctx_with_subst(re, subst)
    {
        (l, format!("(not (= {} 0))", r))
    } else if expr_encodes_as_bool_term_with_subst(re, subst)
        && expr_encodes_as_int_in_bool_ctx_with_subst(le, subst)
    {
        (format!("(not (= {} 0))", l), r)
    } else {
        (l, r)
    }
}


