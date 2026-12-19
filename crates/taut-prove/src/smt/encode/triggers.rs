use super::*;

#[derive(Debug, Clone)]
struct TriggerCandidate {
    smt_term: String,
    covered_vars: BTreeSet<String>,
    priority: u8,
    depth: usize,
}

fn expr_depth(e: &Expr) -> usize {
    match &e.kind {
        ExprKind::Call { args, .. } => {
            1 + args.iter().map(|a| expr_depth(&a.value)).max().unwrap_or(0)
        }
        ExprKind::Index { target, index } => 1 + expr_depth(target).max(expr_depth(index)),
        ExprKind::Field { target, .. } | ExprKind::TupleIndex { target, .. } => {
            1 + expr_depth(target)
        }
        _ => 1,
    }
}

/// Returns `true` if `expr` is valid as an argument inside an SMT E-matching `:pattern` term:
/// strictly variables, literals, field projections, or clean nested index/function applications
/// containing NO interpreted arithmetic/comparison/boolean/control-flow operators.
fn collect_valid_pattern_arg_vars(
    expr: &Expr,
    bound_set: &BTreeSet<String>,
    shadowed: &BTreeSet<String>,
    out_vars: &mut BTreeSet<String>,
) -> bool {
    match &expr.kind {
        ExprKind::Int(_) | ExprKind::UnitValue { .. } | ExprKind::Bool(_) | ExprKind::Float(_) => {
            true
        }
        ExprKind::Ident(s) => {
            if shadowed.contains(s) {
                return false;
            }
            if bound_set.contains(s) {
                out_vars.insert(s.clone());
            }
            true
        }
        ExprKind::Field { target, .. } | ExprKind::TupleIndex { target, .. } => {
            collect_valid_pattern_arg_vars(target, bound_set, shadowed, out_vars)
        }
        ExprKind::Cast { expr: inner, .. } => {
            collect_valid_pattern_arg_vars(inner, bound_set, shadowed, out_vars)
        }
        ExprKind::Index { target, index } => {
            let target_ok = matches!(&target.kind, ExprKind::Ident(_) | ExprKind::Field { .. })
                && collect_valid_pattern_arg_vars(target, bound_set, shadowed, out_vars);
            target_ok && collect_valid_pattern_arg_vars(index, bound_set, shadowed, out_vars)
        }
        ExprKind::Call { callee, args } => {
            if let ExprKind::Ident(fname) = &callee.kind {
                if !is_triggerable_fn_name(fname) || args.is_empty() {
                    return false;
                }
                args.iter()
                    .all(|a| collect_valid_pattern_arg_vars(&a.value, bound_set, shadowed, out_vars))
            } else {
                false
            }
        }
        // Reject arithmetic (+, -, *, /, %, bitwise), comparisons, boolean ops, if, match, let, quantifiers!
        _ => false,
    }
}

fn is_triggerable_fn_name(fname: &str) -> bool {
    if fname.starts_with("__smt_") || fname.starts_with("bytes_") {
        return false;
    }
    !matches!(
        fname,
        "len"
            | "bytes_len"
            | "is_finite"
            | "float_is_nan"
            | "int_to_float"
            | "float_to_int"
            | "wrapping_add"
            | "wrapping_sub"
            | "wrapping_mul"
            | "popcnt"
            | "clz"
            | "ctz"
            | "Some"
            | "Ok"
            | "Err"
            | "set_contains"
            | "set_insert"
            | "set_remove"
            | "map_get"
            | "map_contains"
    )
}

fn expr_mentions_any_var(expr: &Expr, vars: &BTreeSet<String>, shadowed: &BTreeSet<String>) -> bool {
    struct AnyVarFinder<'a> {
        vars: &'a BTreeSet<String>,
        shadowed: &'a BTreeSet<String>,
        found: bool,
    }
    impl<'ast> AstVisitor<'ast> for AnyVarFinder<'_> {
        fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
        fn visit_pattern(&mut self, _: &'ast Pattern) {}
        fn visit_stmt(&mut self, _: &'ast Stmt) {}
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if self.found {
                return;
            }
            match &expr.kind {
                ExprKind::Ident(s) => {
                    if !self.shadowed.contains(s) && self.vars.contains(s) {
                        self.found = true;
                    }
                }
                ExprKind::Binary { .. }
                | ExprKind::Range { .. }
                | ExprKind::Unary { .. }
                | ExprKind::Cast { .. }
                | ExprKind::TryCast { .. }
                | ExprKind::Old(_)
                | ExprKind::Field { .. }
                | ExprKind::TupleIndex { .. }
                | ExprKind::Index { .. }
                | ExprKind::Call { .. }
                | ExprKind::If { .. } => walk_expr(self, expr),
                _ => {}
            }
        }
    }
    let mut v = AnyVarFinder { vars, shadowed, found: false };
    v.visit_expr(expr);
    v.found
}

fn expr_is_compound_with_bound(
    expr: &Expr,
    bound_set: &BTreeSet<String>,
    shadowed: &BTreeSet<String>,
) -> bool {
    match &expr.kind {
        ExprKind::Ident(_) | ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Float(_) => false,
        ExprKind::Cast { expr: inner, .. } => {
            expr_is_compound_with_bound(inner, bound_set, shadowed)
        }
        _ => expr_mentions_any_var(expr, bound_set, shadowed),
    }
}

/// Scans `body` for calls `f(compound_arg)`, ghost lookups `m.get(compound_arg)` /
/// `s.contains(compound_arg)` / `ms.count(compound_arg)`, or array accesses `arr[compound_idx]`
/// that could form a self-recursive E-matching loop with `f(x)` / `m.get(x)` / `arr[i]`.
fn collect_looping_heads(
    expr: &Expr,
    bound_set: &BTreeSet<String>,
    shadowed: &BTreeSet<String>,
    looping_fns: &mut BTreeSet<String>,
    looping_arrs: &mut BTreeSet<String>,
    looping_ghosts: &mut BTreeSet<(String, String)>,
) {
    struct LoopingHeadVisitor<'a> {
        bound_set: &'a BTreeSet<String>,
        shadowed: BTreeSet<String>,
        looping_fns: &'a mut BTreeSet<String>,
        looping_arrs: &'a mut BTreeSet<String>,
        looping_ghosts: &'a mut BTreeSet<(String, String)>,
    }
    impl<'ast> AstVisitor<'ast> for LoopingHeadVisitor<'_> {
        fn visit_type_expr(&mut self, _: &'ast TypeExpr) {}
        fn visit_pattern(&mut self, _: &'ast Pattern) {}
        fn visit_block(&mut self, blk: &'ast Block) {
            let saved = self.shadowed.clone();
            walk_block(self, blk);
            self.shadowed = saved;
        }
        fn visit_stmt(&mut self, stmt: &'ast Stmt) {
            match stmt {
                Stmt::Let { name, value, .. } => {
                    self.visit_expr(value);
                    self.shadowed.insert(name.clone());
                }
                Stmt::Return { value: Some(e), .. } | Stmt::Expr { expr: e, .. } => {
                    self.visit_expr(e);
                }
                _ => {}
            }
        }
        fn visit_expr(&mut self, expr: &'ast Expr) {
            match &expr.kind {
                ExprKind::Call { callee, args } => {
                    if let ExprKind::Ident(fname) = &callee.kind
                        && args
                            .iter()
                            .any(|a| expr_is_compound_with_bound(&a.value, self.bound_set, &self.shadowed))
                    {
                        self.looping_fns.insert(smt_ident(fname));
                    }
                    if let ExprKind::Field { target, field } = &callee.kind
                        && matches!(field.as_str(), "get" | "contains" | "count")
                        && args.len() == 1
                        && expr_is_compound_with_bound(&args[0].value, self.bound_set, &self.shadowed)
                        && let Some(raw_recv) = raw_smt_field_path(target)
                    {
                        self.looping_ghosts.insert((field.clone(), smt_ident(&raw_recv)));
                    }
                    walk_expr(self, expr);
                }
                ExprKind::Index { target, index } => {
                    if expr_is_compound_with_bound(index, self.bound_set, &self.shadowed)
                        && let Some(raw) = raw_smt_field_path(target)
                    {
                        self.looping_arrs.insert(smt_ident(&raw));
                    }
                    walk_expr(self, expr);
                }
                ExprKind::Quantifier { var, var_ty, lo, hi, body, .. } => {
                    if var_ty.is_none() {
                        self.visit_expr(lo);
                        self.visit_expr(hi);
                    }
                    let saved = self.shadowed.clone();
                    self.shadowed.insert(var.clone());
                    self.visit_expr(body);
                    self.shadowed = saved;
                }
                ExprKind::Binary { .. }
                | ExprKind::Range { .. }
                | ExprKind::Unary { .. }
                | ExprKind::Cast { .. }
                | ExprKind::TryCast { .. }
                | ExprKind::Old(_)
                | ExprKind::Field { .. }
                | ExprKind::TupleIndex { .. }
                | ExprKind::If { .. }
                | ExprKind::Block(_)
                | ExprKind::Wrapping(_) => walk_expr(self, expr),
                _ => {}
            }
        }
    }
    let mut v = LoopingHeadVisitor {
        bound_set,
        shadowed: shadowed.clone(),
        looping_fns,
        looping_arrs,
        looping_ghosts,
    };
    v.visit_expr(expr);
}

#[allow(clippy::too_many_arguments)]
fn encode_pattern_term(
    expr: &Expr,
    subst: &BTreeMap<String, String>,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
    fn_param_sorts: &BTreeMap<String, Vec<SmtSort>>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
    default_fp: Option<SmtSort>,
) -> Result<String, String> {
    match &expr.kind {
        ExprKind::Field { target, field } => {
            if let ExprKind::Index { target: arr_t, index } = &target.kind {
                let idx_s = encode_pattern_term(
                    index,
                    subst,
                    float_vars,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                    None,
                )?;
                let ak = if let Some(flat) = flatten_smt_field_path(arr_t, subst) {
                    format!("__arr__{}__f_{}", flat, field)
                } else if let ExprKind::Old(inner_arr) = &arr_t.kind
                    && let Some(flat) = flatten_smt_field_path(inner_arr, subst)
                {
                    format!("__arr__old__{}__f_{}", flat, field)
                } else {
                    return Err("unsupported SoA index field target in pattern".into());
                };
                let raw_arr = subst.get(&ak).map(String::as_str).unwrap_or(ak.as_str());
                let esort = active_array_elem_sort(raw_arr).or_else(|| active_array_elem_sort(&ak));
                if !matches!(
                    esort,
                    Some(SmtArrayElemSort::Int | SmtArrayElemSort::Bool | SmtArrayElemSort::Adt(_))
                ) {
                    return Err("unsupported SoA field array sort in pattern".into());
                }
                return Ok(format!("(select {} {})", smt_ident(raw_arr), idx_s));
            }
            encode_expr_with_float_env_and_aliases(
                expr,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                default_fp,
            )
        }
        // For array indexing `arr[i]`, emit bare `(select __arr__arr i)` rather than the
        // bounds-guarded `(ite (and ...) (select ...) 0)` wrapper (Z3 rejects `ite` in `:pattern`).
        ExprKind::Index { target, index } => {
            let idx_s = encode_pattern_term(
                index,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                None,
            )?;
            let ak = match &target.kind {
                ExprKind::Ident(v) if v.starts_with("__arr__") => v.clone(),
                ExprKind::Ident(v) => {
                    let v_res = subst.get(v).map(|s| s.as_str()).unwrap_or(v.as_str());
                    format!("__arr__{}", v_res.replace('.', "__"))
                }
                ExprKind::Field { .. } => {
                    let flat = flatten_smt_field_path(target, subst)
                        .ok_or_else(|| "complex array field target in pattern".to_string())?;
                    format!("__arr__{}", flat)
                }
                ExprKind::Old(inner_t) => {
                    let flat = flatten_smt_field_path(inner_t, subst)
                        .ok_or_else(|| "complex old(...) array target in pattern".to_string())?;
                    format!("__arr__old__{}", flat)
                }
                _ => return Err("unsupported index target in pattern".into()),
            };
            let raw_arr = subst.get(&ak).map(String::as_str).unwrap_or(ak.as_str());
            if matches!(
                active_array_elem_sort(raw_arr).or_else(|| active_array_elem_sort(&ak)),
                Some(SmtArrayElemSort::Unsupported)
            ) {
                return Err("unsupported non-SMT array element sort in pattern".into());
            }
            Ok(format!("(select {} {})", smt_ident(raw_arr), idx_s))
        }
        ExprKind::Call { callee, args } => {
            if let ExprKind::Ident(fname) = &callee.kind {
                let mut enc_args = Vec::with_capacity(args.len());
                for a in args {
                    enc_args.push(encode_pattern_term(
                        &a.value,
                        subst,
                        float_vars,
                        float_fns,
                        fn_param_sorts,
                        type_aliases,
                        default_fp,
                    )?);
                }
                if enc_args.is_empty() {
                    Ok(smt_ident(fname))
                } else {
                    Ok(format!("({} {})", smt_ident(fname), enc_args.join(" ")))
                }
            } else {
                encode_expr_with_float_env_and_aliases(
                    expr,
                    subst,
                    float_vars,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                    default_fp,
                )
            }
        }
        _ => encode_expr_with_float_env_and_aliases(
            expr,
            subst,
            float_vars,
            float_fns,
            fn_param_sorts,
            type_aliases,
            default_fp,
        ),
    }
}

fn smt_pattern_term_is_clean(term: &str) -> bool {
    // Reject interpreted arithmetic, boolean connectives, comparisons, `ite`, or `let` inside `:pattern`.
    for bad in [
        "(ite ", "(let ", "(and ", "(or ", "(not ", "(=> ", "(= ", "(< ", "(<= ", "(> ", "(>= ",
        "(+ ", "(- ", "(* ", "(/ ", "(div ", "(mod ", "(forall ", "(exists ",
    ] {
        if term.contains(bad) {
            return false;
        }
    }
    term.starts_with('(') && term.ends_with(')')
}

#[allow(clippy::too_many_arguments)]
fn collect_auto_trigger_candidates(
    expr: &Expr,
    bound_set: &BTreeSet<String>,
    shadowed: &BTreeSet<String>,
    looping_fns: &BTreeSet<String>,
    looping_arrs: &BTreeSet<String>,
    looping_ghosts: &BTreeSet<(String, String)>,
    subst: &BTreeMap<String, String>,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
    fn_param_sorts: &BTreeMap<String, Vec<SmtSort>>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
    default_fp: Option<SmtSort>,
    out: &mut Vec<TriggerCandidate>,
) {
    match &expr.kind {
        ExprKind::Index { target, index } => {
            // Suppress matching-looping array accesses (`arr[i]` alongside `arr[i + 1]`) for
            // BOTH bounded and unbounded quantifiers: a symbolic range guard does not stop Z3
            // E-matching from generating fresh index terms recursively.
            let arr_loops = raw_smt_field_path(target)
                .is_some_and(|p| looping_arrs.contains(&smt_ident(&p)));
            if !arr_loops {
                let mut covered = BTreeSet::new();
                if collect_valid_pattern_arg_vars(target, bound_set, shadowed, &mut covered)
                    && collect_valid_pattern_arg_vars(index, bound_set, shadowed, &mut covered)
                    && !covered.is_empty()
                {
                    if let Ok(term) = encode_pattern_term(
                        expr,
                        subst,
                        float_vars,
                        float_fns,
                        fn_param_sorts,
                        type_aliases,
                        default_fp,
                    ) {
                        if smt_pattern_term_is_clean(&term) {
                            out.push(TriggerCandidate {
                                smt_term: term,
                                covered_vars: covered,
                                priority: 0,
                                depth: expr_depth(expr),
                            });
                        }
                    }
                }
            }
            collect_auto_trigger_candidates(
                index,
                bound_set,
                shadowed,
                looping_fns,
                looping_arrs,
                looping_ghosts,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                default_fp,
                out,
            );
        }
        ExprKind::Call { callee, args } => {
            // Priority 0: Ghost view lookups (`seq.get(i)`, `map.get(k)`, `set.contains(k)`, `ms.count(k)`)
            // guarded against expanding matching loops (`m.get(i)` alongside `m.get(i + 1)`).
            if let ExprKind::Field { target, field } = &callee.kind {
                let ghost_loops = raw_smt_field_path(target)
                    .is_some_and(|p| looping_ghosts.contains(&(field.clone(), smt_ident(&p))));
                if !ghost_loops
                    && matches!(field.as_str(), "get" | "contains" | "count")
                    && args.len() == 1
                    && infer_ghost_view_sort(target, subst, float_vars).is_some()
                {
                    let mut covered = BTreeSet::new();
                    if collect_valid_pattern_arg_vars(target, bound_set, shadowed, &mut covered)
                        && collect_valid_pattern_arg_vars(
                            &args[0].value,
                            bound_set,
                            shadowed,
                            &mut covered,
                        )
                        && !covered.is_empty()
                    {
                        if let Ok(term) = encode_expr_with_float_env_and_aliases(
                            expr,
                            subst,
                            float_vars,
                            float_fns,
                            fn_param_sorts,
                            type_aliases,
                            default_fp,
                        ) {
                            if smt_pattern_term_is_clean(&term) {
                                out.push(TriggerCandidate {
                                    smt_term: term,
                                    covered_vars: covered,
                                    priority: 0,
                                    depth: expr_depth(expr),
                                });
                            }
                        }
                    }
                }
            }
            // Priority 1: Pure function applications `f(args...)` (excluding matching loops)
            if let ExprKind::Ident(fname) = &callee.kind {
                if is_triggerable_fn_name(fname)
                    && !args.is_empty()
                    && !looping_fns.contains(&smt_ident(fname))
                {
                    let mut covered = BTreeSet::new();
                    let all_args_valid = args.iter().all(|a| {
                        collect_valid_pattern_arg_vars(&a.value, bound_set, shadowed, &mut covered)
                    });
                    if all_args_valid && !covered.is_empty() {
                        if let Ok(term) = encode_pattern_term(
                            expr,
                            subst,
                            float_vars,
                            float_fns,
                            fn_param_sorts,
                            type_aliases,
                            default_fp,
                        ) {
                            if smt_pattern_term_is_clean(&term) {
                                out.push(TriggerCandidate {
                                    smt_term: term,
                                    covered_vars: covered,
                                    priority: 1,
                                    depth: expr_depth(expr),
                                });
                            }
                        }
                    }
                }
            }
            for a in args {
                collect_auto_trigger_candidates(
                    &a.value,
                    bound_set,
                    shadowed,
                    looping_fns,
                    looping_arrs,
                    looping_ghosts,
                    subst,
                    float_vars,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                    default_fp,
                    out,
                );
            }
        }
        ExprKind::Binary { left, right, .. } | ExprKind::Range { start: left, end: right } => {
            collect_auto_trigger_candidates(
                left,
                bound_set,
                shadowed,
                looping_fns,
                looping_arrs,
                looping_ghosts,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                default_fp,
                out,
            );
            collect_auto_trigger_candidates(
                right,
                bound_set,
                shadowed,
                looping_fns,
                looping_arrs,
                looping_ghosts,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                default_fp,
                out,
            );
        }
        ExprKind::Field { target, field: _ } => {
            if let ExprKind::Index { target: arr_t, index } = &target.kind {
                let raw_t = match &arr_t.kind {
                    ExprKind::Old(inner) => inner.as_ref(),
                    _ => arr_t.as_ref(),
                };
                let arr_loops = raw_smt_field_path(raw_t)
                    .is_some_and(|p| looping_arrs.contains(&smt_ident(&p)));
                if !arr_loops {
                    let mut covered = BTreeSet::new();
                    if collect_valid_pattern_arg_vars(raw_t, bound_set, shadowed, &mut covered)
                        && collect_valid_pattern_arg_vars(index, bound_set, shadowed, &mut covered)
                        && !covered.is_empty()
                    {
                        if let Ok(term) = encode_pattern_term(
                            expr,
                            subst,
                            float_vars,
                            float_fns,
                            fn_param_sorts,
                            type_aliases,
                            default_fp,
                        ) {
                            if smt_pattern_term_is_clean(&term) {
                                out.push(TriggerCandidate {
                                    smt_term: term,
                                    covered_vars: covered,
                                    priority: 0,
                                    depth: expr_depth(expr),
                                });
                            }
                        }
                    }
                }
                collect_auto_trigger_candidates(
                    index,
                    bound_set,
                    shadowed,
                    looping_fns,
                    looping_arrs,
                    looping_ghosts,
                    subst,
                    float_vars,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                    default_fp,
                    out,
                );
            } else {
                collect_auto_trigger_candidates(
                    target,
                    bound_set,
                    shadowed,
                    looping_fns,
                    looping_arrs,
                    looping_ghosts,
                    subst,
                    float_vars,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                    default_fp,
                    out,
                );
            }
        }
        ExprKind::Unary { expr: i, .. }
        | ExprKind::Cast { expr: i, .. }
        | ExprKind::TryCast { expr: i, .. }
        | ExprKind::Old(i)
        | ExprKind::TupleIndex { target: i, .. } => {
            collect_auto_trigger_candidates(
                i,
                bound_set,
                shadowed,
                looping_fns,
                looping_arrs,
                looping_ghosts,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                default_fp,
                out,
            );
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            collect_auto_trigger_candidates(
                cond,
                bound_set,
                shadowed,
                looping_fns,
                looping_arrs,
                looping_ghosts,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                default_fp,
                out,
            );
            collect_auto_trigger_candidates_block(
                then_block,
                bound_set,
                shadowed,
                looping_fns,
                looping_arrs,
                looping_ghosts,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                default_fp,
                out,
            );
            if let Some(eb) = else_branch {
                collect_auto_trigger_candidates(
                    eb,
                    bound_set,
                    shadowed,
                    looping_fns,
                    looping_arrs,
                    looping_ghosts,
                    subst,
                    float_vars,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                    default_fp,
                    out,
                );
            }
        }
        ExprKind::Block(b) | ExprKind::Wrapping(b) => {
            collect_auto_trigger_candidates_block(
                b,
                bound_set,
                shadowed,
                looping_fns,
                looping_arrs,
                looping_ghosts,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                default_fp,
                out,
            );
        }
        ExprKind::Quantifier { var, body, .. } => {
            let mut sh = shadowed.clone();
            sh.insert(var.clone());
            collect_auto_trigger_candidates(
                body,
                bound_set,
                &sh,
                looping_fns,
                looping_arrs,
                looping_ghosts,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                default_fp,
                out,
            );
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_auto_trigger_candidates_block(
    blk: &Block,
    bound_set: &BTreeSet<String>,
    shadowed: &BTreeSet<String>,
    looping_fns: &BTreeSet<String>,
    looping_arrs: &BTreeSet<String>,
    looping_ghosts: &BTreeSet<(String, String)>,
    subst: &BTreeMap<String, String>,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
    fn_param_sorts: &BTreeMap<String, Vec<SmtSort>>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
    default_fp: Option<SmtSort>,
    out: &mut Vec<TriggerCandidate>,
) {
    let mut sh = shadowed.clone();
    for s in &blk.stmts {
        match s {
            Stmt::Let { name, value, .. } => {
                collect_auto_trigger_candidates(
                    value,
                    bound_set,
                    &sh,
                    looping_fns,
                    looping_arrs,
                    looping_ghosts,
                    subst,
                    float_vars,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                    default_fp,
                    out,
                );
                sh.insert(name.clone());
            }
            Stmt::Return { value: Some(e), .. } | Stmt::Expr { expr: e, .. } => {
                collect_auto_trigger_candidates(
                    e,
                    bound_set,
                    &sh,
                    looping_fns,
                    looping_arrs,
                    looping_ghosts,
                    subst,
                    float_vars,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                    default_fp,
                    out,
                );
            }
            _ => {}
        }
    }
    if let Some(t) = &blk.tail {
        collect_auto_trigger_candidates(
            t,
            bound_set,
            &sh,
            looping_fns,
            looping_arrs,
            looping_ghosts,
            subst,
            float_vars,
            float_fns,
            fn_param_sorts,
            type_aliases,
            default_fp,
            out,
        );
    }
}

/// Selects a deterministic minimal set of SMT trigger terms covering every variable in `bound_set`.
/// Returns `None` if no valid non-looping trigger cover spans all bound variables.
fn select_minimal_trigger_cover(
    mut candidates: Vec<TriggerCandidate>,
    bound_set: &BTreeSet<String>,
) -> Option<Vec<String>> {
    if bound_set.is_empty() || candidates.is_empty() {
        return None;
    }
    // Deduplicate by SMT term, preserving best priority/depth.
    candidates.sort_by(|a, b| {
        a.priority
            .cmp(&b.priority)
            .then_with(|| a.depth.cmp(&b.depth))
            .then_with(|| b.covered_vars.len().cmp(&a.covered_vars.len()))
            .then_with(|| a.smt_term.cmp(&b.smt_term))
    });
    let mut seen_terms = BTreeSet::new();
    candidates.retain(|c| seen_terms.insert(c.smt_term.clone()));

    // Prefer a single trigger term that covers all bound variables.
    if let Some(single) = candidates.iter().find(|c| c.covered_vars == *bound_set) {
        return Some(vec![single.smt_term.clone()]);
    }

    // Greedy minimal multi-trigger set cover.
    let mut uncovered = bound_set.clone();
    let mut chosen = Vec::new();
    while !uncovered.is_empty() {
        let best_idx = candidates
            .iter()
            .enumerate()
            .filter_map(|(idx, c)| {
                let gain = c.covered_vars.intersection(&uncovered).count();
                if gain == 0 {
                    None
                } else {
                    Some((idx, c.priority, c.depth, std::cmp::Reverse(gain), &c.smt_term))
                }
            })
            .min_by(|a, b| {
                a.1.cmp(&b.1)
                    .then_with(|| a.2.cmp(&b.2))
                    .then_with(|| a.3.cmp(&b.3))
                    .then_with(|| a.4.cmp(b.4))
            })
            .map(|(idx, ..)| idx)?;
        let c = candidates.remove(best_idx);
        for v in &c.covered_vars {
            uncovered.remove(v);
        }
        chosen.push(c.smt_term);
    }
    Some(chosen)
}

fn smt_int_const_i128(v: i128) -> String {
    if v < 0 {
        format!("(- {})", v.unsigned_abs())
    } else {
        v.to_string()
    }
}

struct ResolvedQuantifierDomain {
    int_bounds: Option<(i128, i128)>,
    int_sk: Option<taut_syntax::ScalarKind>,
    elem_sk: Option<taut_syntax::ScalarKind>,
    alias_predicates: Vec<(String, Expr)>,
}

std::thread_local! {
    static ACTIVE_ALIAS_PRED_NAMES: std::cell::RefCell<BTreeSet<String>> =
        const { std::cell::RefCell::new(BTreeSet::new()) };
}

fn verify_unrestricted_container_payload(
    owner: &str,
    payload_ty: &TypeExpr,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
) -> Result<(), String> {
    let (inner_ty, inner_preds) = unwrap_smt_type_aliases(payload_ty, type_aliases)?;
    if !inner_preds.is_empty() {
        return Err(format!(
            "refined payload type `{:?}` inside `{}` quantifier binder unsupported in SMT",
            payload_ty, owner
        ));
    }
    match &inner_ty {
        TypeExpr::Named { name, args, .. } if args.is_empty() && name == "Int" => Ok(()),
        _ => Err(format!(
            "restricted payload type `{:?}` inside `{}` quantifier binder unsupported in SMT",
            payload_ty, owner
        )),
    }
}

/// Resolves a typed quantifier binder's domain through up to 16 generic or non-generic alias hops,
/// collecting ALL encountered `(alias_name, where_predicate)` entries and enforcing exact finite
/// bounds for fixed-width integer types (`Int8`..`Int64`, `UInt8`..`UInt64`, `Byte`, `ISize`,
/// `USize`, `Char`) while preserving `Int` as unbounded mathematical integers (Z) per D-08.
/// Fails closed (`Err`) on alias cycles, depth exhaustion (> 16 hops), recursive refinement
/// predicates, restricted `Option`/`Result`/`Ghost*` payload types, or unresolved/non-concrete
/// integer-sorted types (e.g. unresolved generic type parameters `T` or unknown aliases).
fn resolve_quantifier_binder_domain(
    ty: &TypeExpr,
    qsort: SmtSort,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
) -> Result<ResolvedQuantifierDomain, String> {
    let (base_ty, alias_predicates) = unwrap_smt_type_aliases(ty, type_aliases)?;
    if !alias_predicates.is_empty() {
        ACTIVE_ALIAS_PRED_NAMES.with(|cell| -> Result<(), String> {
            let active = cell.borrow();
            if active.len() >= 4 {
                return Err(format!(
                    "nested type alias refinement predicates exceed maximum depth in quantifier binder `{:?}`",
                    ty
                ));
            }
            for (aname, _) in &alias_predicates {
                if active.contains(aname) {
                    return Err(format!(
                        "recursive refinement predicate on type alias `{}` in quantifier binder unsupported in SMT",
                        aname
                    ));
                }
            }
            Ok(())
        })?;
    }
    let elem_sk = resolve_smt_elem_scalar_kind(&base_ty, type_aliases);
    if qsort != SmtSort::Int {
        // Fail closed if `Option[T]`, `Result[T, E]`, or `Ghost*[...]` has wrong arity or carries
        // a fixed-width/refined payload type (e.g. bare `GhostSeq`, `Option[Small]`, `GhostSeq[Small]`).
        if let TypeExpr::Named { name, args, .. } = &base_ty {
            let expected_arity = match name.as_str() {
                "Option" | "GhostSeq" | "GhostSet" | "GhostMultiset" => Some(1),
                "Result" | "GhostMap" => Some(2),
                _ => None,
            };
            if let Some(exp) = expected_arity {
                if args.len() != exp {
                    return Err(format!(
                        "container quantifier binder `{}` requires {} type argument(s), found {}",
                        name,
                        exp,
                        args.len()
                    ));
                }
                for arg in args {
                    verify_unrestricted_container_payload(name, arg, type_aliases)?;
                }
            }
        }
        return Ok(ResolvedQuantifierDomain {
            int_bounds: None,
            int_sk: None,
            elem_sk,
            alias_predicates,
        });
    }
    if let TypeExpr::Named { name, args, .. } = &base_ty
        && args.is_empty()
    {
        if name == "Int" {
            return Ok(ResolvedQuantifierDomain {
                int_bounds: None,
                int_sk: Some(taut_syntax::ScalarKind::I64),
                elem_sk,
                alias_predicates,
            });
        }
        if name == "Char" {
            return Ok(ResolvedQuantifierDomain {
                int_bounds: Some((0, 0x10FFFF)),
                int_sk: None,
                elem_sk,
                alias_predicates,
            });
        }
        if !name.contains('.')
            && let Some(ir) = crate::IntRangeDomain::from_scalar_name(
                name,
                crate::IntRangeDomain::VALUE_PTR_WIDTH_BITS,
            )
        {
            return Ok(ResolvedQuantifierDomain {
                int_bounds: Some((ir.min, ir.max)),
                int_sk: Some(ir.to_scalar_kind()),
                elem_sk,
                alias_predicates,
            });
        }
    }
    Err(format!(
        "unresolved or unsupported integer-sorted quantifier binder type `{:?}` in SMT",
        base_ty
    ))
}

fn format_smt_conj(terms: &[String]) -> String {
    if terms.len() == 1 {
        terms[0].clone()
    } else {
        format!("(and {})", terms.join(" "))
    }
}

fn pred_mentions_binder_ident(preds: &[(String, Expr)], raw_var: &str, raw_v_s: &str) -> bool {
    if preds.is_empty() {
        return false;
    }
    let mut idents = BTreeSet::new();
    for (_, p) in preds {
        collect_smt_idents_expr(p, &mut idents);
    }
    idents.remove("self");
    idents.contains(raw_var) || idents.contains(raw_v_s)
}

#[allow(clippy::too_many_arguments)]
fn encode_alias_domain_guards(
    domain: &ResolvedQuantifierDomain,
    v_s: &str,
    pre_binder_subst: &BTreeMap<String, String>,
    inner_sorts: &BTreeMap<String, SmtSort>,
    inner_int_kinds: &BTreeMap<String, taut_syntax::ScalarKind>,
    inner_elem_kinds: &BTreeMap<String, taut_syntax::ScalarKind>,
    float_fns: &BTreeMap<String, SmtSort>,
    fn_param_sorts: &BTreeMap<String, Vec<SmtSort>>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
    default_fp: Option<SmtSort>,
) -> Result<Vec<String>, String> {
    let mut guards = Vec::new();
    if let Some((d_lo, d_hi)) = domain.int_bounds {
        guards.push(format!("(<= {} {})", smt_int_const_i128(d_lo), v_s));
        guards.push(format!("(<= {} {})", v_s, smt_int_const_i128(d_hi)));
    }
    if !domain.alias_predicates.is_empty() {
        let mut pred_subst = pre_binder_subst.clone();
        pred_subst.insert("self".to_string(), v_s.to_string());
        let added_names: Vec<String> = ACTIVE_ALIAS_PRED_NAMES.with(|cell| {
            let mut active = cell.borrow_mut();
            let mut added = Vec::new();
            for (aname, _) in &domain.alias_predicates {
                if active.insert(aname.clone()) {
                    added.push(aname.clone());
                }
            }
            added
        });
        struct ActiveAliasReset(Vec<String>);
        impl Drop for ActiveAliasReset {
            fn drop(&mut self) {
                ACTIVE_ALIAS_PRED_NAMES.with(|cell| {
                    let mut active = cell.borrow_mut();
                    for name in &self.0 {
                        active.remove(name);
                    }
                });
            }
        }
        let _active_guard = ActiveAliasReset(added_names);
        with_active_int_var_kinds(inner_int_kinds, || {
            with_active_elem_int_kinds(inner_elem_kinds, || -> Result<(), String> {
                for (_, pred) in &domain.alias_predicates {
                    let pred_s = encode_expr_with_float_env_and_aliases(
                        pred,
                        &pred_subst,
                        inner_sorts,
                        float_fns,
                        fn_param_sorts,
                        type_aliases,
                        default_fp,
                    )?;
                    guards.push(coerce_smt_term_to_bool(pred, pred_s));
                }
                Ok(())
            })
        })?;
    }
    Ok(guards)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn encode_quantifier_with_auto_triggers(
    is_forall: bool,
    var: &str,
    var_ty: Option<&TypeExpr>,
    triggers: &[Expr],
    lo: &Expr,
    hi: &Expr,
    body: &Expr,
    subst: &BTreeMap<String, String>,
    float_vars: &BTreeMap<String, SmtSort>,
    float_fns: &BTreeMap<String, SmtSort>,
    fn_param_sorts: &BTreeMap<String, Vec<SmtSort>>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
    default_fp: Option<SmtSort>,
) -> Result<String, String> {
    let qkw = if is_forall { "forall" } else { "exists" };

    // Explicit `@verify.trigger(...)`: preserve user-authored trigger annotations verbatim.
    if !triggers.is_empty() {
        // Encode range endpoints first in the OUTER scope so endpoint capture (e.g.
        // `forall i in 0..i { false }`) is detected BEFORE choosing the SMT binder name!
        let range_bounds = if var_ty.is_none() {
            let lo_s = encode_expr_with_float_env_and_aliases(
                lo,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                default_fp,
            )?;
            let hi_s = encode_expr_with_float_env_and_aliases(
                hi,
                subst,
                float_vars,
                float_fns,
                fn_param_sorts,
                type_aliases,
                default_fp,
            )?;
            Some((lo_s, hi_s))
        } else {
            None
        };
        let qsort = var_ty
            .map(|t| type_to_smt_sort_enum_with_aliases(t, type_aliases))
            .transpose()?
            .unwrap_or(SmtSort::Int);
        let domain = var_ty
            .map(|t| resolve_quantifier_binder_domain(t, qsort, type_aliases))
            .transpose()?;
        let pre_binder_subst = subst.clone();
        let mut inner_subst = subst.clone();
        inner_subst.retain(|k, _| !smt_key_matches_var(k, var));
        let raw_v_s = smt_ident(var);
        let captures_subst = inner_subst
            .values()
            .any(|val| smt_text_mentions_ident(&subst_val_to_smt(val), &raw_v_s));
        let captures_bounds = range_bounds.as_ref().is_some_and(|(lo_s, hi_s)| {
            smt_text_mentions_ident(lo_s, &raw_v_s) || smt_text_mentions_ident(hi_s, &raw_v_s)
        });
        let captures_alias_preds = domain
            .as_ref()
            .is_some_and(|d| pred_mentions_binder_ident(&d.alias_predicates, var, &raw_v_s));
        let is_fresh_renamed = captures_subst || captures_bounds || captures_alias_preds;
        let v_s = if is_fresh_renamed {
            let mut used = BTreeSet::new();
            collect_smt_idents_expr(body, &mut used);
            for t in triggers {
                collect_smt_idents_expr(t, &mut used);
            }
            if let Some(d) = &domain {
                for (_, p) in &d.alias_predicates {
                    collect_smt_idents_expr(p, &mut used);
                }
            }
            for (k, val) in &inner_subst {
                used.insert(k.clone());
                used.insert(smt_ident(k));
                collect_smt_tokens(&subst_val_to_smt(val), &mut used);
            }
            if let Some((lo_s, hi_s)) = &range_bounds {
                collect_smt_tokens(lo_s, &mut used);
                collect_smt_tokens(hi_s, &mut used);
            }
            let fresh = fresh_smt_binder("__tn_q", &used);
            inner_subst.insert(var.to_string(), fresh.clone());
            fresh
        } else {
            raw_v_s
        };
        let mut inner_sorts = float_vars.clone();
        if is_fresh_renamed {
            inner_sorts.retain(|k, _| !smt_key_matches_var(k, &v_s));
            if qsort.is_float_like() || qsort.is_ghost_view() {
                inner_sorts.insert(v_s.clone(), qsort);
            }
        } else if qsort.is_float_like() || qsort.is_ghost_view() {
            inner_sorts.retain(|k, _| !smt_key_matches_var_or_ident(k, var, &v_s));
            inner_sorts.insert(var.to_string(), qsort);
            inner_sorts.insert(v_s.clone(), qsort);
        } else {
            inner_sorts.retain(|k, _| !smt_key_matches_var_or_ident(k, var, &v_s));
        }
        let binder_int_sk = match &domain {
            Some(d) => d.int_sk,
            None => Some(taut_syntax::ScalarKind::I64),
        };
        let mut inner_int_kinds = clone_active_int_var_kinds();
        if is_fresh_renamed {
            inner_int_kinds.retain(|k, _| !smt_key_matches_var(k, &v_s));
            if let Some(sk) = binder_int_sk {
                inner_int_kinds.insert(v_s.clone(), sk);
            }
        } else {
            inner_int_kinds.retain(|k, _| !smt_key_matches_var_or_ident(k, var, &v_s));
            if let Some(sk) = binder_int_sk {
                inner_int_kinds.insert(var.to_string(), sk);
                inner_int_kinds.insert(v_s.clone(), sk);
            }
        }
        let binder_elem_sk = domain.as_ref().and_then(|d| d.elem_sk);
        let mut inner_elem_kinds = clone_active_elem_int_kinds();
        if is_fresh_renamed {
            inner_elem_kinds.retain(|k, _| !smt_key_matches_var(k, &v_s));
            if let Some(esk) = binder_elem_sk {
                inner_elem_kinds.insert(v_s.clone(), esk);
            }
        } else {
            inner_elem_kinds.retain(|k, _| !smt_key_matches_var_or_ident(k, var, &v_s));
            if let Some(esk) = binder_elem_sk {
                inner_elem_kinds.insert(var.to_string(), esk);
                inner_elem_kinds.insert(v_s.clone(), esk);
            }
        }
        let q_binders = [var.to_string(), v_s.clone()];
        let body_s = with_active_local_binders(&q_binders, || {
            with_active_int_var_kinds(&inner_int_kinds, || {
                with_active_elem_int_kinds(&inner_elem_kinds, || {
                    encode_expr_with_float_env_and_aliases(
                        body,
                        &inner_subst,
                        &inner_sorts,
                        float_fns,
                        fn_param_sorts,
                        type_aliases,
                        default_fp,
                    )
                })
            })
        })?;
        let mut binder_guards = Vec::new();
        if let Some((lo_s, hi_s)) = range_bounds {
            binder_guards.push(format!("(<= {} {})", lo_s, v_s));
            binder_guards.push(format!("(< {} {})", v_s, hi_s));
        } else if let Some(d) = &domain {
            binder_guards.extend(encode_alias_domain_guards(
                d,
                &v_s,
                &pre_binder_subst,
                &inner_sorts,
                &inner_int_kinds,
                &inner_elem_kinds,
                float_fns,
                fn_param_sorts,
                type_aliases,
                default_fp,
            )?);
        }
        let guarded_body = if binder_guards.is_empty() {
            body_s
        } else if is_forall {
            format!("(=> {} {})", format_smt_conj(&binder_guards), body_s)
        } else {
            format!("(and {} {})", binder_guards.join(" "), body_s)
        };
        let enc_trigs = with_active_local_binders(&q_binders, || {
            with_active_int_var_kinds(&inner_int_kinds, || {
                with_active_elem_int_kinds(&inner_elem_kinds, || -> Result<Vec<String>, String> {
                    let mut out = Vec::with_capacity(triggers.len());
                    for t in triggers {
                        let enc = if matches!(t.kind, ExprKind::Index { .. }) {
                            encode_pattern_term(
                                t,
                                &inner_subst,
                                &inner_sorts,
                                float_fns,
                                fn_param_sorts,
                                type_aliases,
                                default_fp,
                            )?
                        } else {
                            encode_expr_with_float_env_and_aliases(
                                t,
                                &inner_subst,
                                &inner_sorts,
                                float_fns,
                                fn_param_sorts,
                                type_aliases,
                                default_fp,
                            )?
                        };
                        out.push(enc);
                    }
                    Ok(out)
                })
            })
        })?;
        return Ok(format!(
            "({} (({} {})) (! {} :pattern ({})))",
            qkw,
            v_s,
            qsort.as_str(),
            guarded_body,
            enc_trigs.join(" ")
        ));
    }

    // Auto-Trigger Inference: coalesce consecutive same-polarity un-triggered quantifiers so
    // multi-variable patterns like `forall i in 0..n { forall j in i+1..n { xs[i] <= xs[j] } }`
    // and `forall x Int { forall y Int { f(x, y) >= 0 } }` receive minimal complete `:pattern`s,
    // strictly preserving lexical scoping (never allowing an inner binder to capture any free
    // variable in an outer range guard or substitution!).
    let mut inner_subst = subst.clone();
    let mut inner_sorts = float_vars.clone();
    let mut inner_int_kinds = clone_active_int_var_kinds();
    let mut inner_elem_kinds = clone_active_elem_int_kinds();
    let mut binder_decls: Vec<String> = Vec::new();
    let mut bound_raw_set: BTreeSet<String> = BTreeSet::new();
    let mut bound_smt_set: BTreeSet<String> = BTreeSet::new();
    let mut guards: Vec<String> = Vec::new();
    let mut guard_smt_tokens: BTreeSet<String> = BTreeSet::new();
    let mut coalesced_ranges: Vec<(&Expr, &Expr, BTreeSet<String>)> = Vec::new();

    let mut cur_var = var;
    let mut cur_var_ty = var_ty;
    let mut cur_lo = lo;
    let mut cur_hi = hi;
    let mut cur_body = body;

    loop {
        // Encode range bounds BEFORE removing `cur_var` from `inner_subst` (so `lo`/`hi` can
        // reference earlier coalesced binders like `j in i+1..n` without capturing `cur_var`).
        let range_guard_s = if cur_var_ty.is_none() {
            coalesced_ranges.push((cur_lo, cur_hi, bound_raw_set.clone()));
            let (lo_s, hi_s) = with_active_int_var_kinds(&inner_int_kinds, || {
                with_active_elem_int_kinds(&inner_elem_kinds, || -> Result<(String, String), String> {
                    let lo_s = encode_expr_with_float_env_and_aliases(
                        cur_lo,
                        &inner_subst,
                        &inner_sorts,
                        float_fns,
                        fn_param_sorts,
                        type_aliases,
                        default_fp,
                    )?;
                    let hi_s = encode_expr_with_float_env_and_aliases(
                        cur_hi,
                        &inner_subst,
                        &inner_sorts,
                        float_fns,
                        fn_param_sorts,
                        type_aliases,
                        default_fp,
                    )?;
                    Ok((lo_s, hi_s))
                })
            })?;
            Some((lo_s, hi_s))
        } else {
            None
        };

        let qsort = cur_var_ty
            .map(|t| type_to_smt_sort_enum_with_aliases(t, type_aliases))
            .transpose()?
            .unwrap_or(SmtSort::Int);
        let domain = cur_var_ty
            .map(|t| resolve_quantifier_binder_domain(t, qsort, type_aliases))
            .transpose()?;

        let pre_binder_subst = inner_subst.clone();
        inner_subst.retain(|k, _| !smt_key_matches_var(k, cur_var));
        let raw_v_s = smt_ident(cur_var);
        let collides_with_guard = range_guard_s
            .as_ref()
            .is_some_and(|(lo_s, hi_s)| {
                smt_text_mentions_ident(lo_s, &raw_v_s) || smt_text_mentions_ident(hi_s, &raw_v_s)
            })
            || guard_smt_tokens.contains(&raw_v_s)
            || bound_smt_set.contains(&raw_v_s);
        let captures_subst = inner_subst
            .values()
            .any(|val| smt_text_mentions_ident(&subst_val_to_smt(val), &raw_v_s));
        let captures_alias_preds = domain
            .as_ref()
            .is_some_and(|d| pred_mentions_binder_ident(&d.alias_predicates, cur_var, &raw_v_s));
        let is_fresh_renamed = collides_with_guard || captures_subst || captures_alias_preds;
        let v_s = if is_fresh_renamed {
            let mut used = guard_smt_tokens.clone();
            used.extend(bound_smt_set.iter().cloned());
            collect_smt_idents_expr(cur_body, &mut used);
            if let Some(d) = &domain {
                for (_, p) in &d.alias_predicates {
                    collect_smt_idents_expr(p, &mut used);
                }
            }
            if let Some((lo_s, hi_s)) = &range_guard_s {
                collect_smt_tokens(lo_s, &mut used);
                collect_smt_tokens(hi_s, &mut used);
            }
            for (k, val) in &inner_subst {
                used.insert(k.clone());
                used.insert(smt_ident(k));
                collect_smt_tokens(&subst_val_to_smt(val), &mut used);
            }
            let fresh = fresh_smt_binder("__tn_q", &used);
            inner_subst.insert(cur_var.to_string(), fresh.clone());
            fresh
        } else {
            raw_v_s
        };

        if is_fresh_renamed {
            inner_sorts.retain(|k, _| !smt_key_matches_var(k, &v_s));
            if qsort.is_float_like() || qsort.is_ghost_view() {
                inner_sorts.insert(v_s.clone(), qsort);
            }
        } else if qsort.is_float_like() || qsort.is_ghost_view() {
            inner_sorts.retain(|k, _| !smt_key_matches_var_or_ident(k, cur_var, &v_s));
            inner_sorts.insert(cur_var.to_string(), qsort);
            inner_sorts.insert(v_s.clone(), qsort);
        } else {
            inner_sorts.retain(|k, _| !smt_key_matches_var_or_ident(k, cur_var, &v_s));
        }

        let binder_int_sk = match &domain {
            Some(d) => d.int_sk,
            None => Some(taut_syntax::ScalarKind::I64),
        };
        if is_fresh_renamed {
            inner_int_kinds.retain(|k, _| !smt_key_matches_var(k, &v_s));
            if let Some(sk) = binder_int_sk {
                inner_int_kinds.insert(v_s.clone(), sk);
            }
        } else {
            inner_int_kinds.retain(|k, _| !smt_key_matches_var_or_ident(k, cur_var, &v_s));
            if let Some(sk) = binder_int_sk {
                inner_int_kinds.insert(cur_var.to_string(), sk);
                inner_int_kinds.insert(v_s.clone(), sk);
            }
        }

        let binder_elem_sk = domain.as_ref().and_then(|d| d.elem_sk);
        if is_fresh_renamed {
            inner_elem_kinds.retain(|k, _| !smt_key_matches_var(k, &v_s));
            if let Some(esk) = binder_elem_sk {
                inner_elem_kinds.insert(v_s.clone(), esk);
            }
        } else {
            inner_elem_kinds.retain(|k, _| !smt_key_matches_var_or_ident(k, cur_var, &v_s));
            if let Some(esk) = binder_elem_sk {
                inner_elem_kinds.insert(cur_var.to_string(), esk);
                inner_elem_kinds.insert(v_s.clone(), esk);
            }
        }

        bound_raw_set.insert(cur_var.to_string());
        bound_smt_set.insert(v_s.clone());
        binder_decls.push(format!("({} {})", v_s, qsort.as_str()));
        if let Some((lo_s, hi_s)) = range_guard_s {
            collect_smt_tokens(&lo_s, &mut guard_smt_tokens);
            collect_smt_tokens(&hi_s, &mut guard_smt_tokens);
            guards.push(format!("(<= {} {})", lo_s, v_s));
            guards.push(format!("(< {} {})", v_s, hi_s));
        } else if let Some(d) = &domain {
            let d_guards = encode_alias_domain_guards(
                d,
                &v_s,
                &pre_binder_subst,
                &inner_sorts,
                &inner_int_kinds,
                &inner_elem_kinds,
                float_fns,
                fn_param_sorts,
                type_aliases,
                default_fp,
            )?;
            for g in d_guards {
                collect_smt_tokens(&g, &mut guard_smt_tokens);
                guards.push(g);
            }
        }

        if let ExprKind::Quantifier {
            is_forall: next_fa,
            var: next_var,
            var_ty: next_ty,
            triggers: next_trigs,
            lo: next_lo,
            hi: next_hi,
            body: next_body,
        } = &cur_body.kind
        {
            let next_smt = smt_ident(next_var);
            // Stop coalescing if `next_var` could capture a free variable in any accumulated
            // outer range guard (e.g. `forall i in 0..n { forall n in 0..1 { ... } }`) or
            // collides with an already-collected binder.
            let would_capture_guard = guard_smt_tokens.contains(&next_smt)
                || guard_smt_tokens.contains(next_var);
            if *next_fa == is_forall
                && next_trigs.is_empty()
                && !bound_raw_set.contains(next_var)
                && !bound_smt_set.contains(&next_smt)
                && !would_capture_guard
            {
                cur_var = next_var.as_str();
                cur_var_ty = next_ty.as_deref();
                cur_lo = next_lo.as_ref();
                cur_hi = next_hi.as_ref();
                cur_body = next_body.as_ref();
                continue;
            }
        }
        break;
    }

    let coalesced_binders: Vec<String> = bound_raw_set
        .iter()
        .chain(bound_smt_set.iter())
        .cloned()
        .collect();
    let body_s = with_active_local_binders(&coalesced_binders, || {
        with_active_int_var_kinds(&inner_int_kinds, || {
            with_active_elem_int_kinds(&inner_elem_kinds, || {
                encode_expr_with_float_env_and_aliases(
                    cur_body,
                    &inner_subst,
                    &inner_sorts,
                    float_fns,
                    fn_param_sorts,
                    type_aliases,
                    default_fp,
                )
            })
        })
    })?;

    let guarded_body = if guards.is_empty() {
        body_s
    } else if is_forall {
        format!("(=> {} {})", format_smt_conj(&guards), body_s)
    } else {
        format!("(and {} {})", guards.join(" "), body_s)
    };

    let mut looping_fns = BTreeSet::new();
    let mut looping_arrs = BTreeSet::new();
    let mut looping_ghosts = BTreeSet::new();
    let empty_shadowed = BTreeSet::new();
    // Scan coalesced range bounds in their exact lexical bound scope so expanding accesses
    // like `forall i in 0..n { forall j in 0..xs[i + 1] { xs[i] <= xs[j] } }` suppress triggers.
    for (rlo, rhi, r_bound) in &coalesced_ranges {
        if !r_bound.is_empty() {
            collect_looping_heads(
                rlo,
                r_bound,
                &empty_shadowed,
                &mut looping_fns,
                &mut looping_arrs,
                &mut looping_ghosts,
            );
            collect_looping_heads(
                rhi,
                r_bound,
                &empty_shadowed,
                &mut looping_fns,
                &mut looping_arrs,
                &mut looping_ghosts,
            );
        }
    }
    collect_looping_heads(
        cur_body,
        &bound_raw_set,
        &empty_shadowed,
        &mut looping_fns,
        &mut looping_arrs,
        &mut looping_ghosts,
    );

    let mut candidates = Vec::new();
    with_active_int_var_kinds(&inner_int_kinds, || {
        with_active_elem_int_kinds(&inner_elem_kinds, || {
            collect_auto_trigger_candidates(
                cur_body,
                &bound_raw_set,
                &empty_shadowed,
                &looping_fns,
                &looping_arrs,
                &looping_ghosts,
                &inner_subst,
                &inner_sorts,
                float_fns,
                fn_param_sorts,
                type_aliases,
                default_fp,
                &mut candidates,
            );
        });
    });

    let final_body = match select_minimal_trigger_cover(candidates, &bound_raw_set) {
        Some(pat_terms) => format!("(! {} :pattern ({}))", guarded_body, pat_terms.join(" ")),
        None => guarded_body,
    };

    Ok(format!(
        "({} ({}) {})",
        qkw,
        binder_decls.join(" "),
        final_body
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use taut_syntax::{Item, parse};

    fn parse_aliases_and_goal(src: &str) -> (BTreeMap<String, TypeAliasDecl>, Expr) {
        let prog = parse(src).expect("parse triggers test");
        let mut aliases = BTreeMap::new();
        let mut goal = None;
        for item in prog.items {
            match item {
                Item::TypeAlias(ta) => {
                    aliases.insert(ta.name.clone(), ta);
                }
                Item::Fn(f) => {
                    goal = f.body.tail.map(|b| *b);
                }
                _ => {}
            }
        }
        (aliases, goal.expect("goal expr"))
    }

    #[test]
    fn r26_quantifier_alias_named_args_if_subst_and_container_arity_fail_closed() {
        // 1. Named arg `self = 1` or duplicate positional/named `N` MUST fail closed in SMT encoding!
        for bad_src in [
            "alias At[N] = Int where self == N\nfn g() Bool { exists x At[1, self = 1] { x == 2 } }",
            "alias At[N] = Int where self == N\nfn g() Bool { exists x At[1, N = 2] { x == 2 } }",
            "alias At[N] = Int where self == N\nfn g() Bool { exists x At[N = 1, N = 2] { x == 2 } }",
            "alias At[N] = Int where self == N\nfn g() Bool { exists x At[1, Bogus = 2] { x == 2 } }",
            "alias At[N] = Int where self == N\nfn g() Bool { forall self Int { exists x At[N = self] { x == 2 } } }",
            "alias At[N] = Int where self == N\nfn g() Bool { forall self Int { exists x At[self] { x == 2 } } }",
            "alias CastT[T] = Int where self == 16777217.as!(T).as!(Int)\nfn g() Bool { exists x CastT[Float32] { x == 16777217 } }",
            "alias CastProj[T] = Int where self == 16777217.as!(T.Output).as!(Int)\nfn g() Bool { exists x CastProj[Float32] { x == 16777217 } }",
            "alias CastProj[T] = Int where self == 16777217.as!(T.Output).as!(Int)\nfn g() Bool { exists x CastProj[T] { x == 16777217 } }",
            "alias DynProj[T] = Int where self == 1.as(dyn T.Tr).as!(Int)\nfn g() Bool { exists x DynProj[Float32] { x == 1 } }",
            "alias At[N] = Int where self == N\nalias Forward[T] = At[T.Output]\nfn g() Bool { exists x Forward[Float32] { x == 1 } }",
            "alias At[N] = Int where self == N\nalias Forward[T] = At[T.Output]\nfn g() Bool { exists x Forward[T] { x == 1 } }",
            "alias At[N] = Int where self == N\nalias F[...S Int] = At[S]\nfn g() Bool { exists x F[1, 2] { x == 1 } }",
            "alias Id[X] = X\nalias CastAlias[T] = Int where self == 16777217.as!(Id[T]).as!(Int)\nfn g() Bool { exists x CastAlias[Float32] { x == 16777217 } }",
            "fn g() Bool { exists s GhostSeq { true } }",
            "fn g() Bool { exists m GhostMap[Int] { true } }",
            "alias Small = UInt8 where self <= 100\nfn g() Bool { exists x Option[Small] { true } }",
        ] {
            let (aliases, goal) = parse_aliases_and_goal(bad_src);
            let mut q = SmtQuery::new(BTreeMap::new()).with_type_aliases(aliases);
            assert!(
                q.set_goal_expr(&goal, &BTreeMap::new()).is_err(),
                "expected fail-closed Err for:\n{}",
                bad_src
            );
        }

        // 2. `type AtIf[N] = Int where self == (if true { N } else { 0 })` substitutes `N -> 1` cleanly!
        let (aliases, bad_goal) = parse_aliases_and_goal(
            "alias AtIf[N] = Int where self == (if true { N } else { 0 })\nfn g(N Int) Bool { exists x AtIf[1] { x == 2 } }",
        );
        let mut q_bad = SmtQuery::new(BTreeMap::new()).with_type_aliases(aliases.clone());
        q_bad.declare_int("N");
        q_bad.set_int_var_kind("N", taut_syntax::ScalarKind::I64);
        q_bad.premises.push("(= N 2)".into());
        q_bad.set_goal_expr(&bad_goal, &BTreeMap::new()).unwrap();
        assert!(
            !matches!(q_bad.solve(), SmtOutcome::Proved),
            "AtIf[1] must substitute N -> 1 inside `if` and NEVER prove x == 2 via outer N = 2!"
        );

        let (_, ok_goal) = parse_aliases_and_goal(
            "type AtIf[N] = Int where self == (if true { N } else { 0 })\nfn g() Bool { forall x AtIf[1] { x == 1 } }",
        );
        let mut q_ok = SmtQuery::new(BTreeMap::new()).with_type_aliases(aliases);
        q_ok.set_goal_expr(&ok_goal, &BTreeMap::new()).unwrap();
        assert_eq!(q_ok.solve(), SmtOutcome::Proved);
    }
}
