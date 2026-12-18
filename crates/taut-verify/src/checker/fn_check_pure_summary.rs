use super::*;

pub(super) fn expr_root_ident(expr: &Expr) -> Option<&str> {
    match &expr.kind {
        ExprKind::Ident(s) => Some(s.as_str()),
        ExprKind::Field { target, .. } | ExprKind::Index { target, .. } => expr_root_ident(target),
        _ => None,
    }
}

pub(super) fn format_io_caps(caps: &BTreeSet<String>) -> String {
    if caps.is_empty() {
        "io[]".to_string()
    } else {
        let items: Vec<&str> = caps.iter().map(|s| s.as_str()).collect();
        format!("io[{}]", items.join(", "))
    }
}

/// Maps impure builtins / syscalls to their fine-grained `io[Cap]` capability category.
pub(super) fn builtin_required_io_cap(name: &str) -> Option<&'static str> {
    if matches!(
        name,
        "sys_read_file" | "sys_write_file" | "sys_file_ok" | "read_file" | "write_file"
    ) || name.starts_with("sys_fs_")
    {
        return Some("Fs");
    }
    if name.starts_with("net_")
        || name.starts_with("reactor_")
        || name.starts_with("sys_http_")
        || name.starts_with("sys_tcp_")
        || name.starts_with("sys_udp_")
        || name.starts_with("sys_dns_")
        || name.starts_with("sys_tls_")
        || name.starts_with("sys_unix_")
    {
        return Some("Net");
    }
    if matches!(
        name,
        "time_now_ms"
            | "time_now_ns"
            | "time_unix_secs"
            | "time_local_offset_secs"
            | "thread_sleep_ms"
            | "async_sleep"
            | "async_sleep_cancellable"
    ) || name.starts_with("sys_time_")
    {
        return Some("Clock");
    }
    if name.starts_with("sys_sqlite_")
        || name.starts_with("sys_pg_")
        || name.starts_with("sqlite_")
        || name.starts_with("pg_")
    {
        return Some("Db");
    }
    if matches!(name, "sys_env" | "sys_set_env" | "sys_args" | "sys_cwd") {
        return Some("Env");
    }
    if matches!(
        name,
        "sys_exec" | "sys_exec_args" | "sys_exec_stderr" | "sys_exec_exit_code" | "sys_exit" | "sys_pid"
    ) {
        return Some("Process");
    }
    if matches!(
        name,
        "print"
            | "println"
            | "eprint"
            | "eprintln"
            | "dbg"
            | "sys_write_stdout"
            | "sys_write_stderr"
            | "sys_read_line"
            | "sys_is_eof"
    ) {
        return Some("Stdio");
    }
    if name.starts_with("win_") || name.starts_with("metal_") {
        return Some("Gpu");
    }
    if let Some(b) = lookup_builtin(name) {
        if !b.is_pure {
            if name.starts_with("gpu_") || name.starts_with("tg_") {
                return Some("Gpu");
            }
            return Some("Io");
        }
    }
    None
}

// =========================================================================
// E1: Interprocedural Pure Function Summary Inference (Zero-Syntax)
// =========================================================================

fn collect_direct_callees_block(b: &Block, out: &mut BTreeSet<String>) {
    struct DirectCalleeCollector<'a>(&'a mut BTreeSet<String>);
    impl<'ast> AstVisitor<'ast> for DirectCalleeCollector<'_> {
        fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
        fn visit_pattern(&mut self, _pat: &'ast Pattern) {}
        fn visit_expr(&mut self, e: &'ast Expr) {
            if let ExprKind::Call { callee, .. } = &e.kind
                && let ExprKind::Ident(n) = &callee.kind
            {
                self.0.insert(n.clone());
            }
            walk_expr(self, e);
        }
    }
    DirectCalleeCollector(out).visit_block(b);
}

/// Partitions Phase-1 unannotated `pure fn` items into bottom-up acyclic topological waves
/// (safe to verify & cache-lookup in parallel within each wave because every callee lives
/// in an earlier wave) plus any remaining cyclic/post-cycle items in deterministic DFS order.
pub(super) fn group_phase1_pure_fns_into_waves<'a>(
    items: Vec<&'a Item>,
) -> (Vec<Vec<&'a Item>>, Vec<&'a Item>) {
    let n = items.len();
    if n == 0 {
        return (Vec::new(), Vec::new());
    }
    let fns: Vec<&'a FnDecl> = items
        .iter()
        .map(|it| match it {
            Item::Fn(f) => f,
            _ => unreachable!("Phase 1 contains only Item::Fn"),
        })
        .collect();
    let mut name_to_indices: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (idx, f) in fns.iter().enumerate() {
        name_to_indices.entry(f.name.as_str()).or_default().push(idx);
    }
    // `deps[u]` = Phase-1 callees that must finish BEFORE `u`.
    // `rdeps[v]` = callers waiting on `v`.
    let mut deps: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut rdeps: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (idx, f) in fns.iter().enumerate() {
        let mut callees = BTreeSet::new();
        collect_direct_callees_block(&f.body, &mut callees);
        for cname in callees {
            if let Some(targets) = name_to_indices.get(cname.as_str()) {
                for &t in targets {
                    if t != idx {
                        deps[idx].push(t);
                    }
                }
            }
        }
        deps[idx].sort_unstable();
        deps[idx].dedup();
        for &t in &deps[idx] {
            rdeps[t].push(idx);
        }
    }
    let mut indeg: Vec<usize> = deps.iter().map(|d| d.len()).collect();
    let mut assigned = vec![false; n];
    let mut current: Vec<usize> = (0..n).filter(|&i| indeg[i] == 0).collect();
    let mut waves: Vec<Vec<&'a Item>> = Vec::new();
    while !current.is_empty() {
        current.sort_unstable();
        let mut next: Vec<usize> = Vec::new();
        let mut wave_items = Vec::with_capacity(current.len());
        for &u in &current {
            assigned[u] = true;
            wave_items.push(items[u]);
            for &caller in &rdeps[u] {
                if indeg[caller] > 0 {
                    indeg[caller] -= 1;
                    if indeg[caller] == 0 {
                        next.push(caller);
                    }
                }
            }
        }
        waves.push(wave_items);
        current = next;
    }
    // Any nodes remaining unassigned participate in (or depend on) mutual-recursion cycles.
    // Emit them in deterministic bottom-up DFS order for sequential verification.
    let mut rem_visited = vec![0u8; n];
    let mut rem_order = Vec::new();
    fn dfs_rem(
        u: usize,
        deps: &[Vec<usize>],
        assigned: &[bool],
        visited: &mut [u8],
        order: &mut Vec<usize>,
    ) {
        if assigned[u] || visited[u] != 0 {
            return;
        }
        visited[u] = 1;
        for &v in &deps[u] {
            dfs_rem(v, deps, assigned, visited, order);
        }
        visited[u] = 2;
        order.push(u);
    }
    for i in 0..n {
        if !assigned[i] {
            dfs_rem(i, &deps, &assigned, &mut rem_visited, &mut rem_order);
        }
    }
    let cyclic_seq: Vec<&'a Item> = rem_order.into_iter().map(|i| items[i]).collect();
    (waves, cyclic_seq)
}

fn expr_has_escaping_control_flow(e: &Expr) -> bool {
    struct EscapingControlFlowFinder(bool);
    impl<'ast> AstVisitor<'ast> for EscapingControlFlowFinder {
        fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
        fn visit_pattern(&mut self, _pat: &'ast Pattern) {}
        fn visit_stmt(&mut self, s: &'ast Stmt) {
            if self.0 {
                return;
            }
            match s {
                Stmt::Return { .. } | Stmt::Break { .. } | Stmt::Continue { .. } => self.0 = true,
                Stmt::Assert { .. } | Stmt::Ghost { .. } => {}
                Stmt::While { cond, body, .. } => {
                    self.visit_expr(cond);
                    self.visit_block(body);
                }
                Stmt::For { iter, step, body, .. } => {
                    self.visit_expr(iter);
                    if let Some(st) = step {
                        self.visit_expr(st);
                    }
                    self.visit_block(body);
                }
                _ => walk_stmt(self, s),
            }
        }
        fn visit_expr(&mut self, e: &'ast Expr) {
            if self.0 {
                return;
            }
            match &e.kind {
                ExprKind::Try(_) => self.0 = true,
                ExprKind::Lambda { .. } => {}
                _ => walk_expr(self, e),
            }
        }
    }
    let mut v = EscapingControlFlowFinder(false);
    v.visit_expr(e);
    v.0
}

fn expr_within_node_budget(e: &Expr, budget: &mut usize) -> bool {
    struct BudgetVisitor<'a>(&'a mut usize);
    impl<'ast> AstVisitor<'ast> for BudgetVisitor<'_> {
        fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
        fn visit_pattern(&mut self, _pat: &'ast Pattern) {}
        fn visit_expr(&mut self, e: &'ast Expr) {
            if *self.0 == 0 {
                return;
            }
            *self.0 -= 1;
            walk_expr(self, e);
        }
    }
    let mut v = BudgetVisitor(budget);
    v.visit_expr(e);
    *budget > 0
}

fn expr_nested_call_depth(e: &Expr) -> usize {
    match &e.kind {
        ExprKind::Call { callee, args } => {
            let mut max_sub = expr_nested_call_depth(callee);
            for a in args {
                max_sub = max_sub.max(expr_nested_call_depth(&a.value));
            }
            1 + max_sub
        }
        ExprKind::Unary { expr, .. } | ExprKind::Cast { expr, .. } | ExprKind::Old(expr) => {
            expr_nested_call_depth(expr)
        }
        ExprKind::Binary { left, right, .. } => {
            expr_nested_call_depth(left).max(expr_nested_call_depth(right))
        }
        ExprKind::Field { target, .. } => expr_nested_call_depth(target),
        ExprKind::Index { target, index } => {
            expr_nested_call_depth(target).max(expr_nested_call_depth(index))
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            let mut d = expr_nested_call_depth(cond);
            if let Some(t) = &then_block.tail {
                d = d.max(expr_nested_call_depth(t));
            }
            if let Some(eb) = else_branch {
                d = d.max(expr_nested_call_depth(eb));
            }
            d
        }
        ExprKind::Block(b) => b
            .tail
            .as_deref()
            .map(expr_nested_call_depth)
            .unwrap_or(0),
        _ => 0,
    }
}

pub(super) fn inline_simple_pure_tail(f: &FnDecl) -> Option<Expr> {
    let tail = f.body.tail.as_ref()?;
    if f.body.stmts.len() > 24 || expr_has_escaping_control_flow(tail) {
        return None;
    }
    let param_names: BTreeSet<&str> = f.params.iter().map(|p| p.name.as_str()).collect();
    let mut param_nc = non_callable_idents_from_fn_decl(f);
    let mut env_map: BTreeMap<String, Expr> = BTreeMap::new();
    for stmt in &f.body.stmts {
        match stmt {
            Stmt::Let {
                name,
                ty,
                is_mut: false,
                value,
                ..
            } => {
                if param_names.contains(name.as_str())
                    || env_map.contains_key(name)
                    || expr_has_escaping_control_flow(value)
                {
                    return None;
                }
                let inlined_val = if env_map.is_empty() {
                    value.clone()
                } else {
                    substitute_expr_idents_with_non_callable(value, &env_map, &param_nc)
                };
                if !expr_within_node_budget(&inlined_val, &mut 128usize) {
                    return None;
                }
                if ty
                    .as_ref()
                    .is_some_and(type_expr_is_definitely_non_callable)
                    || expr_is_definitely_non_callable_in_scope(value, &param_nc)
                    || expr_is_definitely_non_callable_in_scope(&inlined_val, &param_nc)
                {
                    param_nc.insert(name.clone());
                }
                env_map.insert(name.clone(), inlined_val);
            }
            _ => return None,
        }
    }
    let res = if env_map.is_empty() {
        (**tail).clone()
    } else {
        substitute_expr_idents_with_non_callable(tail, &env_map, &param_nc)
    };
    if !expr_within_node_budget(&res, &mut 192usize) {
        return None;
    }
    Some(res)
}

/// Normalizes an alpha-renamed pure helper body containing simple immutable `let` bindings
/// (free of nested escaping control flow) and early-`return` guards (`if cond { return a } ... tail`)
/// into a pure nested `ExprKind::If` expression so Phase-1 pure post-summary inference handles
/// early-return helpers soundly against canonicalized entry state.
pub(super) fn normalize_guard_returns_to_expr(f_canon: &FnDecl, alpha_body: &Block) -> Option<Expr> {
    let param_names: BTreeSet<&str> = f_canon.params.iter().map(|p| p.name.as_str()).collect();
    let param_nc = non_callable_idents_from_fn_decl(f_canon);

    fn subst_if_needed(
        e: &Expr,
        env_map: &BTreeMap<String, Expr>,
        nc: &BTreeSet<String>,
    ) -> Expr {
        if env_map.is_empty() {
            e.clone()
        } else {
            substitute_expr_idents_with_non_callable(e, env_map, nc)
        }
    }

    fn norm_returning_branch(
        blk: &Block,
        param_names: &BTreeSet<&str>,
        env_map: &BTreeMap<String, Expr>,
        nc: &BTreeSet<String>,
        depth: usize,
    ) -> Option<Expr> {
        if depth > 12 || blk.tail.is_some() {
            return None;
        }
        let (last, init) = blk.stmts.split_last()?;
        let Stmt::Return {
            value: Some(rv), ..
        } = last
        else {
            return None;
        };
        if expr_has_escaping_control_flow(rv) {
            return None;
        }
        norm_slice(init, Some(rv), param_names, env_map, nc, depth + 1)
    }

    fn norm_slice(
        stmts: &[Stmt],
        tail: Option<&Expr>,
        param_names: &BTreeSet<&str>,
        env_map: &BTreeMap<String, Expr>,
        nc: &BTreeSet<String>,
        depth: usize,
    ) -> Option<Expr> {
        if depth > 12 {
            return None;
        }
        let Some((first, rest)) = stmts.split_first() else {
            let t = tail?;
            if expr_has_escaping_control_flow(t) {
                return None;
            }
            return Some(subst_if_needed(t, env_map, nc));
        };
        match first {
            Stmt::Return {
                value: Some(v), ..
            } => {
                if expr_has_escaping_control_flow(v) {
                    return None;
                }
                Some(subst_if_needed(v, env_map, nc))
            }
            Stmt::Let {
                name,
                ty,
                is_mut: false,
                value,
                ..
            } => {
                // Fail closed if the `let` initializer contains nested escaping control flow
                // (`return`/`break`/`continue`/`?`), e.g. `let y = if flag { return 0 } else { 1 }`.
                if param_names.contains(name.as_str())
                    || env_map.contains_key(name)
                    || expr_has_escaping_control_flow(value)
                {
                    return None;
                }
                let inlined_val = subst_if_needed(value, env_map, nc);
                if !expr_within_node_budget(&inlined_val, &mut 128usize) {
                    return None;
                }
                let mut next_env = env_map.clone();
                let mut next_nc = nc.clone();
                if ty
                    .as_ref()
                    .is_some_and(type_expr_is_definitely_non_callable)
                    || expr_is_definitely_non_callable_in_scope(value, nc)
                    || expr_is_definitely_non_callable_in_scope(&inlined_val, nc)
                {
                    next_nc.insert(name.clone());
                }
                next_env.insert(name.clone(), inlined_val);
                norm_slice(rest, tail, param_names, &next_env, &next_nc, depth + 1)
            }
            Stmt::Expr {
                expr:
                    Expr {
                        kind:
                            ExprKind::If {
                                cond,
                                then_block,
                                else_branch: None,
                            },
                        span,
                        ..
                    },
                ..
            } => {
                if expr_has_escaping_control_flow(cond) {
                    return None;
                }
                let then_val =
                    norm_returning_branch(then_block, param_names, env_map, nc, depth + 1)?;
                let else_val = norm_slice(rest, tail, param_names, env_map, nc, depth + 1)?;
                Some(Expr {
                    kind: ExprKind::If {
                        cond: Box::new(subst_if_needed(cond, env_map, nc)),
                        then_block: Block {
                            stmts: Vec::new(),
                            tail: Some(Box::new(then_val)),
                            span: then_block.span,
                        },
                        else_branch: Some(Box::new(else_val)),
                    },
                    span: *span,
                    id: Default::default(),
                })
            }
            _ => None,
        }
    }

    if alpha_body.stmts.len() > 24 {
        return None;
    }
    let out = norm_slice(
        &alpha_body.stmts,
        alpha_body.tail.as_deref(),
        &param_names,
        &BTreeMap::new(),
        &param_nc,
        0,
    )?;
    if !expr_within_node_budget(&out, &mut 192usize) {
        return None;
    }
    Some(out)
}

fn is_pure_param_affine_expr(
    e: &Expr,
    int_params: &BTreeSet<&str>,
    seq_params: &BTreeSet<&str>,
    rec_int_fields: &BTreeSet<(String, String)>,
    depth: usize,
) -> bool {
    if depth > 12 {
        return false;
    }
    match &e.kind {
        ExprKind::Int(_) => true,
        ExprKind::Ident(name) => int_params.contains(name.as_str()),
        ExprKind::Field { target, field } => {
            matches!(&target.kind, ExprKind::Ident(p) if rec_int_fields.contains(&(p.clone(), field.clone())))
        }
        ExprKind::Unary {
            op: UnOp::Neg,
            expr: inner,
        } => is_pure_param_affine_expr(inner, int_params, seq_params, rec_int_fields, depth + 1),
        ExprKind::Binary {
            op: BinOp::Add | BinOp::Sub | BinOp::Mul,
            left,
            right,
        } => {
            is_pure_param_affine_expr(left, int_params, seq_params, rec_int_fields, depth + 1)
                && is_pure_param_affine_expr(right, int_params, seq_params, rec_int_fields, depth + 1)
        }
        ExprKind::Call { callee, args } if args.len() == 1 => {
            if let ExprKind::Ident(cname) = &callee.kind {
                if cname == "len" || cname == "bytes_len" {
                    if let ExprKind::Ident(arg_n) = &args[0].value.kind {
                        return seq_params.contains(arg_n.as_str());
                    }
                }
            }
            false
        }
        ExprKind::Call { callee, args } if args.is_empty() => {
            if let ExprKind::Field { target, field } = &callee.kind {
                if field == "len" || field == "byte_len" {
                    if let ExprKind::Ident(arg_n) = &target.kind {
                        return seq_params.contains(arg_n.as_str());
                    }
                }
            }
            false
        }
        _ => false,
    }
}

fn inline_block_immutable_lets_to_tail(blk: &Block) -> Option<Expr> {
    let tail = blk.tail.as_ref()?;
    if expr_has_escaping_control_flow(tail) {
        return None;
    }
    let mut env_map: BTreeMap<String, Expr> = BTreeMap::new();
    let mut nc: BTreeSet<String> = BTreeSet::new();
    for stmt in &blk.stmts {
        match stmt {
            Stmt::Let {
                name,
                ty,
                is_mut: false,
                value,
                ..
            } => {
                if env_map.contains_key(name) || expr_has_escaping_control_flow(value) {
                    return None;
                }
                let inlined = if env_map.is_empty() {
                    value.clone()
                } else {
                    substitute_expr_idents_with_non_callable(value, &env_map, &nc)
                };
                if ty
                    .as_ref()
                    .is_some_and(type_expr_is_definitely_non_callable)
                    || expr_is_definitely_non_callable_in_scope(value, &nc)
                    || expr_is_definitely_non_callable_in_scope(&inlined, &nc)
                {
                    nc.insert(name.clone());
                }
                env_map.insert(name.clone(), inlined);
            }
            _ => return None,
        }
    }
    if env_map.is_empty() {
        Some((**tail).clone())
    } else {
        Some(substitute_expr_idents_with_non_callable(tail, &env_map, &nc))
    }
}

/// Recursively projects scalar/bool field `field_name` from a pure record-constructing expression
/// (`RecordLit`, `Block` of immutable `let`s, or 2-arm `If` branches).
pub(super) fn project_record_field_expr(
    e: &Expr,
    field_name: &str,
    rec: &RecordDecl,
    depth: usize,
) -> Option<Expr> {
    if depth > 12 {
        return None;
    }
    match &e.kind {
        ExprKind::RecordLit { fields, .. } => {
            let fe = fields
                .iter()
                .find_map(|(fnm, fval)| (fnm == field_name).then_some(fval))
                .or_else(|| {
                    rec.fields
                        .iter()
                        .find(|f| f.name == field_name)
                        .and_then(|f| f.default.as_ref())
                })?;
            if expr_has_escaping_control_flow(fe) {
                return None;
            }
            Some(fe.clone())
        }
        ExprKind::Block(blk) => {
            let tail = inline_block_immutable_lets_to_tail(blk)?;
            project_record_field_expr(&tail, field_name, rec, depth + 1)
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch: Some(eb),
        } => {
            if expr_has_escaping_control_flow(cond) {
                return None;
            }
            let then_tail = inline_block_immutable_lets_to_tail(then_block)?;
            let then_fe = project_record_field_expr(&then_tail, field_name, rec, depth + 1)?;
            let else_fe = project_record_field_expr(eb, field_name, rec, depth + 1)?;
            Some(Expr {
                kind: ExprKind::If {
                    cond: cond.clone(),
                    then_block: Block {
                        stmts: Vec::new(),
                        tail: Some(Box::new(then_fe)),
                        span: then_block.span,
                    },
                    else_branch: Some(Box::new(else_fe)),
                },
                span: e.span,
                id: Default::default(),
            })
        }
        _ => None,
    }
}

/// Checks that `e` is a strictly total, non-recursive, call-safe pure scalar expression
/// over `params`, scalar record fields `p.field`, constants, and SMT-known pure functions,
/// bounded in AST size and nested call depth to keep caller verification deterministic & linear.
#[allow(clippy::too_many_arguments)]
fn is_pure_definitional_scalar_expr(
    e: &Expr,
    params: &BTreeSet<&str>,
    rec_scalar_fields: &BTreeSet<(String, String)>,
    consts: &BTreeMap<String, (ConstDecl, Option<i64>, Option<f64>)>,
    smt_pure_fns: &BTreeMap<String, FnDecl>,
    depth: usize,
    call_depth: usize,
    budget: &mut usize,
) -> bool {
    if depth > 10 || call_depth > 3 || *budget == 0 {
        return false;
    }
    *budget -= 1;
    match &e.kind {
        ExprKind::Int(_) | ExprKind::Bool(_) => true,
        ExprKind::Ident(n) => params.contains(n.as_str()) || consts.contains_key(n),
        ExprKind::Field { target, field } => {
            matches!(&target.kind, ExprKind::Ident(p) if rec_scalar_fields.contains(&(p.clone(), field.clone())))
        }
        ExprKind::Unary {
            op: UnOp::Neg | UnOp::Not,
            expr: inner,
        } => is_pure_definitional_scalar_expr(
            inner,
            params,
            rec_scalar_fields,
            consts,
            smt_pure_fns,
            depth + 1,
            call_depth,
            budget,
        ),
        ExprKind::Binary { op, left, right }
            if !matches!(op, BinOp::Div | BinOp::Mod | BinOp::Concat) =>
        {
            is_pure_definitional_scalar_expr(
                left,
                params,
                rec_scalar_fields,
                consts,
                smt_pure_fns,
                depth + 1,
                call_depth,
                budget,
            ) && is_pure_definitional_scalar_expr(
                right,
                params,
                rec_scalar_fields,
                consts,
                smt_pure_fns,
                depth + 1,
                call_depth,
                budget,
            )
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch: Some(eb),
        } if then_block.stmts.is_empty() && then_block.tail.is_some() => {
            is_pure_definitional_scalar_expr(
                cond,
                params,
                rec_scalar_fields,
                consts,
                smt_pure_fns,
                depth + 1,
                call_depth,
                budget,
            ) && is_pure_definitional_scalar_expr(
                then_block.tail.as_deref().unwrap(),
                params,
                rec_scalar_fields,
                consts,
                smt_pure_fns,
                depth + 1,
                call_depth,
                budget,
            ) && is_pure_definitional_scalar_expr(
                eb,
                params,
                rec_scalar_fields,
                consts,
                smt_pure_fns,
                depth + 1,
                call_depth,
                budget,
            )
        }
        ExprKind::Call { callee, args } => {
            if call_depth >= 3 {
                return false;
            }
            if let ExprKind::Ident(fnm) = &callee.kind
                && smt_pure_fns.contains_key(fnm)
            {
                return args.iter().all(|a| {
                    is_pure_definitional_scalar_expr(
                        &a.value,
                        params,
                        rec_scalar_fields,
                        consts,
                        smt_pure_fns,
                        depth + 1,
                        call_depth + 1,
                        budget,
                    )
                });
            }
            false
        }
        _ => false,
    }
}

/// Synthesizes sound-by-construction definitional `ensures` for simple, strictly total,
/// non-recursive pure inherent methods with empty `ensures` (e.g., `impl SpanRange { fn width(self) Int { self.hi - self.lo } }`).
pub(super) fn infer_definitional_pure_method_ensures(
    m: &FnDecl,
    records: &BTreeMap<String, RecordDecl>,
    type_aliases: &BTreeMap<String, TypeAliasDecl>,
    consts: &BTreeMap<String, (ConstDecl, Option<i64>, Option<f64>)>,
    smt_pure_fns: &BTreeMap<String, FnDecl>,
) -> Vec<Expr> {
    if !m.is_pure
        || !m.ensures.is_empty()
        || !m.type_params.is_empty()
        || m.params.iter().any(|p| p.is_inout || p.name == "result")
        || m.attrs.iter().any(|a| {
            let n = a.name.as_str();
            n == "verify.opaque" || n == "opaque" || n.ends_with(".opaque")
        })
    {
        return Vec::new();
    }
    let Some(ret_ty) = m.ret_ty.as_ref() else {
        return Vec::new();
    };
    let resolve_name = |ty: &TypeExpr| -> Option<String> {
        let mut cur = ty;
        for _ in 0..8 {
            if let TypeExpr::Named { name, args, .. } = cur {
                if !args.is_empty() {
                    return None;
                }
                if let Some(ta) = type_aliases.get(name) {
                    cur = &ta.base;
                    continue;
                }
                return Some(name.clone());
            }
            return None;
        }
        None
    };
    let is_int_or_bool_ty = |ty: &TypeExpr| -> bool {
        resolve_name(ty).is_some_and(|n| {
            n == "Bool" || ScalarKind::from_name(&n).is_some_and(|sk| sk.is_int())
        })
    };
    let norm = match inline_simple_pure_tail(m).or_else(|| normalize_guard_returns_to_expr(m, &m.body)) {
        Some(e) => e,
        None => return Vec::new(),
    };
    let params: BTreeSet<&str> = m.params.iter().map(|p| p.name.as_str()).collect();
    let mut rec_scalar_fields: BTreeSet<(String, String)> = BTreeSet::new();
    for p in &m.params {
        if let Some(rn) = resolve_name(&p.ty)
            && let Some(rec) = records.get(&rn)
        {
            for f in &rec.fields {
                if is_int_or_bool_ty(&f.ty) {
                    rec_scalar_fields.insert((p.name.clone(), f.name.clone()));
                }
            }
        }
    }
    let sp = m.span;
    let res_id = Expr {
        kind: ExprKind::Ident("result".into()),
        span: sp,
        id: Default::default(),
    };
    if is_int_or_bool_ty(ret_ty) {
        if is_pure_definitional_scalar_expr(
            &norm,
            &params,
            &rec_scalar_fields,
            consts,
            smt_pure_fns,
            0,
            0,
            &mut 48usize,
        ) {
            return vec![Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Eq,
                    left: Box::new(res_id),
                    right: Box::new(norm),
                },
                span: sp,
                id: Default::default(),
            }];
        }
        return Vec::new();
    }
    if let Some(rn) = resolve_name(ret_ty)
        && let Some(rec) = records.get(&rn)
        && rec.fields.len() <= 12
    {
        let mut out = Vec::new();
        for fld in &rec.fields {
            if !is_int_or_bool_ty(&fld.ty) {
                continue;
            }
            if let Some(proj) = project_record_field_expr(&norm, &fld.name, rec, 0)
                && is_pure_definitional_scalar_expr(
                    &proj,
                    &params,
                    &rec_scalar_fields,
                    consts,
                    smt_pure_fns,
                    0,
                    0,
                    &mut 48usize,
                )
            {
                out.push(Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Eq,
                        left: Box::new(Expr {
                            kind: ExprKind::Field {
                                target: Box::new(res_id.clone()),
                                field: fld.name.clone(),
                            },
                            span: sp,
                            id: Default::default(),
                        }),
                        right: Box::new(proj),
                    },
                    span: sp,
                    id: Default::default(),
                });
            }
        }
        return out;
    }
    Vec::new()
}

fn expr_contains_branch(e: &Expr) -> bool {
    struct BranchFinder(bool);
    impl<'ast> AstVisitor<'ast> for BranchFinder {
        fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
        fn visit_pattern(&mut self, _pat: &'ast Pattern) {}
        fn visit_expr(&mut self, e: &'ast Expr) {
            if self.0 {
                return;
            }
            if matches!(e.kind, ExprKind::If { .. } | ExprKind::Match { .. }) {
                self.0 = true;
                return;
            }
            if !matches!(e.kind, ExprKind::Lambda { .. }) {
                walk_expr(self, e);
            }
        }
    }
    let mut v = BranchFinder(false);
    v.visit_expr(e);
    v.0
}

fn mk_len_call_expr(target: Expr, sp: Span) -> Expr {
    Expr {
        kind: ExprKind::Call {
            callee: Box::new(Expr {
                kind: ExprKind::Ident("len".into()),
                span: sp,
                id: Default::default(),
            }),
            args: vec![CallArg {
                name: None,
                value: target,
            }],
        },
        span: sp,
        id: Default::default(),
    }
}

impl CheckerCtx {
    /// Strictly verifies that `target` resolves to the built-in `List` or `Bytes` type constructor
    /// (and is NOT a user record/enum/alias/const/param/local of the same or different name).
    fn is_builtin_seq_ctor_receiver(&self, target: &Expr, expected: &str, f: &FnDecl) -> bool {
        let base_expr = match &target.kind {
            ExprKind::GenericInst { expr, .. } if expected == "List" => expr.as_ref(),
            _ => target,
        };
        let ExprKind::Ident(tname) = &base_expr.kind else {
            return false;
        };
        if tname != expected {
            return false;
        }
        if f.params.iter().any(|p| p.name == expected)
            || self.defs.records.contains_key(expected)
            || self.defs.enums.contains_key(expected)
            || self.defs.type_aliases.contains_key(expected)
            || self.defs.consts.contains_key(expected)
        {
            return false;
        }
        !f.body.stmts.iter().any(|s| match s {
            Stmt::Let { name, .. } => name == expected,
            Stmt::LetTuple { names, .. } => names.iter().any(|n| n == expected),
            Stmt::LetRecord { fields, .. } => fields.iter().any(|(_, b, _)| b == expected),
            _ => false,
        })
    }

    /// Silently verifies a candidate `ensures` predicate via L0 + Z3 SMT without emitting
    /// any diagnostics or inflating proof records (100% sound-by-construction filter).
    #[cfg(test)]
    pub(super) fn verify_candidate_ensures_silent(
        &self,
        f_canon: &FnDecl,
        cand: &Expr,
        tail_expr: &Expr,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
    ) -> bool {
        self.verify_candidate_ensures_silent_checked(
            f_canon,
            cand,
            tail_expr,
            env,
            smt_int_vars,
            smt_premises,
            &mut None,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn verify_candidate_ensures_silent_checked(
        &self,
        f_canon: &FnDecl,
        cand: &Expr,
        tail_expr: &Expr,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        vacuous_premises: &mut Option<bool>,
    ) -> bool {
        let ret_sym = if smt_int_vars.contains("result")
            || env.int_kinds.contains_key("result")
            || env.ints.contains_key("result")
            || self.fn_state.cur_int_var_kinds.contains_key("result")
        {
            let mut k = 0usize;
            loop {
                let cand_sym = format!("__pure_summary_result_{}", k);
                if !smt_int_vars.contains(&cand_sym)
                    && !env.int_kinds.contains_key(&cand_sym)
                    && !env.ints.contains_key(&cand_sym)
                    && !self.fn_state.cur_int_var_kinds.contains_key(&cand_sym)
                {
                    break cand_sym;
                }
                k += 1;
            }
        } else {
            "result".to_string()
        };
        let mut check_env = env.clone();
        check_env.remove_var_and_fields(&ret_sym);
        let abs = eval_abs_int_branch_sensitive(env, tail_expr);
        check_env.ints.insert(ret_sym.clone(), abs);
        if let Some(rt) = &f_canon.ret_ty
            && let Some(sk) = self.repr_scalar_kind_of_ty(rt)
            && sk.is_int()
        {
            check_env.int_kinds.insert(ret_sym.clone(), sk);
        }
        let cand_check = if ret_sym != "result" {
            let mut sm = BTreeMap::new();
            sm.insert(
                "result".to_string(),
                Expr {
                    kind: ExprKind::Ident(ret_sym.clone()),
                    span: cand.span,
                    id: Default::default(),
                },
            );
            let mut nc = BTreeSet::new();
            nc.insert("result".to_string());
            nc.insert(ret_sym.clone());
            substitute_expr_idents_with_non_callable_env(cand, &sm, &nc, &nc)
        } else {
            cand.clone()
        };
        if matches!(
            check_env.check_predicate(&cand_check, Some(&ret_sym)),
            L0Result::Proved
        ) {
            return true;
        }
        if *vacuous_premises == Some(true) {
            return false;
        }
        let mut q = self.new_smt_query();
        q.speculative = true;
        q.need_model = false;
        q.rlimit = 60_000;
        self.declare_query_vars(&mut q, smt_int_vars);
        q.declare_int(ret_sym.clone());
        if let Some(rt) = &f_canon.ret_ty
            && let Some(sk) = self.repr_scalar_kind_of_ty(rt)
            && sk.is_int()
        {
            q.set_int_var_kind(ret_sym.clone(), sk);
        }
        for (p, s) in smt_premises {
            let _ = q.add_premise_expr(p, s);
        }
        if q.add_binding_eq(&ret_sym, tail_expr, &BTreeMap::new()).is_err() {
            if q.is_block_declared(&f_canon.body, &BTreeMap::new()) {
                if let Ok(body_smt) = q.encode_block_with_default_fp(&f_canon.body, &BTreeMap::new(), None) {
                    q.premises.push(format!("(= {} {})", ret_sym, body_smt));
                } else {
                    return false;
                }
            } else {
                return false;
            }
        }
        let mut goal_subst = BTreeMap::new();
        if ret_sym != "result" {
            goal_subst.insert("result".to_string(), ret_sym.clone());
        }
        if q.set_goal_expr(cand, &goal_subst).is_err() {
            return false;
        }
        if !matches!(q.solve(), SmtOutcome::Proved) {
            return false;
        }
        // Fail-closed vacuity guard (`DEF-185`): never infer a speculative postcondition from
        // unsatisfiable premises (which would vacuously prove `result < param` and poison callers).
        let is_vacuous = *vacuous_premises.get_or_insert_with(|| q.check_premises_unsat_any_stage());
        !is_vacuous
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn infer_pure_relational_and_length_ensures(
        &self,
        f: &FnDecl,
        f_canon: &FnDecl,
        ret_expr_canon: &Expr,
        env: &L0Env,
        smt_int_vars: &BTreeSet<String>,
        smt_premises: &[(Expr, BTreeMap<String, String>)],
        inferred_lo: Option<i64>,
    ) -> Vec<Expr> {
        let mut out = Vec::new();
        let sp = f.span;
        let Some(ret_ty) = f.ret_ty.as_ref() else {
            return out;
        };
        let base_ret = self.resolve_base_type(ret_ty);
        let ret_name = match &base_ret {
            TypeExpr::Named { name, .. } => name.as_str(),
            _ => return out,
        };

        let mut int_params: BTreeSet<&str> = BTreeSet::new();
        let mut seq_params: BTreeSet<&str> = BTreeSet::new();
        let mut rec_int_fields: BTreeSet<(String, String)> = BTreeSet::new();
        for p in &f.params {
            let pb = self.resolve_base_type(&p.ty);
            match pb {
                TypeExpr::Named { name, .. } => {
                    if self.is_int_type_name(&name) {
                        int_params.insert(p.name.as_str());
                    } else if matches!(
                        name.as_str(),
                        "List" | "Text" | "Bytes" | "BytesSlice" | "Span" | "MutSpan"
                    ) {
                        seq_params.insert(p.name.as_str());
                    } else if let Some(rec) = self.defs.records.get(&name) {
                        for fld in &rec.fields {
                            if self.is_repr_int_ty(&fld.ty) {
                                rec_int_fields.insert((p.name.clone(), fld.name.clone()));
                            }
                        }
                    }
                }
                TypeExpr::Array { .. } => {
                    seq_params.insert(p.name.as_str());
                }
                _ => {}
            }
        }

        let res_id = Expr {
            kind: ExprKind::Ident("result".into()),
            span: sp,
            id: Default::default(),
        };

        // Case 1: Integer-returning pure functions
        let mut vacuous_premises: Option<bool> = None;
        if self.is_int_type_name(ret_name) {
            if let Some(inlined) = inline_simple_pure_tail(f) {
                // 1a. Exact affine / length expression (`i + 1`, `a - b`, `len(xs)`, `2 * x + 1`)
                if !matches!(inlined.kind, ExprKind::Int(_))
                    && is_pure_param_affine_expr(&inlined, &int_params, &seq_params, &rec_int_fields, 0)
                {
                    let eq_cand = Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(res_id.clone()),
                            right: Box::new(inlined),
                        },
                        span: sp,
                        id: Default::default(),
                    };
                    if self.verify_candidate_ensures_silent_checked(
                        f_canon,
                        &eq_cand,
                        ret_expr_canon,
                        env,
                        smt_int_vars,
                        smt_premises,
                        &mut vacuous_premises,
                    ) {
                        out.push(eq_cand);
                        return out;
                    }
                }
            }

            // 1b. Relational bounds (`abs`, `min`, `max`, `clamp`, `n / 2`, `i % len(xs)`, `x & 255`, etc.)
            let try_relational = f.params.len() <= 5
                && (expr_contains_branch(ret_expr_canon)
                    || matches!(
                        ret_expr_canon.kind,
                        ExprKind::Binary {
                            op: BinOp::Div | BinOp::Mod | BinOp::BitAnd | BinOp::Shr | BinOp::Sub | BinOp::Add,
                            ..
                        } | ExprKind::Call { .. } | ExprKind::Block(_)
                    ));
            if try_relational {
                let mut referenced = BTreeSet::new();
                collect_free_idents_expr(ret_expr_canon, &BTreeSet::new(), &mut referenced);
                let mut candidates: Vec<Expr> = Vec::new();
                if inferred_lo.is_none_or(|lo| lo < 0) {
                    candidates.push(Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Ge,
                            left: Box::new(res_id.clone()),
                            right: Box::new(Expr {
                                kind: ExprKind::Int(0),
                                span: sp,
                                id: Default::default(),
                            }),
                        },
                        span: sp,
                        id: Default::default(),
                    });
                }
                for p in &f.params {
                    if !referenced.contains(&p.name) {
                        continue;
                    }
                    if int_params.contains(p.name.as_str()) {
                        let pid = Expr {
                            kind: ExprKind::Ident(p.name.clone()),
                            span: sp,
                            id: Default::default(),
                        };
                        candidates.push(Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Ge,
                                left: Box::new(res_id.clone()),
                                right: Box::new(pid.clone()),
                            },
                            span: sp,
                            id: Default::default(),
                        });
                        let lt_p = Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Lt,
                                left: Box::new(res_id.clone()),
                                right: Box::new(pid.clone()),
                            },
                            span: sp,
                            id: Default::default(),
                        };
                        if self.verify_candidate_ensures_silent_checked(
                            f_canon,
                            &lt_p,
                            ret_expr_canon,
                            env,
                            smt_int_vars,
                            smt_premises,
                            &mut vacuous_premises,
                        ) {
                            out.push(lt_p);
                        } else {
                            candidates.push(Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Le,
                                    left: Box::new(res_id.clone()),
                                    right: Box::new(pid),
                                },
                                span: sp,
                                id: Default::default(),
                            });
                        }
                    } else if seq_params.contains(p.name.as_str()) {
                        let plen = mk_len_call_expr(
                            Expr {
                                kind: ExprKind::Ident(p.name.clone()),
                                span: sp,
                                id: Default::default(),
                            },
                            sp,
                        );
                        let lt_len = Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Lt,
                                left: Box::new(res_id.clone()),
                                right: Box::new(plen.clone()),
                            },
                            span: sp,
                            id: Default::default(),
                        };
                        if self.verify_candidate_ensures_silent_checked(
                            f_canon,
                            &lt_len,
                            ret_expr_canon,
                            env,
                            smt_int_vars,
                            smt_premises,
                            &mut vacuous_premises,
                        ) {
                            out.push(lt_len);
                        } else {
                            candidates.push(Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Le,
                                    left: Box::new(res_id.clone()),
                                    right: Box::new(plen),
                                },
                                span: sp,
                                id: Default::default(),
                            });
                        }
                    }
                }
                for cand in candidates {
                    if self.verify_candidate_ensures_silent_checked(
                        f_canon,
                        &cand,
                        ret_expr_canon,
                        env,
                        smt_int_vars,
                        smt_premises,
                        &mut vacuous_premises,
                    ) {
                        out.push(cand);
                    }
                }
            }
            return out;
        }

        // Case 2 & Case 3: Collection length & Record-returning pure helpers
        let Some(inlined) = inline_simple_pure_tail(f)
            .or_else(|| normalize_guard_returns_to_expr(f_canon, &f_canon.body))
        else {
            return out;
        };
        let res_len = mk_len_call_expr(res_id, sp);
        if ret_name == "List" {
            match &inlined.kind {
                ExprKind::Ident(p) if seq_params.contains(p.as_str()) => {
                    out.push(Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(res_len),
                            right: Box::new(mk_len_call_expr(
                                Expr {
                                    kind: ExprKind::Ident(p.clone()),
                                    span: sp,
                                    id: Default::default(),
                                },
                                sp,
                            )),
                        },
                        span: sp,
                        id: Default::default(),
                    });
                }
                ExprKind::List(elems) => {
                    out.push(Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(res_len),
                            right: Box::new(Expr {
                                kind: ExprKind::Int(elems.len() as i64),
                                span: sp,
                                id: Default::default(),
                            }),
                        },
                        span: sp,
                        id: Default::default(),
                    });
                }
                ExprKind::Call { callee, args } => {
                    // Strictly built-in `List.filled(n, v)` / `List[T].filled(n, v)` / `list_filled(n, v)`
                    let is_builtin_list_filled = args.len() == 2
                        && args.iter().all(|a| a.name.is_none())
                        && match &callee.kind {
                            ExprKind::Ident(c) if c == "list_filled" => {
                                !self.defs.all_fns.contains_key("list_filled")
                            }
                            ExprKind::Field { target, field } if field == "filled" => {
                                self.is_builtin_seq_ctor_receiver(target, "List", f)
                            }
                            _ => false,
                        };
                    if is_builtin_list_filled
                        && is_pure_param_affine_expr(&args[0].value, &int_params, &seq_params, &rec_int_fields, 0)
                    {
                        out.push(Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Eq,
                                left: Box::new(res_len),
                                right: Box::new(args[0].value.clone()),
                            },
                            span: sp,
                            id: Default::default(),
                        });
                        return out;
                    }
                    // `push(xs, v)` or `xs.push(v)` -> `len(result) == len(xs) + 1`
                    let push_src = match &callee.kind {
                        ExprKind::Ident(c) if c == "push" && args.len() == 2 => {
                            if let ExprKind::Ident(p) = &args[0].value.kind {
                                seq_params.contains(p.as_str()).then(|| p.clone())
                            } else {
                                None
                            }
                        }
                        ExprKind::Field { target, field }
                            if field == "push" && args.len() == 1 =>
                        {
                            if let ExprKind::Ident(p) = &target.kind {
                                seq_params.contains(p.as_str()).then(|| p.clone())
                            } else {
                                None
                            }
                        }
                        _ => None,
                    };
                    if let Some(src_p) = push_src {
                        out.push(Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Eq,
                                left: Box::new(res_len),
                                right: Box::new(Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::Add,
                                        left: Box::new(mk_len_call_expr(
                                            Expr {
                                                kind: ExprKind::Ident(src_p),
                                                span: sp,
                                                id: Default::default(),
                                            },
                                            sp,
                                        )),
                                        right: Box::new(Expr {
                                            kind: ExprKind::Int(1),
                                            span: sp,
                                            id: Default::default(),
                                        }),
                                    },
                                    span: sp,
                                    id: Default::default(),
                                }),
                            },
                            span: sp,
                            id: Default::default(),
                        });
                    }
                }
                _ => {}
            }
        } else if ret_name == "Bytes" || ret_name == "Span" || ret_name == "MutSpan" {
            match &inlined.kind {
                ExprKind::Ident(p) if seq_params.contains(p.as_str()) => {
                    out.push(Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(res_len),
                            right: Box::new(mk_len_call_expr(
                                Expr {
                                    kind: ExprKind::Ident(p.clone()),
                                    span: sp,
                                    id: Default::default(),
                                },
                                sp,
                            )),
                        },
                        span: sp,
                        id: Default::default(),
                    });
                }
                ExprKind::ByteStr(bs) => {
                    out.push(Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(res_len),
                            right: Box::new(Expr {
                                kind: ExprKind::Int(bs.len() as i64),
                                span: sp,
                                id: Default::default(),
                            }),
                        },
                        span: sp,
                        id: Default::default(),
                    });
                }
                ExprKind::Call { callee, args } if ret_name == "Bytes" => {
                    let is_builtin_bytes_sized = args.iter().all(|a| a.name.is_none())
                        && match &callee.kind {
                            ExprKind::Ident(c) if c == "bytes_filled" && args.len() == 2 => {
                                !self.defs.all_fns.contains_key("bytes_filled")
                            }
                            ExprKind::Ident(c) if c == "bytes_zeroed" && args.len() == 1 => {
                                !self.defs.all_fns.contains_key("bytes_zeroed")
                            }
                            ExprKind::Field { target, field }
                                if (field == "filled" && args.len() == 2)
                                    || (field == "zeroed" && args.len() == 1) =>
                            {
                                self.is_builtin_seq_ctor_receiver(target, "Bytes", f)
                            }
                            _ => false,
                        };
                    if is_builtin_bytes_sized
                        && is_pure_param_affine_expr(&args[0].value, &int_params, &seq_params, &rec_int_fields, 0)
                    {
                        out.push(Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Eq,
                                left: Box::new(res_len),
                                right: Box::new(args[0].value.clone()),
                            },
                            span: sp,
                            id: Default::default(),
                        });
                    }
                }
                _ => {}
            }
        } else if ret_name == "Text" {
            match &inlined.kind {
                ExprKind::Str(s) => {
                    out.push(Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(res_len),
                            right: Box::new(Expr {
                                kind: ExprKind::Int(s.len() as i64),
                                span: sp,
                                id: Default::default(),
                            }),
                        },
                        span: sp,
                        id: Default::default(),
                    });
                }
                ExprKind::Ident(p) if seq_params.contains(p.as_str()) => {
                    out.push(Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Eq,
                            left: Box::new(res_len),
                            right: Box::new(mk_len_call_expr(
                                Expr {
                                    kind: ExprKind::Ident(p.clone()),
                                    span: sp,
                                    id: Default::default(),
                                },
                                sp,
                            )),
                        },
                        span: sp,
                        id: Default::default(),
                    });
                }
                _ => {}
            }
        } else if let Some(rec) = self.defs.records.get(ret_name).cloned()
            && rec.fields.len() <= 12
        {
            // Case 3: Pure record-returning helpers (`fn make_range(...) SpanRange { ... }`,
            // `if a <= b { SpanRange { ... } } else { SpanRange { ... } }`) — project exact
            // scalar/bool field definitions onto `result.<field>` for zero-annotation callers!
            let param_names: BTreeSet<&str> = f.params.iter().map(|p| p.name.as_str()).collect();
            let norm_e = inline_simple_pure_tail(f)
                .or_else(|| normalize_guard_returns_to_expr(f_canon, &f_canon.body))
                .unwrap_or_else(|| inlined.clone());
            for fld in &rec.fields {
                if !(self.is_repr_int_ty(&fld.ty) || self.is_bool_ty(&fld.ty)) {
                    continue;
                }
                let Some(proj) = project_record_field_expr(&norm_e, &fld.name, &rec, 0) else {
                    continue;
                };
                if expr_has_escaping_control_flow(&proj)
                    || !expr_within_node_budget(&proj, &mut 64usize)
                    || expr_nested_call_depth(&proj) > 3
                    || !self.expr_smt_encodable(&proj)
                {
                    continue;
                }
                let mut free = BTreeSet::new();
                collect_free_idents_expr(&proj, &BTreeSet::new(), &mut free);
                let all_known = free.iter().all(|id| {
                    param_names.contains(id.as_str())
                        || self.defs.consts.contains_key(id)
                        || self.smt.smt_pure_fns.contains_key(id)
                });
                if !all_known {
                    continue;
                }
                out.push(Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Eq,
                        left: Box::new(Expr {
                            kind: ExprKind::Field {
                                target: Box::new(Expr {
                                    kind: ExprKind::Ident("result".into()),
                                    span: sp,
                                    id: Default::default(),
                                }),
                                field: fld.name.clone(),
                            },
                            span: sp,
                            id: Default::default(),
                        }),
                        right: Box::new(proj),
                    },
                    span: sp,
                    id: Default::default(),
                });
            }
        }
        out
    }
}

pub(super) fn collect_expr_fn_calls_for_induct(e: &Expr, out: &mut Vec<(String, Vec<Expr>)>) {
    struct InductCallCollector<'a>(&'a mut Vec<(String, Vec<Expr>)>);
    impl<'ast> AstVisitor<'ast> for InductCallCollector<'_> {
        fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
        fn visit_pattern(&mut self, _pat: &'ast Pattern) {}
        fn visit_expr(&mut self, e: &'ast Expr) {
            if let ExprKind::Call { callee, args } = &e.kind
                && let ExprKind::Ident(fname) = &callee.kind
            {
                self.0.push((fname.clone(), args.iter().map(|a| a.value.clone()).collect()));
            }
            walk_expr(self, e);
        }
    }
    InductCallCollector(out).visit_expr(e);
}

struct CallToFinder<'a> {
    target: &'a str,
    found: bool,
}

impl<'ast> AstVisitor<'ast> for CallToFinder<'_> {
    fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
    fn visit_pattern(&mut self, _pat: &'ast Pattern) {}
    fn visit_expr(&mut self, e: &'ast Expr) {
        if self.found {
            return;
        }
        if let ExprKind::Call { callee, .. } = &e.kind
            && matches!(&callee.kind, ExprKind::Ident(n) if n == self.target)
        {
            self.found = true;
            return;
        }
        walk_expr(self, e);
    }
}

fn expr_contains_call_to(e: &Expr, target: &str) -> bool {
    let mut v = CallToFinder { target, found: false };
    v.visit_expr(e);
    v.found
}

fn block_contains_call_to(b: &Block, target: &str) -> bool {
    let mut v = CallToFinder { target, found: false };
    v.visit_block(b);
    v.found
}

pub(super) fn all_self_calls_strictly_decrease_param(
    e: &Expr,
    target: &str,
    param_idx: usize,
    param_name: &str,
) -> bool {
    struct DecreaseChecker<'a> {
        target: &'a str,
        param_idx: usize,
        param_name: &'a str,
        ok: bool,
    }
    impl<'ast> AstVisitor<'ast> for DecreaseChecker<'_> {
        fn visit_type_expr(&mut self, _ty: &'ast TypeExpr) {}
        fn visit_pattern(&mut self, _pat: &'ast Pattern) {}
        fn visit_block(&mut self, b: &'ast Block) {
            if !self.ok {
                return;
            }
            if !b.stmts.is_empty() {
                self.ok = false;
                return;
            }
            walk_block(self, b);
        }
        fn visit_expr(&mut self, e: &'ast Expr) {
            if !self.ok {
                return;
            }
            match &e.kind {
                ExprKind::Call { callee, args } => {
                    if matches!(&callee.kind, ExprKind::Ident(n) if n == self.target) {
                        let Some(arg) = args.get(self.param_idx) else {
                            self.ok = false;
                            return;
                        };
                        let strictly_smaller = matches!(
                            &arg.value.kind,
                            ExprKind::Binary { op: BinOp::Sub, left, right }
                                if matches!(&left.kind, ExprKind::Ident(v) if v == self.param_name)
                                && matches!(&right.kind, ExprKind::Int(k) if *k >= 1)
                        );
                        if !strictly_smaller {
                            self.ok = false;
                            return;
                        }
                    }
                    walk_expr(self, e);
                }
                ExprKind::If {
                    cond,
                    then_block,
                    else_branch,
                } => {
                    if expr_contains_call_to(cond, self.target) {
                        self.ok = false;
                        return;
                    }
                    self.visit_block(then_block);
                    if let Some(eb) = else_branch {
                        self.visit_expr(eb);
                    }
                }
                _ => walk_expr(self, e),
            }
        }
    }
    let mut v = DecreaseChecker {
        target,
        param_idx,
        param_name,
        ok: true,
    };
    v.visit_expr(e);
    v.ok
}

/// Sound structural well-foundedness check for natural-number recursive `pure fn`s:
/// verifies that the function is genuinely self-recursive with a terminating base guard
/// (`p <= c`, `p < c`, or `p == 0` with `c >= 0`) and that EVERY recursive self-call
/// strictly decreases `p` by a positive integer literal `k >= 1` (`p - k`).
/// Non-terminating definitions like `fn bogus(n Int) Int { 1 + bogus(n) }` are strictly rejected.
pub(super) fn is_well_founded_nat_rec_fn(f: &FnDecl) -> bool {
    if !f.is_pure || f.params.is_empty() {
        return false;
    }
    if !block_contains_call_to(&f.body, &f.name) {
        return false;
    }
    if !f.body.stmts.is_empty() {
        return false;
    }
    let Some(tail) = f.body.tail.as_deref() else {
        return false;
    };
    let ExprKind::If {
        cond,
        then_block,
        else_branch: Some(else_expr),
    } = &tail.kind
    else {
        return false;
    };
    if expr_contains_call_to(cond, &f.name) {
        return false;
    }
    for (pidx, p) in f.params.iter().enumerate() {
        let pname = &p.name;
        let is_base_then = match &cond.kind {
            ExprKind::Binary { op: BinOp::Le, left, right } => {
                matches!(&left.kind, ExprKind::Ident(v) if v == pname)
                    && matches!(&right.kind, ExprKind::Int(c) if *c >= 0)
            }
            ExprKind::Binary { op: BinOp::Lt, left, right } => {
                matches!(&left.kind, ExprKind::Ident(v) if v == pname)
                    && matches!(&right.kind, ExprKind::Int(c) if *c >= 1)
            }
            ExprKind::Binary { op: BinOp::Eq, left, right } => {
                matches!(&left.kind, ExprKind::Ident(v) if v == pname)
                    && matches!(&right.kind, ExprKind::Int(0))
            }
            _ => false,
        };
        if is_base_then
            && !block_contains_call_to(then_block, &f.name)
            && expr_contains_call_to(else_expr, &f.name)
            && all_self_calls_strictly_decrease_param(else_expr, &f.name, pidx, pname)
        {
            return true;
        }
        let is_rec_then = match &cond.kind {
            ExprKind::Binary { op: BinOp::Gt, left, right } => {
                matches!(&left.kind, ExprKind::Ident(v) if v == pname)
                    && matches!(&right.kind, ExprKind::Int(c) if *c >= 0)
            }
            ExprKind::Binary { op: BinOp::Ge, left, right } => {
                matches!(&left.kind, ExprKind::Ident(v) if v == pname)
                    && matches!(&right.kind, ExprKind::Int(c) if *c >= 1)
            }
            _ => false,
        };
        if is_rec_then
            && !expr_contains_call_to(else_expr, &f.name)
            && block_contains_call_to(then_block, &f.name)
            && then_block.stmts.is_empty()
            && then_block.tail.as_deref().is_some_and(|t| {
                all_self_calls_strictly_decrease_param(t, &f.name, pidx, pname)
            })
        {
            return true;
        }
    }
    false
}
