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

fn collect_direct_callees_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match &expr.kind {
        ExprKind::Call { callee, args } => {
            if let ExprKind::Ident(n) = &callee.kind {
                out.insert(n.clone());
            }
            collect_direct_callees_expr(callee, out);
            for a in args {
                collect_direct_callees_expr(&a.value, out);
            }
        }
        ExprKind::Binary { left, right, .. } | ExprKind::Range { start: left, end: right } => {
            collect_direct_callees_expr(left, out);
            collect_direct_callees_expr(right, out);
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::GenericInst { expr: e, .. } => collect_direct_callees_expr(e, out),
        ExprKind::Index { target, index } => {
            collect_direct_callees_expr(target, out);
            collect_direct_callees_expr(index, out);
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            collect_direct_callees_expr(cond, out);
            collect_direct_callees_block(then_block, out);
            if let Some(eb) = else_branch {
                collect_direct_callees_expr(eb, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_direct_callees_expr(scrutinee, out);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    collect_direct_callees_expr(g, out);
                }
                collect_direct_callees_expr(&arm.body, out);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) | ExprKind::Comptime(b) => {
            collect_direct_callees_block(b, out);
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => {
            for e in es {
                collect_direct_callees_expr(e, out);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                collect_direct_callees_expr(v, out);
            }
        }
        _ => {}
    }
}

fn collect_direct_callees_block(b: &Block, out: &mut BTreeSet<String>) {
    for s in &b.stmts {
        match s {
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::LetRecord { value, .. } => {
                collect_direct_callees_expr(value, out)
            }
            Stmt::Assign { target, value, .. } => {
                collect_direct_callees_expr(target, out);
                collect_direct_callees_expr(value, out);
            }
            Stmt::Return { value: Some(v), .. } | Stmt::Expr { expr: v, .. } => {
                collect_direct_callees_expr(v, out)
            }
            Stmt::While { cond, body, .. } => {
                collect_direct_callees_expr(cond, out);
                collect_direct_callees_block(body, out);
            }
            Stmt::For { iter, body, .. } => {
                collect_direct_callees_expr(iter, out);
                collect_direct_callees_block(body, out);
            }
            _ => {}
        }
    }
    if let Some(t) = &b.tail {
        collect_direct_callees_expr(t, out);
    }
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

fn block_has_escaping_control_flow(blk: &Block) -> bool {
    for s in &blk.stmts {
        let escapes = match s {
            Stmt::Return { .. } | Stmt::Break { .. } | Stmt::Continue { .. } => true,
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::LetRecord { value, .. }
            | Stmt::Expr { expr: value, .. } => expr_has_escaping_control_flow(value),
            Stmt::Assign { target, value, .. } => {
                expr_has_escaping_control_flow(target) || expr_has_escaping_control_flow(value)
            }
            Stmt::While { cond, body, .. } => {
                expr_has_escaping_control_flow(cond) || block_has_escaping_control_flow(body)
            }
            Stmt::For { iter, body, .. } => {
                expr_has_escaping_control_flow(iter) || block_has_escaping_control_flow(body)
            }
            Stmt::Phase { body, .. } | Stmt::Defer { body, .. } => {
                block_has_escaping_control_flow(body)
            }
            _ => false,
        };
        if escapes {
            return true;
        }
    }
    blk.tail
        .as_deref()
        .is_some_and(expr_has_escaping_control_flow)
}

fn expr_has_escaping_control_flow(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Try(_) => true,
        ExprKind::Block(b)
        | ExprKind::Unsafe(b)
        | ExprKind::Wrapping(b)
        | ExprKind::Comptime(b) => block_has_escaping_control_flow(b),
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            expr_has_escaping_control_flow(cond)
                || block_has_escaping_control_flow(then_block)
                || else_branch
                    .as_deref()
                    .is_some_and(expr_has_escaping_control_flow)
        }
        ExprKind::Match { scrutinee, arms } => {
            expr_has_escaping_control_flow(scrutinee)
                || arms.iter().any(|a| {
                    a.guard
                        .as_ref()
                        .is_some_and(expr_has_escaping_control_flow)
                        || expr_has_escaping_control_flow(&a.body)
                })
        }
        ExprKind::Binary { left, right, .. }
        | ExprKind::Range {
            start: left,
            end: right,
        }
        | ExprKind::Index {
            target: left,
            index: right,
        } => expr_has_escaping_control_flow(left) || expr_has_escaping_control_flow(right),
        ExprKind::Unary { expr: i, .. }
        | ExprKind::Cast { expr: i, .. }
        | ExprKind::TryCast { expr: i, .. }
        | ExprKind::Await(i)
        | ExprKind::Field { target: i, .. }
        | ExprKind::TupleIndex { target: i, .. }
        | ExprKind::GenericInst { expr: i, .. } => expr_has_escaping_control_flow(i),
        ExprKind::Call { callee, args } => {
            expr_has_escaping_control_flow(callee)
                || args.iter().any(|a| expr_has_escaping_control_flow(&a.value))
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => {
            es.iter().any(expr_has_escaping_control_flow)
        }
        ExprKind::RecordLit { fields, .. } => {
            fields.iter().any(|(_, v)| expr_has_escaping_control_flow(v))
        }
        ExprKind::Lambda { .. } => false,
        _ => false,
    }
}

pub(super) fn inline_simple_pure_tail(f: &FnDecl) -> Option<Expr> {
    let tail = f.body.tail.as_ref()?;
    if expr_has_escaping_control_flow(tail) {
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
    if env_map.is_empty() {
        Some((**tail).clone())
    } else {
        Some(substitute_expr_idents_with_non_callable(tail, &env_map, &param_nc))
    }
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

    norm_slice(
        &alpha_body.stmts,
        alpha_body.tail.as_deref(),
        &param_names,
        &BTreeMap::new(),
        &param_nc,
        0,
    )
}

fn is_pure_param_affine_expr(
    e: &Expr,
    int_params: &BTreeSet<&str>,
    seq_params: &BTreeSet<&str>,
    depth: usize,
) -> bool {
    if depth > 12 {
        return false;
    }
    match &e.kind {
        ExprKind::Int(_) => true,
        ExprKind::Ident(name) => int_params.contains(name.as_str()),
        ExprKind::Unary {
            op: UnOp::Neg,
            expr: inner,
        } => is_pure_param_affine_expr(inner, int_params, seq_params, depth + 1),
        ExprKind::Binary {
            op: BinOp::Add | BinOp::Sub | BinOp::Mul,
            left,
            right,
        } => {
            is_pure_param_affine_expr(left, int_params, seq_params, depth + 1)
                && is_pure_param_affine_expr(right, int_params, seq_params, depth + 1)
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

fn expr_contains_branch(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::If { .. } | ExprKind::Match { .. } => true,
        ExprKind::Binary { left, right, .. } => {
            expr_contains_branch(left) || expr_contains_branch(right)
        }
        ExprKind::Unary { expr: i, .. } => expr_contains_branch(i),
        ExprKind::Block(b) => b.tail.as_deref().is_some_and(expr_contains_branch),
        _ => false,
    }
}

fn collect_ident_refs_in_expr(e: &Expr, out: &mut BTreeSet<String>) {
    match &e.kind {
        ExprKind::Ident(s) => {
            out.insert(s.clone());
        }
        ExprKind::Binary { left, right, .. } => {
            collect_ident_refs_in_expr(left, out);
            collect_ident_refs_in_expr(right, out);
        }
        ExprKind::Unary { expr: i, .. }
        | ExprKind::Field { target: i, .. }
        | ExprKind::Cast { expr: i, .. } => collect_ident_refs_in_expr(i, out),
        ExprKind::Call { callee, args } => {
            collect_ident_refs_in_expr(callee, out);
            for a in args {
                collect_ident_refs_in_expr(&a.value, out);
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            collect_ident_refs_in_expr(cond, out);
            if let Some(t) = &then_block.tail {
                collect_ident_refs_in_expr(t, out);
            }
            if let Some(eb) = else_branch {
                collect_ident_refs_in_expr(eb, out);
            }
        }
        ExprKind::Block(b) => {
            if let Some(t) = &b.tail {
                collect_ident_refs_in_expr(t, out);
            }
        }
        _ => {}
    }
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
                    && is_pure_param_affine_expr(&inlined, &int_params, &seq_params, 0)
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
                collect_ident_refs_in_expr(ret_expr_canon, &mut referenced);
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

        // Case 2: Collection (`List[T]` / `Text` / `Bytes` / `Span` / `MutSpan`) length summaries
        let Some(inlined) = inline_simple_pure_tail(f) else {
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
                        && is_pure_param_affine_expr(&args[0].value, &int_params, &seq_params, 0)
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
                        && is_pure_param_affine_expr(&args[0].value, &int_params, &seq_params, 0)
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
        }
        out
    }
}

pub(super) fn collect_expr_fn_calls_for_induct(e: &Expr, out: &mut Vec<(String, Vec<Expr>)>) {
    match &e.kind {
        ExprKind::Call { callee, args } => {
            if let ExprKind::Ident(fname) = &callee.kind {
                let arg_exprs: Vec<Expr> = args.iter().map(|a| a.value.clone()).collect();
                out.push((fname.clone(), arg_exprs));
            }
            for a in args {
                collect_expr_fn_calls_for_induct(&a.value, out);
            }
        }
        ExprKind::Binary { left, right, .. } => {
            collect_expr_fn_calls_for_induct(left, out);
            collect_expr_fn_calls_for_induct(right, out);
        }
        ExprKind::Unary { expr, .. } => collect_expr_fn_calls_for_induct(expr, out),
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            collect_expr_fn_calls_for_induct(cond, out);
            if let Some(t) = &then_block.tail {
                collect_expr_fn_calls_for_induct(t, out);
            }
            if let Some(eb) = else_branch {
                collect_expr_fn_calls_for_induct(eb, out);
            }
        }
        ExprKind::Block(b) => {
            if let Some(t) = &b.tail {
                collect_expr_fn_calls_for_induct(t, out);
            }
        }
        ExprKind::Quantifier { body, .. } => collect_expr_fn_calls_for_induct(body, out),
        _ => {}
    }
}

fn expr_contains_call_to(e: &Expr, target: &str) -> bool {
    match &e.kind {
        ExprKind::Call { callee, args } => {
            if matches!(&callee.kind, ExprKind::Ident(n) if n == target) {
                return true;
            }
            args.iter().any(|a| expr_contains_call_to(&a.value, target))
        }
        ExprKind::Binary { left, right, .. } => {
            expr_contains_call_to(left, target) || expr_contains_call_to(right, target)
        }
        ExprKind::Unary { expr, .. } => expr_contains_call_to(expr, target),
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            expr_contains_call_to(cond, target)
                || block_contains_call_to(then_block, target)
                || else_branch
                    .as_deref()
                    .is_some_and(|eb| expr_contains_call_to(eb, target))
        }
        ExprKind::Block(b) => block_contains_call_to(b, target),
        _ => false,
    }
}

fn block_contains_call_to(b: &Block, target: &str) -> bool {
    b.stmts.iter().any(|s| match s {
        Stmt::Let { value, .. } => expr_contains_call_to(value, target),
        Stmt::Return { value: Some(v), .. } => expr_contains_call_to(v, target),
        Stmt::Expr { expr, .. } => expr_contains_call_to(expr, target),
        _ => false,
    }) || b.tail.as_deref().is_some_and(|t| expr_contains_call_to(t, target))
}

pub(super) fn all_self_calls_strictly_decrease_param(
    e: &Expr,
    target: &str,
    param_idx: usize,
    param_name: &str,
) -> bool {
    match &e.kind {
        ExprKind::Call { callee, args } => {
            if matches!(&callee.kind, ExprKind::Ident(n) if n == target) {
                let Some(arg) = args.get(param_idx) else {
                    return false;
                };
                let strictly_smaller = matches!(
                    &arg.value.kind,
                    ExprKind::Binary { op: BinOp::Sub, left, right }
                        if matches!(&left.kind, ExprKind::Ident(v) if v == param_name)
                        && matches!(&right.kind, ExprKind::Int(k) if *k >= 1)
                );
                if !strictly_smaller {
                    return false;
                }
            }
            args.iter()
                .all(|a| all_self_calls_strictly_decrease_param(&a.value, target, param_idx, param_name))
        }
        ExprKind::Binary { left, right, .. } => {
            all_self_calls_strictly_decrease_param(left, target, param_idx, param_name)
                && all_self_calls_strictly_decrease_param(right, target, param_idx, param_name)
        }
        ExprKind::Unary { expr, .. } => {
            all_self_calls_strictly_decrease_param(expr, target, param_idx, param_name)
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            !expr_contains_call_to(cond, target)
                && then_block.stmts.is_empty()
                && then_block.tail.as_deref().is_none_or(|t| {
                    all_self_calls_strictly_decrease_param(t, target, param_idx, param_name)
                })
                && else_branch.as_deref().is_none_or(|eb| {
                    all_self_calls_strictly_decrease_param(eb, target, param_idx, param_name)
                })
        }
        ExprKind::Block(b) => {
            b.stmts.is_empty()
                && b.tail.as_deref().is_none_or(|t| {
                    all_self_calls_strictly_decrease_param(t, target, param_idx, param_name)
                })
        }
        _ => true,
    }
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
