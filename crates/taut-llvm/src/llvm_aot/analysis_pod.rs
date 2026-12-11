use super::*;

/// Bundles companion `@ffi.c_src` files and all recursively referenced local `#include "..."` headers
/// into `bundle_dir`, preserving their relative directory layout from their common ancestor root.
/// Returns forward-slash relative paths (within `bundle_dir`) for the top-level C sources.
pub(super) fn bundle_companion_c_sources(
    c_sources: &[PathBuf],
    bundle_dir: &Path,
) -> Result<Vec<String>, String> {
    if c_sources.is_empty() {
        return Ok(Vec::new());
    }
    let mut visited: Vec<PathBuf> = Vec::new();
    let mut queue: Vec<PathBuf> = Vec::new();
    for src in c_sources {
        let canon = fs::canonicalize(src).unwrap_or_else(|_| src.clone());
        if !visited.contains(&canon) {
            visited.push(canon.clone());
            queue.push(canon);
        }
    }
    while let Some(file) = queue.pop() {
        let Ok(txt) = fs::read_to_string(&file) else {
            continue;
        };
        let parent = file.parent().unwrap_or_else(|| Path::new("."));
        for line in txt.lines() {
            let trimmed = line.trim_start();
            if let Some(rest) = trimmed.strip_prefix("#include") {
                let rest = rest.trim_start();
                if let Some(after_q) = rest.strip_prefix('"') {
                    if let Some(end_q) = after_q.find('"') {
                        let inc_rel = &after_q[..end_q];
                        let cand = parent.join(inc_rel);
                        if cand.exists() {
                            let canon = fs::canonicalize(&cand).unwrap_or(cand);
                            if !visited.contains(&canon) {
                                visited.push(canon.clone());
                                queue.push(canon);
                            }
                        }
                    }
                }
            }
        }
    }
    // Compute deepest common ancestor directory of all visited source & local header files
    let mut common_comps: Vec<std::path::Component<'_>> = visited[0]
        .parent()
        .unwrap_or_else(|| Path::new("."))
        .components()
        .collect();
    for f in &visited[1..] {
        let comps: Vec<std::path::Component<'_>> = f
            .parent()
            .unwrap_or_else(|| Path::new("."))
            .components()
            .collect();
        let mut keep = 0usize;
        while keep < common_comps.len() && keep < comps.len() && common_comps[keep] == comps[keep] {
            keep += 1;
        }
        common_comps.truncate(keep);
    }
    let common_root: PathBuf = common_comps.iter().collect();
    fs::create_dir_all(bundle_dir).map_err(|e| e.to_string())?;
    for f in &visited {
        let rel = f
            .strip_prefix(&common_root)
            .ok()
            .filter(|p| !p.as_os_str().is_empty())
            .map(|p| p.to_path_buf())
            .unwrap_or_else(|| PathBuf::from(f.file_name().unwrap_or_default()));
        let dst = bundle_dir.join(&rel);
        if let Some(p) = dst.parent() {
            fs::create_dir_all(p).map_err(|e| e.to_string())?;
        }
        fs::copy(f, &dst).map_err(|e| {
            format!(
                "failed to bundle companion source {} -> {}: {}",
                f.display(),
                dst.display(),
                e
            )
        })?;
    }
    let mut rel_csrcs = Vec::with_capacity(c_sources.len());
    for src in c_sources {
        let canon = fs::canonicalize(src).unwrap_or_else(|_| src.clone());
        let rel = canon
            .strip_prefix(&common_root)
            .ok()
            .filter(|p| !p.as_os_str().is_empty())
            .map(|p| p.to_path_buf())
            .unwrap_or_else(|| PathBuf::from(canon.file_name().unwrap_or_default()));
        rel_csrcs.push(rel.to_string_lossy().replace('\\', "/"));
    }
    Ok(rel_csrcs)
}

pub(super) fn pod_record_layout_of_ty(
    ty: &TypeExpr,
    alias_bases: &BTreeMap<String, TypeExpr>,
    records: &BTreeMap<String, LlvmRecordLayout>,
) -> Option<LlvmRecordLayout> {
    match resolve_alias_ty(ty, alias_bases) {
        TypeExpr::Named { name, args, .. } if args.is_empty() => {
            let lay = records.get(&name)?;
            if lay.is_small_pod() {
                Some(lay.clone())
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(super) fn option_scalar_elem_ty(
    ty: &TypeExpr,
    alias_bases: &BTreeMap<String, TypeExpr>,
    record_names: &BTreeSet<String>,
    enum_names: &BTreeSet<String>,
) -> Option<TypeExpr> {
    match resolve_alias_ty(ty, alias_bases) {
        TypeExpr::Named { name, args, .. } if name == "Option" && args.len() == 1 => {
            let elem = &args[0];
            let resolved_elem = resolve_alias_ty(elem, alias_bases);
            if resolved_elem.display_name() != "Any"
                && !is_rc_type_expr(&resolved_elem, alias_bases, record_names, enum_names)
            {
                Some(elem.clone())
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(super) fn pattern_binds_name(pat: &Pattern, name: &str) -> bool {
    match pat {
        Pattern::Ident(s, _) => s == name,
        Pattern::Variant { binding: Some(b), .. } => b == name,
        Pattern::VariantMulti { patterns, .. } | Pattern::Tuple(patterns, _) => {
            patterns.iter().any(|p| pattern_binds_name(p, name))
        }
        Pattern::Record { fields, .. } => {
            fields.iter().any(|(_, p)| pattern_binds_name(p, name))
        }
        Pattern::Bind { name: bn, pat, .. } => bn == name || pattern_binds_name(pat, name),
        _ => false,
    }
}

pub(super) fn param_only_used_for_field_reads(param: &str, blk: &Block) -> bool {
    let empty_ne = BTreeSet::new();
    let empty_vt = BTreeMap::new();
    let empty_rec = BTreeMap::new();
    let empty_al = BTreeMap::new();
    local_pod_is_stack_safe(
        param,
        &blk.stmts,
        blk.tail.as_deref(),
        &empty_ne,
        &empty_vt,
        &empty_rec,
        &empty_al,
    )
}

pub(super) fn local_pod_is_stack_safe(
    var: &str,
    stmts: &[Stmt],
    tail: Option<&Expr>,
    non_escaping_pod_params: &BTreeSet<(String, usize)>,
    var_types: &BTreeMap<String, TypeExpr>,
    records: &BTreeMap<String, LlvmRecordLayout>,
    alias_bases: &BTreeMap<String, TypeExpr>,
) -> bool {
    for st in stmts {
        match st {
            Stmt::Let { name, value, .. } => {
                if !expr_pod_var_safe(var, value, non_escaping_pod_params, var_types, records, alias_bases) {
                    return false;
                }
                if name == var {
                    // Shadowed for the rest of this block!
                    return true;
                }
            }
            Stmt::LetTuple { names, value, .. } => {
                if !expr_pod_var_safe(var, value, non_escaping_pod_params, var_types, records, alias_bases) {
                    return false;
                }
                if names.iter().any(|n| n == var) {
                    return true;
                }
            }
            Stmt::Assign { target, op, value, .. } => {
                // Reject mutating `var` or `var.field` directly!
                match &target.kind {
                    ExprKind::Ident(n) if n == var => return false,
                    ExprKind::Field { target: obj, .. }
                        if matches!(&obj.kind, ExprKind::Ident(n) if n == var) =>
                    {
                        return false;
                    }
                    ExprKind::Index { target: arr, index } => {
                        if !expr_pod_var_safe(var, arr, non_escaping_pod_params, var_types, records, alias_bases)
                            || !expr_pod_var_safe(var, index, non_escaping_pod_params, var_types, records, alias_bases)
                        {
                            return false;
                        }
                        // Assigning `book[idx] = var` into a flat POD list copies scalar fields by value!
                        let flat_pod_dst = *op == AssignOp::Set
                            && matches!(&value.kind, ExprKind::Ident(vn) if vn == var)
                            && matches!(&arr.kind, ExprKind::Ident(an) if var_types.get(an).and_then(|t| match resolve_alias_ty(t, alias_bases) {
                                TypeExpr::Named { name, args, .. } if name == "List" && args.len() == 1 => {
                                    pod_record_layout_of_ty(&args[0], alias_bases, records)
                                }
                                _ => None,
                            }).is_some());
                        if !flat_pod_dst
                            && !expr_pod_var_safe(var, value, non_escaping_pod_params, var_types, records, alias_bases)
                        {
                            return false;
                        }
                        continue;
                    }
                    _ => {
                        if !expr_pod_var_safe(var, target, non_escaping_pod_params, var_types, records, alias_bases) {
                            return false;
                        }
                    }
                }
                if !expr_pod_var_safe(var, value, non_escaping_pod_params, var_types, records, alias_bases) {
                    return false;
                }
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    if !expr_pod_var_safe(var, v, non_escaping_pod_params, var_types, records, alias_bases) {
                        return false;
                    }
                }
            }
            Stmt::Expr { expr, .. } | Stmt::Assert { cond: expr, .. } => {
                if !expr_pod_var_safe(var, expr, non_escaping_pod_params, var_types, records, alias_bases) {
                    return false;
                }
            }
            Stmt::While { cond, body, .. } => {
                if !expr_pod_var_safe(var, cond, non_escaping_pod_params, var_types, records, alias_bases)
                    || !local_pod_is_stack_safe(
                        var,
                        &body.stmts,
                        body.tail.as_deref(),
                        non_escaping_pod_params,
                        var_types,
                        records,
                        alias_bases,
                    )
                {
                    return false;
                }
            }
            Stmt::For { binding, iter, body, .. } => {
                if !expr_pod_var_safe(var, iter, non_escaping_pod_params, var_types, records, alias_bases) {
                    return false;
                }
                let shadowed = match binding {
                    ForBinding::Ident(v) => v == var,
                    ForBinding::Tuple(vs) => vs.iter().any(|v| v == var),
                };
                if !shadowed
                    && !local_pod_is_stack_safe(
                        var,
                        &body.stmts,
                        body.tail.as_deref(),
                        non_escaping_pod_params,
                        var_types,
                        records,
                        alias_bases,
                    )
                {
                    return false;
                }
            }
            Stmt::Mutate { target, body, .. } | Stmt::Phase { target, body, .. } => {
                if target == var
                    || !local_pod_is_stack_safe(
                        var,
                        &body.stmts,
                        body.tail.as_deref(),
                        non_escaping_pod_params,
                        var_types,
                        records,
                        alias_bases,
                    )
                {
                    return false;
                }
            }
            Stmt::Defer { .. } => return false,
            Stmt::Break { .. } | Stmt::Continue { .. } | Stmt::Ghost { .. } => {}
        }
    }
    if let Some(t) = tail {
        return expr_pod_var_safe(var, t, non_escaping_pod_params, var_types, records, alias_bases);
    }
    true
}

pub(super) fn expr_pod_var_safe(
    var: &str,
    expr: &Expr,
    non_escaping_pod_params: &BTreeSet<(String, usize)>,
    var_types: &BTreeMap<String, TypeExpr>,
    records: &BTreeMap<String, LlvmRecordLayout>,
    alias_bases: &BTreeMap<String, TypeExpr>,
) -> bool {
    match &expr.kind {
        ExprKind::Ident(s) => s != var,
        ExprKind::Field { target, .. } => {
            if matches!(&target.kind, ExprKind::Ident(s) if s == var) {
                return true;
            }
            expr_pod_var_safe(var, target, non_escaping_pod_params, var_types, records, alias_bases)
        }
        ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Str(_)
        | ExprKind::UnitValue { .. } => true,
        ExprKind::Unary { expr: e, .. }
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Await(e)
        | ExprKind::GenericInst { expr: e, .. }
        | ExprKind::Old(e)
        | ExprKind::ArrayRepeat { value: e, .. } => {
            expr_pod_var_safe(var, e, non_escaping_pod_params, var_types, records, alias_bases)
        }
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index { target: left, index: right }
        | ExprKind::Range { start: left, end: right } => {
            expr_pod_var_safe(var, left, non_escaping_pod_params, var_types, records, alias_bases)
                && expr_pod_var_safe(var, right, non_escaping_pod_params, var_types, records, alias_bases)
        }
        ExprKind::Call { callee, args } => {
            if !expr_pod_var_safe(var, callee, non_escaping_pod_params, var_types, records, alias_bases) {
                return false;
            }
            let direct_fname = match &callee.kind {
                ExprKind::Ident(f) => Some(f.as_str()),
                _ => None,
            };
            for (idx, a) in args.iter().enumerate() {
                if matches!(&a.value.kind, ExprKind::Ident(s) if s == var) {
                    let ok = direct_fname
                        .is_some_and(|f| non_escaping_pod_params.contains(&(f.to_string(), idx)));
                    if !ok {
                        return false;
                    }
                } else if !expr_pod_var_safe(var, &a.value, non_escaping_pod_params, var_types, records, alias_bases) {
                    return false;
                }
            }
            true
        }
        ExprKind::RecordLit { fields, .. } => fields
            .iter()
            .all(|(_, v)| expr_pod_var_safe(var, v, non_escaping_pod_params, var_types, records, alias_bases)),
        ExprKind::List(es) | ExprKind::Tuple(es) | ExprKind::MacroCall { args: es, .. } => es
            .iter()
            .all(|e| expr_pod_var_safe(var, e, non_escaping_pod_params, var_types, records, alias_bases)),
        ExprKind::If { cond, then_block, else_branch }
        | ExprKind::ComptimeIf { cond, then_block, else_branch } => {
            expr_pod_var_safe(var, cond, non_escaping_pod_params, var_types, records, alias_bases)
                && local_pod_is_stack_safe(
                    var,
                    &then_block.stmts,
                    then_block.tail.as_deref(),
                    non_escaping_pod_params,
                    var_types,
                    records,
                    alias_bases,
                )
                && else_branch.as_deref().is_none_or(|eb| {
                    expr_pod_var_safe(var, eb, non_escaping_pod_params, var_types, records, alias_bases)
                })
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => local_pod_is_stack_safe(
            var,
            &b.stmts,
            b.tail.as_deref(),
            non_escaping_pod_params,
            var_types,
            records,
            alias_bases,
        ),
        ExprKind::Match { scrutinee, arms } => {
            if !expr_pod_var_safe(var, scrutinee, non_escaping_pod_params, var_types, records, alias_bases) {
                return false;
            }
            for arm in arms {
                if arm.patterns.iter().any(|p| pattern_binds_name(p, var)) {
                    continue;
                }
                if let Some(g) = &arm.guard {
                    if !expr_pod_var_safe(var, g, non_escaping_pod_params, var_types, records, alias_bases) {
                        return false;
                    }
                }
                if !expr_pod_var_safe(var, &arm.body, non_escaping_pod_params, var_types, records, alias_bases) {
                    return false;
                }
            }
            true
        }
        ExprKind::Lambda { params, body, .. } => {
            if params.iter().any(|p| p.name == var) {
                true
            } else {
                // Conservatively reject any mention of `var` inside a closure (may escape!)
                !expr_mentions_ident(var, body)
            }
        }
        _ => false,
    }
}

pub(super) fn expr_mentions_ident(name: &str, expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Ident(s) => s == name,
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index { target: left, index: right }
        | ExprKind::Range { start: left, end: right } => {
            expr_mentions_ident(name, left) || expr_mentions_ident(name, right)
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Await(e)
        | ExprKind::GenericInst { expr: e, .. }
        | ExprKind::Old(e)
        | ExprKind::ArrayRepeat { value: e, .. } => expr_mentions_ident(name, e),
        ExprKind::Call { callee, args } => {
            expr_mentions_ident(name, callee)
                || args.iter().any(|a| expr_mentions_ident(name, &a.value))
        }
        ExprKind::RecordLit { fields, .. } => {
            fields.iter().any(|(_, v)| expr_mentions_ident(name, v))
        }
        ExprKind::List(es) | ExprKind::Tuple(es) | ExprKind::MacroCall { args: es, .. } => {
            es.iter().any(|e| expr_mentions_ident(name, e))
        }
        ExprKind::If { cond, then_block, else_branch } => {
            expr_mentions_ident(name, cond)
                || block_mentions_ident(name, then_block)
                || else_branch
                    .as_deref()
                    .is_some_and(|e| expr_mentions_ident(name, e))
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
            block_mentions_ident(name, b)
        }
        ExprKind::Match { scrutinee, arms } => {
            expr_mentions_ident(name, scrutinee)
                || arms.iter().any(|a| {
                    a.guard.as_ref().is_some_and(|g| expr_mentions_ident(name, g))
                        || expr_mentions_ident(name, &a.body)
                })
        }
        ExprKind::Lambda { body, .. } => expr_mentions_ident(name, body),
        _ => false,
    }
}

pub(super) fn block_mentions_ident(name: &str, blk: &Block) -> bool {
    blk.stmts.iter().any(|s| match s {
        Stmt::Let { value, .. } | Stmt::LetTuple { value, .. } => expr_mentions_ident(name, value),
        Stmt::Assign { target, value, .. } => {
            expr_mentions_ident(name, target) || expr_mentions_ident(name, value)
        }
        Stmt::Return { value: Some(v), .. } | Stmt::Expr { expr: v, .. } | Stmt::Assert { cond: v, .. } => {
            expr_mentions_ident(name, v)
        }
        Stmt::While { cond, body, .. } => {
            expr_mentions_ident(name, cond) || block_mentions_ident(name, body)
        }
        Stmt::For { iter, body, .. } => {
            expr_mentions_ident(name, iter) || block_mentions_ident(name, body)
        }
        Stmt::Mutate { target, body, .. } | Stmt::Phase { target, body, .. } => {
            target == name || block_mentions_ident(name, body)
        }
        Stmt::Defer { body, .. } => block_mentions_ident(name, body),
        _ => false,
    }) || blk.tail.as_deref().is_some_and(|t| expr_mentions_ident(name, t))
}

pub(super) fn llvm_sret_symbol(fname: &str) -> String {
    // Dot-delimited LLVM IR symbol cannot collide with any Taut source function
    // (`taut_fn_<sanitized>`) or C `extern fn` identifier.
    format!("taut_fn.{}.sret", sanitize(fname))
}

pub(super) fn llvm_opt_unboxed_symbol(fname: &str) -> String {
    format!("taut_fn.{}.opt_unboxed", sanitize(fname))
}

pub(super) fn llvm_fn_is_preemptible(f: &FnDecl) -> bool {
    f.attrs.iter().any(|a| a.name == "sync.preemptible") || f.name.starts_with("__closure_")
}

pub(super) fn llvm_specialized_fn_attrs(f: &FnDecl) -> String {
    let mut fn_attrs = String::new();
    let mut has_explicit_inline = false;
    let mut is_cold = false;
    for attr in &f.attrs {
        if attr.name == "inline" {
            has_explicit_inline = true;
            match attr.args.first().map(|a| &a.value.kind) {
                Some(ExprKind::Ident(s) | ExprKind::Str(s)) if s == "always" => {
                    fn_attrs.push_str(" alwaysinline");
                }
                Some(ExprKind::Ident(s) | ExprKind::Str(s)) if s == "never" => {
                    fn_attrs.push_str(" noinline");
                }
                None => fn_attrs.push_str(" alwaysinline"),
                _ => {}
            }
        } else if attr.name == "cold" {
            is_cold = true;
            fn_attrs.push_str(" cold");
        }
    }
    if !has_explicit_inline && !is_cold && fn_is_small_non_recursive_leaf(f) {
        fn_attrs.push_str(" alwaysinline");
    }
    fn_attrs
}

pub(super) fn fn_is_small_non_recursive_leaf(f: &FnDecl) -> bool {
    fn count_block(b: &Block, fname: &str, count: &mut usize) -> bool {
        for s in &b.stmts {
            *count += 1;
            if *count > 32 {
                return false;
            }
            match s {
                Stmt::While { .. } | Stmt::For { .. } | Stmt::Defer { .. } => return false,
                Stmt::Let { value, .. }
                | Stmt::LetTuple { value, .. }
                | Stmt::Return { value: Some(value), .. }
                | Stmt::Expr { expr: value, .. }
                | Stmt::Assert { cond: value, .. } => {
                    if !count_expr(value, fname, count) {
                        return false;
                    }
                }
                Stmt::Assign { target, value, .. } => {
                    if !count_expr(target, fname, count) || !count_expr(value, fname, count) {
                        return false;
                    }
                }
                Stmt::Mutate { body, .. } | Stmt::Phase { body, .. } => {
                    if !count_block(body, fname, count) {
                        return false;
                    }
                }
                _ => {}
            }
        }
        if let Some(t) = &b.tail {
            return count_expr(t, fname, count);
        }
        true
    }
    fn count_expr(e: &Expr, fname: &str, count: &mut usize) -> bool {
        *count += 1;
        if *count > 32 {
            return false;
        }
        match &e.kind {
            ExprKind::Call { callee, args } => {
                if matches!(&callee.kind, ExprKind::Ident(c) if c == fname) {
                    return false;
                }
                count_expr(callee, fname, count)
                    && args.iter().all(|a| count_expr(&a.value, fname, count))
            }
            ExprKind::Binary { left, right, .. }
            | ExprKind::Index { target: left, index: right } => {
                count_expr(left, fname, count) && count_expr(right, fname, count)
            }
            ExprKind::Unary { expr: inner, .. }
            | ExprKind::Field { target: inner, .. }
            | ExprKind::TupleIndex { target: inner, .. } => count_expr(inner, fname, count),
            ExprKind::RecordLit { fields, .. } => {
                fields.iter().all(|(_, v)| count_expr(v, fname, count))
            }
            ExprKind::If { cond, then_block, else_branch } => {
                count_expr(cond, fname, count)
                    && count_block(then_block, fname, count)
                    && else_branch
                        .as_deref()
                        .is_none_or(|eb| count_expr(eb, fname, count))
            }
            ExprKind::Block(b) => count_block(b, fname, count),
            _ => true,
        }
    }
    let mut c = 0usize;
    count_block(&f.body, &f.name, &mut c)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum OptUnboxedMethodKind {
    IsSome,
    IsNone,
    UnwrapOr,
}

pub(super) fn unwrap_trivial_expr(mut expr: &Expr) -> &Expr {
    loop {
        match &expr.kind {
            ExprKind::Block(b) if b.stmts.is_empty() => {
                if let Some(tail) = &b.tail {
                    expr = tail;
                } else {
                    return expr;
                }
            }
            _ => return expr,
        }
    }
}

/// Inspects a resolved `FnDecl`'s signature and AST body to prove whether calling `f`
/// is semantically identical to an unboxed `Option[Scalar]` `is_some`, `is_none`, or
/// `unwrap_or` operation. Never relies on method symbol names.
pub(super) fn classify_opt_unboxed_method(
    f: &FnDecl,
    alias_bases: &BTreeMap<String, TypeExpr>,
    record_names: &BTreeSet<String>,
    enum_names: &BTreeSet<String>,
) -> Option<OptUnboxedMethodKind> {
    if f.is_async
        || !f.type_params.is_empty()
        || !f.requires.is_empty()
        || !f.ensures.is_empty()
        || f.attrs
            .iter()
            .any(|a| a.name == "sync.preemptible" || a.name == "mem.arena")
        || f.params.is_empty()
        || f.params.iter().any(|p| p.is_inout)
        || !f.body.stmts.is_empty()
    {
        return None;
    }
    let elem_ty = option_scalar_elem_ty(&f.params[0].ty, alias_bases, record_names, enum_names)?;
    let tail = unwrap_trivial_expr(f.body.tail.as_ref()?);
    let ExprKind::Match { scrutinee, arms } = &tail.kind else {
        return None;
    };
    if !matches!(&unwrap_trivial_expr(scrutinee).kind, ExprKind::Ident(s) if s == &f.params[0].name)
    {
        return None;
    }
    if arms.len() != 2 || !arms.iter().all(|a| a.guard.is_none() && a.patterns.len() == 1) {
        return None;
    }
    enum OptPat<'a> {
        Some(Option<&'a str>),
        None,
        Wildcard,
    }
    fn classify_pat(p: &Pattern) -> Option<OptPat<'_>> {
        match p {
            Pattern::Variant { name, binding, .. }
                if name == "Some" || name == "Option.Some" =>
            {
                Some(OptPat::Some(binding.as_deref()))
            }
            Pattern::Variant {
                name,
                binding: None,
                ..
            } if name == "None" || name == "Option.None" => Some(OptPat::None),
            Pattern::Wildcard(_) => Some(OptPat::Wildcard),
            _ => None,
        }
    }
    let p0 = classify_pat(&arms[0].patterns[0])?;
    let p1 = classify_pat(&arms[1].patterns[0])?;
    let (some_binding, some_body, none_body) = match (p0, p1) {
        (OptPat::Some(b), OptPat::None | OptPat::Wildcard) => (
            b,
            unwrap_trivial_expr(&arms[0].body),
            unwrap_trivial_expr(&arms[1].body),
        ),
        (OptPat::None, OptPat::Some(b)) => (
            b,
            unwrap_trivial_expr(&arms[1].body),
            unwrap_trivial_expr(&arms[0].body),
        ),
        (OptPat::None, OptPat::Wildcard) => (
            None,
            unwrap_trivial_expr(&arms[1].body),
            unwrap_trivial_expr(&arms[0].body),
        ),
        _ => return None,
    };

    let ret_ty = f.ret_ty.as_ref()?;
    let resolved_ret = resolve_alias_ty(ret_ty, alias_bases);
    match f.params.len() {
        1 => {
            if !matches!(&resolved_ret, TypeExpr::Named { name, args, .. } if name == "Bool" && args.is_empty())
            {
                return None;
            }
            match (&some_body.kind, &none_body.kind) {
                (ExprKind::Bool(true), ExprKind::Bool(false)) => {
                    Some(OptUnboxedMethodKind::IsSome)
                }
                (ExprKind::Bool(false), ExprKind::Bool(true)) => {
                    Some(OptUnboxedMethodKind::IsNone)
                }
                _ => None,
            }
        }
        2 => {
            let elem_name = resolve_alias_ty(&elem_ty, alias_bases).display_name();
            let fallback_name = resolve_alias_ty(&f.params[1].ty, alias_bases).display_name();
            if fallback_name != elem_name || resolved_ret.display_name() != elem_name {
                return None;
            }
            let bind_name = some_binding.filter(|b| *b != "_")?;
            if matches!(&some_body.kind, ExprKind::Ident(s) if s == bind_name)
                && matches!(&none_body.kind, ExprKind::Ident(s) if s == &f.params[1].name)
            {
                Some(OptUnboxedMethodKind::UnwrapOr)
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(super) fn can_lower_unboxed_opt_match(arms: &[MatchArm]) -> bool {
    !arms.is_empty()
        && arms.iter().all(|arm| {
            arm.patterns.len() == 1
                && match &arm.patterns[0] {
                    Pattern::Wildcard(_) => true,
                    Pattern::Variant { name, .. } if name == "Some" => true,
                    Pattern::Variant { name, binding: None, .. } if name == "None" => true,
                    _ => false,
                }
        })
}

pub(super) fn sanitize(s: &str) -> String {
    s.chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect()
}

