use super::*;

/// Stage-1 package-local expansion of self-contained top-level `comptime { ... }` blocks and
/// top-level `macro!(...)` calls BEFORE `taut-pkg` collects `PackageExports`. Any block/macro
/// depending on cross-package imports that are not yet merged is left untouched for full
/// `expand_comptime_and_macros` after all packages are linked.
pub fn expand_local_comptime_blocks(file_items: &mut Vec<Item>, sibling_items: &[Item]) {
    let has_top_ct = file_items
        .iter()
        .any(|i| matches!(i, Item::ComptimeBlock(_) | Item::MacroCall { .. }));
    if !has_top_ct {
        return;
    }
    for _round in 0..4 {
        if !file_items
            .iter()
            .any(|i| matches!(i, Item::ComptimeBlock(_) | Item::MacroCall { .. }))
        {
            break;
        }
        let mut combined = Vec::with_capacity(sibling_items.len() + file_items.len());
        combined.extend(sibling_items.iter().cloned());
        combined.extend(file_items.iter().cloned());
        let tmp_prog = Program {
            items: combined,
            source_files: Vec::new(),
            file_packages: Vec::new(),
            file_pkg_roots: Vec::new(),
            test_file_ids: Vec::new(),
            file_visibility: Vec::new(),
            build_config: BTreeMap::new(),
            comptime_items: Vec::new(),
            comptime_diagnostics: Vec::new(),
            comptime_artifacts: BTreeMap::new(),
            node_provenance: Default::default(),
        };
        let ctx = ComptimeContext::from_program(&tmp_prog);
        let old_items = std::mem::take(file_items);
        let mut new_items = Vec::with_capacity(old_items.len());
        let mut expanded_any = false;
        for item in old_items {
            match item {
                Item::ComptimeBlock(blk) => {
                    let fid = blk.span.file_id;
                    let mut eval = Evaluator::new(&ctx);
                    if let Ok(val) = eval.eval_block(&blk)
                        && !eval.used_whole_program_reflection
                        && let Ok(generated) = splice_items_from_ctval(&val, fid)
                    {
                        new_items.extend(generated);
                        expanded_any = true;
                    } else {
                        new_items.push(Item::ComptimeBlock(blk));
                    }
                }
                Item::MacroCall { name, args, span } => {
                    if let Ok(Some(generated)) = expand_local_top_level_macro(&ctx, &name, &args, span) {
                        new_items.extend(generated);
                        expanded_any = true;
                    } else {
                        new_items.push(Item::MacroCall { name, args, span });
                    }
                }
                other => new_items.push(other),
            }
        }
        *file_items = new_items;
        if !expanded_any {
            break;
        }
    }
}

/// Expand all top-level `comptime { ... }`, top-level `macro!(...)`, expression-level `comptime { ... }`,
/// `comptime if`, `comptime for`, and `name!(...)` macro calls across `program`.
/// Generic `comptime if` / `comptime for` depending on unresolved type parameters are safely
/// preserved for expansion during generic monomorphization (`eval_comptime_in_fn`).
pub fn expand_comptime_and_macros(program: &mut Program) -> Result<(), String> {
    let mut prov_out = std::mem::take(&mut program.node_provenance);
    let mut next_prov_id: u32 = 1_000_000;
    // Pass 1: expand top-level `comptime { ... }` and top-level `name!(...)` (up to 4 rounds for generated items)
    for _round in 0..4 {
        let ctx = ComptimeContext::from_program(program);
        let has_top_ct = program.items.iter().any(|i| {
            matches!(i, Item::ComptimeBlock(_) | Item::MacroCall { .. })
        });
        if !has_top_ct {
            break;
        }
        let old_items = std::mem::take(&mut program.items);
        let mut new_items = Vec::with_capacity(old_items.len());
        for item in old_items {
            match item {
                Item::ComptimeBlock(blk) => {
                    let fid = blk.span.file_id;
                    let cspan = blk.span;
                    let mut eval = Evaluator::new(&ctx);
                    let val = eval.eval_block(&blk)?;
                    let mut generated = splice_items_from_ctval(&val, fid)?;
                    crate::mark_expanded_items_provenance(
                        &mut generated,
                        cspan,
                        None,
                        &mut prov_out,
                        &mut next_prov_id,
                    );
                    new_items.extend(generated);
                }
                Item::MacroCall { name, args, span } => {
                    let mut generated = expand_top_level_macro(&ctx, &name, &args, span)?;
                    crate::mark_expanded_items_provenance(
                        &mut generated,
                        span,
                        None,
                        &mut prov_out,
                        &mut next_prov_id,
                    );
                    new_items.extend(generated);
                }
                other => new_items.push(other),
            }
        }
        program.items = new_items;
    }

    // Pass 1b: expand user-defined `@derive_impl(TraitName)` generators on records and enums (ADR-0005).
    // Manual `impl Trait for T` always takes precedence; `@derive_impl(Trait)` takes precedence over built-in `derive.rs`.
    {
        let ctx = ComptimeContext::from_program(program);
        if !ctx.derive_impls.is_empty() {
            let mut existing_explicit_impls: BTreeSet<(String, String)> = BTreeSet::new();
            let mut existing_inherent_methods: BTreeSet<(String, String)> = BTreeSet::new();
            for item in &program.items {
                if let Item::Impl(imp) = item {
                    if let Some(iface) = &imp.interface {
                        let iname = iface.display_name();
                        existing_explicit_impls
                            .insert((imp.target_ty.display_name(), iname.clone()));
                        if let TypeExpr::Named { name, .. } = &imp.target_ty {
                            existing_explicit_impls.insert((name.clone(), iname));
                        }
                    } else {
                        for m in &imp.methods {
                            existing_inherent_methods
                                .insert((imp.target_ty.display_name(), m.name.clone()));
                            if let TypeExpr::Named { name, .. } = &imp.target_ty {
                                existing_inherent_methods.insert((name.clone(), m.name.clone()));
                            }
                        }
                    }
                }
            }
            let mut derived_items = Vec::new();
            for item in &program.items {
                let (tname, attrs, span) = match item {
                    Item::Record(r) => (&r.name, &r.attrs, r.span),
                    Item::Enum(e) => (&e.name, &e.attrs, e.span),
                    _ => continue,
                };
                for attr in attrs {
                    if attr.name != "derive" {
                        continue;
                    }
                    for arg in &attr.args {
                        let ExprKind::Ident(dname) = &arg.value.kind else {
                            continue;
                        };
                        let has_direct_impl = ctx.derive_impls.contains_key(dname);
                        let canonical = if has_direct_impl {
                            dname.as_str()
                        } else {
                            match dname.as_str() {
                                "Serialize" => "ToJson",
                                "Deserialize" => "FromJson",
                                other => other,
                            }
                        };
                        if existing_explicit_impls.contains(&(tname.clone(), dname.clone()))
                            || (!has_direct_impl
                                && existing_explicit_impls.contains(&(tname.clone(), canonical.to_string())))
                            || (dname == "FromRepr"
                                && existing_inherent_methods.contains(&(tname.clone(), "from_int".into())))
                            || (dname == "Name"
                                && existing_inherent_methods.contains(&(tname.clone(), "name".into())))
                        {
                            continue;
                        }
                        if let Some(gen_fn) = ctx.derive_impls.get(dname).or_else(|| ctx.derive_impls.get(canonical)) {
                            let info = ctx.type_info_val(&TypeExpr::Named {
                                name: tname.clone(),
                                version: None,
                                args: Vec::new(),
                                span,
                            });
                            let mut eval = Evaluator::new(&ctx);
                            let val = eval.call_fn(gen_fn, vec![info]).map_err(|e| {
                                format!(
                                    "@derive({}) generator `{}` failed on `{}` at {}: {}",
                                    dname, gen_fn.name, tname, span, e
                                )
                            })?;
                            program.comptime_diagnostics.extend(eval.diagnostics);
                            let mut items = splice_items_from_ctval(&val, 0)?;
                            if !items.is_empty() {
                                crate::mark_expanded_items_provenance(
                                    &mut items,
                                    span,
                                    None,
                                    &mut prov_out,
                                    &mut next_prov_id,
                                );
                                existing_explicit_impls.insert((tname.clone(), dname.clone()));
                                if !has_direct_impl {
                                    existing_explicit_impls.insert((tname.clone(), canonical.to_string()));
                                }
                                for it in &items {
                                    if let Item::Impl(imp) = it {
                                        if let Some(iface) = &imp.interface {
                                            existing_explicit_impls.insert((tname.clone(), iface.display_name()));
                                        } else {
                                            for m in &imp.methods {
                                                existing_inherent_methods
                                                    .insert((tname.clone(), m.name.clone()));
                                            }
                                        }
                                    }
                                }
                                derived_items.extend(items);
                            }
                        }
                    }
                }
            }
            program.items.extend(derived_items);
        }
    }

    // Pass 1c: expand generic `@gpu.specialize(spec_name = Type | [Type1, ...], ...)` kernels
    // into concrete monomorphized `@gpu.kernel` / `@gpu.device` items BEFORE Pass 2 evaluates
    // `comptime if` inside function bodies (so `comptime if type_name[T]() == "Float16"` folds!).
    expand_gpu_specializations(program)?;

    // Pass 2: expand expressions/statements/predicates inside all items
    let ctx = ComptimeContext::from_program(program);
    for item in &mut program.items {
        expand_item(&ctx, item)?;
    }
    if let Ok(mut guard) = ctx.expansion_prov.lock() {
        prov_out.extend(std::mem::take(&mut guard.1));
    }

    // Pass 3: run user/stdlib `@comptime.check` static verifier hooks and collect
    // structured diagnostics (`compile_error_at`) + named artifacts (`comptime_emit_artifact`).
    {
        let check_ctx = ComptimeContext::from_program(program);
        if !check_ctx.comptime_checks.is_empty() {
            let mut eval = Evaluator::new(&check_ctx);
            for check_fn in &check_ctx.comptime_checks {
                eval.call_fn(check_fn, Vec::new()).map_err(|e| {
                    format!(
                        "@comptime.check `{}` failed at {}: {}",
                        check_fn.name, check_fn.span, e
                    )
                })?;
            }
            program.comptime_diagnostics.extend(eval.diagnostics);
            for (k, v) in eval.artifacts {
                merge_comptime_artifact(&mut program.comptime_artifacts, k, v);
            }
        }
    }

    // Move declarative `Item::Macro` and compile-time-only `comptime fn` definitions out of
    // runtime `program.items` into `program.comptime_items` so codegen never emits them while
    // LSP / IDE navigation retains exact spans & signatures!
    let mut kept = Vec::with_capacity(program.items.len());
    for item in std::mem::take(&mut program.items) {
        match item {
            Item::Macro(_) => program.comptime_items.push(item),
            Item::Fn(ref f)
                if f.is_comptime
                    || f.attrs
                        .iter()
                        .any(|a| a.name == "derive_impl" || a.name == "comptime.check") =>
            {
                program.comptime_items.push(item)
            }
            other => kept.push(other),
        }
    }
    program.items = kept;
    expand_record_updates(program, &mut prov_out, &mut next_prov_id);
    resolve_const_patterns(program)?;
    program.node_provenance = prov_out;
    crate::assign_node_ids(program);
    Ok(())
}

#[derive(Clone)]
enum ResolvedConstPat {
    Int(i64),
    Bool(bool),
    Str(String),
}

fn resolve_const_patterns(program: &mut Program) -> Result<(), String> {
    let ctx = ComptimeContext::from_program(program);
    if ctx.consts.is_empty() && !program_has_const_range(program) {
        return Ok(());
    }
    // Collect all declared enum variant names (both short and qualified) plus built-in Option/Result variants
    // so enum variants always keep precedence over identically-named constants.
    let mut enum_variants: BTreeSet<String> = ["Some", "None", "Ok", "Err"]
        .into_iter()
        .map(String::from)
        .collect();
    for item in &program.items {
        if let Item::Enum(ed) = item {
            for v in &ed.variants {
                enum_variants.insert(v.name.clone());
                enum_variants.insert(format!("{}.{}", ed.name, v.name));
            }
        }
    }

    let mut const_vals: BTreeMap<String, ResolvedConstPat> = BTreeMap::new();
    for (cname, cexpr) in &ctx.consts {
        let mut eval = Evaluator::new(&ctx);
        if let Ok(val) = eval.eval_expr(cexpr) {
            match val {
                CtVal::Int(n) => {
                    const_vals.insert(cname.clone(), ResolvedConstPat::Int(n));
                }
                CtVal::Bool(b) => {
                    const_vals.insert(cname.clone(), ResolvedConstPat::Bool(b));
                }
                CtVal::Text(s) => {
                    const_vals.insert(cname.clone(), ResolvedConstPat::Str(s));
                }
                _ => {}
            }
        }
    }

    for item in &mut program.items {
        match item {
            Item::Fn(f) => resolve_const_pats_in_fn(f, &const_vals, &enum_variants)?,
            Item::Impl(imp) => {
                for m in &mut imp.methods {
                    resolve_const_pats_in_fn(m, &const_vals, &enum_variants)?;
                }
            }
            Item::Interface(iface) => {
                for m in &mut iface.methods {
                    if let Some(b) = &mut m.default_body {
                        resolve_const_pats_in_block(b, &const_vals, &enum_variants)?;
                    }
                }
            }
            Item::Const(c) => resolve_const_pats_in_expr(&mut c.value, &const_vals, &enum_variants)?,
            _ => {}
        }
    }
    Ok(())
}

fn program_has_const_range(program: &Program) -> bool {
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
            ExprKind::Block(b) => block_has(b),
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
            | Stmt::Assign { value, .. }
            | Stmt::Expr { expr: value, .. } => expr_has(value),
            Stmt::Return { value, .. } => value.as_ref().is_some_and(expr_has),
            Stmt::Break { value, .. } => value.as_deref().is_some_and(expr_has),
            Stmt::While { cond, body, .. } => expr_has(cond) || block_has(body),
            Stmt::For { iter, body, .. } => expr_has(iter) || block_has(body),
            Stmt::Defer { body, .. } | Stmt::Mutate { body, .. } => block_has(body),
            _ => false,
        }) || b.tail.as_deref().is_some_and(expr_has)
    }
    program.items.iter().any(|it| match it {
        Item::Fn(f) => block_has(&f.body),
        Item::Impl(imp) => imp.methods.iter().any(|m| block_has(&m.body)),
        _ => false,
    })
}

fn resolve_const_pats_in_fn(
    f: &mut FnDecl,
    consts: &BTreeMap<String, ResolvedConstPat>,
    enum_variants: &BTreeSet<String>,
) -> Result<(), String> {
    for r in &mut f.requires {
        resolve_const_pats_in_expr(r, consts, enum_variants)?;
    }
    for e in &mut f.ensures {
        resolve_const_pats_in_expr(e, consts, enum_variants)?;
    }
    resolve_const_pats_in_block(&mut f.body, consts, enum_variants)
}

fn resolve_const_pats_in_pat(
    pat: &mut Pattern,
    consts: &BTreeMap<String, ResolvedConstPat>,
    enum_variants: &BTreeSet<String>,
) -> Result<(), String> {
    match pat {
        Pattern::Variant {
            name,
            binding: None,
            span,
        } => {
            if !enum_variants.contains(name.as_str())
                && let Some(cv) = consts.get(name.as_str())
            {
                let sp = *span;
                *pat = match cv {
                    ResolvedConstPat::Int(n) => Pattern::Int(*n, sp),
                    ResolvedConstPat::Bool(b) => Pattern::Bool(*b, sp),
                    ResolvedConstPat::Str(s) => Pattern::Str(s.clone(), sp),
                };
            }
        }
        Pattern::ConstRange {
            start_const,
            start_int,
            end_const,
            end_int,
            inclusive,
            span,
        } => {
            let resolve_bound = |cname: &Option<String>, cint: Option<i64>| -> Result<i64, String> {
                if let Some(n) = cint {
                    return Ok(n);
                }
                let name = cname
                    .as_deref()
                    .ok_or_else(|| format!("missing range pattern bound at {}", span))?;
                match consts.get(name) {
                    Some(ResolvedConstPat::Int(n)) => Ok(*n),
                    Some(_) => Err(format!(
                        "range pattern bound `{}` at {} must be an integer constant",
                        name, span
                    )),
                    None => Err(format!(
                        "unresolved constant `{}` in match range pattern at {}",
                        name, span
                    )),
                }
            };
            let lo = resolve_bound(start_const, *start_int)?;
            let hi = resolve_bound(end_const, *end_int)?;
            let inc = *inclusive;
            let sp = *span;
            *pat = Pattern::Range {
                start: lo,
                end: hi,
                inclusive: inc,
                span: sp,
            };
        }
        Pattern::VariantMulti { patterns, .. } | Pattern::Tuple(patterns, _) => {
            for p in patterns {
                resolve_const_pats_in_pat(p, consts, enum_variants)?;
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                resolve_const_pats_in_pat(p, consts, enum_variants)?;
            }
        }
        Pattern::Bind { pat: inner, .. } => {
            resolve_const_pats_in_pat(inner, consts, enum_variants)?;
        }
        _ => {}
    }
    Ok(())
}

fn resolve_const_pats_in_block(
    blk: &mut Block,
    consts: &BTreeMap<String, ResolvedConstPat>,
    enum_variants: &BTreeSet<String>,
) -> Result<(), String> {
    for stmt in &mut blk.stmts {
        match stmt {
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::Expr { expr: value, .. } => {
                resolve_const_pats_in_expr(value, consts, enum_variants)?;
            }
            Stmt::Assign { target, value, .. } => {
                resolve_const_pats_in_expr(target, consts, enum_variants)?;
                resolve_const_pats_in_expr(value, consts, enum_variants)?;
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    resolve_const_pats_in_expr(v, consts, enum_variants)?;
                }
            }
            Stmt::Break { value, .. } => {
                if let Some(v) = value {
                    resolve_const_pats_in_expr(v, consts, enum_variants)?;
                }
            }
            Stmt::Assert { cond, proof, .. } => {
                resolve_const_pats_in_expr(cond, consts, enum_variants)?;
                if let Some(pb) = proof {
                    resolve_const_pats_in_block(pb, consts, enum_variants)?;
                }
            }
            Stmt::While {
                cond,
                invariants,
                decreases,
                body,
                ..
            } => {
                resolve_const_pats_in_expr(cond, consts, enum_variants)?;
                for inv in invariants {
                    resolve_const_pats_in_expr(inv, consts, enum_variants)?;
                }
                if let Some(dec) = decreases {
                    resolve_const_pats_in_expr(dec, consts, enum_variants)?;
                }
                resolve_const_pats_in_block(body, consts, enum_variants)?;
            }
            Stmt::For {
                iter,
                step,
                invariants,
                body,
                ..
            } => {
                resolve_const_pats_in_expr(iter, consts, enum_variants)?;
                if let Some(st) = step {
                    resolve_const_pats_in_expr(st, consts, enum_variants)?;
                }
                for inv in invariants {
                    resolve_const_pats_in_expr(inv, consts, enum_variants)?;
                }
                resolve_const_pats_in_block(body, consts, enum_variants)?;
            }
            Stmt::Defer { body, .. }
            | Stmt::Mutate { body, .. }
            | Stmt::Ghost { body, .. } => {
                resolve_const_pats_in_block(body, consts, enum_variants)?;
            }
            Stmt::Continue { .. } => {}
            _ => {}
        }
    }
    if let Some(t) = &mut blk.tail {
        resolve_const_pats_in_expr(t, consts, enum_variants)?;
    }
    Ok(())
}

fn resolve_const_pats_in_expr(
    expr: &mut Expr,
    consts: &BTreeMap<String, ResolvedConstPat>,
    enum_variants: &BTreeSet<String>,
) -> Result<(), String> {
    match &mut expr.kind {
        ExprKind::Match { scrutinee, arms } => {
            resolve_const_pats_in_expr(scrutinee, consts, enum_variants)?;
            for arm in arms {
                for p in &mut arm.patterns {
                    resolve_const_pats_in_pat(p, consts, enum_variants)?;
                }
                if let Some(g) = &mut arm.guard {
                    resolve_const_pats_in_expr(g, consts, enum_variants)?;
                }
                resolve_const_pats_in_expr(&mut arm.body, consts, enum_variants)?;
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            resolve_const_pats_in_expr(cond, consts, enum_variants)?;
            resolve_const_pats_in_block(then_block, consts, enum_variants)?;
            if let Some(eb) = else_branch {
                resolve_const_pats_in_expr(eb, consts, enum_variants)?;
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
            resolve_const_pats_in_block(b, consts, enum_variants)?;
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::ArrayRepeat { value: e, .. }
        | ExprKind::Await(e)
        | ExprKind::Old(e)
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. } => {
            resolve_const_pats_in_expr(e, consts, enum_variants)?;
        }
        ExprKind::Binary { left, right, .. }
        | ExprKind::Range {
            start: left,
            end: right,
            ..
        }
        | ExprKind::Index {
            target: left,
            index: right,
        } => {
            resolve_const_pats_in_expr(left, consts, enum_variants)?;
            resolve_const_pats_in_expr(right, consts, enum_variants)?;
        }
        ExprKind::Call { callee, args } => {
            resolve_const_pats_in_expr(callee, consts, enum_variants)?;
            for a in args {
                resolve_const_pats_in_expr(&mut a.value, consts, enum_variants)?;
            }
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => {
            for e in es {
                resolve_const_pats_in_expr(e, consts, enum_variants)?;
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                resolve_const_pats_in_expr(v, consts, enum_variants)?;
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            resolve_const_pats_in_expr(base, consts, enum_variants)?;
            for (_, v) in fields {
                resolve_const_pats_in_expr(v, consts, enum_variants)?;
            }
        }
        ExprKind::Lambda { body, .. } => {
            resolve_const_pats_in_expr(body, consts, enum_variants)?;
        }
        ExprKind::Quantifier {
            triggers,
            lo,
            hi,
            body,
            ..
        } => {
            for t in triggers {
                resolve_const_pats_in_expr(t, consts, enum_variants)?;
            }
            resolve_const_pats_in_expr(lo, consts, enum_variants)?;
            resolve_const_pats_in_expr(hi, consts, enum_variants)?;
            resolve_const_pats_in_expr(body, consts, enum_variants)?;
        }
        _ => {}
    }
    Ok(())
}

/// Expand any remaining `comptime if` / `comptime for` / `comptime { ... }` / `name!(...)` inside
/// a freshly monomorphized function (called from `taut-codegen` after substituting generic `T`).
pub fn eval_comptime_in_fn(ctx: &ComptimeContext, f: &mut FnDecl) -> Result<(), String> {
    let type_params: BTreeSet<String> = f.type_params.iter().cloned().collect();
    let mut var_types = BTreeMap::new();
    for p in &f.params {
        var_types.insert(p.name.clone(), p.ty.clone());
    }
    for r in &mut f.requires {
        expand_expr(ctx, r, &type_params, &var_types, 0)?;
    }
    for e in &mut f.ensures {
        expand_expr(ctx, e, &type_params, &var_types, 0)?;
    }
    expand_block(ctx, &mut f.body, &type_params, &mut var_types, 0)
}

pub(super) fn splice_items_from_ctval(val: &CtVal, file_id: u32) -> Result<Vec<Item>, String> {
    match val {
        CtVal::QuoteItems(items) => Ok(items.clone()),
        CtVal::Text(src) => {
            if src.trim().is_empty() {
                return Ok(Vec::new());
            }
            let parsed = parse_with_file_id(src, file_id)
                .map_err(|e| format!("comptime generated invalid Taut items ({}):\n{}", e, src))?;
            Ok(parsed.items)
        }
        CtVal::List(elems) => {
            let mut out = Vec::new();
            for e in elems {
                out.extend(splice_items_from_ctval(e, file_id)?);
            }
            Ok(out)
        }
        CtVal::Unit => Ok(Vec::new()),
        other => Err(format!(
            "top-level `comptime` block must return `QuoteItems`, `Text`, or `List[...]` of generated code, got {:?}",
            other
        )),
    }
}

pub(super) fn splice_match_arms_from_ctval(
    val: &CtVal,
    file_id: u32,
) -> Result<Vec<MatchArm>, String> {
    match val {
        CtVal::QuoteMatchArms(arms) => Ok(arms.clone()),
        CtVal::Text(src) => {
            if src.trim().is_empty() {
                return Ok(Vec::new());
            }
            parse_match_arms_str(src, file_id).map_err(|e| {
                format!("comptime generated invalid Taut match arms ({}):\n{}", e, src)
            })
        }
        CtVal::List(elems) => {
            let mut out = Vec::new();
            for e in elems {
                out.extend(splice_match_arms_from_ctval(e, file_id)?);
            }
            Ok(out)
        }
        CtVal::Unit => Ok(Vec::new()),
        other => Err(format!(
            "`comptime` inside `match` must return `quote match_arms`, `Text`, or `List[...]` of match arms, got {:?}",
            other
        )),
    }
}

pub(super) fn unwrap_quote_fragment(mut expr: &Expr) -> &Expr {
    while let ExprKind::Block(b) = &expr.kind {
        if b.stmts.is_empty() {
            if let Some(t) = &b.tail {
                expr = t;
                continue;
            }
        }
        break;
    }
    expr
}

/// Stage-1 helper for top-level `macro!(...)` calls: returns `Ok(None)` if a `comptime fn`
/// touches whole-program reflection (`fns_with_attr`, etc.), deferring expansion to Stage-2.
fn expand_local_top_level_macro(
    ctx: &ComptimeContext,
    name: &str,
    args: &[Expr],
    span: Span,
) -> Result<Option<Vec<Item>>, String> {
    if let Some(fdecl) = ctx.fns.get(name) {
        let mut eval = Evaluator::new(ctx);
        let mut ct_args = Vec::new();
        for a in args {
            ct_args.push(eval.eval_expr(a)?);
        }
        let val = eval.call_fn(fdecl, ct_args)?;
        if eval.used_whole_program_reflection {
            return Ok(None);
        }
        return splice_items_from_ctval(&val, span.file_id).map(Some);
    }
    expand_top_level_macro(ctx, name, args, span).map(Some)
}

/// Resolves `$unquote_ident$<expr>` declaration names inside a declarative `macro` returning
/// `quote items { ... }` (supports both bare identifier args `def_fn!(foo)` and `Text` expressions
/// like `def_fn!("enc_" ++ "add")`), validating the resulting identifier fail-closed.
fn resolve_macro_decl_name(
    ctx: &ComptimeContext,
    name: &mut String,
    subst: &BTreeMap<String, Expr>,
    span: Span,
) -> Result<(), String> {
    let Some(expr_src) = name.strip_prefix(crate::UNQUOTE_IDENT_NAME_PREFIX) else {
        return Ok(());
    };
    let mut expr = parse_expr_str(expr_src, span.file_id).map_err(|e| {
        format!(
            "invalid expression `{}` inside `unquote_ident(...)`: {}",
            expr_src, e.message
        )
    })?;
    subst_expr_params(&mut expr, subst);
    let resolved = if let ExprKind::Ident(id) = &expr.kind {
        id.clone()
    } else {
        let mut eval = Evaluator::new(ctx);
        let val = eval.eval_expr(&expr)?;
        match val {
            CtVal::Text(s) => s,
            other => {
                return Err(format!(
                    "`unquote_ident(...)` expects Text or identifier argument, got {:?}",
                    other
                ));
            }
        }
    };
    eval::validate_unquote_ident(&resolved)?;
    *name = resolved;
    Ok(())
}

pub(super) fn expand_top_level_macro(
    ctx: &ComptimeContext,
    name: &str,
    args: &[Expr],
    span: Span,
) -> Result<Vec<Item>, String> {
    if let Some(fdecl) = ctx.fns.get(name) {
        let mut eval = Evaluator::new(ctx);
        let mut ct_args = Vec::new();
        for a in args {
            ct_args.push(eval.eval_expr(a)?);
        }
        let val = eval.call_fn(fdecl, ct_args)?;
        return splice_items_from_ctval(&val, 0);
    }
    if let Some(mdecl) = ctx.macros.get(name) {
        if mdecl.params.len() != args.len() {
            return Err(format!(
                "macro `{}` expects {} argument(s), got {}",
                name,
                mdecl.params.len(),
                args.len()
            ));
        }
        let mut subst = BTreeMap::new();
        for (p, a) in mdecl.params.iter().zip(args.iter()) {
            subst.insert(p.clone(), a.clone());
        }
        match &unwrap_quote_fragment(&mdecl.body).kind {
            ExprKind::QuoteExpr(_) => {
                return Err(format!(
                    "fragment kind mismatch: macro `{}!` returns `quote expr`, which cannot be expanded in declaration/item position (expected `quote items`) at {}",
                    name, span
                ));
            }
            ExprKind::QuoteItems(qitems) => {
                let mut out_items = qitems.clone();
                let hyg_id = HYGIENE_COUNTER.fetch_add(1, Ordering::Relaxed);
                let param_set: BTreeSet<String> = mdecl.params.iter().cloned().collect();
                for it in &mut out_items {
                    match it {
                        Item::Fn(f) => {
                            resolve_macro_decl_name(ctx, &mut f.name, &subst, f.span)?;
                            let mut renames = BTreeMap::new();
                            hygienize_block(&mut f.body, &param_set, &mut renames, hyg_id);
                            subst_block_params(&mut f.body, &subst);
                        }
                        Item::Impl(imp) => {
                            for m in &mut imp.methods {
                                resolve_macro_decl_name(ctx, &mut m.name, &subst, m.span)?;
                                let mut renames = BTreeMap::new();
                                hygienize_block(&mut m.body, &param_set, &mut renames, hyg_id);
                                subst_block_params(&mut m.body, &subst);
                            }
                        }
                        Item::Const(c) => {
                            resolve_macro_decl_name(ctx, &mut c.name, &subst, c.span)?;
                            subst_expr_params(&mut c.value, &subst);
                        }
                        Item::Record(r) => {
                            resolve_macro_decl_name(ctx, &mut r.name, &subst, r.span)?;
                        }
                        Item::Enum(e) => {
                            resolve_macro_decl_name(ctx, &mut e.name, &subst, e.span)?;
                        }
                        Item::TypeAlias(ta) => {
                            resolve_macro_decl_name(ctx, &mut ta.name, &subst, ta.span)?;
                        }
                        _ => {}
                    }
                }
                return Ok(out_items);
            }
            _ => {}
        }
        let mut body = mdecl.body.clone();
        subst_expr_params(&mut body, &subst);
        let mut eval = Evaluator::new(ctx);
        let val = eval.eval_expr(&body)?;
        return splice_items_from_ctval(&val, 0);
    }
    Err(format!("unknown top-level macro `{}!` at {}", name, span))
}

pub(super) fn expand_item(ctx: &ComptimeContext, item: &mut Item) -> Result<(), String> {
    let empty_tp = BTreeSet::new();
    match item {
        Item::Fn(f) => {
            let tp: BTreeSet<String> = f.type_params.iter().cloned().collect();
            let mut vt = BTreeMap::new();
            for p in &mut f.params {
                vt.insert(p.name.clone(), p.ty.clone());
                if let Some(pr) = &mut p.predicate {
                    expand_expr(ctx, pr, &tp, &vt, 0)?;
                }
            }
            for r in &mut f.requires {
                expand_expr(ctx, r, &tp, &vt, 0)?;
            }
            for e in &mut f.ensures {
                expand_expr(ctx, e, &tp, &vt, 0)?;
            }
            expand_block(ctx, &mut f.body, &tp, &mut vt, 0)?;
        }
        Item::TypeAlias(ta) => {
            let mut vt = BTreeMap::new();
            vt.insert("self".into(), ta.base.clone());
            if let Some(p) = &mut ta.predicate {
                expand_expr(ctx, p, &empty_tp, &vt, 0)?;
            }
        }
        Item::Record(r) => {
            let tp: BTreeSet<String> = r.type_params.iter().cloned().collect();
            let mut vt = BTreeMap::new();
            for f in &r.fields {
                vt.insert(f.name.clone(), f.ty.clone());
            }
            for f in &mut r.fields {
                let mut fvt = vt.clone();
                fvt.insert("self".into(), f.ty.clone());
                if let Some(p) = &mut f.predicate {
                    expand_expr(ctx, p, &tp, &fvt, 0)?;
                }
                if let Some(d) = &mut f.default {
                    expand_expr(ctx, d, &tp, &vt, 0)?;
                }
            }
            for w in &mut r.where_clauses {
                expand_expr(ctx, w, &tp, &vt, 0)?;
            }
        }
        Item::Impl(imp) => {
            let mut tp: BTreeSet<String> = imp.type_params.iter().cloned().collect();
            for m in &mut imp.methods {
                let mut mtp = tp.clone();
                mtp.extend(m.type_params.iter().cloned());
                let mut mvt = BTreeMap::new();
                mvt.insert("self".into(), imp.target_ty.clone());
                for p in &m.params {
                    mvt.insert(p.name.clone(), p.ty.clone());
                }
                for r in &mut m.requires {
                    expand_expr(ctx, r, &mtp, &mvt, 0)?;
                }
                for e in &mut m.ensures {
                    expand_expr(ctx, e, &mtp, &mvt, 0)?;
                }
                expand_block(ctx, &mut m.body, &mtp, &mut mvt, 0)?;
            }
            let _ = &mut tp;
        }
        Item::Const(c) => {
            let vt = BTreeMap::new();
            expand_expr(ctx, &mut c.value, &empty_tp, &vt, 0)?;
        }
        _ => {}
    }
    Ok(())
}

pub(super) fn expand_block(
    ctx: &ComptimeContext,
    blk: &mut Block,
    type_params: &BTreeSet<String>,
    var_types: &mut BTreeMap<String, TypeExpr>,
    depth: usize,
) -> Result<(), String> {
    let saved = var_types.clone();
    let old_stmts = std::mem::take(&mut blk.stmts);
    let mut new_stmts = Vec::with_capacity(old_stmts.len());
    for mut s in old_stmts {
        match &mut s {
            Stmt::Let { name, ty, value, .. } => {
                expand_expr(ctx, value, type_params, var_types, depth)?;
                let eff = ty
                    .clone()
                    .unwrap_or_else(|| quick_infer_expr_ty(ctx, value, var_types));
                var_types.insert(name.clone(), eff);
                new_stmts.push(s);
            }
            Stmt::LetTuple { names, ty, value, .. } => {
                expand_expr(ctx, value, type_params, var_types, depth)?;
                if let Some(TypeExpr::Tuple(ts, _)) = ty {
                    for (n, t) in names.iter().zip(ts.iter()) {
                        var_types.insert(n.clone(), t.clone());
                    }
                }
                new_stmts.push(s);
            }
            Stmt::Assign { target, value, .. } => {
                expand_expr(ctx, target, type_params, var_types, depth)?;
                expand_expr(ctx, value, type_params, var_types, depth)?;
                new_stmts.push(s);
            }
            Stmt::Return { value: Some(e), .. } | Stmt::Assert { cond: e, .. } => {
                expand_expr(ctx, e, type_params, var_types, depth)?;
                new_stmts.push(s);
            }
            Stmt::Expr { expr, span, .. } => {
                // If `comptime for` is a statement, unroll into flat statements directly!
                if let ExprKind::ComptimeFor { binding, iter, body } = &expr.kind {
                    if !expr_mentions_type_params(iter, type_params) {
                        let unrolled =
                            expand_comptime_for_stmts(ctx, binding, iter, body, type_params, var_types, depth)?;
                        new_stmts.extend(unrolled);
                        continue;
                    }
                }
                expand_expr(ctx, expr, type_params, var_types, depth)?;
                // Flatten `Stmt::Expr(Block(stmts, None))` produced by `comptime if` / `comptime for`
                if let ExprKind::Block(inner) = &expr.kind {
                    if inner.tail.is_none() && inner.stmts.is_empty() {
                        continue;
                    }
                }
                let _ = span;
                new_stmts.push(s);
            }
            Stmt::Mutate { body, .. }
            | Stmt::Phase { body, .. }
            | Stmt::Defer { body, .. }
            | Stmt::Ghost { body, .. } => {
                expand_block(ctx, body, type_params, var_types, depth)?;
                new_stmts.push(s);
            }
            Stmt::While { cond, body, .. } => {
                expand_expr(ctx, cond, type_params, var_types, depth)?;
                expand_block(ctx, body, type_params, var_types, depth)?;
                new_stmts.push(s);
            }
            Stmt::For { iter, step, body, .. } => {
                expand_expr(ctx, iter, type_params, var_types, depth)?;
                if let Some(se) = step {
                    expand_expr(ctx, se, type_params, var_types, depth)?;
                }
                expand_block(ctx, body, type_params, var_types, depth)?;
                new_stmts.push(s);
            }
            _ => new_stmts.push(s),
        }
    }
    blk.stmts = new_stmts;
    if let Some(tail) = &mut blk.tail {
        expand_expr(ctx, tail, type_params, var_types, depth)?;
    }
    *var_types = saved;
    Ok(())
}

pub(super) fn expand_expr(
    ctx: &ComptimeContext,
    expr: &mut Expr,
    type_params: &BTreeSet<String>,
    var_types: &BTreeMap<String, TypeExpr>,
    depth: usize,
) -> Result<(), String> {
    if depth > MAX_MACRO_DEPTH {
        return Err(format!("comptime/macro expansion depth limit ({}) exceeded", MAX_MACRO_DEPTH));
    }
    // Check direct compile-time reflection & build-config calls before mutably borrowing `expr.kind`
    let should_fold_call = match &expr.kind {
        ExprKind::Call { callee, .. } => match &callee.kind {
            ExprKind::GenericInst {
                expr: inner,
                type_args,
            } => matches!(
                &inner.kind,
                ExprKind::Ident(fname)
                    if matches!(
                        fname.as_str(),
                        "type_name"
                            | "type_kind"
                            | "field_count"
                            | "field_names"
                            | "has_field"
                            | "size_of_c"
                            | "align_of_c"
                            | "offset_of_c"
                    )
            ) && !type_args.iter().any(|t| type_mentions_type_params(t, type_params)),
            ExprKind::Ident(fname) => {
                matches!(fname.as_str(), "config" | "target_os" | "target_arch")
            }
            _ => false,
        },
        _ => false,
    };
    if should_fold_call {
        let sp = expr.span;
        let mut eval = Evaluator::new(ctx);
        if let Ok(val) = eval.eval_expr(expr) {
            *expr = ctval_to_ast_expr(&val, sp)?;
            return Ok(());
        }
    }
    match &mut expr.kind {
        ExprKind::Comptime(blk) => {
            if block_mentions_type_params(blk, type_params) {
                return Ok(());
            }
            let sp = expr.span;
            let mut eval = Evaluator::new(ctx);
            let val = eval.eval_block(blk)?;
            *expr = ctval_to_ast_expr(&val, sp)?;
            return Ok(());
        }
        ExprKind::ComptimeIf {
            cond,
            then_block,
            else_branch,
        } => {
            if expr_mentions_type_params(cond, type_params) {
                // Defer to generic monomorphization! Do NOT expand unselected branches prematurely!
                return Ok(());
            }
            let sp = expr.span;
            let mut eval = Evaluator::new(ctx);
            let cond_val = eval.eval_expr(cond)?;
            let take_then = match cond_val {
                CtVal::Bool(b) => b,
                other => {
                    return Err(format!(
                        "`comptime if` condition must evaluate to `Bool`, got {:?} at {}",
                        other, cond.span
                    ));
                }
            };
            if take_then {
                let mut chosen = then_block.clone();
                let mut vt = var_types.clone();
                expand_block(ctx, &mut chosen, type_params, &mut vt, depth + 1)?;
                *expr = Expr {
                    kind: ExprKind::Block(chosen),
                    span: sp,
                 id: Default::default() };
            } else if let Some(eb) = else_branch.take() {
                let mut chosen = *eb;
                expand_expr(ctx, &mut chosen, type_params, var_types, depth + 1)?;
                *expr = chosen;
            } else {
                *expr = Expr {
                    kind: ExprKind::Block(Block {
                        stmts: Vec::new(),
                        tail: None,
                        span: sp,
                    }),
                    span: sp,
                 id: Default::default() };
            }
            return Ok(());
        }
        ExprKind::ComptimeFor {
            binding,
            iter,
            body,
        } => {
            if expr_mentions_type_params(iter, type_params) {
                return Ok(());
            }
            let sp = expr.span;
            let mut vt = var_types.clone();
            let stmts = expand_comptime_for_stmts(ctx, binding, iter, body, type_params, &mut vt, depth)?;
            *expr = Expr {
                kind: ExprKind::Block(Block {
                    stmts,
                    tail: None,
                    span: sp,
                }),
                span: sp,
             id: Default::default() };
            return Ok(());
        }
        ExprKind::MacroCall { name, args } => {
            // First expand any nested macros/comptime inside args
            for a in args.iter_mut() {
                expand_expr(ctx, a, type_params, var_types, depth + 1)?;
            }
            if args.iter().any(|a| expr_mentions_type_params(a, type_params)) && ctx.fns.contains_key(name.as_str()) {
                // Typed generator macro invoked inside generic fn on type param `T`: defer until monomorphization!
                return Ok(());
            }
            let mname = name.clone();
            let margs = args.clone();
            let sp = expr.span;
            let parent_id = if expr.id.is_valid() {
                Some(expr.id)
            } else {
                None
            };
            let mut expanded = expand_expr_macro(ctx, &mname, &margs, var_types, sp)?;
            expand_expr(ctx, &mut expanded, type_params, var_types, depth + 1)?;
            if let Ok(mut guard) = ctx.expansion_prov.lock() {
                let (ref mut next_id, ref mut map) = *guard;
                crate::mark_expanded_expr_provenance(&mut expanded, sp, parent_id, map, next_id);
            }
            *expr = expanded;
            return Ok(());
        }
        ExprKind::Call { callee, args } => {
            expand_expr(ctx, callee, type_params, var_types, depth)?;
            for a in args {
                expand_expr(ctx, &mut a.value, type_params, var_types, depth)?;
            }
        }
        ExprKind::Binary { left, right, .. } => {
            expand_expr(ctx, left, type_params, var_types, depth)?;
            expand_expr(ctx, right, type_params, var_types, depth)?;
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
            expand_expr(ctx, inner, type_params, var_types, depth)?;
        }
        ExprKind::Range { start, end } => {
            expand_expr(ctx, start, type_params, var_types, depth)?;
            expand_expr(ctx, end, type_params, var_types, depth)?;
        }
        ExprKind::Lambda { body, .. } => {
            expand_expr(ctx, body, type_params, var_types, depth)?;
        }
        ExprKind::Index { target, index } => {
            expand_expr(ctx, target, type_params, var_types, depth)?;
            expand_expr(ctx, index, type_params, var_types, depth)?;
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                expand_expr(ctx, v, type_params, var_types, depth)?;
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            expand_expr(ctx, base, type_params, var_types, depth)?;
            for (_, v) in fields {
                expand_expr(ctx, v, type_params, var_types, depth)?;
            }
        }
        ExprKind::Tuple(es) | ExprKind::List(es) => {
            for e in es {
                expand_expr(ctx, e, type_params, var_types, depth)?;
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            expand_expr(ctx, cond, type_params, var_types, depth)?;
            let mut vt = var_types.clone();
            expand_block(ctx, then_block, type_params, &mut vt, depth)?;
            if let Some(eb) = else_branch {
                expand_expr(ctx, eb, type_params, var_types, depth)?;
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            expand_expr(ctx, scrutinee, type_params, var_types, depth)?;
            let old_arms = std::mem::take(arms);
            let mut new_arms = Vec::with_capacity(old_arms.len());
            for mut a in old_arms {
                if a.patterns.is_empty() {
                    let expanded = expand_match_arm_splice(
                        ctx,
                        &mut a,
                        type_params,
                        var_types,
                        depth,
                    )?;
                    new_arms.extend(expanded);
                } else {
                    if let Some(g) = &mut a.guard {
                        expand_expr(ctx, g, type_params, var_types, depth)?;
                    }
                    expand_expr(ctx, &mut a.body, type_params, var_types, depth)?;
                    new_arms.push(a);
                }
            }
            *arms = new_arms;
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) => {
            let mut vt = var_types.clone();
            expand_block(ctx, b, type_params, &mut vt, depth)?;
        }
        _ => {}
    }
    Ok(())
}

pub(super) fn expand_comptime_for_stmts(
    ctx: &ComptimeContext,
    binding: &str,
    iter: &Expr,
    body: &Block,
    type_params: &BTreeSet<String>,
    var_types: &mut BTreeMap<String, TypeExpr>,
    depth: usize,
) -> Result<Vec<Stmt>, String> {
    let mut eval = Evaluator::new(ctx);
    let iter_val = eval.eval_expr(iter)?;
    let items = match iter_val {
        CtVal::List(xs) => xs,
        other => {
            return Err(format!(
                "`comptime for` iterable must evaluate to a `List`, got {:?} at {}",
                other, iter.span
            ));
        }
    };
    let mut out = Vec::new();
    for item_val in items {
        let mut iter_blk = body.clone();
        subst_ctval_in_block(&mut iter_blk, binding, &item_val);
        expand_block(ctx, &mut iter_blk, type_params, var_types, depth + 1)?;
        out.extend(iter_blk.stmts);
        if let Some(tail) = iter_blk.tail {
            let sp = tail.span;
            out.push(Stmt::Expr {
                expr: *tail,
                is_discard: false,
                span: sp,
            });
        }
    }
    Ok(out)
}

fn expand_match_arm_splice(
    ctx: &ComptimeContext,
    arm: &mut MatchArm,
    type_params: &BTreeSet<String>,
    var_types: &BTreeMap<String, TypeExpr>,
    depth: usize,
) -> Result<Vec<MatchArm>, String> {
    if depth > MAX_MACRO_DEPTH {
        return Err(format!(
            "comptime match-arm expansion depth exceeded ({}) at {}",
            MAX_MACRO_DEPTH, arm.span
        ));
    }
    let fid = arm.span.file_id;
    let raw_arms: Vec<MatchArm> = match &arm.body.kind {
        ExprKind::Comptime(blk) => {
            if expr_mentions_type_params(&arm.body, type_params) {
                return Ok(vec![arm.clone()]);
            }
            let mut eval = Evaluator::new(ctx);
            let val = eval.eval_block(blk)?;
            splice_match_arms_from_ctval(&val, fid)?
        }
        ExprKind::ComptimeFor {
            binding,
            iter,
            body,
        } => {
            if expr_mentions_type_params(iter, type_params) {
                return Ok(vec![arm.clone()]);
            }
            let mut eval = Evaluator::new(ctx);
            let iter_val = eval.eval_expr(iter)?;
            let items = match iter_val {
                CtVal::List(xs) => xs,
                other => {
                    return Err(format!(
                        "`comptime for` iterable in `match` must evaluate to a `List`, got {:?} at {}",
                        other, iter.span
                    ));
                }
            };
            let mut acc = Vec::new();
            for item_val in items {
                let mut env = BTreeMap::new();
                bind_comptime_for_pattern(&mut env, binding, item_val).map_err(|f| match f {
                    Flow::Err(s) => s,
                    _ => "unexpected control flow in comptime for binding".into(),
                })?;
                let val = eval.eval_block_env(body, &mut env).map_err(|f| match f {
                    Flow::Err(s) => s,
                    Flow::Return(v) => format!("unexpected return {:?} in match arm template", v),
                    _ => "unexpected break/continue in match arm template".into(),
                })?;
                acc.extend(splice_match_arms_from_ctval(&val, fid)?);
            }
            acc
        }
        ExprKind::ComptimeIf {
            cond,
            then_block,
            else_branch,
        } => {
            if expr_mentions_type_params(cond, type_params) {
                return Ok(vec![arm.clone()]);
            }
            let mut eval = Evaluator::new(ctx);
            let cv = eval.eval_expr(cond)?;
            if matches!(cv, CtVal::Bool(true)) {
                let val = eval.eval_block(then_block)?;
                splice_match_arms_from_ctval(&val, fid)?
            } else if let Some(eb) = else_branch {
                let mut sub = MatchArm {
                    patterns: Vec::new(),
                    guard: None,
                    body: (**eb).clone(),
                    span: eb.span,
                };
                match &sub.body.kind {
                    ExprKind::Block(blk) => {
                        let val = eval.eval_block(blk)?;
                        splice_match_arms_from_ctval(&val, fid)?
                    }
                    _ => {
                        return expand_match_arm_splice(ctx, &mut sub, type_params, var_types, depth + 1);
                    }
                }
            } else {
                Vec::new()
            }
        }
        ExprKind::MacroCall { name, args } => {
            if let Some(mdecl) = ctx.macros.get(name.as_str()) {
                if mdecl.params.len() != args.len() {
                    return Err(format!(
                        "macro `{}!` expects {} argument(s), got {} at {}",
                        name,
                        mdecl.params.len(),
                        args.len(),
                        arm.span
                    ));
                }
                let frag = unwrap_quote_fragment(&mdecl.body);
                let ExprKind::QuoteMatchArms(qarms) = &frag.kind else {
                    return Err(format!(
                        "macro `{}!` used inside `match` must return `quote match_arms {{ ... }}` at {}",
                        name, arm.span
                    ));
                };
                let mut subst = BTreeMap::new();
                for (p, a) in mdecl.params.iter().zip(args.iter()) {
                    subst.insert(p.clone(), a.clone());
                }
                let mut out_arms = qarms.clone();
                let mut eval = Evaluator::new(ctx);
                let mut ct_env = BTreeMap::new();
                for (p, a) in mdecl.params.iter().zip(args.iter()) {
                    if let Ok(v) = eval.eval_expr(a) {
                        ct_env.insert(p.clone(), v);
                    }
                }
                if !ct_env.is_empty() {
                    out_arms = eval
                        .splice_quoted_match_arms(&out_arms, &mut ct_env)
                        .map_err(|f| match f {
                            Flow::Err(s) => s,
                            _ => "unexpected control flow in match macro".into(),
                        })?;
                }
                for a in &mut out_arms {
                    if let Some(g) = &mut a.guard {
                        subst_expr_params(g, &subst);
                    }
                    subst_expr_params(&mut a.body, &subst);
                }
                out_arms
            } else if let Some(fdecl) = ctx.fns.get(name.as_str()) {
                if args.iter().any(|a| expr_mentions_type_params(a, type_params)) {
                    return Ok(vec![arm.clone()]);
                }
                let mut eval = Evaluator::new(ctx);
                let mut ct_args = Vec::with_capacity(args.len());
                for a in args {
                    ct_args.push(eval.eval_expr(a)?);
                }
                let val = eval.call_fn(fdecl, ct_args)?;
                splice_match_arms_from_ctval(&val, fid)?
            } else {
                return Err(format!(
                    "unknown macro or comptime function `{}!` inside `match` at {}",
                    name, arm.span
                ));
            }
        }
        other => {
            return Err(format!(
                "unsupported comptime match-arm splice `{:?}` at {}",
                other, arm.span
            ));
        }
    };

    let mut final_arms = Vec::with_capacity(raw_arms.len());
    for mut ga in raw_arms {
        if ga.patterns.is_empty() {
            final_arms.extend(expand_match_arm_splice(
                ctx,
                &mut ga,
                type_params,
                var_types,
                depth + 1,
            )?);
        } else {
            if let Some(g) = &mut ga.guard {
                expand_expr(ctx, g, type_params, var_types, depth + 1)?;
            }
            expand_expr(ctx, &mut ga.body, type_params, var_types, depth + 1)?;
            final_arms.push(ga);
        }
    }
    Ok(final_arms)
}

pub(super) fn expand_expr_macro(
    ctx: &ComptimeContext,
    name: &str,
    args: &[Expr],
    var_types: &BTreeMap<String, TypeExpr>,
    span: Span,
) -> Result<Expr, String> {
    // 1. Declarative macro: `macro name(p1, p2) { body }` or `macro name(p1) { quote expr { ... } }`
    if let Some(mdecl) = ctx.macros.get(name) {
        if mdecl.params.len() != args.len() {
            return Err(format!(
                "macro `{}!` expects {} argument(s), got {} at {}",
                name,
                mdecl.params.len(),
                args.len(),
                span
            ));
        }
        let frag = unwrap_quote_fragment(&mdecl.body);
        if matches!(&frag.kind, ExprKind::QuoteItems(_)) {
            return Err(format!(
                "fragment kind mismatch: macro `{}!` returns `quote items`, which cannot be expanded in expression position (expected `quote expr`) at {}",
                name, span
            ));
        }
        if matches!(&frag.kind, ExprKind::QuoteMatchArms(_)) {
            return Err(format!(
                "fragment kind mismatch: macro `{}!` returns `quote match_arms`, which can only be expanded inside a `match` block at {}",
                name, span
            ));
        }
        let mut subst = BTreeMap::new();
        for (p, a) in mdecl.params.iter().zip(args.iter()) {
            subst.insert(p.clone(), a.clone());
        }
        let mut body = match &frag.kind {
            ExprKind::QuoteExpr(blk) => Expr {
                kind: ExprKind::Block(blk.clone()),
                span,
             id: Default::default() },
            _ => mdecl.body.clone(),
        };
        // Hygienic alpha-renaming (ADR-0004): give every local binding introduced by the macro
        // template a fresh per-expansion identity BEFORE splicing caller arguments, so template
        // locals never capture caller variables and nested expansions never collide.
        let hyg_id = HYGIENE_COUNTER.fetch_add(1, Ordering::Relaxed);
        let param_set: BTreeSet<String> = mdecl.params.iter().cloned().collect();
        let mut renames = BTreeMap::new();
        hygienize_expr(&mut body, &param_set, &mut renames, hyg_id);
        subst_expr_params(&mut body, &subst);
        return Ok(body);
    }
    // 2. Loom-style typed generator function macro:
    //    `fn twice(types List[TypeInfo]) Text { "$0 + $0" }` invoked as `twice!(x)`
    if let Some(fdecl) = ctx.fns.get(name) {
        let mut eval = Evaluator::new(ctx);
        let result_val = if fdecl.params.len() == 1
            && fdecl.params[0].ty.display_name().starts_with("List[")
        {
            let type_infos: Vec<CtVal> = args
                .iter()
                .map(|a| {
                    let ty = quick_infer_expr_ty(ctx, a, var_types);
                    ctx.type_info_val(&ty)
                })
                .collect();
            eval.call_fn(fdecl, vec![CtVal::List(type_infos)])?
        } else if fdecl.params.is_empty() && args.is_empty() {
            eval.call_fn(fdecl, Vec::new())?
        } else {
            let mut ct_args = Vec::with_capacity(args.len());
            for a in args {
                ct_args.push(eval.eval_expr(a)?);
            }
            eval.call_fn(fdecl, ct_args)?
        };
        let CtVal::Text(mut src) = result_val else {
            return ctval_to_ast_expr(&result_val, span);
        };
        // Splice `$0`, `$1`, ... placeholders with argument source strings (reverse order so `$10` precedes `$1`!)
        for idx in (0..args.len()).rev() {
            let placeholder = format!("${}", idx);
            if src.contains(&placeholder) {
                let arg_src = format_expr_src(&args[idx]);
                src = src.replace(&placeholder, &arg_src);
            }
        }
        return parse_expr_str(&src, span.file_id).map_err(|e| {
            format!(
                "macro `{}!` produced invalid Taut expression ({}):\n{}",
                name, e, src
            )
        });
    }
    Err(format!("unknown macro `{}!` at {}", name, span))
}

#[derive(Clone, Debug)]
enum SpecArg {
    Type(TypeExpr),
    Int(i64),
    Bool(bool),
}

fn expr_to_spec_arg(expr: &Expr) -> Result<SpecArg, String> {
    match &expr.kind {
        ExprKind::Int(n) => Ok(SpecArg::Int(*n)),
        ExprKind::Unary {
            op: UnOp::Neg,
            expr: inner,
        } => {
            if let ExprKind::Int(n) = &inner.kind {
                Ok(SpecArg::Int(n.wrapping_neg()))
            } else {
                Err(format!(
                    "@gpu.specialize const integer argument must be an integer literal at {}",
                    expr.span
                ))
            }
        }
        ExprKind::Bool(b) => Ok(SpecArg::Bool(*b)),
        ExprKind::Ident(name) => Ok(SpecArg::Type(TypeExpr::Named {
            name: name.clone(),
            version: None,
            args: Vec::new(),
            span: expr.span,
        })),
        ExprKind::Str(s) => parse_type_str(s, expr.span.file_id)
            .map(SpecArg::Type)
            .map_err(|e| format!("invalid type `{}` in @gpu.specialize: {}", s, e)),
        ExprKind::GenericInst { expr: inner, type_args } => {
            if let ExprKind::Ident(name) = &inner.kind {
                Ok(SpecArg::Type(TypeExpr::Named {
                    name: name.clone(),
                    version: None,
                    args: type_args.clone(),
                    span: expr.span,
                }))
            } else {
                Err(format!("unsupported generic type in @gpu.specialize at {}", expr.span))
            }
        }
        _ => Err(format!(
            "@gpu.specialize expects type names or Int/Bool const values (e.g. `k_f16 = [Float16, 128, true]`) at {}",
            expr.span
        )),
    }
}

#[derive(Clone, Copy, Debug)]
enum SpecConstVal {
    Int(i64),
    Bool(bool),
}

fn fold_spec_expr(expr: &mut Expr) {
    let sp = expr.span;
    let replacement = match &expr.kind {
        ExprKind::Unary { op, expr: inner } => match (op, &inner.kind) {
            (UnOp::Neg, ExprKind::Int(n)) => Some(ExprKind::Int(n.wrapping_neg())),
            (UnOp::Not, ExprKind::Bool(b)) => Some(ExprKind::Bool(!*b)),
            _ => None,
        },
        ExprKind::Binary { op, left, right } => match (&left.kind, &right.kind) {
            (ExprKind::Int(a), ExprKind::Int(b)) => match op {
                BinOp::Add => Some(ExprKind::Int(a.wrapping_add(*b))),
                BinOp::Sub => Some(ExprKind::Int(a.wrapping_sub(*b))),
                BinOp::Mul => Some(ExprKind::Int(a.wrapping_mul(*b))),
                BinOp::Div if *b != 0 => Some(ExprKind::Int(a.wrapping_div(*b))),
                BinOp::Mod if *b != 0 => Some(ExprKind::Int(a.wrapping_rem(*b))),
                BinOp::BitAnd => Some(ExprKind::Int(a & b)),
                BinOp::BitOr => Some(ExprKind::Int(a | b)),
                BinOp::BitXor => Some(ExprKind::Int(a ^ b)),
                BinOp::Shl => Some(ExprKind::Int(a.wrapping_shl(*b as u32))),
                BinOp::Shr => Some(ExprKind::Int(a.wrapping_shr(*b as u32))),
                BinOp::Eq => Some(ExprKind::Bool(a == b)),
                BinOp::Ne => Some(ExprKind::Bool(a != b)),
                BinOp::Lt => Some(ExprKind::Bool(a < b)),
                BinOp::Le => Some(ExprKind::Bool(a <= b)),
                BinOp::Gt => Some(ExprKind::Bool(a > b)),
                BinOp::Ge => Some(ExprKind::Bool(a >= b)),
                _ => None,
            },
            (ExprKind::Bool(a), ExprKind::Bool(b)) => match op {
                BinOp::And => Some(ExprKind::Bool(*a && *b)),
                BinOp::Or => Some(ExprKind::Bool(*a || *b)),
                BinOp::Eq => Some(ExprKind::Bool(a == b)),
                BinOp::Ne => Some(ExprKind::Bool(a != b)),
                _ => None,
            },
            _ => None,
        },
        ExprKind::If { cond, then_block, else_branch }
        | ExprKind::ComptimeIf { cond, then_block, else_branch } => match &cond.kind {
            ExprKind::Bool(true) => {
                if then_block.stmts.is_empty() {
                    if let Some(tail) = &then_block.tail {
                        Some(tail.kind.clone())
                    } else {
                        Some(ExprKind::Block(Block {
                            stmts: Vec::new(),
                            tail: None,
                            span: sp,
                        }))
                    }
                } else {
                    Some(ExprKind::Block(then_block.clone()))
                }
            }
            ExprKind::Bool(false) => {
                if let Some(eb) = else_branch {
                    match &eb.kind {
                        ExprKind::Block(b) if b.stmts.is_empty() => {
                            if let Some(tail) = &b.tail {
                                Some(tail.kind.clone())
                            } else {
                                Some(ExprKind::Block(Block {
                                    stmts: Vec::new(),
                                    tail: None,
                                    span: sp,
                                }))
                            }
                        }
                        _ => Some(eb.kind.clone()),
                    }
                } else {
                    Some(ExprKind::Block(Block {
                        stmts: Vec::new(),
                        tail: None,
                        span: sp,
                    }))
                }
            }
            _ => None,
        },
        _ => None,
    };
    if let Some(kind) = replacement {
        expr.kind = kind;
    }
}

fn subst_spec_in_block(
    blk: &mut Block,
    subst: &BTreeMap<String, TypeExpr>,
    csubst: &BTreeMap<String, SpecConstVal>,
) {
    let old_stmts = std::mem::take(&mut blk.stmts);
    let mut new_stmts = Vec::with_capacity(old_stmts.len());
    for mut st in old_stmts {
        subst_spec_in_stmt(&mut st, subst, csubst);
        // Drop empty no-op blocks left behind by folded dead `if false { ... }` statements
        if let Stmt::Expr { expr, .. } = &st {
            if let ExprKind::Block(b) = &expr.kind {
                if b.stmts.is_empty() && b.tail.is_none() {
                    continue;
                }
            }
        }
        new_stmts.push(st);
    }
    blk.stmts = new_stmts;
    if let Some(t) = &mut blk.tail {
        subst_spec_in_expr(t, subst, csubst);
    }
}

fn subst_spec_in_stmt(
    stmt: &mut Stmt,
    subst: &BTreeMap<String, TypeExpr>,
    csubst: &BTreeMap<String, SpecConstVal>,
) {
    match stmt {
        Stmt::Let { ty, value, .. } => {
            if let Some(t) = ty {
                subst_type_in_type_expr(t, subst);
            }
            subst_spec_in_expr(value, subst, csubst);
        }
        Stmt::LetTuple { value, .. } => subst_spec_in_expr(value, subst, csubst),
        Stmt::Assign { target, value, .. } => {
            subst_spec_in_expr(target, subst, csubst);
            subst_spec_in_expr(value, subst, csubst);
        }
        Stmt::Expr { expr, .. } | Stmt::Assert { cond: expr, .. } => {
            subst_spec_in_expr(expr, subst, csubst)
        }
        Stmt::Return { value, .. } => {
            if let Some(v) = value {
                subst_spec_in_expr(v, subst, csubst);
            }
        }
        Stmt::While { cond, invariants, decreases, body, .. } => {
            subst_spec_in_expr(cond, subst, csubst);
            for inv in invariants {
                subst_spec_in_expr(inv, subst, csubst);
            }
            if let Some(d) = decreases {
                subst_spec_in_expr(d, subst, csubst);
            }
            subst_spec_in_block(body, subst, csubst);
        }
        Stmt::For { iter, step, body, .. } => {
            subst_spec_in_expr(iter, subst, csubst);
            if let Some(s) = step {
                subst_spec_in_expr(s, subst, csubst);
            }
            subst_spec_in_block(body, subst, csubst);
        }
        Stmt::Defer { body, .. }
        | Stmt::Ghost { body, .. }
        | Stmt::Mutate { body, .. }
        | Stmt::Phase { body, .. } => subst_spec_in_block(body, subst, csubst),
        Stmt::Break { value: Some(v), .. } => subst_spec_in_expr(v, subst, csubst),
        Stmt::Break { value: None, .. } | Stmt::Continue { .. } => {}
    }
}

fn subst_spec_in_expr(
    expr: &mut Expr,
    subst: &BTreeMap<String, TypeExpr>,
    csubst: &BTreeMap<String, SpecConstVal>,
) {
    match &mut expr.kind {
        ExprKind::Ident(name) => {
            if let Some(&cv) = csubst.get(name) {
                expr.kind = match cv {
                    SpecConstVal::Int(n) => ExprKind::Int(n),
                    SpecConstVal::Bool(b) => ExprKind::Bool(b),
                };
                return;
            }
        }
        ExprKind::Binary { left, right, .. }
        | ExprKind::Range { start: left, end: right }
        | ExprKind::Index { target: left, index: right } => {
            subst_spec_in_expr(left, subst, csubst);
            subst_spec_in_expr(right, subst, csubst);
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Await(inner)
        | ExprKind::Old(inner)
        | ExprKind::Try(inner)
        | ExprKind::ArrayRepeat { value: inner, .. }
        | ExprKind::Field { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. } => subst_spec_in_expr(inner, subst, csubst),
        ExprKind::Cast { expr: inner, ty } | ExprKind::TryCast { expr: inner, ty } => {
            subst_spec_in_expr(inner, subst, csubst);
            subst_type_in_type_expr(ty, subst);
        }
        ExprKind::GenericInst { expr: inner, type_args } => {
            subst_spec_in_expr(inner, subst, csubst);
            for t in type_args {
                subst_type_in_type_expr(t, subst);
            }
        }
        ExprKind::Call { callee, args } => {
            subst_spec_in_expr(callee, subst, csubst);
            for a in args {
                subst_spec_in_expr(&mut a.value, subst, csubst);
            }
        }
        ExprKind::MacroCall { args, .. } | ExprKind::Tuple(args) | ExprKind::List(args) => {
            for a in args {
                subst_spec_in_expr(a, subst, csubst);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                subst_spec_in_expr(v, subst, csubst);
            }
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            subst_spec_in_expr(base, subst, csubst);
            for (_, v) in fields {
                subst_spec_in_expr(v, subst, csubst);
            }
        }
        ExprKind::Lambda { params, ret_ty, body } => {
            for p in params {
                if let Some(t) = &mut p.ty {
                    subst_type_in_type_expr(t, subst);
                }
            }
            if let Some(r) = ret_ty {
                subst_type_in_type_expr(r, subst);
            }
            subst_spec_in_expr(body, subst, csubst);
        }
        ExprKind::If { cond, then_block, else_branch }
        | ExprKind::ComptimeIf { cond, then_block, else_branch } => {
            subst_spec_in_expr(cond, subst, csubst);
            // Only substitute the live branch when `cond` already folded to a constant Bool,
            // so dead branches referencing incompatible specialized types never fail later passes!
            match &cond.kind {
                ExprKind::Bool(true) => {
                    subst_spec_in_block(then_block, subst, csubst);
                }
                ExprKind::Bool(false) => {
                    if let Some(eb) = else_branch {
                        subst_spec_in_expr(eb, subst, csubst);
                    }
                }
                _ => {
                    subst_spec_in_block(then_block, subst, csubst);
                    if let Some(eb) = else_branch {
                        subst_spec_in_expr(eb, subst, csubst);
                    }
                }
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            subst_spec_in_expr(scrutinee, subst, csubst);
            for arm in arms {
                if let Some(g) = &mut arm.guard {
                    subst_spec_in_expr(g, subst, csubst);
                }
                subst_spec_in_expr(&mut arm.body, subst, csubst);
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
            subst_spec_in_block(b, subst, csubst);
        }
        ExprKind::ComptimeFor { iter, body, .. } => {
            subst_spec_in_expr(iter, subst, csubst);
            subst_spec_in_block(body, subst, csubst);
        }
        ExprKind::Quantifier { body, .. } => subst_spec_in_expr(body, subst, csubst),
        _ => {}
    }
    if !csubst.is_empty() {
        fold_spec_expr(expr);
    }
}

fn subst_type_in_type_expr(ty: &mut TypeExpr, subst: &BTreeMap<String, TypeExpr>) {
    match ty {
        TypeExpr::Named { name, args, .. } => {
            if args.is_empty() {
                if let Some(repl) = subst.get(name) {
                    *ty = repl.clone();
                    return;
                }
            }
            for a in args {
                subst_type_in_type_expr(a, subst);
            }
        }
        TypeExpr::Dyn { args, .. } => {
            for a in args {
                subst_type_in_type_expr(a, subst);
            }
        }
        TypeExpr::Tuple(es, _) => {
            for e in es {
                subst_type_in_type_expr(e, subst);
            }
        }
        TypeExpr::Fn { params, ret, .. } => {
            for p in params {
                subst_type_in_type_expr(p, subst);
            }
            if let Some(r) = ret {
                subst_type_in_type_expr(r, subst);
            }
        }
        TypeExpr::Array { elem, .. } => {
            subst_type_in_type_expr(elem, subst);
        }
    }
}

fn expand_gpu_specializations(program: &mut Program) -> Result<(), String> {
    let has_spec = program.items.iter().any(|it| {
        matches!(it, Item::Fn(f) if f.attrs.iter().any(|a| a.name == "gpu.specialize"))
    });
    if !has_spec {
        return Ok(());
    }
    let old_items = std::mem::take(&mut program.items);
    let mut new_items = Vec::with_capacity(old_items.len() + 8);
    for item in old_items {
        let Item::Fn(f) = item else {
            new_items.push(item);
            continue;
        };
        let spec_attrs: Vec<Attr> = f
            .attrs
            .iter()
            .filter(|a| a.name == "gpu.specialize")
            .cloned()
            .collect();
        if spec_attrs.is_empty() {
            new_items.push(Item::Fn(f));
            continue;
        }
        for attr in &spec_attrs {
            for arg in &attr.args {
                let Some(spec_name) = &arg.key else {
                    return Err(format!(
                        "@gpu.specialize on `{}` requires named entries `spec_name = Type` at {}",
                        f.name, arg.value.span
                    ));
                };
                let spec_args: Vec<SpecArg> = match &arg.value.kind {
                    ExprKind::List(es) => {
                        let mut v = Vec::with_capacity(es.len());
                        for e in es {
                            v.push(expr_to_spec_arg(e)?);
                        }
                        v
                    }
                    _ => vec![expr_to_spec_arg(&arg.value)?],
                };
                if spec_args.len() != f.type_params.len() {
                    return Err(format!(
                        "@gpu.specialize `{}` on `{}` supplies {} arg(s), expected {} ({:?}) at {}",
                        spec_name,
                        f.name,
                        spec_args.len(),
                        f.type_params.len(),
                        f.type_params,
                        arg.value.span
                    ));
                }
                let mut subst = BTreeMap::new();
                let mut csubst = BTreeMap::new();
                for (tp, sa) in f.type_params.iter().zip(spec_args.into_iter()) {
                    match sa {
                        SpecArg::Type(ct) => {
                            subst.insert(tp.clone(), ct);
                        }
                        SpecArg::Int(n) => {
                            csubst.insert(tp.clone(), SpecConstVal::Int(n));
                        }
                        SpecArg::Bool(b) => {
                            csubst.insert(tp.clone(), SpecConstVal::Bool(b));
                        }
                    }
                }
                let mut spec = f.clone();
                spec.name = spec_name.clone();
                spec.type_params.clear();
                spec.type_param_bounds.clear();
                spec.attrs.retain(|a| a.name != "gpu.specialize");
                for p in &mut spec.params {
                    subst_type_in_type_expr(&mut p.ty, &subst);
                }
                if let Some(rt) = &mut spec.ret_ty {
                    subst_type_in_type_expr(rt, &subst);
                }
                for req in &mut spec.requires {
                    subst_spec_in_expr(req, &subst, &csubst);
                }
                for ens in &mut spec.ensures {
                    subst_spec_in_expr(ens, &subst, &csubst);
                }
                subst_spec_in_block(&mut spec.body, &subst, &csubst);
                new_items.push(Item::Fn(spec));
            }
        }
    }
    program.items = new_items;
    Ok(())
}

/// Desugars record update expressions (`Record { ..base, f = v }`) into
/// `{ let __rec_upd_N [Record] = base; Record { f = v, g = __rec_upd_N.g, ... } }`
/// once all record and bitfield definitions (including comptime-generated and imported ones)
/// are present. Preserves single evaluation of `base`, full `where` invariant verification,
/// LLVM stack promotion / SROA, Perceus RC balance, and GPU shader compatibility.
fn expand_record_updates(
    program: &mut Program,
    prov_out: &mut BTreeMap<NodeId, NodeProvenance>,
    next_prov_id: &mut u32,
) {
    struct RecFieldInfo {
        is_generic: bool,
        field_names: Vec<String>,
    }
    let mut rec_by_name: BTreeMap<String, RecFieldInfo> = BTreeMap::new();
    for item in &program.items {
        match item {
            Item::Record(r) => {
                let info = RecFieldInfo {
                    is_generic: !r.type_params.is_empty(),
                    field_names: r.fields.iter().map(|f| f.name.clone()).collect(),
                };
                rec_by_name.entry(r.name.clone()).or_insert(info);
            }
            Item::Bitfield(b) => {
                let info = RecFieldInfo {
                    is_generic: false,
                    field_names: b.fields.iter().map(|f| f.name.clone()).collect(),
                };
                rec_by_name.entry(b.name.clone()).or_insert(info);
            }
            _ => {}
        }
    }

    fn desugar_expr(
        expr: &mut Expr,
        rec_by_name: &BTreeMap<String, RecFieldInfo>,
        self_rec: Option<&str>,
        counter: &mut usize,
        prov_out: &mut BTreeMap<NodeId, NodeProvenance>,
        next_prov_id: &mut u32,
    ) {
        let sp = expr.span;
        match &mut expr.kind {
            ExprKind::RecordUpdate { .. } => {
                let old = std::mem::replace(&mut expr.kind, ExprKind::Tuple(Vec::new()));
                let ExprKind::RecordUpdate {
                    name,
                    version,
                    mut base,
                    mut fields,
                } = old
                else {
                    unreachable!()
                };
                let eff_name = if name == "Self" {
                    self_rec.map(|s| s.to_string()).unwrap_or(name)
                } else {
                    name
                };
                desugar_expr(&mut base, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                for (_, v) in &mut fields {
                    desugar_expr(v, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                }
                let tmp = format!("__rec_upd_{}", *counter);
                *counter += 1;
                let base_span = base.span;
                let info_opt = rec_by_name.get(&eff_name);
                let mut all_fields = fields;
                let tmp_ty = if let Some(info) = info_opt {
                    let provided: BTreeSet<String> =
                        all_fields.iter().map(|(k, _)| k.clone()).collect();
                    for fname in &info.field_names {
                        if !provided.contains(fname) {
                            all_fields.push((
                                fname.clone(),
                                Expr {
                                    kind: ExprKind::Field {
                                        target: Box::new(Expr {
                                            kind: ExprKind::Ident(tmp.clone()),
                                            span: sp,
                                         id: Default::default() }),
                                        field: fname.clone(),
                                    },
                                    span: sp,
                                 id: Default::default() },
                            ));
                        }
                    }
                    if info.is_generic {
                        None
                    } else {
                        Some(TypeExpr::Named {
                            name: eff_name.clone(),
                            args: Vec::new(),
                            version: version.clone(),
                            span: sp,
                        })
                    }
                } else {
                    None
                };
                expr.kind = ExprKind::Block(Block {
                    stmts: vec![Stmt::Let {
                        name: tmp,
                        ty: tmp_ty,
                        value: *base,
                        is_mut: false,
                        span: base_span,
                    }],
                    tail: Some(Box::new(Expr {
                        kind: ExprKind::RecordLit {
                            name: eff_name,
                            version,
                            fields: all_fields,
                        },
                        span: sp,
                     id: Default::default() })),
                    span: sp,
                });
                crate::mark_desugared_expr_provenance(
                    expr,
                    sp,
                    None,
                    Some(crate::DesugarOrigin::RecordUpdate),
                    prov_out,
                    next_prov_id,
                );
            }
            ExprKind::Binary { left, right, .. }
            | ExprKind::Range { start: left, end: right } => {
                desugar_expr(left, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                desugar_expr(right, rec_by_name, self_rec, counter, prov_out, next_prov_id);
            }
            ExprKind::Unary { expr: inner, .. }
            | ExprKind::Old(inner)
            | ExprKind::Await(inner)
            | ExprKind::Try(inner)
            | ExprKind::ArrayRepeat { value: inner, .. }
            | ExprKind::Field { target: inner, .. }
            | ExprKind::TupleIndex { target: inner, .. }
            | ExprKind::Cast { expr: inner, .. }
            | ExprKind::TryCast { expr: inner, .. }
            | ExprKind::GenericInst { expr: inner, .. } => {
                desugar_expr(inner, rec_by_name, self_rec, counter, prov_out, next_prov_id);
            }
            ExprKind::Index { target, index } => {
                desugar_expr(target, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                desugar_expr(index, rec_by_name, self_rec, counter, prov_out, next_prov_id);
            }
            ExprKind::Call { callee, args } => {
                desugar_expr(callee, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                for a in args {
                    desugar_expr(&mut a.value, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                }
            }
            ExprKind::MacroCall { args, .. } | ExprKind::Tuple(args) | ExprKind::List(args) => {
                for a in args {
                    desugar_expr(a, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                }
            }
            ExprKind::RecordLit { fields, .. } => {
                for (_, v) in fields {
                    desugar_expr(v, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                }
            }
            ExprKind::Lambda { body, .. } => {
                desugar_expr(body, rec_by_name, self_rec, counter, prov_out, next_prov_id);
            }
            ExprKind::If { cond, then_block, else_branch }
            | ExprKind::ComptimeIf { cond, then_block, else_branch } => {
                desugar_expr(cond, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                desugar_block(then_block, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                if let Some(eb) = else_branch {
                    desugar_expr(eb, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                desugar_expr(scrutinee, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                for arm in arms {
                    if let Some(g) = &mut arm.guard {
                        desugar_expr(g, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                    }
                    desugar_expr(&mut arm.body, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                }
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Comptime(b) => {
                desugar_block(b, rec_by_name, self_rec, counter, prov_out, next_prov_id);
            }
            ExprKind::ComptimeFor { iter, body, .. } => {
                desugar_expr(iter, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                desugar_block(body, rec_by_name, self_rec, counter, prov_out, next_prov_id);
            }
            ExprKind::Quantifier { body, .. } => {
                desugar_expr(body, rec_by_name, self_rec, counter, prov_out, next_prov_id);
            }
            _ => {}
        }
    }

    fn desugar_block(
        blk: &mut Block,
        rec_by_name: &BTreeMap<String, RecFieldInfo>,
        self_rec: Option<&str>,
        counter: &mut usize,
        prov_out: &mut BTreeMap<NodeId, NodeProvenance>,
        next_prov_id: &mut u32,
    ) {
        for stmt in &mut blk.stmts {
            match stmt {
                Stmt::Let { value, .. } | Stmt::LetTuple { value, .. } => {
                    desugar_expr(value, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                }
                Stmt::Assign { target, value, .. } => {
                    desugar_expr(target, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                    desugar_expr(value, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                }
                Stmt::Return { value: Some(v), .. } => {
                    desugar_expr(v, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                }
                Stmt::Break { value: Some(v), .. } => {
                    desugar_expr(v, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                }
                Stmt::Assert { cond, .. } => {
                    desugar_expr(cond, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                }
                Stmt::Expr { expr, .. } => {
                    desugar_expr(expr, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                }
                Stmt::Mutate { body, .. }
                | Stmt::Defer { body, .. }
                | Stmt::Phase { body, .. }
                | Stmt::Ghost { body, .. } => {
                    desugar_block(body, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                }
                Stmt::While { cond, invariants, decreases, body, .. } => {
                    desugar_expr(cond, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                    for inv in invariants {
                        desugar_expr(inv, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                    }
                    if let Some(d) = decreases {
                        desugar_expr(d, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                    }
                    desugar_block(body, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                }
                Stmt::For { iter, step, body, .. } => {
                    desugar_expr(iter, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                    if let Some(st) = step {
                        desugar_expr(st, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                    }
                    desugar_block(body, rec_by_name, self_rec, counter, prov_out, next_prov_id);
                }
                Stmt::Return { value: None, .. }
                | Stmt::Break { value: None, .. }
                | Stmt::Continue { .. } => {}
            }
        }
        if let Some(tail) = &mut blk.tail {
            desugar_expr(tail, rec_by_name, self_rec, counter, prov_out, next_prov_id);
        }
    }

    fn desugar_fn(
        f: &mut FnDecl,
        rec_by_name: &BTreeMap<String, RecFieldInfo>,
        self_rec: Option<&str>,
        counter: &mut usize,
        prov_out: &mut BTreeMap<NodeId, NodeProvenance>,
        next_prov_id: &mut u32,
    ) {
        for p in &mut f.params {
            if let Some(d) = &mut p.default {
                desugar_expr(d, rec_by_name, self_rec, counter, prov_out, next_prov_id);
            }
            if let Some(pr) = &mut p.predicate {
                desugar_expr(pr, rec_by_name, self_rec, counter, prov_out, next_prov_id);
            }
        }
        for r in &mut f.requires {
            desugar_expr(r, rec_by_name, self_rec, counter, prov_out, next_prov_id);
        }
        for e in &mut f.ensures {
            desugar_expr(e, rec_by_name, self_rec, counter, prov_out, next_prov_id);
        }
        desugar_block(&mut f.body, rec_by_name, self_rec, counter, prov_out, next_prov_id);
    }

    let mut counter = 0usize;
    for item in &mut program.items {
        match item {
            Item::Fn(f) => desugar_fn(f, &rec_by_name, None, &mut counter, prov_out, next_prov_id),
            Item::Impl(imp) => {
                let sname = match &imp.target_ty {
                    TypeExpr::Named { name, .. } => Some(name.as_str()),
                    _ => None,
                };
                for m in &mut imp.methods {
                    desugar_fn(m, &rec_by_name, sname, &mut counter, prov_out, next_prov_id);
                }
            }
            Item::Const(c) => desugar_expr(&mut c.value, &rec_by_name, None, &mut counter, prov_out, next_prov_id),
            Item::Record(r) => {
                for f in &mut r.fields {
                    if let Some(d) = &mut f.default {
                        desugar_expr(d, &rec_by_name, None, &mut counter, prov_out, next_prov_id);
                    }
                }
            }
            _ => {}
        }
    }
}

