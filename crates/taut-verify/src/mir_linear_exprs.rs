//! Expression-level linear-token consumption & `E0862` `await`-suspension checks.

use super::*;

pub(super) fn expr_contains_await(expr: &Expr) -> Option<Span> {
    match &expr.kind {
        ExprKind::Await(_) => Some(expr.span),
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::Field { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::ArrayRepeat { value: e, .. }
        | ExprKind::GenericInst { expr: e, .. }
        | ExprKind::MatchPred { scrutinee: e, .. } => expr_contains_await(e),
        ExprKind::Binary { left, right, .. }
        | ExprKind::Index { target: left, index: right }
        | ExprKind::Range { start: left, end: right } => {
            expr_contains_await(left).or_else(|| expr_contains_await(right))
        }
        ExprKind::Call { callee, args } => expr_contains_await(callee)
            .or_else(|| args.iter().find_map(|a| expr_contains_await(&a.value))),
        ExprKind::RecordLit { fields, .. } => {
            fields.iter().find_map(|(_, v)| expr_contains_await(v))
        }
        ExprKind::RecordUpdate { base, fields, .. } => expr_contains_await(base)
            .or_else(|| fields.iter().find_map(|(_, v)| expr_contains_await(v))),
        ExprKind::List(es) | ExprKind::Tuple(es) => es.iter().find_map(expr_contains_await),
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => expr_contains_await(cond)
            .or_else(|| block_contains_await(then_block))
            .or_else(|| else_branch.as_deref().and_then(expr_contains_await)),
        ExprKind::Match { scrutinee, arms } => expr_contains_await(scrutinee).or_else(|| {
            arms.iter().find_map(|a| {
                a.guard
                    .as_ref()
                    .and_then(expr_contains_await)
                    .or_else(|| expr_contains_await(&a.body))
            })
        }),
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => block_contains_await(b),
        _ => None,
    }
}

pub(super) fn block_contains_await(blk: &Block) -> Option<Span> {
    for s in &blk.stmts {
        let hit = match s {
            Stmt::Let { value, .. } | Stmt::LetTuple { value, .. } => expr_contains_await(value),
            Stmt::Assign { target, value, .. } => {
                expr_contains_await(target).or_else(|| expr_contains_await(value))
            }
            Stmt::Return { value: Some(e), .. }
            | Stmt::Expr { expr: e, .. }
            | Stmt::Assert { cond: e, proof: None, .. } => expr_contains_await(e),
            Stmt::While { cond, body, .. } => {
                expr_contains_await(cond).or_else(|| block_contains_await(body))
            }
            Stmt::For { iter, body, .. } => {
                expr_contains_await(iter).or_else(|| block_contains_await(body))
            }
            Stmt::Phase { body, .. } | Stmt::Defer { body, .. } => block_contains_await(body),
            _ => None,
        };
        if hit.is_some() {
            return hit;
        }
    }
    blk.tail.as_deref().and_then(expr_contains_await)
}

/// Records whether a sibling argument/receiver/field/element `sub` leaves a live linear
/// value pending in the call/literal frame while subsequent siblings are evaluated.
#[allow(clippy::too_many_arguments)]
fn record_pending_linear_temp(
    sub: &Expr,
    borrows: bool,
    live_before: &BTreeMap<String, (String, Span)>,
    live_after: &BTreeMap<String, (String, Span)>,
    var_ty_names: &BTreeMap<String, String>,
    ctx: &LinearCtx<'_>,
    pending_linear_temps: &mut Vec<(String, Span)>,
) {
    let sub_ty = (ctx.infer_ty_name)(sub, var_ty_names);
    if let Some(ref tn) = sub_ty {
        // If `sub` evaluated to a non-linear type (e.g. `consume(t) -> Int` in
        // `combine(consume(t), await tick())`), any consumed resource is already gone!
        if !is_linear_ty_name(tn, ctx.linear_records) {
            return;
        }
        // Even when the callee parameter/receiver *borrows*, a fresh linear temporary
        // (e.g. `mint()` in `borrow(mint(), await tick())` or `mint().peek(await tick())`)
        // has no named entry in `live_after` and remains live across sibling evaluation!
        if borrows {
            if let ExprKind::Ident(id) = &sub.kind
                && live_after.contains_key(id)
            {
                return;
            }
            pending_linear_temps.push((tn.clone(), sub.span));
            return;
        }
        let before_len = pending_linear_temps.len();
        for (k, (ty, sp)) in live_before {
            if !live_after.contains_key(k) {
                pending_linear_temps.push((format!("{} ({})", k, ty), *sp));
            }
        }
        if pending_linear_temps.len() == before_len {
            pending_linear_temps.push((tn.clone(), sub.span));
        }
        return;
    }
    if !borrows
        && matches!(
            &sub.kind,
            ExprKind::Ident(_)
                | ExprKind::Tuple(_)
                | ExprKind::RecordLit { .. }
                | ExprKind::List(_)
                | ExprKind::If { .. }
                | ExprKind::Match { .. }
                | ExprKind::Block(_)
        )
    {
        for (k, (ty, sp)) in live_before {
            if !live_after.contains_key(k) {
                pending_linear_temps.push((format!("{} ({})", k, ty), *sp));
            }
        }
    }
}

/// Returns `true` iff every control-flow path through `expr` definitely returns/exits.
#[allow(clippy::too_many_arguments)]
pub(super) fn consume_linear_expr<'a>(
    expr: &'a Expr,
    ctx: &LinearCtx<'_>,
    var_ty_names: &mut BTreeMap<String, String>,
    live: &mut LinearStateMap,
    consumed: &mut LinearStateMap,
    active_defers: &mut LinearFlow<'a>,
    in_move_pos: bool,
    loop_depth: usize,
    diags: &mut Vec<Diagnostic>,
) -> bool {
    match &expr.kind {
        ExprKind::Ident(s) => {
            if let Some((ty, _)) = consumed.get(s) {
                if !ctx.e0821_exempt_params.contains(s) {
                    diags.push(Diagnostic {
                        code: "E0821".into(),
                        message: format!(
                            "use-after-consume of linear resource `{}` of type `{}` in `{}`",
                            s, ty, ctx.fn_name
                        ),
                        span: expr.span,
                        notes: vec!["a linear resource can be consumed at most once".into()],
                        counterexample: BTreeMap::new(),
                    });
                }
            } else if in_move_pos {
                if let Some((ty, sp)) = live.remove(s) {
                    consumed.insert(s.clone(), (ty, sp));
                } else if let Some(borrow_root) = is_borrowed_linear_source(expr) {
                    let lin_ty = var_ty_names
                        .get(s)
                        .cloned()
                        .or_else(|| (ctx.infer_ty_name)(expr, var_ty_names))
                        .or_else(|| {
                            lookup_let_record_rhs_ty(expr)
                                .and_then(|t| type_expr_to_linear_name(&t, ctx.linear_records))
                        });
                    if let Some(ty) = lin_ty
                        && is_linear_ty_name(&ty, ctx.linear_records)
                    {
                        diags.push(Diagnostic {
                            code: "E0821".into(),
                            message: format!(
                                "cannot move/consume linear resource `{}` of type `{}` from borrowed/`inout` binding in `{}`",
                                borrow_root, ty, ctx.fn_name
                            ),
                            span: expr.span,
                            notes: vec![
                                "moving an owned linear value out of an `inout` or `@mem.borrow` parameter would duplicate ownership with the caller".into(),
                            ],
                            counterexample: BTreeMap::new(),
                        });
                    }
                }
            }
            false
        }
        ExprKind::Field { target, field } => {
            // Comptime `.type` / `.type.*` does NOT evaluate or consume its operand at runtime (`D-76`).
            if field == "type"
                || matches!(&target.kind, ExprKind::Field { field: tf, .. } if tf == "type")
            {
                return false;
            }
            if in_move_pos {
                let lin_ty = (ctx.infer_ty_name)(expr, var_ty_names).or_else(|| {
                    lookup_let_record_rhs_ty(expr)
                        .and_then(|t| type_expr_to_linear_name(&t, ctx.linear_records))
                });
                if let Some(ty) = lin_ty
                    && is_linear_ty_name(&ty, ctx.linear_records)
                {
                    diags.push(Diagnostic {
                        code: "E0821".into(),
                        message: format!(
                            "cannot move/consume linear value of type `{}` out of a projected field in `{}`",
                            ty, ctx.fn_name
                        ),
                        span: expr.span,
                        notes: vec![
                            "destructure the enclosing record instead of moving a linear subfield via projection".into(),
                        ],
                        counterexample: BTreeMap::new(),
                    });
                }
            }
            consume_linear_expr(
                target,
                ctx,
                var_ty_names,
                live,
                consumed,
                active_defers,
                false,
                loop_depth,
                diags,
            );
            false
        }
        ExprKind::TupleIndex { target, .. } => {
            if in_move_pos {
                let lin_ty = (ctx.infer_ty_name)(expr, var_ty_names).or_else(|| {
                    lookup_let_record_rhs_ty(expr)
                        .and_then(|t| type_expr_to_linear_name(&t, ctx.linear_records))
                });
                if let Some(ty) = lin_ty
                    && is_linear_ty_name(&ty, ctx.linear_records)
                {
                    diags.push(Diagnostic {
                        code: "E0821".into(),
                        message: format!(
                            "cannot move/consume linear value of type `{}` out of a projected tuple field in `{}`",
                            ty, ctx.fn_name
                        ),
                        span: expr.span,
                        notes: vec![
                            "destructure the enclosing tuple instead of moving a linear subfield via projection".into(),
                        ],
                        counterexample: BTreeMap::new(),
                    });
                }
            }
            consume_linear_expr(
                target,
                ctx,
                var_ty_names,
                live,
                consumed,
                active_defers,
                false,
                loop_depth,
                diags,
            );
            false
        }
        ExprKind::Index { target, index } => {
            if in_move_pos {
                let lin_ty = (ctx.infer_ty_name)(expr, var_ty_names).or_else(|| {
                    lookup_let_record_rhs_ty(expr)
                        .and_then(|t| type_expr_to_linear_name(&t, ctx.linear_records))
                });
                if let Some(ty) = lin_ty
                    && is_linear_ty_name(&ty, ctx.linear_records)
                {
                    diags.push(Diagnostic {
                        code: "E0821".into(),
                        message: format!(
                            "cannot move/consume linear value of type `{}` out of an indexed container in `{}`",
                            ty, ctx.fn_name
                        ),
                        span: expr.span,
                        notes: vec![
                            "cannot partially move a linear element out of an indexed container".into(),
                        ],
                        counterexample: BTreeMap::new(),
                    });
                }
            }
            consume_linear_expr(
                target,
                ctx,
                var_ty_names,
                live,
                consumed,
                active_defers,
                false,
                loop_depth,
                diags,
            );
            consume_linear_expr(
                index,
                ctx,
                var_ty_names,
                live,
                consumed,
                active_defers,
                false,
                loop_depth,
                diags,
            );
            false
        }
        ExprKind::Call { callee, args } => {
            // `x.type.offset_of(f)` evaluates at compile time and does NOT consume `x` (`D-76`).
            if let ExprKind::Field { target, field } = &callee.kind
                && field == "offset_of"
                && matches!(&target.kind, ExprKind::Field { field: tf, .. } if tf == "type")
            {
                return false;
            }
            let temp_base = active_defers.pending_temps.len();
            if let ExprKind::Field { target, .. } = &callee.kind {
                let recv_borrows = (ctx.is_param_borrowing)(expr, 0, var_ty_names);
                let live_before = live.clone();
                consume_linear_expr(
                    target,
                    ctx,
                    var_ty_names,
                    live,
                    consumed,
                    active_defers,
                    !recv_borrows,
                    loop_depth,
                    diags,
                );
                record_pending_linear_temp(
                    target,
                    recv_borrows,
                    &live_before,
                    live,
                    var_ty_names,
                    ctx,
                    &mut active_defers.pending_temps,
                );
                for (i, a) in args.iter().enumerate() {
                    if active_defers.pending_temps.len() > temp_base
                        && let Some(aw_sp) = expr_contains_await(&a.value)
                    {
                        for (desc, _) in &active_defers.pending_temps[temp_base..] {
                            diags.push(Diagnostic {
                                code: "E0862".into(),
                                message: format!(
                                    "linear resource `{}` cannot be held live across `await` in `{}`",
                                    desc, ctx.fn_name
                                ),
                                span: aw_sp,
                                notes: vec![
                                    "suspending at `await` in a subsequent argument may cancel the coroutine frame and silently drop earlier evaluated `@linear` temporaries; evaluate `await` before creating or passing `@linear` resources".into(),
                                ],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                    let arg_borrows = (ctx.is_param_borrowing)(expr, i + 1, var_ty_names);
                    let live_before_a = live.clone();
                    consume_linear_expr(
                        &a.value,
                        ctx,
                        var_ty_names,
                        live,
                        consumed,
                        active_defers,
                        !arg_borrows,
                        loop_depth,
                        diags,
                    );
                    record_pending_linear_temp(
                        &a.value,
                        arg_borrows,
                        &live_before_a,
                        live,
                        var_ty_names,
                        ctx,
                        &mut active_defers.pending_temps,
                    );
                }
            } else {
                consume_linear_expr(
                    callee,
                    ctx,
                    var_ty_names,
                    live,
                    consumed,
                    active_defers,
                    false,
                    loop_depth,
                    diags,
                );
                for (i, a) in args.iter().enumerate() {
                    if active_defers.pending_temps.len() > temp_base
                        && let Some(aw_sp) = expr_contains_await(&a.value)
                    {
                        for (desc, _) in &active_defers.pending_temps[temp_base..] {
                            diags.push(Diagnostic {
                                code: "E0862".into(),
                                message: format!(
                                    "linear resource `{}` cannot be held live across `await` in `{}`",
                                    desc, ctx.fn_name
                                ),
                                span: aw_sp,
                                notes: vec![
                                    "suspending at `await` in a subsequent argument may cancel the coroutine frame and silently drop earlier evaluated `@linear` temporaries; evaluate `await` before creating or passing `@linear` resources".into(),
                                ],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                    let arg_borrows = (ctx.is_param_borrowing)(expr, i, var_ty_names);
                    let live_before_a = live.clone();
                    consume_linear_expr(
                        &a.value,
                        ctx,
                        var_ty_names,
                        live,
                        consumed,
                        active_defers,
                        !arg_borrows,
                        loop_depth,
                        diags,
                    );
                    record_pending_linear_temp(
                        &a.value,
                        arg_borrows,
                        &live_before_a,
                        live,
                        var_ty_names,
                        ctx,
                        &mut active_defers.pending_temps,
                    );
                }
            }
            active_defers.pending_temps.truncate(temp_base);
            false
        }
        ExprKind::RecordLit { fields, .. } => {
            let temp_base = active_defers.pending_temps.len();
            for (_, v) in fields {
                if active_defers.pending_temps.len() > temp_base
                    && let Some(aw_sp) = expr_contains_await(v)
                {
                    for (desc, _) in &active_defers.pending_temps[temp_base..] {
                        diags.push(Diagnostic {
                            code: "E0862".into(),
                            message: format!(
                                "linear resource `{}` cannot be held live across `await` in `{}`",
                                desc, ctx.fn_name
                            ),
                            span: aw_sp,
                            notes: vec![
                                "suspending at `await` inside a record literal would hold earlier `@linear` field values across a suspension point; evaluate `await` first".into(),
                            ],
                            counterexample: BTreeMap::new(),
                        });
                    }
                }
                let live_before = live.clone();
                consume_linear_expr(
                    v,
                    ctx,
                    var_ty_names,
                    live,
                    consumed,
                    active_defers,
                    true,
                    loop_depth,
                    diags,
                );
                record_pending_linear_temp(
                    v,
                    false,
                    &live_before,
                    live,
                    var_ty_names,
                    ctx,
                    &mut active_defers.pending_temps,
                );
            }
            active_defers.pending_temps.truncate(temp_base);
            false
        }
        ExprKind::List(es) | ExprKind::Tuple(es) => {
            let temp_base = active_defers.pending_temps.len();
            for e in es {
                if active_defers.pending_temps.len() > temp_base
                    && let Some(aw_sp) = expr_contains_await(e)
                {
                    for (desc, _) in &active_defers.pending_temps[temp_base..] {
                        diags.push(Diagnostic {
                            code: "E0862".into(),
                            message: format!(
                                "linear resource `{}` cannot be held live across `await` in `{}`",
                                desc, ctx.fn_name
                            ),
                            span: aw_sp,
                            notes: vec![
                                "suspending at `await` inside a tuple/list literal would hold earlier `@linear` elements across a suspension point; evaluate `await` first".into(),
                            ],
                            counterexample: BTreeMap::new(),
                        });
                    }
                }
                let live_before = live.clone();
                consume_linear_expr(
                    e,
                    ctx,
                    var_ty_names,
                    live,
                    consumed,
                    active_defers,
                    true,
                    loop_depth,
                    diags,
                );
                record_pending_linear_temp(
                    e,
                    false,
                    &live_before,
                    live,
                    var_ty_names,
                    ctx,
                    &mut active_defers.pending_temps,
                );
            }
            active_defers.pending_temps.truncate(temp_base);
            false
        }
        ExprKind::MatchPred { scrutinee, .. } => {
            // `.match(Pat)` forbids bindings (`E0306`) and inspects tags/fields without consuming
            // a persistent `@linear` place rooted at a local binding (while rejecting temporary
            // `@linear` rvalues AND temporary-rooted projections such as `make_pair().0.match(_)`).
            fn projection_root<'a>(mut e: &'a Expr) -> &'a Expr {
                loop {
                    match &e.kind {
                        ExprKind::Field { target, .. }
                        | ExprKind::TupleIndex { target, .. }
                        | ExprKind::Index { target, .. } => e = target,
                        _ => return e,
                    }
                }
            }
            let root = projection_root(scrutinee);
            let is_persistent_place = matches!(&root.kind, ExprKind::Ident(_));
            consume_linear_expr(
                scrutinee,
                ctx,
                var_ty_names,
                live,
                consumed,
                active_defers,
                false,
                loop_depth,
                diags,
            );
            if !is_persistent_place {
                let leaked_ty = (ctx.infer_ty_name)(scrutinee, var_ty_names)
                    .filter(|ty| is_linear_ty_name(ty, ctx.linear_records))
                    .or_else(|| {
                        (ctx.infer_ty_name)(root, var_ty_names)
                            .filter(|ty| is_linear_ty_name(ty, ctx.linear_records))
                    });
                if let Some(ty) = leaked_ty {
                    diags.push(Diagnostic {
                        code: "E0821".into(),
                        message: format!(
                            "temporary linear value of type `{}` in `.match(...)` in `{}` is dropped without being consumed",
                            ty, ctx.fn_name
                        ),
                        span: scrutinee.span,
                        notes: vec![
                            "bind the `@linear` value to a local variable before inspecting it with `.match(...)`, then consume it".into(),
                        ],
                        counterexample: BTreeMap::new(),
                    });
                }
            }
            false
        }
        ExprKind::Match { scrutinee, arms } => {
            let scrut_ty = (ctx.infer_ty_name)(scrutinee, var_ty_names);
            let scrut_is_linear = scrut_ty
                .as_deref()
                .is_some_and(|t| is_linear_ty_name(t, ctx.linear_records));
            let pre_scrut_live = live.clone();
            consume_linear_expr(
                scrutinee,
                ctx,
                var_ty_names,
                live,
                consumed,
                active_defers,
                scrut_is_linear,
                loop_depth,
                diags,
            );
            // Track the linear scrutinee while arm guards evaluate so non-binding/wildcard
            // guards like `_ if await ready()` still see the scrutinee as live across `await`.
            let mut moved_scrut_entries: Vec<(String, (String, Span))> = Vec::new();
            if scrut_is_linear {
                for (k, v) in &pre_scrut_live {
                    if !live.contains_key(k) {
                        moved_scrut_entries.push((k.clone(), v.clone()));
                    }
                }
                if moved_scrut_entries.is_empty()
                    && let Some(ref sty) = scrut_ty
                {
                    moved_scrut_entries.push((
                        "<match scrutinee>".to_string(),
                        (sty.clone(), scrutinee.span),
                    ));
                }
            }
            let pre_live = live.clone();
            let mut merged_live: BTreeMap<String, (String, Span)> = BTreeMap::new();
            let mut all_cons: Vec<BTreeMap<String, (String, Span)>> = Vec::new();
            let mut any_non_returning = false;
            for arm in arms {
                let mut arm_live = pre_live.clone();
                let mut arm_cons = consumed.clone();
                let mut arm_tys = var_ty_names.clone();
                let mut arm_locals: Vec<String> = Vec::new();
                if let Some(ref sty) = scrut_ty {
                    for pat in &arm.patterns {
                        bind_linear_pattern(
                            pat,
                            sty,
                            ctx.fn_name,
                            ctx.linear_records,
                            ctx.linear_enum_payloads,
                            ctx.all_variants_linear_enums,
                            &mut arm_tys,
                            &mut arm_live,
                            &mut arm_cons,
                            &mut arm_locals,
                            diags,
                        );
                    }
                }
                if let Some(guard) = &arm.guard {
                    let mut guard_live = arm_live.clone();
                    let mut guard_cons = arm_cons.clone();
                    if scrut_is_linear && arm_locals.is_empty() {
                        for (sk, sv) in &moved_scrut_entries {
                            guard_live.entry(sk.clone()).or_insert_with(|| sv.clone());
                        }
                    }
                    consume_linear_expr(
                        guard,
                        ctx,
                        &mut arm_tys,
                        &mut guard_live,
                        &mut guard_cons,
                        active_defers,
                        false,
                        loop_depth,
                        diags,
                    );
                    for (k, (ty, sp)) in arm_live.iter() {
                        if !guard_live.contains_key(k) && !ctx.e0821_exempt_params.contains(k) {
                            diags.push(Diagnostic {
                                code: "E0821".into(),
                                message: format!(
                                    "linear resource `{}` of type `{}` cannot be consumed inside a `match` guard in `{}`",
                                    k, ty, ctx.fn_name
                                ),
                                span: *sp,
                                notes: vec!["a failed match guard falls through to subsequent arms; consume linear resources inside arm bodies instead".into()],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                }
                let mut arm_ret = false;
                if let ExprKind::Block(ablk) = &arm.body.kind {
                    check_linear_block(
                        ablk,
                        ctx,
                        &mut arm_tys,
                        &mut arm_live,
                        &mut arm_cons,
                        active_defers,
                        &mut arm_ret,
                        loop_depth,
                        diags,
                    );
                } else {
                    arm_ret = consume_linear_expr(
                        &arm.body,
                        ctx,
                        &mut arm_tys,
                        &mut arm_live,
                        &mut arm_cons,
                        active_defers,
                        in_move_pos,
                        loop_depth,
                        diags,
                    );
                }
                if !arm_ret {
                    for local in arm_locals {
                        if let Some((ty, sp)) = arm_live.remove(&local) {
                            diags.push(Diagnostic {
                                code: "E0821".into(),
                                message: format!(
                                    "linear resource `{}` of type `{}` bound in `match` arm of `{}` is dropped without being consumed",
                                    local, ty, ctx.fn_name
                                ),
                                span: sp,
                                notes: vec![format!("consume or return `{}` inside the `match` arm", local)],
                                counterexample: BTreeMap::new(),
                            });
                        }
                    }
                    any_non_returning = true;
                    merged_live.extend(arm_live);
                    all_cons.push(arm_cons);
                }
            }
            if any_non_returning {
                let pre_live_keys: BTreeSet<String> = live.keys().cloned().collect();
                for cmap in all_cons {
                    for (k, v) in cmap {
                        if !merged_live.contains_key(&k) || pre_live_keys.contains(&k) {
                            consumed.insert(k, v);
                        }
                    }
                }
                *live = merged_live;
                false
            } else {
                !arms.is_empty()
            }
        }
        ExprKind::If { cond, then_block, else_branch } => {
            consume_linear_expr(
                cond,
                ctx,
                var_ty_names,
                live,
                consumed,
                active_defers,
                false,
                loop_depth,
                diags,
            );
            let mut live_t = live.clone();
            let mut cons_t = consumed.clone();
            let mut ret_t = false;
            check_linear_block(
                then_block,
                ctx,
                &mut var_ty_names.clone(),
                &mut live_t,
                &mut cons_t,
                active_defers,
                &mut ret_t,
                loop_depth,
                diags,
            );
            if let Some(eb) = else_branch {
                let mut live_e = live.clone();
                let mut cons_e = consumed.clone();
                let mut ret_e = false;
                if let ExprKind::Block(eblk) = &eb.kind {
                    check_linear_block(
                        eblk,
                        ctx,
                        &mut var_ty_names.clone(),
                        &mut live_e,
                        &mut cons_e,
                        active_defers,
                        &mut ret_e,
                        loop_depth,
                        diags,
                    );
                } else {
                    ret_e = consume_linear_expr(
                        eb,
                        ctx,
                        &mut var_ty_names.clone(),
                        &mut live_e,
                        &mut cons_e,
                        active_defers,
                        in_move_pos,
                        loop_depth,
                        diags,
                    );
                }
                if ret_t && ret_e {
                    live.clear();
                    return true;
                }
                let pre_live_keys: BTreeSet<String> = live.keys().cloned().collect();
                let mut merged_live = BTreeMap::new();
                if !ret_t {
                    merged_live.extend(live_t);
                }
                if !ret_e {
                    merged_live.extend(live_e);
                }
                // ONLY merge `consumed` from branches that actually fall through (never from
                // unconditionally returning branches), while preserving MaybeLive consumption
                // for pre-existing live locals so subsequent `break`/reuse catches double consume.
                if !ret_t {
                    for (k, v) in cons_t {
                        if !merged_live.contains_key(&k) || pre_live_keys.contains(&k) {
                            consumed.entry(k).or_insert(v);
                        }
                    }
                }
                if !ret_e {
                    for (k, v) in cons_e {
                        if !merged_live.contains_key(&k) || pre_live_keys.contains(&k) {
                            consumed.entry(k).or_insert(v);
                        }
                    }
                }
                *live = merged_live;
                false
            } else {
                if !ret_t {
                    for (k, (ty, sp)) in live.iter() {
                        if !live_t.contains_key(k) {
                            consumed.entry(k.clone()).or_insert_with(|| (ty.clone(), *sp));
                            if !ctx.e0821_exempt_params.contains(k) {
                                diags.push(Diagnostic {
                                    code: "E0821".into(),
                                    message: format!(
                                        "linear resource `{}` of type `{}` is consumed inside `if` branch without `else` in `{}`",
                                        k, ty, ctx.fn_name
                                    ),
                                    span: *sp,
                                    notes: vec!["consume the resource on both `if` and `else` branches or return inside the `if` branch".into()],
                                    counterexample: BTreeMap::new(),
                                });
                            }
                        }
                    }
                }
                false
            }
        }
        ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
            let mut r = false;
            check_linear_block(
                b,
                ctx,
                var_ty_names,
                live,
                consumed,
                active_defers,
                &mut r,
                loop_depth,
                diags,
            );
            r
        }
        ExprKind::Binary { op, left, right } => {
            consume_linear_expr(
                left,
                ctx,
                var_ty_names,
                live,
                consumed,
                active_defers,
                false,
                loop_depth,
                diags,
            );
            if matches!(op, BinOp::And | BinOp::Or | BinOp::Implies) {
                let mut live_r = live.clone();
                let mut cons_r = consumed.clone();
                consume_linear_expr(
                    right,
                    ctx,
                    var_ty_names,
                    &mut live_r,
                    &mut cons_r,
                    active_defers,
                    false,
                    loop_depth,
                    diags,
                );
                for (k, (ty, sp)) in live.iter() {
                    if !live_r.contains_key(k) && !ctx.e0821_exempt_params.contains(k) {
                        diags.push(Diagnostic {
                            code: "E0821".into(),
                            message: format!(
                                "linear resource `{}` of type `{}` is conditionally consumed in short-circuit right-hand side in `{}`",
                                k, ty, ctx.fn_name
                            ),
                            span: *sp,
                            notes: vec!["short-circuit `&&`/`||`/`=>` may skip the right-hand side; consume linear resources unconditionally or in both `if`/`else` branches".into()],
                            counterexample: BTreeMap::new(),
                        });
                    }
                }
            } else {
                consume_linear_expr(
                    right,
                    ctx,
                    var_ty_names,
                    live,
                    consumed,
                    active_defers,
                    false,
                    loop_depth,
                    diags,
                );
            }
            false
        }
        ExprKind::Try(e) => {
            consume_linear_expr(
                e,
                ctx,
                var_ty_names,
                live,
                consumed,
                active_defers,
                in_move_pos,
                loop_depth,
                diags,
            );
            // Early-return propagation `?` runs enclosing `defer` blocks on the error path;
            // any linear resource still live after defers would be dropped!
            let mut try_live = live.clone();
            let mut try_cons = consumed.clone();
            let mut try_tys = var_ty_names.clone();
            let mut scratch_diags = Vec::new();
            let defers_to_run: Vec<&Block> =
                active_defers.defers.iter().map(|(b, _)| *b).collect();
            run_deferred_blocks(
                &defers_to_run,
                ctx,
                &mut try_tys,
                &mut try_live,
                &mut try_cons,
                &mut scratch_diags,
            );
            for (v, (ty, _)) in try_live.iter() {
                if ctx.e0821_exempt_params.contains(v) {
                    continue;
                }
                diags.push(Diagnostic {
                    code: "E0821".into(),
                    message: format!(
                        "`?` early return in `{}` would drop unconsumed linear resource `{}` of type `{}`",
                        ctx.fn_name, v, ty
                    ),
                    span: expr.span,
                    notes: vec!["handle the error explicitly (consuming/rolling back the linear resource) instead of using `?` while it is live".into()],
                    counterexample: BTreeMap::new(),
                });
            }
            for (desc, _) in &active_defers.pending_temps {
                diags.push(Diagnostic {
                    code: "E0821".into(),
                    message: format!(
                        "`?` early return in `{}` would drop unconsumed linear temporary `{}`",
                        ctx.fn_name, desc
                    ),
                    span: expr.span,
                    notes: vec!["evaluate `?` before constructing or passing `@linear` sibling arguments/fields".into()],
                    counterexample: BTreeMap::new(),
                });
            }
            false
        }
        ExprKind::Await(e) => {
            consume_linear_expr(
                e,
                ctx,
                var_ty_names,
                live,
                consumed,
                active_defers,
                false,
                loop_depth,
                diags,
            );
            // VF-08 / DEF-156 (`E0862`): Any `@linear` resource live across an `await`
            // suspension point (including owned `@mem.consume` params, owning-method `self`,
            // defer-scheduled locals, and match scrutinees during guards) risks silent drop/leak
            // if the stackless coroutine frame is cancelled.
            for (v, (ty, _)) in live.iter() {
                diags.push(Diagnostic {
                    code: "E0862".into(),
                    message: format!(
                        "linear resource `{}` of type `{}` cannot be held live across `await` in `{}`",
                        v, ty, ctx.fn_name
                    ),
                    span: expr.span,
                    notes: vec![
                        "suspending at `await` may cancel the coroutine frame and silently drop live `@linear` resources; consume, commit, or rollback the resource before `await`".into(),
                    ],
                    counterexample: BTreeMap::new(),
                });
            }
            false
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::TryCast { expr: e, .. }
        | ExprKind::ArrayRepeat { value: e, .. }
        | ExprKind::GenericInst { expr: e, .. } => {
            consume_linear_expr(
                e,
                ctx,
                var_ty_names,
                live,
                consumed,
                active_defers,
                in_move_pos,
                loop_depth,
                diags,
            )
        }
        ExprKind::Range { start: a, end: b } => {
            consume_linear_expr(
                a,
                ctx,
                var_ty_names,
                live,
                consumed,
                active_defers,
                false,
                loop_depth,
                diags,
            );
            consume_linear_expr(
                b,
                ctx,
                var_ty_names,
                live,
                consumed,
                active_defers,
                false,
                loop_depth,
                diags,
            );
            false
        }
        ExprKind::RecordUpdate { base, fields, .. } => {
            let temp_base = active_defers.pending_temps.len();
            let base_ty = (ctx.infer_ty_name)(base, var_ty_names);
            let base_is_lin = base_ty
                .as_deref()
                .is_some_and(|t| is_linear_ty_name(t, ctx.linear_records));
            let live_before_base = live.clone();
            consume_linear_expr(
                base,
                ctx,
                var_ty_names,
                live,
                consumed,
                active_defers,
                base_is_lin,
                loop_depth,
                diags,
            );
            record_pending_linear_temp(
                base,
                !base_is_lin,
                &live_before_base,
                live,
                var_ty_names,
                ctx,
                &mut active_defers.pending_temps,
            );
            for (_, v) in fields {
                if active_defers.pending_temps.len() > temp_base
                    && let Some(aw_sp) = expr_contains_await(v)
                {
                    for (desc, _) in &active_defers.pending_temps[temp_base..] {
                        diags.push(Diagnostic {
                            code: "E0862".into(),
                            message: format!(
                                "linear resource `{}` cannot be held live across `await` in `{}`",
                                desc, ctx.fn_name
                            ),
                            span: aw_sp,
                            notes: vec![
                                "suspending at `await` inside a record update would hold earlier `@linear` values across a suspension point; evaluate `await` first".into(),
                            ],
                            counterexample: BTreeMap::new(),
                        });
                    }
                }
                let live_before = live.clone();
                consume_linear_expr(
                    v,
                    ctx,
                    var_ty_names,
                    live,
                    consumed,
                    active_defers,
                    true,
                    loop_depth,
                    diags,
                );
                record_pending_linear_temp(
                    v,
                    false,
                    &live_before,
                    live,
                    var_ty_names,
                    ctx,
                    &mut active_defers.pending_temps,
                );
            }
            active_defers.pending_temps.truncate(temp_base);
            false
        }
        _ => false,
    }
}
